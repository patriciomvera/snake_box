import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s36322 : Store4 := (node (node (node (node (node (node (lf 106505) (lf 3457321) (lf 106505) (lf 106505)) (node (lf 129205167038635) (lf 9371729710346070769708) (lf 129205167038635) (lf 129205167038635)) (node (lf 125358017413317) (lf 1157559256599134258) (lf 125358017413317) (lf 125358017413317)) (node (lf 1056849) (lf 693636810684973078) (lf 1056849) (lf 1056849))) (node (node (lf 11745353871) (lf 3408225) (lf 11745353871) (lf 11745353871)) (node (lf 16174686353) (lf 9372062982216054931510) (lf 16174686353) (lf 16174686353)) (node (lf 52232104534031) (lf 8707502788712033533960) (lf 52232104534031) (lf 52232104534031)) (node (lf 139104127639757) (lf 1062939679261245476) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 13745439023113) (lf 7896026197850478526480) (lf 13745439023113) (lf 13745439023113)) (node (lf 7010591510958326464662) (lf 1157502079175065608) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134705007206597) (lf 9224254817156718952456) (lf 134705007206597) (lf 134705007206597)) (node (lf 66528440148023) (lf 135251339690026) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 86441664369572614550798350) (lf 9150422815860589019164) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 8389107741) (lf 1157516373631746068) (lf 8389107741) (lf 8389107741)) (node (lf 122610245066907) (lf 9224254819355742208012) (lf 122610245066907) (lf 122610245066907)) (lf 139105067245805))) (node (node (node (lf 91269532598408) (lf 3227955) (lf 91269532598408) (lf 91269532598408)) (node (lf 103915460059301) (lf 9298239971626505338924) (lf 103915460059301) (lf 103915460059301)) (node (lf 50033081294923) (lf 141303619682374) (lf 50033081294923) (lf 50033081294923)) (node (lf 9445732885817342951584) (lf 107762206408726) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 79724190736521) (lf 3539313) (lf 79724190736521) (lf 79724190736521)) (node (lf 64325255864371) (lf 9371927876426256826426) (lf 64325255864371) (lf 64325255864371)) (node (lf 7583965261) (lf 7231799291609604079624) (lf 7583965261) (lf 7583965261)) (node (lf 9298226494919463764140) (lf 9002776811174164250662) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 32437673631771) (lf 7895918115857467949080) (lf 32437673631771) (lf 32437673631771)) (node (lf 12416622745) (lf 1098966828892192776) (lf 12416622745) (lf 12416622745)) (node (lf 135804653068499) (lf 9002956938666584981512) (lf 135804653068499) (lf 135804653068499)) (node (lf 1144050111280234678) (lf 9076743938051301589042) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1319071) (lf 9372062967922403770396) (lf 1319071) (lf 1319071)) (node (lf 4228309023) (lf 1157522970835828758) (lf 4228309023) (lf 4228309023)) (node (lf 8389369947) (lf 6125057700878335901710) (lf 8389369947) (lf 8389369947)) (lf 1153061708849987774))) (node (node (node (lf 900812294652559497) (lf 3547567) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 8707709974640019669132) (lf 9371765743541136310324) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 42336231399437) (lf 17248977012) (lf 42336231399437) (lf 42336231399437)) (node (lf 974887) (lf 765696603746287642) (lf 974887) (lf 974887))) (node (node (lf 46732801155093) (lf 3244411) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702591025317) (lf 9150548944137946316878) (lf 134702591025317) (lf 134702591025317)) (node (lf 50033618231379) (lf 90169080578056) (lf 50033618231379) (lf 50033618231379)) (node (lf 16309182643) (lf 11140644902) (lf 16309182643) (lf 16309182643))) (node (node (lf 119859250970779) (lf 7379409283991684235292) (lf 119859250970779) (lf 119859250970779)) (node (lf 67623924883483) (lf 882794047046451212) (lf 67623924883483) (lf 67623924883483)) (node (lf 14564384981) (lf 7231790286609372577804) (lf 14564384981) (lf 14564384981)) (node (lf 69827377979451) (lf 1062960569982206022) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 3691372583) (lf 7379535385880762466334) (lf 3691372583) (lf 3691372583)) (node (lf 516153) (lf 17248239642) (lf 516153) (lf 516153)) (node (lf 14832738461) (lf 1125977980356050958) (lf 14832738461) (lf 14832738461)) (lf 3482023))) (node (node (node (lf 112161729937549) (lf 3490125) (lf 112161729937549) (lf 112161729937549)) (node (lf 3288719377) (lf 9297996782744185028662) (lf 3288719377) (lf 3288719377)) (node (lf 130306155323589) (lf 7748263089678137262088) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906726059) (lf 6272640672762163413028) (lf 15906726059) (lf 15906726059))) (node (node (lf 47832447049751) (lf 3539327) (lf 47832447049751) (lf 47832447049751)) (node (lf 93696104730989123407855638) (lf 9372081014206750490710) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327135043605) (lf 93467615510536) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905641074869) (lf 882798990151155754) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 8117288054694580748428) (lf 7600842270470639566876) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 138001260109979) (lf 747686058359308302) (lf 138001260109979) (lf 138001260109979)) (node (lf 52232909840411) (lf 7453232280287582666764) (lf 52232909840411) (lf 52232909840411)) (node (lf 9372081034555501134010) (lf 1108019656671526982) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 12416524455) (lf 8043744273325080887326) (lf 12416524455) (lf 12416524455)) (node (lf 1548449) (lf 1157554857747251238) (lf 1548449) (lf 1548449)) (node (lf 14967070879) (lf 765693305211404308) (lf 14967070879) (lf 14967070879)) (lf 3522841)))) (node (node (node (node (lf 172045) (lf 3195179) (lf 172045) (lf 172045)) (node (lf 128655344124075) (lf 8855274919476792344620) (lf 128655344124075) (lf 128655344124075)) (node (lf 1468220762757857351) (lf 909834887673495620) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1827025) (lf 90170020102166) (lf 1827025) (lf 1827025))) (node (node (lf 1187857) (lf 3514795) (lf 1187857) (lf 1187857)) (node (lf 168229171789875) (lf 8855355991966666555450) (lf 168229171789875) (lf 168229171789875)) (node (lf 114912858300559) (lf 6124985639985762959368) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507057823917) (lf 115459727441956) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 84628054252200188107194376) (lf 8043681215233716191248) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 3825655833) (lf 738678858701897736) (lf 3825655833) (lf 3825655833)) (node (lf 9003002018649834406084) (lf 9127378952) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905775538391) (lf 882803388197666866) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 122606218076311) (lf 8043699236229295472668) (lf 122606218076311) (lf 122606218076311)) (node (lf 16980091067) (lf 141297176854548) (lf 16980091067) (lf 16980091067)) (node (lf 138003407855819) (lf 9395814412) (lf 138003407855819) (lf 138003407855819)) (lf 9445872513899808129212))) (node (node (node (lf 40133852274697) (lf 3391797) (lf 40133852274697) (lf 40133852274697)) (node (lf 130303739125901) (lf 9372080991117006307372) (lf 130303739125901) (lf 130303739125901)) (node (lf 120410416455883) (lf 1157554860163170378) (lf 120410416455883) (lf 120410416455883)) (node (lf 16242262244) (lf 10066903062) (lf 16242262244) (lf 16242262244))) (node (node (lf 114908697043081) (lf 3309941) (lf 114908697043081) (lf 114908697043081)) (node (lf 64324987412501) (lf 9298276008120105762874) (lf 64324987412501) (lf 64324987412501)) (node (lf 7583965201) (lf 9002686722688942260232) (lf 7583965201) (lf 7583965201)) (node (lf 1657395039200477232) (lf 801731997835083814) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 1270046982769180699) (lf 9371864807339775852568) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 16711622809) (lf 1125988426656464904) (lf 16711622809) (lf 16711622809)) (node (lf 1108007568621101266) (lf 9076861008551869251592) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 113643749955258445950812216) (lf 9224480020227832070194) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1351717) (lf 6862963501421172195358) (lf 1351717) (lf 1351717)) (node (lf 8523341855) (lf 1157554856673509398) (lf 8523341855) (lf 8523341855)) (node (lf 6241820701) (lf 91268994875406) (lf 6241820701) (lf 6241820701)) (lf 1056889))) (node (node (node (lf 24740957921293) (lf 3424585) (lf 24740957921293) (lf 24740957921293)) (node (lf 25841409253391) (lf 7600977391653600460852) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344237589254090412032012) (lf 1157560360539963508) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16712081609) (lf 107762474844186) (lf 16712081609) (lf 16712081609))) (node (node (lf 117108525703317) (lf 3375485) (lf 117108525703317) (lf 117108525703317)) (node (lf 134702322458773) (lf 9371927887421373104206) (lf 134702322458773) (lf 134702322458773)) (node (lf 120410953392339) (lf 6272640657369000624136) (lf 120410953392339) (lf 120410953392339)) (node (lf 68727597867061) (lf 111061815083046) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 51129237069845) (lf 7895918118056491204636) (lf 51129237069845) (lf 51129237069845)) (node (lf 103916399648923) (lf 1157540562351046668) (lf 103916399648923) (lf 103916399648923)) (node (lf 14564368585) (lf 675616914617319436) (lf 14564368585) (lf 14564368585)) (node (lf 1702428837122097210) (lf 1126010965704917062) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 12282306727) (lf 7896044219945569435678) (lf 12282306727) (lf 12282306727)) (node (lf 466993) (lf 882795697723179044) (lf 466993) (lf 466993)) (node (lf 6376087631) (lf 6124994653782087483412) (lf 6376087631) (lf 6376087631)) (lf 3211535))) (node (node (node (lf 25840603766799) (lf 3162451) (lf 25840603766799) (lf 25840603766799)) (node (lf 3288670225) (lf 7896134305132256542774) (lf 3288670225) (lf 3288670225)) (node (lf 121509793800333) (lf 9076428662987640897544) (lf 121509793800333) (lf 121509793800333)) (node (lf 1126029664986939562) (lf 9002758795676143108132) (lf 1126029664986939562) (lf 1126029664986939562))) (node (node (lf 10671562903) (lf 6862891436130552741904) (lf 10671562903) (lf 10671562903)) (node (lf 135802102669491) (lf 9372063014101892137072) (lf 135802102669491) (lf 135802102669491)) (node (lf 119311307530437) (lf 7453286321284087955464) (lf 119311307530437) (lf 119311307530437)) (node (lf 134705544077493) (lf 945849385739665450) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1302559) (lf 6863008536317934354460) (lf 1302559) (lf 1302559)) (node (lf 9224227824150620029082) (lf 10805690382) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 67626072694811) (lf 9002758782482003574796) (lf 67626072694811) (lf 67626072694811)) (node (lf 9372076526007534436538) (lf 9076743951245441122378) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 101716168319113) (lf 9371927861033094037534) (lf 101716168319113) (lf 101716168319113)) (node (lf 2105529) (lf 1107976778603741222) (lf 2105529) (lf 2105529)) (node (lf 17114587343) (lf 97866467393556) (lf 17114587343) (lf 17114587343)) (lf 3375389)))) (node (node (node (node (lf 565269) (lf 3326251) (lf 565269) (lf 565269)) (node (lf 59926403964965) (lf 7600977387255553949740) (lf 59926403964965) (lf 59926403964965)) (node (lf 12101460473106039078920) (lf 1157559257807093828) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1810641) (lf 7748380190965030502422) (lf 1810641) (lf 1810641))) (node (node (lf 26939175854089) (lf 3342701) (lf 26939175854089) (lf 26939175854089)) (node (lf 133603213615283) (lf 9298086856935755857978) (lf 133603213615283) (lf 133603213615283)) (node (lf 114363102478478) (lf 7748299118475156291592) (lf 114363102478478) (lf 114363102478478)) (node (lf 139104127590605) (lf 137449960325156) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 101715094446217) (lf 9372026932528314974224) (lf 101715094446217) (lf 101715094446217)) (node (lf 3825541145) (lf 882794046778015752) (lf 3825541145) (lf 3825541145)) (node (lf 1761367) (lf 7748542312855034740744) (lf 1761367) (lf 1761367)) (node (lf 136905775308983) (lf 1062947375842639922) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 8191210140627843104918) (lf 9371900838335818137628) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12684992669) (lf 1157559254585868308) (lf 12684992669) (lf 12684992669)) (node (lf 9224371956933029675210) (lf 115458116829196) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 115457138711704186634616894))) (node (node (node (lf 13490069641) (lf 3359035) (lf 13490069641) (lf 13490069641)) (node (lf 103915460010125) (lf 9298077843139431333934) (lf 103915460010125) (lf 103915460010125)) (node (lf 119860593524939) (lf 1157554860700041298) (lf 119860593524939) (lf 119860593524939)) (node (lf 1876133) (lf 135249997512726) (lf 1876133) (lf 1876133))) (node (node (lf 7674638256168252850312) (lf 3408249) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 101716973740197) (lf 9371873843126332932172) (lf 101716973740197) (lf 101716973740197)) (node (lf 14027448465) (lf 7748326140072920563720) (lf 14027448465) (lf 14027448465)) (node (lf 16846332147) (lf 9224173768856100552742) (lf 16846332147) (lf 16846332147))) (node (node (lf 102815008792731) (lf 9298275989428408090648) (lf 102815008792731) (lf 102815008792731)) (node (lf 67624059232283) (lf 1157506477490077708) (lf 67624059232283) (lf 67624059232283)) (node (lf 5973401685) (lf 9076897037348888281096) (lf 5973401685) (lf 5973401685)) (node (lf 136905775554777) (lf 1098986069003124804) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 125905692598437) (lf 9371729702649489375262) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114325179) (lf 1157559254720086038) (lf 17114325179) (lf 17114325179)) (node (lf 14832853205) (lf 97866064740366) (lf 14832853205) (lf 14832853205)) (lf 2105593))) (node (node (node (lf 5167751181) (lf 3162443) (lf 5167751181) (lf 5167751181)) (node (lf 96218744414351) (lf 9371873829932193398836) (lf 96218744414351) (lf 96218744414351)) (node (lf 130306155323595) (lf 5534653800828964536328) (lf 130306155323595) (lf 130306155323595)) (node (lf 136355549839560) (lf 1098962979258941466) (lf 136355549839560) (lf 136355549839560))) (node (node (lf 116558702772373) (lf 3473789) (lf 116558702772373) (lf 116558702772373)) (node (lf 9002857885867424645268) (lf 9371909876321398472788) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119861130461395) (lf 7748380183268449107976) (lf 119861130461395) (lf 119861130461395)) (node (lf 1675405039931916340) (lf 9224317884044176670758) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 85837127663781805736280076) (lf 9297870667660967264284) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 105015911276715) (lf 1157559254048997388) (lf 105015911276715) (lf 105015911276715)) (node (lf 14564270233) (lf 84671790792716) (lf 14564270233) (lf 14564270233)) (node (lf 139105067163867) (lf 1108000964973576262) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 22542605918217) (lf 9297996769550045495326) (lf 22542605918217) (lf 22542605918217)) (node (lf 96718788214909369626001440) (lf 1157554857613033508) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8523604055) (lf 90169885884436) (lf 8523604055) (lf 8523604055)) (lf 3457297))) (node (node (node (lf 1216014782356914191) (lf 3293523) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 11879702697) (lf 8043744286519220420662) (lf 11879702697) (lf 11879702697)) (node (lf 8117504253868195217548) (lf 5682236760618164142088) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129722466349) (lf 765702101304426532) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 14429659287) (lf 8043492064049366286352) (lf 14429659287) (lf 14429659287)) (node (lf 135802505322675) (lf 88520082333708) (lf 135802505322675) (lf 135802505322675)) (node (lf 134705007206611) (lf 9076599799773481287688) (lf 134705007206611) (lf 134705007206611)) (node (lf 9150688575524852891828) (lf 1107978974740922410) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 34636696870927) (lf 9371765730346996776988) (lf 34636696870927) (lf 34636696870927)) (node (lf 4094124085) (lf 1157562552718147598) (lf 4094124085) (lf 4094124085)) (node (lf 104576584825608357357895706) (lf 765688907164893196) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727329366109) (lf 9076861049233799479378) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6789194545579406164104) (lf 9372080983420424912926) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 9445588753034933305504) (lf 909820594022334506) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 778333) (lf 1062930883168223252) (lf 778333) (lf 778333)) (lf 3490077)))) (node (node (node (node (lf 1368201) (lf 3506477) (lf 1368201) (lf 1368201)) (node (lf 90673421238059478307651596) (lf 9298113870836938735660) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 119310502109321) (lf 2105414) (lf 119310502109321) (lf 119310502109321)) (node (lf 2105561) (lf 9224119716864478986262) (lf 2105561) (lf 2105561))) (node (node (lf 82208726765350394861289480) (lf 3441009) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 133053122248883) (lf 9371900854828492554298) (lf 133053122248883) (lf 133053122248883)) (node (lf 5436465229) (lf 5682272789415183171592) (lf 5436465229) (lf 5436465229)) (node (lf 9298240007368016167116) (lf 7453250308979743342630) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 7969822190145161576596) (lf 6862891440528599253016) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12416639145) (lf 1157540562082611208) (lf 12416639145) (lf 12416639145)) (node (lf 65427317907479) (lf 9076707886164538376200) (lf 65427317907479) (lf 65427317907479)) (node (lf 1144050661371822294) (lf 1125997771565350962) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 270367) (lf 9150566931048665137180) (lf 270367) (lf 270367)) (node (lf 4228341807) (lf 1157515274254319638) (lf 4228341807) (lf 4228341807)) (node (lf 9224362949183415074970) (lf 137448349712396) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 140204578889919))) (node (node (node (lf 92919001391241) (lf 3440961) (lf 92919001391241) (lf 92919001391241)) (node (lf 6936768500368374268044) (lf 9372026949020989390894) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1679437) (lf 17248911468) (lf 1679437) (lf 1679437)) (node (lf 16443547845) (lf 7453232287984164061210) (lf 16443547845) (lf 16443547845))) (node (node (lf 29139004497941) (lf 3506553) (lf 29139004497941) (lf 29139004497941)) (node (lf 99517816152213) (lf 9372026965513663807564) (lf 99517816152213) (lf 99517816152213)) (node (lf 16174948553) (lf 7231862342004387381256) (lf 16174948553) (lf 16174948553)) (node (lf 16577880275) (lf 107763280150566) (lf 16577880275) (lf 16577880275))) (node (node (lf 102265185861787) (lf 6346391615862070296604) (lf 102265185861787) (lf 102265185861787)) (node (lf 67624193450011) (lf 747686058225090572) (lf 67624193450011) (lf 67624193450011)) (node (lf 5973385241) (lf 639588117598289932) (lf 5973385241) (lf 5973385241)) (node (lf 16712114361) (lf 115461874925636) (lf 16712114361) (lf 16712114361))) (node (node (lf 125355869667493) (lf 6863008537417445982238) (lf 125355869667493) (lf 125355869667493)) (node (lf 12819226783) (lf 1157522971104264218) (lf 12819226783) (lf 12819226783)) (node (lf 14832804045) (lf 1062927584633339918) (lf 14832804045) (lf 14832804045)) (lf 3318163))) (node (node (node (lf 112711552868493) (lf 3293515) (lf 112711552868493) (lf 112711552868493)) (node (lf 792729753094504590) (lf 9372026952319524274228) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 112713566560397) (lf 6272523563778688778248) (lf 112713566560397) (lf 112713566560397)) (node (lf 136355549610152) (lf 115459056353306) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 1237015) (lf 3383707) (lf 1237015) (lf 1237015)) (node (lf 30239992635415) (lf 9150666042126304673878) (lf 30239992635415) (lf 30239992635415)) (node (lf 1744981) (lf 9076545756577952743432) (lf 1744981) (lf 1744981)) (node (lf 134706483601589) (lf 137450094542886) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 121506572230797) (lf 6862963500321660567580) (lf 121506572230797) (lf 121506572230797)) (node (lf 138001528610987) (lf 725160913396727822) (lf 138001528610987) (lf 138001528610987)) (node (lf 67626206978075) (lf 90169349013516) (lf 67626206978075) (lf 67626206978075)) (node (lf 140204578660539) (lf 1126029657402867782) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 101716168335525) (lf 9371864810638310735902) (lf 101716168335525) (lf 101716168335525)) (node (lf 1564833) (lf 1157518573862993958) (lf 1564833) (lf 1564833)) (node (lf 8523603999) (lf 7453232284685629177876) (lf 8523603999) (lf 8523603999)) (lf 3408153))) (node (node (node (lf 11745239183) (lf 3539285) (lf 11745239183) (lf 11745239183)) (node (lf 11879686289) (lf 9298140897932261146678) (lf 11879686289) (lf 11879686289)) (node (lf 8707854109071898083468) (lf 7231763262812585050120) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1639371844329504812) (lf 882795691616272420) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 118209782210711) (lf 9371720687753653223440) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015642742935) (lf 141303619682337) (lf 105015642742935) (lf 105015642742935)) (node (lf 134704470319253) (lf 8707745983091911983112) (lf 134704470319253) (lf 134704470319253)) (node (lf 8523817079) (lf 115460130095146) (lf 8523817079) (lf 8523817079))) (node (node (lf 52228882882575) (lf 7822257242551085383708) (lf 52228882882575) (lf 52228882882575)) (node (lf 4094074909) (lf 1157509776561881108) (lf 4094074909) (lf 4094074909)) (node (lf 121510733373595) (lf 882782497476739084) (lf 121510733373595) (lf 121510733373595)) (node (lf 114852675792889672658419772) (lf 137455329034356) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 163830319906859) (lf 9371864816135868874792) (lf 163830319906859) (lf 163830319906859)) (node (lf 117111747322053) (lf 1125993376136511530) (lf 117111747322053) (lf 117111747322053)) (node (lf 761937) (lf 1125981278890934292) (lf 761937) (lf 761937)) (lf 3490079))))) (node (node (node (node (node (lf 172041) (lf 3506473) (lf 172041) (lf 172041)) (node (lf 102266259734699) (lf 9371765739143089799212) (lf 102266259734699) (lf 102266259734699)) (node (lf 125358554284229) (lf 1157560356110778418) (lf 125358554284229) (lf 125358554284229)) (node (lf 106390194915959185433296928) (lf 6125057705276382412822) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 13892837519) (lf 3440993) (lf 13892837519) (lf 13892837519)) (node (lf 1466419) (lf 9372080996614564446262) (lf 1466419) (lf 1466419)) (node (lf 12322848423588720623686) (lf 78074452492296) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 139104127639725) (lf 11006427172) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 84626873552489231146975240) (lf 9371765723749927010320) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 9076653869361651925158) (lf 725157614459142152) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510330671253) (lf 909801896486158344) (lf 121510330671253) (lf 121510330671253)) (node (lf 8523800631) (lf 137450362978346) (lf 8523800631) (lf 8523800631))) (node (node (lf 86441664369572614550765582) (lf 9297996768450533867548) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12685107381) (lf 801729254290505748) (lf 12685107381) (lf 12685107381)) (node (lf 138003676356811) (lf 909804095509413900) (lf 138003676356811) (lf 138003676356811)) (lf 139105067245757))) (node (node (node (lf 1122313) (lf 3277107) (lf 1122313) (lf 1122313)) (node (lf 95119232770189) (lf 9372026947921477763116) (lf 95119232770189) (lf 95119232770189)) (node (lf 181424653697099) (lf 135247849635873) (lf 181424653697099) (lf 181424653697099)) (node (lf 1925349) (lf 909809593067552790) (lf 1925349) (lf 1925349))) (node (node (lf 97316511015053) (lf 3178869) (lf 97316511015053) (lf 97316511015053)) (node (lf 64325524299827) (lf 9150666026733141884986) (lf 64325524299827) (lf 64325524299827)) (node (lf 5436448785) (lf 675614715594063880) (lf 5436448785) (lf 5436448785)) (node (lf 9298240007367613317292) (lf 9076563787469136674854) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 50029859676187) (lf 8043492068447412797464) (lf 50029859676187) (lf 50029859676187)) (node (lf 16711622837) (lf 1157559253780561928) (lf 16711622837) (lf 16711622837)) (node (lf 122609976631447) (lf 9076743914961557405704) (lf 122609976631447) (lf 122609976631447)) (node (lf 2039929) (lf 9076861031641613434930) (lf 2039929) (lf 2039929))) (node (node (lf 1319069) (lf 6862945487022662680606) (lf 1319069) (lf 1319069)) (node (lf 8523341879) (lf 141297311072278) (lf 8523341879) (lf 8523341879)) (node (lf 6241869853) (lf 7231862345302922264590) (lf 6241869853) (lf 6241869853)) (lf 2105473))) (node (node (node (lf 1155085) (lf 3211591) (lf 1155085) (lf 1155085)) (node (lf 8707709976289488437388) (lf 7822257255745224917044) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 59928551710733) (lf 17248993398) (lf 59928551710733) (lf 59928551710733)) (node (lf 581671) (lf 93468823470106) (lf 581671) (lf 581671))) (node (node (lf 3557007381) (lf 3277179) (lf 3557007381) (lf 3557007381)) (node (lf 134702591025301) (lf 9298122896727891165262) (lf 134702591025301) (lf 134702591025301)) (node (lf 185823237144659) (lf 9002749773083725561864) (lf 185823237144659) (lf 185823237144659)) (node (lf 9224480056519836713138) (lf 1098969576328708134) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1286173) (lf 7526983236581629083676) (lf 1286173) (lf 1286173)) (node (lf 94902964506261946789871642) (lf 88520081850380) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 14564384969) (lf 666609715362562060) (lf 14564384969) (lf 14564384969)) (node (lf 68727731871803) (lf 13556596806) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1324087980348211239) (lf 7527109338470707314718) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 516145) (lf 1157559254988521498) (lf 516145) (lf 516145)) (node (lf 16980353181) (lf 8707773007988211138574) (lf 16980353181) (lf 16980353181)) (lf 3514795))) (node (node (node (lf 112161730035853) (lf 3539277) (lf 112161730035853) (lf 112161730035853)) (node (lf 7583703087) (lf 9371783759039157452854) (lf 7583703087) (lf 7583703087)) (node (lf 114912724033677) (lf 8707493781512778776584) (lf 114912724033677) (lf 114912724033677)) (node (lf 16846250187) (lf 7231871364596804927524) (lf 16846250187) (lf 16846250187))) (node (node (lf 1252047977422454807) (lf 7895891089861657165840) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 93696104730988573316399126) (lf 9298239996915272777818) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 102762089264516544363790356) (lf 9076563770976462258184) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139104664461525) (lf 107763548586026) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 8117414157133615939732) (lf 8043564128240474112028) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 138001260044443) (lf 882794047180668942) (lf 138001260044443) (lf 138001260044443)) (node (lf 67626341195803) (lf 7748380185467472363532) (lf 67626341195803) (lf 67626341195803)) (node (lf 9372081034555501002938) (lf 1126034055449444422) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 11342766217) (lf 8855419026968287068190) (lf 11342766217) (lf 11342766217)) (node (lf 2105533) (lf 11141390374) (lf 2105533) (lf 2105533)) (node (lf 14967038159) (lf 7748398204264028389396) (lf 14967038159) (lf 14967038159)) (lf 3244315)))) (node (node (node (node (lf 303117) (lf 3244331) (lf 303117) (lf 303117)) (node (lf 1417261) (lf 9150422824656682041388) (lf 1417261) (lf 1417261)) (node (lf 1646665) (lf 1157554859760517188) (lf 1646665) (lf 1646665)) (node (lf 2105567) (lf 6272640665065582018582) (lf 2105567) (lf 2105567))) (node (node (lf 9346855575561) (lf 3539297) (lf 9346855575561) (lf 9346855575561)) (node (lf 168229171806259) (lf 9298077849736501100602) (lf 168229171806259) (lf 168229171806259)) (node (lf 122609439694991) (lf 7231790284410349322248) (lf 122609439694991) (lf 122609439694991)) (node (lf 139104396091597) (lf 129753378816036) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 84122774184073) (lf 9371864802941729341456) (lf 84122774184073) (lf 84122774184073)) (node (lf 8120639543) (lf 747686057956655112) (lf 8120639543) (lf 8120639543)) (node (lf 8117540287063797563540) (lf 1098953083654291464) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 136905775538359) (lf 107764085456946) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 105014032031887) (lf 9371864809538799108124) (lf 105014032031887) (lf 105014032031887)) (node (lf 12685058221) (lf 909815645347594260) (lf 12685058221) (lf 12685058221)) (node (lf 120410684874907) (lf 1098955282677547020) (lf 120410684874907) (lf 120410684874907)) (lf 9445872510601273245884))) (node (node (node (lf 40134926082057) (lf 3424565) (lf 40134926082057) (lf 40134926082057)) (node (lf 97318390243469) (lf 9371756733043346669614) (lf 97318390243469) (lf 97318390243469)) (node (lf 129206509478091) (lf 13557309514) (lf 129206509478091) (lf 129206509478091)) (node (lf 1941733) (lf 1098960780235685910) (lf 1941733) (lf 1941733))) (node (node (lf 114910844559501) (lf 3342709) (lf 114910844559501) (lf 114910844559501)) (node (lf 93091568025198314593337380) (lf 9372062984415078187066) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14027448525) (lf 7231817306008113594376) (lf 14027448525) (lf 14027448525)) (node (lf 13577380161132188794928) (lf 7748434242956652068902) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 1270064574955225115) (lf 7896134288639582126104) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 1531963) (lf 725157614727577612) (lf 1531963) (lf 1531963)) (node (lf 999917878962176150) (lf 134149546344456) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 13872528070710259286072) (lf 909834881834991684) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 3557105701) (lf 8043555122140730982430) (lf 3557105701) (lf 3557105701)) (node (lf 12819325111) (lf 10805755926) (lf 12819325111) (lf 12819325111)) (node (lf 8389369933) (lf 9002758783581515202574) (lf 8389369933) (lf 8389369933)) (lf 1056881))) (node (node (node (lf 42333143965709) (lf 3457353) (lf 42333143965709) (lf 42333143965709)) (node (lf 97318524510375) (lf 9298077846437966217268) (lf 97318524510375) (lf 97318524510375)) (node (lf 100344827939109294114947084) (lf 1157562559563251828) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16712081577) (lf 909811792090808346) (lf 16712081577) (lf 16712081577))) (node (node (lf 117110136316053) (lf 3391869) (lf 117110136316053) (lf 117110136316053)) (node (lf 6936804533563976614036) (lf 9372026966613175435342) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 133605361361107) (lf 7231871349203642138632) (lf 133605361361107) (lf 133605361361107)) (node (lf 66528305913909) (lf 9224281855247157641254) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 33537051025421) (lf 8043492070646436053020) (lf 33537051025421) (lf 33537051025421)) (node (lf 103916399583387) (lf 1157554856002420748) (lf 103916399583387) (lf 103916399583387)) (node (lf 16711885013) (lf 82472767504396) (lf 16711885013) (lf 16711885013)) (node (lf 1702429936633724986) (lf 1062964968028782662) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 12282355879) (lf 8043618172535514284062) (lf 12282355879) (lf 12282355879)) (node (lf 1056825) (lf 90170758578212) (lf 1056825) (lf 1056825)) (node (lf 8523604059) (lf 693635711173345300) (lf 8523604059) (lf 8523604059)) (lf 3375377))) (node (node (node (lf 43432789811215) (lf 3195219) (lf 43432789811215) (lf 43432789811215)) (node (lf 7583703081) (lf 9150512902146787754038) (lf 7583703081) (lf 7583703081)) (node (lf 130305886822541) (lf 9224002615577585745928) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941613) (lf 9076545771971115532324) (lf 1941613) (lf 1941613))) (node (node (lf 100615985504407) (lf 8043483056850111528976) (lf 100615985504407) (lf 100615985504407)) (node (lf 101717107859607) (lf 9372081028500401651824) (lf 101717107859607) (lf 101717107859607)) (node (lf 134704738771155) (lf 7748434226463977652232) (lf 134704738771155) (lf 134704738771155)) (node (lf 9298276040563618513108) (lf 1062942977796128810) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 17044242358287) (lf 7527091322972686172188) (lf 17044242358287) (lf 17044242358287)) (node (lf 9224227824150619963546) (lf 17248141326) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 67626072629275) (lf 9076545758776975998988) (lf 67626072629275) (lf 67626072629275)) (node (lf 2072701) (lf 135253487173706) (lf 2072701) (lf 2072701))) (node (node (lf 12416524453) (lf 9372026940224896368670) (lf 12416524453) (lf 12416524453)) (node (lf 1450145) (lf 1157560355305472038) (lf 1450145) (lf 1450145)) (node (lf 14966972575) (lf 882786895523250196) (lf 14966972575) (lf 14966972575)) (lf 3391773)))) (node (node (node (node (lf 565285) (lf 3375405) (lf 565285) (lf 565285)) (node (lf 59926403964941) (lf 9298077842039919706156) (lf 59926403964941) (lf 59926403964941)) (node (lf 14027399365) (lf 111061479538758) (lf 14027399365) (lf 14027399365)) (node (lf 2105565) (lf 8707610882799672016918) (lf 2105565) (lf 2105565))) (node (node (lf 44531361898505) (lf 3285391) (lf 44531361898505) (lf 44531361898505)) (node (lf 133603213631667) (lf 9371873833230728282170) (lf 133603213631667) (lf 133603213631667)) (node (lf 999913480378728590) (lf 8707529810309797806088) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 139104127590573) (lf 6567806593440074252326) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 119307280490633) (lf 9372062961325334003728) (lf 119307280490633) (lf 119307280490633)) (node (lf 8120639529) (lf 88519813414920) (lf 8120639529) (lf 8120639529)) (node (lf 65426781003847) (lf 8707773004689676255240) (lf 65426781003847) (lf 65426781003847)) (node (lf 140204310421719) (lf 11945951282) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 8191210140627843104910) (lf 8043744272225569259548) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 16980091053) (lf 1107974028952256532) (lf 16980091053) (lf 16980091053)) (node (lf 8191345281055680184474) (lf 9002956940865608237068) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 14093889002893577273406))) (node (node (node (lf 11342651529) (lf 3350935) (lf 11342651529) (lf 11342651529)) (node (lf 130304812884133) (lf 9371864819434403758126) (lf 130304812884133) (lf 130304812884133)) (node (lf 128656686547147) (lf 17248698450) (lf 128656686547147) (lf 128656686547147)) (node (lf 16443613413) (lf 90170288537626) (lf 16443613413) (lf 16443613413))) (node (node (lf 7674638256168252833928) (lf 3424633) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 101716973740181) (lf 9371900864724097204300) (lf 101716973740181) (lf 101716973740181)) (node (lf 14027432137) (lf 84671522357256) (lf 14027432137) (lf 14027432137)) (node (lf 16443662547) (lf 882796791127900198) (lf 16443662547) (lf 16443662547))) (node (node (lf 120407194837147) (lf 9372062965723380514840) (lf 120407194837147) (lf 120407194837147)) (node (lf 34638576115755) (lf 1157507577001721868) (lf 34638576115755) (lf 34638576115755)) (node (lf 8120901719) (lf 9224470989938833129480) (lf 8120901719) (lf 8120901719)) (node (lf 16712130777) (lf 1107993268392083524) (lf 16712130777) (lf 16712130777))) (node (node (lf 125906229502117) (lf 6862999530218191224862) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819292335) (lf 1157560354231730198) (lf 12819292335) (lf 12819292335)) (node (lf 14832853197) (lf 882783596988366862) (lf 14832853197) (lf 14832853197)) (lf 2105585))) (node (node (node (lf 42334217805837) (lf 3195211) (lf 42334217805837) (lf 42334217805837)) (node (lf 105015105904783) (lf 9371900851529957670964) (lf 105015105904783) (lf 105015105904783)) (node (lf 114912724082829) (lf 5682227753418909384712) (lf 114912724082829) (lf 114912724082829)) (node (lf 136355549839528) (lf 1107970178647900186) (lf 136355549839528) (lf 136355549839528))) (node (node (lf 116560313385109) (lf 3506557) (lf 116560313385109) (lf 116560313385109)) (node (lf 1499191) (lf 9371927890719907987540) (lf 1499191) (lf 1499191)) (node (lf 133055269994707) (lf 8707610875103090622472) (lf 133055269994707) (lf 133055269994707)) (node (lf 1675407238955171892) (lf 129753513033766) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 85837127663781805736230924) (lf 9371657643955939688476) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 105015911276699) (lf 1107974028415385612) (lf 105015911276699) (lf 105015911276699)) (node (lf 16711884953) (lf 6125057699778824273932) (lf 16711884953) (lf 16711884953)) (node (lf 139105067163835) (lf 1126015363751493702) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 10920724719606218145800) (lf 9371783745845017919518) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1564861) (lf 17248321572) (lf 1564861) (lf 1564861)) (node (lf 6376054815) (lf 6272640663966070390804) (lf 6376054815) (lf 6376054815)) (lf 3490065))) (node (node (node (lf 1216014783430656015) (lf 3342675) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 11879702673) (lf 8855401025763917086774) (lf 11879702673) (lf 11879702673)) (node (lf 8707800064226900869260) (lf 6051171642093026263048) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68726792233005) (lf 93469494558756) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 118209782161559) (lf 9371657637358869921808) (lf 118209782161559) (lf 118209782161559)) (node (lf 100617327796375) (lf 88520619204628) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510330785941) (lf 882780298453483528) (lf 121510330785941) (lf 121510330785941)) (node (lf 9298262528114529304756) (lf 1125993373518839850) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 52228882915343) (lf 7379535384781250838556) (lf 52228882915343) (lf 52228882915343)) (node (lf 4094124077) (lf 725162013311025172) (lf 4094124077) (lf 4094124077)) (node (lf 121510733439179) (lf 93467883945996) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727329366077) (lf 135254024044626) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1400875) (lf 9371729708147047514152) (lf 1400875) (lf 1400875)) (node (lf 1613893) (lf 1157554858015686698) (lf 1613893) (lf 1613893)) (node (lf 778329) (lf 9932685332) (lf 778329) (lf 778329)) (lf 3359007)))) (node (node (node (node (lf 1237135) (lf 3522861) (lf 1237135) (lf 1237135)) (node (lf 90673421238059478307602444) (lf 9298122878036193493036) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 13490495625) (lf 134148203790369) (lf 13490495625) (lf 13490495625)) (node (lf 1777825) (lf 765694404723032086) (lf 1777825) (lf 1777825))) (node (node (lf 82209907429036952849072140) (lf 3457393) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 133053390684339) (lf 8855419042361449857082) (lf 133053390684339) (lf 133053390684339)) (node (lf 5436465225) (lf 6051207670890045292552) (lf 5436465225) (lf 5436465225)) (node (lf 9298240007368016167084) (lf 7748398214159633039398) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 7969822190145161576584) (lf 7895909108658213191704) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12416639129) (lf 1157554855733985288) (lf 12416639129) (lf 12416639129)) (node (lf 65426780905495) (lf 9224281838754483224584) (lf 65426780905495) (lf 65426780905495)) (node (lf 1144050661371822262) (lf 111062620389426) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 270365) (lf 9298140883638609985564) (lf 270365) (lf 270365)) (node (lf 4228341791) (lf 1157516373765963798) (lf 4228341791) (lf 4228341791)) (node (lf 9224371956382669815962) (lf 6051198666989325418510) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 140204310257855))) (node (node (node (lf 110511187435657) (lf 3473729) (lf 110511187435657) (lf 110511187435657)) (node (lf 8707709976289488486564) (lf 9298276001523035996206) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535388921925) (lf 1157559260491448428) (lf 44535388921925) (lf 44535388921925)) (node (lf 16443547813) (lf 7748380193164053757978) (lf 16443547813) (lf 16443547813))) (node (node (lf 46731190542357) (lf 3539321) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702322573477) (lf 9372062994310682837068) (lf 134702322573477) (lf 134702322573477)) (node (lf 14027399313) (lf 738665110377365512) (lf 14027399313) (lf 14027399313)) (node (lf 16577880243) (lf 9224254833649393369126) (lf 16577880243) (lf 16577880243))) (node (node (lf 119857371906203) (lf 6641539521041959993372) (lf 119857371906203) (lf 119857371906203)) (node (lf 32439015923739) (lf 1157516373094875148) (lf 32439015923739) (lf 32439015923739)) (node (lf 8120901705) (lf 78074720927756) (lf 8120901705) (lf 8120901705)) (node (lf 9445854497302812229816) (lf 135253084520516) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 125356406538405) (lf 7896026205547059920926) (lf 125356406538405) (lf 125356406538405)) (node (lf 17114325167) (lf 1157536165243994138) (lf 17114325167) (lf 17114325167)) (node (lf 16980353237) (lf 9530032142) (lf 16980353237) (lf 16980353237)) (lf 3350935))) (node (node (node (lf 112711552966797) (lf 3342667) (lf 112711552966797) (lf 112711552966797)) (node (lf 855780697969082510) (lf 9298276004821570879540) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 130306960629963) (lf 7231754255613330292744) (lf 130306960629963) (lf 130306960629963)) (node (lf 1117024664285675688) (lf 9076743924857162055706) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 30238650343447) (lf 3408255) (lf 30238650343447) (lf 30238650343447)) (node (lf 65424633258023) (lf 9372026971011221946454) (lf 65424633258023) (lf 65424633258023)) (node (lf 51132995625029) (lf 7231889363602151653384) (lf 51132995625029) (lf 51132995625029)) (node (lf 139104933028069) (lf 9224471006431507546150) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 103914386137229) (lf 8043555121041219354652) (lf 103914386137229) (lf 103914386137229)) (node (lf 138001528610971) (lf 1157506477624295438) (lf 138001528610971) (lf 138001528610971)) (node (lf 67626341195859) (lf 6272640659568023879692) (lf 67626341195859) (lf 67626341195859)) (node (lf 138005018534075) (lf 16375513158) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 92919941079177) (lf 8043708244528061857822) (lf 92919941079177) (lf 92919941079177)) (node (lf 2105535) (lf 882796797234806822) (lf 2105535) (lf 2105535)) (node (lf 14967070935) (lf 7748380189865518874644) (lf 14967070935) (lf 14967070935)) (lf 3424537))) (node (node (node (lf 13892722831) (lf 3359067) (lf 13892722831) (lf 13892722831)) (node (lf 16174686381) (lf 9371927874227233570870) (lf 16174686381) (lf 16174686381)) (node (lf 1695823) (lf 639585918575034376) (lf 1695823) (lf 1695823)) (node (lf 1639378441399271468) (lf 107763145932836) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 14429905047) (lf 7600842263873569800208) (lf 14429905047) (lf 14429905047)) (node (lf 135802505322663) (lf 134151224172660) (lf 135802505322663) (lf 135802505322663)) (node (lf 134704738771141) (lf 107761266884616) (lf 134704738771141) (lf 134704738771141)) (node (lf 69827109511255) (lf 9076743933653255077930) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 52231030431767) (lf 7896044218846057807900) (lf 52231030431767) (lf 52231030431767)) (node (lf 8389107765) (lf 738678859507204116) (lf 8389107765) (lf 8389107765)) (node (lf 138003542139035) (lf 7453367388276404027404) (lf 138003542139035) (lf 138003542139035)) (lf 114852675792889672658288700)) (node (node (lf 163831125213227) (lf 9372026945722454507560) (lf 163831125213227) (lf 163831125213227)) (node (lf 125908377247941) (lf 882803394304573490) (lf 125908377247941) (lf 125908377247941)) (node (lf 729169) (lf 135249863294996) (lf 729169) (lf 729169)) (lf 3178789))))) (node (node (node (node (node (lf 303113) (lf 3522857) (lf 303113) (lf 303113)) (node (lf 128654538801323) (lf 7527109346167288709164) (lf 128654538801323) (lf 128654538801323)) (node (lf 125358554316997) (lf 1125997774183022642) (lf 125358554316997) (lf 125358554316997)) (node (lf 1827037) (lf 7231862349700968775702) (lf 1827037) (lf 1827037))) (node (node (lf 13892968591) (lf 3473761) (lf 13892968591) (lf 13892968591)) (node (lf 32439284441139) (lf 8043681238323460374586) (lf 32439284441139) (lf 32439284441139)) (node (lf 12322848423588720623630) (lf 9002650693891923230728) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 130307900154029) (lf 1098968476817080356) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 84628054252200188107210772) (lf 8043618164838932889616) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 9076653869361651925142) (lf 725160912994074632) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134705007206549) (lf 945830694041993224) (lf 134705007206549) (lf 134705007206549)) (node (lf 69826975031351) (lf 9076897056040585953322) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 87421577519247) (lf 9371783744745506291740) (lf 87421577519247) (lf 87421577519247)) (node (lf 12685107373) (lf 1157522970701611028) (lf 12685107373) (lf 12685107373)) (node (lf 122610245001371) (lf 945832893065248780) (lf 122610245001371) (lf 122610245001371)) (lf 9445872513900345131196))) (node (node (node (lf 1677860873) (lf 3309875) (lf 1677860873) (lf 1677860873)) (node (lf 130303739125925) (lf 9298276000423524368428) (lf 130303739125925) (lf 130303739125925)) (node (lf 181425459003467) (lf 135248588226630) (lf 181425459003467) (lf 181425459003467)) (node (lf 1990885) (lf 945838390623387670) (lf 1990885) (lf 1990885))) (node (node (lf 114908697059469) (lf 3195253) (lf 114908697059469) (lf 114908697059469)) (node (lf 29140480991253) (lf 9298239979323086733370) (lf 29140480991253) (lf 29140480991253)) (node (lf 7583965257) (lf 8707538817509052563464) (lf 7583965257) (lf 7583965257)) (node (lf 1974385) (lf 9224137740059081523238) (lf 1974385) (lf 1974385))) (node (node (lf 50031738724379) (lf 9371765728147973521432) (lf 50031738724379) (lf 50031738724379)) (node (lf 12416524441) (lf 1107974028146950152) (lf 12416524441) (lf 12416524441)) (node (lf 135804116164759) (lf 9224317867551502254088) (lf 135804116164759) (lf 135804116164759)) (node (lf 66528305946681) (lf 135251876560946) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1319065) (lf 8043537107742221467678) (lf 1319065) (lf 1319065)) (node (lf 4228243487) (lf 1157536164975558678) (lf 4228243487) (lf 4228243487)) (node (lf 6241820749) (lf 90169483231246) (lf 6241820749) (lf 6241820749)) (lf 1056895))) (node (node (node (lf 1946296333) (lf 3375433) (lf 1946296333) (lf 1946296333)) (node (lf 1433647) (lf 8043618184630142189620) (lf 1433647) (lf 1433647)) (node (lf 59928551661581) (lf 16778535034) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175112393) (lf 801725400765317146) (lf 16175112393) (lf 16175112393))) (node (node (lf 5704687637) (lf 3309947) (lf 5704687637) (lf 5704687637)) (node (lf 103915996881045) (lf 9371909873022863589454) (lf 103915996881045) (lf 103915996881045)) (node (lf 185823505580115) (lf 9076536749378697986056) (lf 185823505580115) (lf 185823505580115)) (node (lf 2007157) (lf 1107976775717666854) (lf 2007157) (lf 2007157))) (node (node (lf 15944730714125) (lf 7600770212876601507868) (lf 15944730714125) (lf 15944730714125)) (node (lf 94905178124558541550665770) (lf 909815644810723340) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16711885015) (lf 81373255860236) (lf 16711885015) (lf 16711885015)) (node (lf 69827243499579) (lf 1098989367538040902) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 100617059377319) (lf 7600896314765679738910) (lf 100617059377319) (lf 100617059377319)) (node (lf 499769) (lf 1157562553523453978) (lf 499769) (lf 499769)) (node (lf 1826911) (lf 115458251046926) (lf 1826911) (lf 1826911)) (lf 3547567))) (node (node (node (lf 918828892453732493) (lf 3359055) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 3288702993) (lf 9371846809433940754486) (lf 3288702993) (lf 3288702993)) (node (lf 130306155323533) (lf 76974940848136) (lf 130306155323533) (lf 130306155323533)) (node (lf 16846250155) (lf 747687702794911780) (lf 16846250155) (lf 16846250155))) (node (node (lf 1252047979033067543) (lf 5829873768000938803216) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 101717107957927) (lf 9372026973210245202010) (lf 101717107957927) (lf 101717107957927)) (node (lf 102762974726248130400632852) (lf 9224137723566407106568) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104664461493) (lf 9076680883258471776298) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 8117414157133615939724) (lf 6862999529118679597084) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 7010609527555859234970) (lf 1157536164438687758) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 67626072694859) (lf 8707610877302113878028) (lf 67626072694859) (lf 67626072694859)) (node (lf 9372081034554964132026) (lf 1126035154961088582) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 97318121808009) (lf 9150566932148176764958) (lf 97318121808009) (lf 97318121808009)) (node (lf 1515697) (lf 17248337958) (lf 1515697) (lf 1515697)) (node (lf 17114587351) (lf 93468420816916) (lf 17114587351) (lf 17114587351)) (lf 3277083)))) (node (node (node (node (lf 565261) (lf 3260715) (lf 565261) (lf 565261)) (node (lf 59926672416811) (lf 9297996777246626889772) (lf 59926672416811) (lf 59926672416811)) (node (lf 40136939708425) (lf 13154656324) (lf 40136939708425) (lf 40136939708425)) (node (lf 1826977) (lf 6567788570245471715350) (lf 1826977) (lf 1826977))) (node (node (lf 26939175854093) (lf 3178861) (lf 26939175854093) (lf 26939175854093)) (node (lf 102816619602099) (lf 9371864826031473524794) (lf 102816619602099) (lf 102816619602099)) (node (lf 122059751022794) (lf 666607516339306504) (lf 122059751022794) (lf 122059751022794)) (node (lf 139104396091565) (lf 134151425392676) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 101715094462613) (lf 9371873810140984098832) (lf 101715094462613) (lf 101715094462613)) (node (lf 3825639449) (lf 1157516372826439688) (lf 3825639449) (lf 3825639449)) (node (lf 9003002018649834406036) (lf 1107960283043250184) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 140204444672215) (lf 909824986230341682) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 122606218076303) (lf 8043708243428550230044) (lf 122606218076303) (lf 122606218076303)) (node (lf 12685058205) (lf 1157554856539291668) (lf 12685058205) (lf 12685058205)) (node (lf 138003407855771) (lf 1107962482066505740) (lf 138003407855771) (lf 138003407855771)) (lf 69827243728991))) (node (node (node (lf 10268844169) (lf 3359031) (lf 10268844169) (lf 10268844169)) (node (lf 130304007577765) (lf 9371765740242601426990) (lf 130304007577765) (lf 130304007577765)) (node (lf 129207314784459) (lf 17248632906) (lf 129207314784459) (lf 129207314784459)) (node (lf 2007269) (lf 1107967979624644630) (lf 2007269) (lf 2007269))) (node (node (lf 7674566190327676371080) (lf 3252619) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 93091568025198314593337364) (lf 9371864833728054919240) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14027448521) (lf 693629114103578632) (lf 14027448521) (lf 14027448521)) (node (lf 1153054011597390000) (lf 8707664934791293583398) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 1270064576834273307) (lf 9371900836136794882072) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 33539064487963) (lf 1157503178955145228) (lf 33539064487963) (lf 33539064487963)) (node (lf 9076798002144061571222) (lf 135249057988616) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13872528070710125068344) (lf 945863679390826564) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 1315079681447624741) (lf 6862972508620426952734) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 12819325103) (lf 17248206870) (lf 12819325103) (lf 12819325103)) (node (lf 6241755165) (lf 765690006676520974) (lf 6241755165) (lf 6241755165)) (lf 2105599))) (node (node (node (lf 42334217707533) (lf 3490121) (lf 42334217707533) (lf 42334217707533)) (node (lf 97318524510351) (lf 9371864822732938641460) (lf 97318524510351) (lf 97318524510351)) (node (lf 100344827939109294114897932) (lf 5239505895649074839560) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16174882985) (lf 945840589646643226) (lf 16174882985) (lf 16174882985))) (node (node (lf 117110136348821) (lf 3416479) (lf 117110136348821) (lf 117110136348821)) (node (lf 9002857885867424759972) (lf 9372062995410194464846) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 133605361377491) (lf 747672309632122888) (lf 133605361377491) (lf 133605361377491)) (node (lf 68727329169461) (lf 8707809049979369701414) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 51129237069837) (lf 8855148809891132719132) (lf 51129237069837) (lf 51129237069837)) (node (lf 138001394393259) (lf 10805673996) (lf 138001394393259) (lf 138001394393259)) (node (lf 14564368537) (lf 7231817308207136849932) (lf 14564368537) (lf 14564368537)) (node (lf 140204713140467) (lf 14093533254) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 100067236446375) (lf 8855274911780210950174) (lf 100067236446375) (lf 100067236446375)) (node (lf 401441) (lf 909817295487451172) (lf 401441) (lf 401441)) (node (lf 6376087583) (lf 6125057704176870785044) (lf 6376087583) (lf 6376087583)) (lf 3408145))) (node (node (node (lf 43433863553039) (lf 3227987) (lf 43433863553039) (lf 43433863553039)) (node (lf 7583703057) (lf 9371873831031705026614) (lf 7583703057) (lf 7583703057)) (node (lf 130306960629901) (lf 5460875831733246869512) (lf 130306960629901) (lf 130306960629901)) (node (lf 68727060930637) (lf 9224119724561060380708) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 118208171548823) (lf 6862900443329807499280) (lf 118208171548823) (lf 118208171548823)) (node (lf 135802102669479) (lf 9372081032898448162936) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311307530389) (lf 97865662087176) (lf 119311307530389) (lf 119311307530389)) (node (lf 9298276040563618513076) (lf 11409080362) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 34636696870935) (lf 7896026204447548293148) (lf 34636696870935) (lf 34636696870935)) (node (lf 9224218816401005428890) (lf 1157559254183215118) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 104575551798932480008470554) (lf 9224119711366920847372) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 68727732084845) (lf 9076897073632771997770) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 11342749833) (lf 9298275992726942973982) (lf 11342749833) (lf 11342749833)) (node (lf 2105521) (lf 882798996258062378) (lf 2105521) (lf 2105521)) (node (lf 17114587295) (lf 107762072190996) (lf 17114587295) (lf 17114587295)) (lf 3440925)))) (node (node (node (node (lf 1171593) (lf 3391789) (lf 1171593) (lf 1171593)) (node (lf 59926403915789) (lf 9371864818334892130348) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912455598217) (lf 141303082745926) (lf 114912455598217) (lf 114912455598217)) (node (lf 1810593) (lf 91269531746326) (lf 1810593) (lf 1810593))) (node (node (lf 44531361882121) (lf 3375473) (lf 44531361882121) (lf 44531361882121)) (node (lf 102266796671155) (lf 8043735281518988918842) (lf 102266796671155) (lf 102266796671155)) (node (lf 122059751022734) (lf 81372987424776) (lf 122059751022734) (lf 122059751022734)) (node (lf 130307497500845) (lf 7231889380094826070054) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 119309428007061) (lf 9372080975723843518480) (lf 119309428007061) (lf 119309428007061)) (node (lf 8120639513) (lf 141296371548168) (lf 8120639513) (lf 8120639513)) (node (lf 47834326425623) (lf 111059801817096) (lf 47834326425623) (lf 47834326425623)) (node (lf 135805995245751) (lf 1098976173398474802) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 8191210140627843072142) (lf 9371909845535072895004) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 16980091037) (lf 1125988427461771284) (lf 16980091037) (lf 16980091037)) (node (lf 9224371956933029675162) (lf 129751768203276) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 14093889002893308837950))) (node (node (node (lf 13490135177) (lf 3375425) (lf 13490135177) (lf 13490135177)) (node (lf 130303739076749) (lf 9298140893534214635566) (lf 130303739076749) (lf 130303739076749)) (node (lf 128657491853515) (lf 1157559258746617938) (lf 128657491853515) (lf 128657491853515)) (node (lf 15906676933) (lf 6272640667264605274138) (lf 15906676933) (lf 15906676933))) (node (node (lf 1220629) (lf 3449251) (lf 1220629) (lf 1220629)) (node (lf 103915996995749) (lf 9371909871923351961676) (lf 103915996995749) (lf 103915996995749)) (node (lf 16174948557) (lf 9002704737087451774984) (lf 16174948557) (lf 16174948557)) (node (lf 16443662515) (lf 7748515307749944885286) (lf 16443662515) (lf 16443662515))) (node (node (lf 120409073885339) (lf 9372080980121890029592) (lf 120409073885339) (lf 120409073885339)) (node (lf 67624193450035) (lf 1157509776025010188) (lf 67624193450035) (lf 67624193450035)) (node (lf 5973401625) (lf 6051171644292049518604) (lf 5973401625) (lf 5973401625)) (node (lf 16712130745) (lf 1126007667170000964) (lf 16712130745) (lf 16712130745))) (node (node (lf 98967590600869) (lf 8043591150937750011934) (lf 98967590600869) (lf 98967590600869)) (node (lf 12819292319) (lf 1125988427595989014) (lf 12819292319) (lf 12819292319)) (node (lf 16980353243) (lf 107761669537806) (lf 16980353243) (lf 16980353243)) (lf 3187075))) (node (node (node (lf 95118293082253) (lf 3244363) (lf 95118293082253) (lf 95118293082253)) (node (lf 7010555477762724118670) (lf 9371909858729212428340) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 121509793849541) (lf 6051162634893771505672) (lf 121509793849541) (lf 121509793849541)) (node (lf 131956697792680) (lf 1125984577425817626) (lf 131956697792680) (lf 131956697792680))) (node (node (lf 116560313417877) (lf 3539325) (lf 116560313417877) (lf 116560313417877)) (node (lf 31339772796951) (lf 9372026969911710318676) (lf 31339772796951) (lf 31339772796951)) (node (lf 133055538430163) (lf 91268592222216) (lf 133055538430163) (lf 133055538430163)) (node (lf 139104664576213) (lf 134151559610406) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 86322065875085) (lf 6862945485923151052828) (lf 86322065875085) (lf 86322065875085)) (node (lf 138001528610995) (lf 1125988426924900364) (lf 138001528610995) (lf 138001528610995)) (node (lf 1794139) (lf 7231862344203410636812) (lf 1794139) (lf 1794139)) (node (lf 139105067032763) (lf 15838576710) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 10920724719606218129416) (lf 8043681222930297585694) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 1564857) (lf 1157559255659610148) (lf 1564857) (lf 1564857)) (node (lf 8523604047) (lf 7231871355800711905300) (lf 8523604047) (lf 8523604047)) (lf 3522833))) (node (node (node (lf 1216014783430770703) (lf 3391829) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 16174686383) (lf 9298122883533751631926) (lf 16174686383) (lf 16174686383)) (node (lf 8707854109071898132620) (lf 6272532570977943535624) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1639378441600868428) (lf 801730898323456036) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 12282224791) (lf 9371702673355143708688) (lf 12282224791) (lf 12282224791)) (node (lf 135801968418983) (lf 141303082745889) (lf 135801968418983) (lf 135801968418983)) (node (lf 134704470319301) (lf 7453367386077380771848) (lf 134704470319301) (lf 134704470319301)) (node (lf 9298276040562678857908) (lf 111062083518506) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 52231030431771) (lf 7527109337371195686940) (lf 52231030431771) (lf 52231030431771)) (node (lf 4094124061) (lf 1157507577538592788) (lf 4094124061) (lf 4094124061)) (node (lf 138003542139091) (lf 801717704183922700) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727329235005) (lf 137453047332946) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 32438747504683) (lf 9371765736944066543656) (lf 32438747504683) (lf 32438747504683)) (node (lf 46734412161093) (lf 17248370730) (lf 46734412161093) (lf 46734412161093)) (node (lf 778321) (lf 1098959680724058132) (lf 778321) (lf 778321)) (lf 3408159)))) (node (node (node (node (lf 1368207) (lf 3162419) (lf 1368207) (lf 1368207)) (node (lf 97318390292645) (lf 9298140892434703007788) (lf 97318390292645) (lf 97318390292645)) (node (lf 972891882211803272) (lf 134151224066118) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 2105553) (lf 93468555034646) (lf 2105553) (lf 2105553))) (node (node (lf 82209907429036952849072136) (lf 3482023) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 133053390700723) (lf 9150566947541339553850) (lf 133053390700723) (lf 133053390700723)) (node (lf 7583965263) (lf 6124994647185017716744) (lf 7583965263) (lf 7583965263)) (node (lf 8855504637150434525356) (lf 8707628905994274553894) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 7969822190145161560200) (lf 8043483061248158040088) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 16711622839) (lf 10805641224) (lf 16711622839) (lf 16711622839)) (node (lf 135804250415315) (lf 8707809033486695284744) (lf 135804250415315) (lf 135804250415315)) (node (lf 1117028513516011702) (lf 9076707909254282559538) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 270361) (lf 9371927859933582409756) (lf 270361) (lf 270361)) (node (lf 8523341883) (lf 765700457405693974) (lf 8523341883) (lf 8523341883)) (node (lf 6241869909) (lf 81373390077966) (lf 6241869909) (lf 6241869909)) (lf 9445881521099733975230))) (node (node (node (lf 110512261177481) (lf 3506497) (lf 110512261177481) (lf 110512261177481)) (node (lf 8707655931444491223180) (lf 9372062977818008420398) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 51132458688581) (lf 1157560360003092588) (lf 51132458688581) (lf 51132458688581)) (node (lf 15369543845) (lf 91269800181786) (lf 15369543845) (lf 15369543845))) (node (node (lf 3556974613) (lf 3187075) (lf 3556974613) (lf 3556974613)) (node (lf 134702322573461) (lf 9372081008709192351820) (lf 134702322573461) (lf 134702322573461)) (node (lf 16174948497) (lf 7453223270889304653832) (lf 16174948497) (lf 16174948497)) (node (lf 16846315731) (lf 909818389160575014) (lf 16846315731) (lf 16846315731))) (node (node (lf 981886983952629915) (lf 6715326497336932417564) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 67623924949035) (lf 765700456734605324) (lf 67623924949035) (lf 67623924949035)) (node (lf 5973286937) (lf 6051198665889813790732) (lf 5973286937) (lf 5973286937)) (node (lf 2056315) (lf 137452107808836) (lf 2056315) (lf 2056315))) (node (node (lf 125356406571173) (lf 8043600158137004769310) (lf 125356406571173) (lf 125356406571173)) (node (lf 17114325151) (lf 1157554856941944858) (lf 17114325151) (lf 17114325151)) (node (lf 14832803997) (lf 1098956382189174798) (lf 14832803997) (lf 14832803997)) (lf 3416479))) (node (node (node (lf 94568470151309) (lf 3391821) (lf 94568470151309) (lf 94568470151309)) (node (lf 855780697969049742) (lf 9372062981116543303732) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 121509793849485) (lf 630578719320277000) (lf 121509793849485) (lf 121509793849485)) (node (lf 16846266603) (lf 137449289236506) (lf 16846266603) (lf 16846266603))) (node (node (lf 47830836387863) (lf 3473791) (lf 47830836387863) (lf 47830836387863)) (node (lf 65424633258007) (lf 9298276023513268551766) (lf 65424633258007) (lf 65424633258007)) (node (lf 64327135158341) (lf 765686708141637640) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104933028053) (lf 801734196858339370) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 121506572181645) (lf 9297933718055750565916) (lf 121506572181645) (lf 121506572181645)) (node (lf 102816351084699) (lf 1157507577135939598) (lf 102816351084699) (lf 102816351084699)) (node (lf 52232909905947) (lf 7231871351402665394188) (lf 52232909905947) (lf 52232909905947)) (node (lf 138004481663163) (lf 16509747270) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 11342766245) (lf 8043735266125826129950) (lf 11342766245) (lf 11342766245)) (node (lf 1548473) (lf 141298384814118) (lf 1548473) (lf 1548473)) (node (lf 14967070927) (lf 91269397528596) (lf 14967070927) (lf 14967070927)) (lf 3473689))) (node (node (node (lf 96217938927759) (lf 3318163) (lf 96217938927759) (lf 96217938927759)) (node (lf 11879653521) (lf 9372026953419035902006) (lf 11879653521) (lf 11879653521)) (node (lf 44535523139599) (lf 7453124191697502322696) (lf 44535523139599) (lf 44535523139599)) (node (lf 132507057873101) (lf 9224254832549881741348) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 963870386419859607) (lf 9371756716550672252944) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 135802505322647) (lf 137449759055994) (lf 135802505322647) (lf 135802505322647)) (node (lf 119311307415701) (lf 9002893888271801679880) (lf 119311307415701) (lf 119311307415701)) (node (lf 69827109511223) (lf 9076861027243566923818) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 86441664234464075638292494) (lf 8043618171436002656284) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 4094009373) (lf 1157515274120101908) (lf 4094009373) (lf 4094009373)) (node (lf 122610245066955) (lf 107761535320076) (lf 122610245066955) (lf 122610245066955)) (lf 114852675792889672121417788)) (node (node (lf 163831125229611) (lf 8855220876281263800364) (lf 163831125229611) (lf 163831125229611)) (node (lf 1026937276964864197) (lf 1157554858552557618) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1056857) (lf 9224480003735157653524) (lf 1056857) (lf 1056857)) (lf 3211559))))) (node (node (node (node (node (lf 565257) (lf 3162411) (lf 565257) (lf 565257)) (node (lf 128655344107691) (lf 8043618180232095678508) (lf 128655344107691) (lf 128655344107691)) (node (lf 5839118407) (lf 107762944622660) (lf 5839118407) (lf 5839118407)) (node (lf 1827033) (lf 738672806958759958) (lf 1827033) (lf 1827033))) (node (node (lf 927837191354318991) (lf 3490145) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 168228903354419) (lf 8043699252721969889338) (lf 168228903354419) (lf 168228903354419)) (node (lf 12322848423588720590862) (lf 6051198663690790535176) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 139104396091621) (lf 111061680865316) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 84628054252200188107210760) (lf 9297996761853464100880) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 9076653869361651826838) (lf 1157506477221642248) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134704470204565) (lf 1062924286098456584) (lf 134704470204565) (lf 134704470204565)) (node (lf 140204444672243) (lf 9224480015829785559082) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 105014032031895) (lf 8043681221830785957916) (lf 105014032031895) (lf 105014032031895)) (node (lf 12685107357) (lf 88520618721300) (lf 12685107357) (lf 12685107357)) (node (lf 138003676356763) (lf 1062926485121712140) (lf 138003676356763) (lf 138003676356763)) (lf 9445872513900345000124))) (node (node (node (lf 22541666230281) (lf 3326259) (lf 22541666230281) (lf 22541666230281)) (node (lf 103915460059277) (lf 9372062976718496792620) (lf 103915460059277) (lf 103915460059277)) (node (lf 181425459019851) (lf 1157540566511796298) (lf 181425459019851) (lf 181425459019851)) (node (lf 1990891) (lf 1062931982679851030) (lf 1990891) (lf 1990891))) (node (node (lf 97316510998665) (lf 3228021) (lf 97316510998665) (lf 97316510998665)) (node (lf 64324987412517) (lf 9372026955618059157562) (lf 64324987412517) (lf 64324987412517)) (node (lf 5436416017) (lf 82472499068936) (lf 5436416017) (lf 5436416017)) (node (lf 13577380161132188794928) (lf 7231925408891845099558) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 50031738740763) (lf 8043618169236979400728) (lf 50031738740763) (lf 50031738740763)) (node (lf 16711622825) (lf 1157560353292206088) (lf 16711622825) (lf 16711622825)) (node (lf 135804653068439) (lf 129751499767816) (lf 135804653068439) (lf 135804653068439)) (node (lf 13872528070710259515448) (lf 137450899849266) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1319057) (lf 9371702681051725103134) (lf 1319057) (lf 1319057)) (node (lf 8523341871) (lf 1062938032812687382) (lf 8523341871) (lf 8523341871)) (node (lf 8389369941) (lf 7748380186566983991310) (lf 8389369941) (lf 8389369941)) (lf 1056893))) (node (node (node (lf 5167521805) (lf 3408201) (lf 5167521805) (lf 5167521805)) (node (lf 26941189349415) (lf 9297996781644673400884) (lf 26941189349415) (lf 26941189349415)) (node (lf 100344827939109294114947140) (lf 17249026170) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15369576617) (lf 9076599809669085937690) (lf 15369576617) (lf 15369576617))) (node (node (lf 99516339658901) (lf 3342715) (lf 99516339658901) (lf 99516339658901)) (node (lf 134702859460773) (lf 9298140911126400680014) (lf 134702859460773) (lf 134702859460773)) (node (lf 185823505596499) (lf 9224110701968642834440) (lf 185823505596499) (lf 185823505596499)) (node (lf 68727597867093) (lf 7748542329347709157414) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 33537051025429) (lf 7822131141761518780444) (lf 33537051025429) (lf 33537051025429)) (node (lf 103916399648939) (lf 945844441829752844) (lf 103916399648939) (lf 103916399648939)) (node (lf 14564384921) (lf 6124994649384040972300) (lf 14564384921) (lf 14564384921)) (node (lf 1702429936701104186) (lf 1107996566926999622) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 11745435815) (lf 7822257243650597011486) (lf 11745435815) (lf 11745435815)) (node (lf 499761) (lf 747687708901818404) (lf 499761) (lf 499761)) (node (lf 6376087639) (lf 137448483930126) (lf 6376087639) (lf 6376087639)) (lf 3383707))) (node (node (node (lf 1171471) (lf 3457359) (lf 1171471) (lf 1171471)) (node (lf 7583703085) (lf 9371864823832450269238) (lf 7583703085) (lf 7583703085)) (node (lf 130306960629957) (lf 9002641686692668473352) (lf 130306960629957) (lf 130306960629957)) (node (lf 15772246187) (lf 91270471270436) (lf 15772246187) (lf 15772246187))) (node (node (lf 1252047979033116695) (lf 6715317483540607893520) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 101717107957911) (lf 9372063002007264231514) (lf 101717107957911) (lf 101717107957911)) (node (lf 102762974726248130400518164) (lf 801715505160667144) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 139104664330421) (lf 909820588183830570) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 8117414157133615890572) (lf 8043591149838238384156) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 9224227824150620029098) (lf 1157554856136638478) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 50033349713947) (lf 91268860657676) (lf 50033349713947) (lf 50033349713947)) (node (lf 9298289549712696230074) (lf 115462277578826) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 11879653541) (lf 9298140884738121613342) (lf 11879653541) (lf 11879653541)) (node (lf 1515681) (lf 1157559255793827878) (lf 1515681) (lf 1515681)) (node (lf 14967038111) (lf 9076563777573532024852) (lf 14967038111) (lf 14967038111)) (lf 3293467)))) (node (node (node (node (lf 303125) (lf 3309867) (lf 303125) (lf 303125)) (node (lf 24741897609229) (lf 9371783753541599313964) (lf 24741897609229) (lf 24741897609229)) (node (lf 12101460473106039095364) (lf 17248583748) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1810649) (lf 7453232285785140805654) (lf 1810649) (lf 1810649))) (node (node (lf 44531361898509) (lf 3244397) (lf 44531361898509) (lf 44531361898509)) (node (lf 133602945179827) (lf 8043708259921224646714) (lf 133602945179827) (lf 133602945179827)) (node (lf 999913480378728590) (lf 7453151213295266594824) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 132507057627309) (lf 135250937036836) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 119307280507029) (lf 9371900831738748370960) (lf 119307280507029) (lf 119307280507029)) (node (lf 8120639541) (lf 801729253485199368) (lf 8120639541) (lf 8120639541)) (node (lf 9003002018649834291348) (lf 1125974681821167624) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 140204444672183) (lf 945853783786176562) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 122608365592719) (lf 8043735265026314502172) (lf 122608365592719) (lf 122608365592719)) (node (lf 16980091061) (lf 17248190484) (lf 16980091061) (lf 16980091061)) (node (lf 138003407790235) (lf 1125976880844423180) (lf 138003407790235) (lf 138003407790235)) (lf 69827243728959))) (node (node (node (lf 11342585993) (lf 3424567) (lf 11342585993) (lf 11342585993)) (node (lf 130304007577741) (lf 9297996778346138517550) (lf 130304007577741) (lf 130304007577741)) (node (lf 129207314800843) (lf 1157559258209747018) (lf 129207314800843) (lf 129207314800843)) (node (lf 1876165) (lf 1125982378402562070) (lf 1876165) (lf 1876165))) (node (node (lf 7674638256168252850316) (lf 3375481) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 93091568025198314593222676) (lf 9372026963314640552008) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16174948559) (lf 7453178234893030866952) (lf 16174948559) (lf 16174948559)) (node (lf 16577896691) (lf 97867675353126) (lf 16577896691) (lf 16577896691))) (node (node (lf 1270064576834289691) (lf 9372026936926361485336) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 67624059232299) (lf 725160913262510092) (lf 67624059232299) (lf 67624059232299)) (node (lf 1108007568621101206) (lf 137448081276936) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 16712130805) (lf 13153910852) (lf 16712130805) (lf 16712130805))) (node (node (lf 99517413531813) (lf 8043564129339985739806) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819325087) (lf 1098966829831716886) (lf 12819325087) (lf 12819325087)) (node (lf 8389369885) (lf 801718803695550478) (lf 8389369885) (lf 8389369885)) (lf 2105597))) (node (node (node (lf 5167620109) (lf 3539273) (lf 5167620109) (lf 5167620109)) (node (lf 105015105904807) (lf 8043708256622689763380) (lf 105015105904807) (lf 105015105904807)) (node (lf 114912724082885) (lf 5460866824533992112136) (lf 114912724082885) (lf 114912724082885)) (node (lf 16711753897) (lf 10335338522) (lf 16711753897) (lf 16711753897))) (node (node (lf 98966516727957) (lf 3441021) (lf 98966516727957) (lf 98966516727957)) (node (lf 9002857885867424759956) (lf 9372081009808703979598) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1089990970954121427) (lf 7453232278088559411208) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 1675407239156768820) (lf 115459861659686) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 85837127663781805736280084) (lf 9150296715071022415900) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 138001394393243) (lf 17248124940) (lf 138001394393243) (lf 138001394393243)) (node (lf 16711885001) (lf 693631313126834188) (lf 16711885001) (lf 16711885001)) (node (lf 140204713140459) (lf 1098993765584617542) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 1384489) (lf 9150422816960100646942) (lf 1384489) (lf 1384489)) (node (lf 1056817) (lf 945846092506480676) (lf 1056817) (lf 1056817)) (node (lf 6376054863) (lf 738671707447132180) (lf 6376054863) (lf 6376054863)) (lf 3440913))) (node (node (node (lf 43433863667727) (lf 3277139) (lf 43433863667727) (lf 43433863667727)) (node (lf 11879702701) (lf 9371900852629469298742) (lf 11879702701) (lf 11879702701)) (node (lf 8707854109071898132676) (lf 5534662808028219293704) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68727060930605) (lf 7231889378995314442276) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 12282175639) (lf 7895918111459421437968) (lf 12282175639) (lf 12282175639)) (node (lf 105015642841255) (lf 88519813898248) (lf 105015642841255) (lf 105015642841255)) (node (lf 121510330785989) (lf 9002812823478508863496) (lf 121510330785989) (lf 121510330785989)) (node (lf 9298276040563618382004) (lf 1098971775351963690) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 52228882915351) (lf 8043600157037493141532) (lf 52228882915351) (lf 52228882915351)) (node (lf 9224227823600260169882) (lf 1125988427059118094) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 104576584825608357357961242) (lf 7231889365801174908940) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727732084797) (lf 9224480033421971603530) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 12416524425) (lf 9372062969021915398174) (lf 12416524425) (lf 12416524425)) (node (lf 2105505) (lf 93469293461546) (lf 2105505) (lf 2105505)) (node (lf 9371950412022486253726) (lf 909808493555925012) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3473693)))) (node (node (node (node (lf 1237129) (lf 3457325) (lf 1237129) (lf 1237129)) (node (lf 90671650296583557193433100) (lf 9298086849239174463532) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14564270277) (lf 1318982) (lf 14564270277) (lf 14564270277)) (node (lf 1777873) (lf 9002758787979561713686) (lf 1777873) (lf 1777873))) (node (node (lf 44533509398537) (lf 3408241) (lf 44533509398537) (lf 44533509398537)) (node (lf 1089973376620331187) (lf 9298113878533520130106) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 122059683872910) (lf 9002677715489687502856) (lf 122059683872910) (lf 122059683872910)) (node (lf 139104127393965) (lf 765703200816054310) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 6789122479188201341064) (lf 5829873772398985314328) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12416639157) (lf 945844441561317384) (lf 12416639157) (lf 12416639157)) (node (lf 65426781003799) (lf 9002920909869565952008) (lf 65426781003799) (lf 65426781003799)) (node (lf 140204310192311) (lf 1107983372787433522) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1318945) (lf 8855419025868775440412) (lf 1318945) (lf 1318945)) (node (lf 4228341815) (lf 1157509776696098838) (lf 4228341815) (lf 4228341815)) (node (lf 9224371956933029609626) (lf 135249326424076) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 140204578889951))) (node (node (node (lf 13490266249) (lf 3408193) (lf 13490266249) (lf 13490266249)) (node (lf 130304812884109) (lf 9298239972726016966702) (lf 130304812884109) (lf 130304812884109)) (node (lf 128657491869899) (lf 1126015366369067090) (lf 128657491869899) (lf 128657491869899)) (node (lf 15906676901) (lf 6567788572444494970906) (lf 15906676901) (lf 15906676901))) (node (node (lf 1946361877) (lf 3473785) (lf 1946361877) (lf 1946361877)) (node (lf 103915996995733) (lf 9371927886321861476428) (lf 103915996995733) (lf 103915996995733)) (node (lf 14027432081) (lf 6125057697579801018376) (lf 14027432081) (lf 14027432081)) (node (lf 16846348531) (lf 8707745999584586399782) (lf 16846348531) (lf 16846348531))) (node (node (lf 120409073901723) (lf 6198817663272125448220) (lf 120409073901723) (lf 120409073901723)) (node (lf 34638576050203) (lf 738678858970333196) (lf 34638576050203) (lf 34638576050203)) (node (lf 8120901717) (lf 6124958620587021942796) (lf 8120901717) (lf 8120901717)) (node (lf 16712114393) (lf 111063828348996) (lf 16712114393) (lf 16712114393))) (node (node (lf 1026919682631073957) (lf 9371756724247253647390) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 17114325175) (lf 738678859909857306) (lf 17114325175) (lf 17114325175)) (node (lf 14832853149) (lf 909805195021041678) (lf 14832853149) (lf 14832853149)) (lf 3285391))) (node (node (node (lf 112710479126669) (lf 3260747) (lf 112710479126669) (lf 112710479126669)) (node (lf 855780697969082534) (lf 9371927873127721943092) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 130305886871749) (lf 6124949611188743929864) (lf 130305886871749) (lf 130305886871749)) (node (lf 136354744303784) (lf 111061009776666) (lf 136354744303784) (lf 136354744303784))) (node (node (lf 954862087519273109) (lf 3359103) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 34638307680295) (lf 9372062998708729348180) (lf 34638307680295) (lf 34638307680295)) (node (lf 133055538446547) (lf 9002758780282980319240) (lf 133055538446547) (lf 133055538446547)) (node (lf 139104664576181) (lf 135251071254566) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 103914386186389) (lf 8043537106642709839900) (lf 103914386186389) (lf 103914386186389)) (node (lf 105015911211163) (lf 1157562552583929868) (lf 105015911211163) (lf 105015911211163)) (node (lf 51133398278171) (lf 738667309400621068) (lf 51133398278171) (lf 51133398278171)) (node (lf 140204578791611) (lf 1108015258624950342) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 97318121824421) (lf 8043699237328807100446) (lf 97318121824421) (lf 97318121824421)) (node (lf 1564849) (lf 765703206922960934) (lf 1564849) (lf 1564849)) (node (lf 6375989279) (lf 747678906701889556) (lf 6375989279) (lf 6375989279)) (lf 3211543))) (node (node (node (lf 10671497359) (lf 3424597) (lf 10671497359) (lf 10671497359)) (node (lf 11879686313) (lf 9371909859828724056118) (lf 11879686313) (lf 11879686313)) (node (lf 8707854107422429315212) (lf 6567680476157833232392) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1639378441600868396) (lf 97867541135396) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 14429708439) (lf 9297933711458680799248) (lf 14429708439) (lf 14429708439)) (node (lf 135801968418967) (lf 2105377) (lf 135801968418967) (lf 135801968418967)) (node (lf 117112149942421) (lf 7748515291257270468616) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023543) (lf 9076707904856236048426) (lf 2023543) (lf 2023543))) (node (node (lf 34636696838159) (lf 7600896313666168111132) (lf 34636696838159) (lf 34636696838159)) (node (lf 8389107771) (lf 725164212334313492) (lf 8389107771) (lf 8389107771)) (node (lf 121510733439131) (lf 97865930522636) (lf 121510733439131) (lf 121510733439131)) (node (lf 114852675792889672658419804) (lf 9224480052113669275756) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1342104577880981547) (lf 8043618178033072422952) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 5704884293) (lf 1157559256062263338) (lf 5704884293) (lf 5704884293)) (node (lf 761945) (lf 1107966880113016852) (lf 761945) (lf 761945)) (lf 3440927)))) (node (node (node (node (lf 1368215) (lf 3195187) (lf 1368215) (lf 1368215)) (node (lf 97318390292621) (lf 9371927868729675431980) (lf 97318390292621) (lf 97318390292621)) (node (lf 1663051) (lf 134149076582470) (lf 1663051) (lf 1663051)) (node (lf 1712289) (lf 882787995034877974) (lf 1712289) (lf 1712289))) (node (node (lf 82209907429036952849055752) (lf 3506545) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1482805) (lf 9298140900131284402234) (lf 1482805) (lf 1482805)) (node (lf 5436465169) (lf 6567716504954852261896) (lf 5436465169) (lf 5436465169)) (node (lf 9298240007368015970476) (lf 93469628776486) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1269787) (lf 6862900447727854010392) (lf 1269787) (lf 1269787)) (node (lf 12416622761) (lf 17248092168) (lf 12416622761) (lf 12416622761)) (node (lf 119311441748119) (lf 115457848393736) (lf 119311441748119) (lf 119311441748119)) (node (lf 1144050661371592886) (lf 115460666966066) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 270353) (lf 9372026939125384740892) (lf 270353) (lf 270353)) (node (lf 4228309039) (lf 1157518572789252118) (lf 4228309039) (lf 4228309039)) (node (lf 6241869901) (lf 693632412638461966) (lf 6241869901) (lf 6241869901)) (lf 1153061709118423230))) (node (node (node (lf 110512261243017) (lf 3522881) (lf 110512261243017) (lf 110512261243017)) (node (lf 8707709976289488486540) (lf 9372080992216517935150) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 59928551710789) (lf 1126029660020228204) (lf 59928551710789) (lf 59928551710789)) (node (lf 974919) (lf 9224119719063502241818) (lf 974919) (lf 974919))) (node (node (lf 5704458261) (lf 3219847) (lf 5704458261) (lf 5704458261)) (node (lf 101716973625493) (lf 8043744299713359953998) (lf 101716973625493) (lf 101716973625493)) (node (lf 1728595) (lf 8707601867903835865096) (lf 1728595) (lf 1728595)) (node (lf 16846315699) (lf 1062940778772873254) (lf 16846315699) (lf 16846315699))) (node (node (lf 119859250954395) (lf 6862900449926877265948) (lf 119859250954395) (lf 119859250954395)) (node (lf 67623924949019) (lf 801729253753634828) (lf 67623924949019) (lf 67623924949019)) (node (lf 8120901657) (lf 6124985642184786214924) (lf 8120901657) (lf 8120901657)) (node (lf 69827377979483) (lf 945866977925742662) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1368103) (lf 9371765731446508404766) (lf 1368103) (lf 1368103)) (node (lf 516157) (lf 10805788698) (lf 516157) (lf 516157)) (node (lf 16980353229) (lf 1107963581578133518) (lf 16980353229) (lf 16980353229)) (lf 3449251))) (node (node (node (lf 112160656195725) (lf 3457357) (lf 112160656195725) (lf 112160656195725)) (node (lf 855780147877691534) (lf 8043618185729653817398) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 130305886871693) (lf 7453115184498247565320) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906726091) (lf 9224480007033692536858) (lf 15906726091) (lf 15906726091))) (node (node (lf 47832447000599) (lf 3506559) (lf 47832447000599) (lf 47832447000599)) (node (lf 65424633159703) (lf 9372062999808240975958) (lf 65424633159703) (lf 65424633159703)) (node (lf 64327135158293) (lf 7453250292487068925960) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104933028021) (lf 97867943788586) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 6936696433977169445004) (lf 6862972507520915324956) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 138001260109995) (lf 738678859104550926) (lf 138001260109995) (lf 138001260109995)) (node (lf 67626341195851) (lf 747674508655378444) (lf 67626341195851) (lf 67626341195851)) (node (lf 9372081034555501134042) (lf 16778215494) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 11879653543) (lf 9371900839435329765406) (lf 11879653543) (lf 11879653543)) (node (lf 1548465) (lf 909818394999078950) (lf 1548465) (lf 1548465)) (node (lf 17114587355) (lf 7231889370199221420052) (lf 17114587355) (lf 17114587355)) (lf 3490073))) (node (node (node (lf 113810124972175) (lf 3375457) (lf 113810124972175) (lf 113810124972175)) (node (lf 16174686377) (lf 9298276005921082507318) (lf 16174686377) (lf 16174686377)) (node (lf 43435743043599) (lf 7748272096877392019464) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507057873069) (lf 909817289648947236) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1253401) (lf 7527091316375616405520) (lf 1253401) (lf 1253401)) (node (lf 135801968320663) (lf 725156514947497992) (lf 135801968320663) (lf 135801968320663)) (node (lf 134704738771093) (lf 9076680864566774104072) (lf 134704738771093) (lf 134704738771093)) (node (lf 8121147447) (lf 134151828045866) (lf 8121147447) (lf 8121147447))) (node (node (lf 86441664369572614550798358) (lf 8855274910680699322396) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8389107757) (lf 747686058761961492) (lf 8389107757) (lf 8389107757)) (node (lf 138003676356819) (lf 9076680866765797359628) (lf 138003676356819) (lf 138003676356819)) (lf 114852675792886373586534460)) (node (node (lf 102816082665643) (lf 9297942734051098345516) (lf 102816082665643) (lf 102816082665643)) (node (lf 116561924391109) (lf 17248436274) (lf 116561924391109) (lf 116561924391109)) (node (lf 729121) (lf 6125012669280108625942) (lf 729121) (lf 729121)) (lf 3424553))))))
set_option maxRecDepth 524288 in
private def p36322 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f92845c65d0cbe19843d787ad1506184c30583e307b6032c066892512e2422c1b5859714c629ec09287431789424632e86610c4e188c3d687b115021ebc54183e907c60f6c36386c914de290406580cd059a0a74492836b17e6422e3d687b1150214fc18a80b5033a1ebc54189710b5e0e0408f814f0fd61ef43ec8109004622043d98a7d0f4618741f783ed21161a14533805f094202c4301807b00ee29b42eb89bea1171984311908aa11f423c05a865d0cc2188c021866b0f5a1ec454087b314fa1ebc54183e307b606a411a8a03037a099c1bf821b0572205c1b387c114c61fbc5fb86c714de032c066892512e20674625c5af02a52fde6258bf7067a3002847c6270c46010c33587ad0f622a043d98a7d0f5e2a0c3d186190c2642340d4823514061a8c133837f043611ac40b850f0f8229bc46886c70b4e1dfa846c7ad0f622a043d78a8307d20f8c1688a410d922f545c882a50532300283ac7ad0f6629f425087af150616ac02187b115021e8c30983ef07d20f8c3769075059642344b8805502c6240c0cf826d053a04d4098908514f626fc49285cd0a7e180c44287c111361a9a846c5ab0f460f8c1ed819b07021dfc46987c30fe2054408f836b053941d63d887af0dda1bac3d68a8115061e8c30c86130c1602d47c680cb019a1644492897114f6067429f838120ea14a453b508b97e6010c05a87ad0f622a043d78a830f661e8c501869b0d460dfc31386530ca2422c62086eb0dda032c066892512e2067418a853f0b5e1cb40a98fcb1161422e3d687b115021ebc54186190d8e1b245378a41019a017401e900297e71eb43d88a810f5e2a0c3d9861d0c260fb41f182390d361a8c313865f0ca211c41fc86eb14de1b1c841420f97e62d2c1078bd0a1132e440048b50a10f1b0414e50858c320fbc1f48119002e0472841cbf716a21eb41f683e317aa08e41078a02a1032db43d6861d07de0fb459180b10116240a83fc6bf06c20a724ffc63b0d6a27fa83ec361027141ee1f683db003e006c12a50798aca131283bc7b30f5e198434c50758b46171c817507384ee06bc0f85071a0e20ddc1b9895ca0e325641bf8982a0df1ea429985c70c05400e2599002a05f40bc0a9506d8c1612520c9c3db0c16064a835c631037141a63178404a0cf1aec14e50618c06418444150258c06409427350658c061e4446b887ea0af068c2db9056a0c720a415750618f7e22cc395505f838a097282ec63d0375416e31881baa0b309bc11f50578bba188282ac5490a19412625685dd209e412431084290a921012829c6b7060941461fc85b908e1413e2d885b308092df65be8b7b07e1413641b83d0a09708c40de5049895a123a823c429091d41160e3825ca0871c6c35c852aa08306bc030503f8d5e1c6a81ec6690c5140ee180830720731aec14d50378d6e1c6281ac33d051540ce3e2888a903f071418047d7903e1f5a818c7bf116540be30187eb119a2202813c59d204d40b64668814a04f171c813502b8c5a1012814c1a30b82016c0b250278a62130430184e3204b2204811c8cd10e9221e3e188870c0540861bf901f8b5619cc10d844d10322186444886091af236446b48bf917e1f5a80ec8cd1051406e2629019825e21b43f1c8ad0fc5405e3178402a02b141c16650138cba1a72808c63d0379403e13b838b035e08e2806c3850535402e0d28fe50c320fc2804c153055e1fb4803c8b51055401635b8628a0070fe420e5001835e3ffe1c582cc9ffb197431586289ff70e2c13b83f09ff318dc31e846e822f069408b4bd98cba18a25bfcb7f17020fc25ebcbd717b20fc27fbc3ab06c93fd615f81d903753fbe0678fef01a93eae7d587d69fe70c947f74ff1912620327f7c54d1fc93fb615c80ce9fd7108c7c2cf8503f53fa635f86289fcf06942a8811a9fcb069408d4fe3875a0daa7f0c4c51fbf10947eec85510d93f6e43e88c49fb319943144fd78cce18a27e6c3811f993f5633384369fa319947e84fd391b220c27e8c35f04111e563d9868f096a09ec35645d58f4a17543ca4fcf8f4a1e527e6c7a70b5e0f440a988371f9723343f54fc98f561aa47e3c3d11136227441d4fc589ee13527e1c6b909ad1ede09787e50f6e215c2134fc1919a225a7dfc86d118322b44604fbd844601727ddc63b0c513ee635d86289f6f1aec14c4871912a236443247b9898a21c436987b911513ed6403888d917a22323dac8070f6a223433d4a31859206f24fec7af13fa28c27d9c3ed07b6199c12b4f978d723e5a408c24903f91eee3dd88109f63109c7d7cf8503f91f2645f87c89f5b1af43144fab917e21aa42ac8ad10a93e763d987af1f393ea622c84048ff71fec4034f9f8f661ebc7cf4fa785123e967cc84c49f4721f44384fa1809a2d2a437c89310dd3e7e112869a9f3b115c34c4f9b898e0a2c7ccc87110fa209240fc8bf103d3e5e3d887ad07d20f6c38c871b0a4a0c027cac0c117213e4e16c8bb28ff722f43fd4f91854e0a227c7c4f701a93e363d887af09f21baa7c5c89310453e2601880b09f0f1c0456649ff8f621ebc15d86ec93fb1ecc3d789ff13f93e164078f8390fa21627c0c43f084928de1fc846e93ff1ecc3d786710ce628da4fec9ff0cda27f27bfc21117a5210e45f8842901722b44054f7d8e320bdc2954f7b8c8630623fec8bf0ff9) (ReplayFast.packedGroup 6 0x426420e49bf8f5e1eb454183810b5e1ecc53e84a904da067c3d88a810f460fbc4df509b8f5e1eb454183810b5e1ecc53e84a904da067c3d88a810f460fbc3638537137f1cb445888b30f7a1efc3f587cf1106054404d8603023e05cc0338193137d42663d687b314fa1ebc541866f1406429c5fb80230f622a043d186190c260fbc1f483e307e60fe453786c70a6e169c39688b10f7a21d427380b5023a249405d909c82f703643d787ad15061e8c30583ef07b616bc1c0860302a20f440bd811f032226fa5fbc40f0f5a1ec454087b314fa1ebc541861d0c32184c1f783e9213619bc3368a0314ce429c850909908f2010c02c805b120625c40cf826d0b5e0e0453187cd0f7a1fac0a88153016a2fdc29f8925211242a600b8118a14f1eb43d98a7d0f5e2a0c3378a030f622a0430c83e906260c5418790a713ea249452090a5a0e6007c7f250a18f5a1ec45408a6f0a6e1ebc54186c70f6629f484d866d14ce19bc501840f0f460fb41f1872d11661efc3e790a1211a2c8c481862d04da1bd45319097048542863d687b1150229bc29b87af15061b1c3d1872d11661efc3e787b314fa426c3368a670cde280c207861d0c264284531841b08f1298e02180591206067c531509b881e1eb43d88a810f6629f43d78a830f462c6c20d90a1214a22643df88b3214e426c53786c70a6e1cb284dc7ad0f622a042078b1b214e106c3d98a7d2142429444c87bf0ffe305484d853f124a00fc4fa864303a5429e189831513ea00fc492509b881e2c6c20d87ad0f6629f485090a511321efc45987db15ea1ec454087af15061e8c30c86130e5a1cac36286c92136143c520810701962492852c40f0f5a1ecc53e87a30c3a184c30586ab094212742548a6714da240c23c80a109294286135826d13ea00f4481509b81b21bdc20787ad0c32182c60a852f0a3629da84cc40f0f5a1ecc53e87af15060fe4533866d08362c6a5fbc11f081e1eb43d88a810f6629f43d78a830f46187430c861307de0f8c05a850f02c61b144b8872d212a0514459866f0cda1efc5018a670f9e11e402c890304da298e254809e881f18ac531866b0f5a1ec454087b314fa1ebc54187a30c32184c305869b0d322fdc20785f70bf614cc29b853b0a7e29dc5378a65124a0fe4284850b0d8a032406589710dda0e04357877f0a5a232c08587bd211a225c4818a7b84da1aaa207cbf70f661ebc53186990cd61eb43d88a8115061e8c30c86130c16426405a909b0d8a1b1c3648a6f1482142406580cd07e6115c1fc892512e229940ce85af0702103c3de87eb1196053c3be811f0b2629ec613c5690ad6309a207c7ad0f6629f425287b115020c540ce87a30c32182c3ec884711620414207872b01b2146c37b852d14ed426e84c80b50cd61eb43d88a810f6629f43d78a830f4618741f783ed213625c40cd85af070242543bf83c906260c5446588d313ea24943de87c3112e1fc43558153094a12a40218a65120600fc059509ba13202d43d987af14c61a6434d866b0f5a1ec45408a7d0f46426c39688b1116622e43de87bf0f86232c44c87df214224940ce81090046423448190a384da12a435550a18f5e1eb454187a30192031c5378a410b4e427e1bd877ea1370c541878925018e290284ccbf70f661ebc53186990d361eb430983ef07c6426484d909d92e2016c0b3509b8cd61eb43d88a810f6629f43d78a830f4618641f783e90b5e0e043bf909511960f2418983150f7a27d44928897023a1aac01f84a514c942663d687b115021ebc54186190c261b14363850d14dd42561c085af0e5a1dfc848c8b1211f2334465508d8c3a0fbc1f680590165422e36385370b4e1cb4841c4e5204622c25fbcbf721031ec43d9865297ef2fdc84a50758d8218a25fbc7b30f5e298c34d87ad0f622a0454183e907c60f6c83a86290d821af48008a410d9242045fb908aa103298c3d987af0d360fb41f48f9f04522d4401b9081003a07c283ac6b30c512fce45a88ce8fc31f143f04a6397e6420c53186230f62189c3d786610cba423437586c50f5a1c6c32f866b0f66186430986530ca2423c285846b0d4641d4533508f89ea00dc844c61d0c3210725f9c6230cc22fcc841c7ad0f622a043d78a832106422436286c7211e29bc32f86230f661ec43d7861d0ca619440d790510d45422684481a90cd61eb43d98a7d0f5e2a0c3d18043046a280c133837f0436205440b87bd0f82225c468877f0bf21aaa844d08314c6197c31386230cd61eb43d887b314fa1ebc54187a30c3a184c1f783e302ce25c42d783810efe232c3de889721121bac84a90510d46299c0d784a113ea09ac355508394c6189c31187ad0f622a043d78a8314821bb4364908f2111298e311866b0f5a1ec454087af15061e8c05a90830352298c52081bd0d920dec1878685055e299c41585ab0f7e233c3bf4a63a1064244847865d0cbe198431187ad0f622a043d987af150618741f183db05720d9c5318bf70d8e29bc84a90510d46425e0d78652a12b1ec43d98650a123189c31187b10f5e0b24376508b86ce298a841c7ad0f622a043d78a832106422c52086c90c46189c3768c40a107197c33086270c461ecc3d887af0c3a184c1f683e304721a8c23890830a0e1baa841c6612122420a845c6270c461ec43d7908b0dd6424462050938036)) (q (ReplayFast.packedGroup 6 0xf6c31586990cba197c37a898b00aa242c0cf826d09521aac44f87c30fa6026c033825b09262116519806d15611bd63d687af157a1e8c309860b07c60f6c0cd85af07021dfc46987c30fe2054408f836b0b2e2a340928ab68ddf1f0444d46a38f5e1ecc32d8235008619ac3d687b115762af455c87a30c3a0fbc1f683e907c61b1436382d1156602d406680cb131624a40cd85af0702054c29f83150fd61ef43ec889702121a8c4fc826b004e1aac485849d016201ec55846a38f5a1ebc55e87b115761b1c55983e90f66196c11a83e30d8a0b44066861d07de0fb4839805f0d3f0074058465b8d46188c34f440f8286082c337804900ca2d2a0bdc40f02f515be37a86250ddd103e205909882f7036405080db00fe037c05a860b07de0f6c0bd856f081e06522b7c40b016a1ecc3d887af0f5a0fa41f189f113de277c36380c118762c8c4db862b0cb607b4168440f814202d43d887ad07d20f8c20782cf002a007458682df164e138635d871a881f028405a80d901b6037c03f817b0ade0c243d887ad081e2b5c0608a5c881f102c06c80b50f5a1e8c30c860b108a103c35588990f7e212445984110e56138437b852f15a121163d987b118761dbe31586508adf1ecc3d887af0f5a2bac5748ad50d8e0054591407f8f661eb430583ef07b61294253849b13d62444565807f032905ee30c86130a1e143418487b30f5a187430583ef07da0f6c0bd856f032a27ac135826d134e23cc01780b08adf1ecc3d6856f13d6098c13689b100f223ca2b7c6190c26143c1f987b30f621eb4208884b0f8222dc2b78ae904c609b451e807d122515be30c860b0f661eb43d1872d0e561bdc207852f15b5103e3d787ad04c6099c135826d081e1b2448a807d147d103e3d683e907c6103c03e88fd11f22fdc47a440f8f5a0fa41f18a2b14022fdc4f9417b87e6182c1f783db081e05ec0ca440f8f661eb43d189eb08221aac42488b5113105ee03384bf07e60c240ce87b30f621ebc3d687a30c160fbc1ed8191023e1044422884910961f1c3df87c110f61f3c44c88b7013a1aac4888aeb15d22b6c0bd807f0e5a13243b7877515962b942e4856e82f7019c184819d0f661eb43d187cf107202741e88911073e01f451c40a18f661ec43d787ad0f4618643098a8314fa2a0453b8a65094a14ec537909b137e24940ce83150142280c133866f0d5622643df87db109205ec0849063082105ee0bd80430f5a26fc4928a7714ca18741f783ed004600a4059890282f71eb43d98a7d14ee299425287b115021ebc54180a1140619bc3d182670d56226c3e08885107622643df87db112e1ef440a87eb2136103c61d86c914820dfc4df8925062a0674537853b07d20f8c10d81a905a202d4066810502f625c2050c7ad137e249484d8a6f0f622a0453b8a65081e1ebc541861d07de0fb41f483e318621b24520884f14ce28b41688243019a028402f8023005602c44fa801d20e528b63d987b1036606bc32d40a1881e1eb43d98a7d0f5e2a0c3368b1b0f622a0453b8a650b5626fc4928315213629bc29d84a50f460fb41ed804321421aac131826b04da28b44fa890303c6028412e50a1833a1864309889711321ef43df885d0fb61134084906387e6298e05a850e909f1eb43d88a81137e249418a819d14ee299429d87b314fa1294831884f0086016c02c8971120609b453187cd0f9e1f443de87bf0f821fac3ed883b110a05ec083484fa0c61eb43d88a810f5e2a0c61886c9148226fc49283150f6629f453b8a650a761294207861d0c260fb41f1847904860fcc0d481af082227d4427826b03aa20163e2880498631eb43d88a81137e249418a909b0f6629f453b8a650a76129420787af15061e8c30e861318761cb433688b714ce1f044259063082230c41f98478a0c71eb44df892514ee29940118029211a240a4dfca6f0f5a1ec45408a7714ca14ec20787af15061e8c1f683e32142429c84280b501960324520897106f60c3c39689bf1162090c3de81a920c5429e53787ad0f622a043d78a830d922904852c0cb2109428684d8a6f0f5a1ecc53e87b11502103c3d78a830c32184c1f783e907c6280c3378c3b0d922904065850f05a20474317909d83da06e284dc7b30f6229dc61e4c3180861eb43d98a7d0f622a0453b8a650a7612943d183150e5a22cc3df89bf033a1f3c4b88055120609b404f49bf80861eb43d98a7d0f622a0453b8a650a761ebc54187a3212a26fc336890300b2299a537ca77202e1ebc3d68a830f622a0453786c70f6629f453b8a65081e187430c861307d230c453384790086426461d866f1406016402d890312e2426c1898315061e27d44928a410066429284cc7b30f6230f63168650986319b41fa8c0a94ef1eb43d98a7d0f5e2a0c53b8a670cda103c61c4bf7835e0b4253bcbf70046186480187ad0f6629f43d88a81186227d41898bf700461ebc54187a30c3a18641f783e914de1b1c29b85a70e5a22c43de887514ee19bc501908d1206009c492811d016a139c1f9841c94ef1ebc3d68a830f622a0453786c7081e30ec3168a7698634264207909d1876191c8508a77881e1eb43d887af0c32182c37586af0d6630f46188c150a52144c53b50a197ee008c30c9002a13b2fdc01187ad0f622a043d78a830c321b1c8018a6ea1332fdc011861d0c32) (ReplayFast.packedGroup 6 0x1864309840f0dfe2acc28780b50d3e017c40bc0c9019a24a4526853f10251a7e30e83ef07da0fa4017869f03e1204e364837b055a1dd63968829119a22c237fc17d0f5a1ebc55e84bf0f622aec3d183e907c6422c05a908505a224a40608a4c881f1ec43d68abb0c320fa418a830b1252028401980ef1fc906ae3d687af157a05f43d88abb0f460fa41f182cd149a1b241878bd518020a945c881ab097e422c55984f7081d06ae0d587b10f5a2aec3d78abd02fa0fa41f182cd149a1b245ea8c01054a2e4457c830f06f6083c02187a30c32184c3058c350dfe2ad4299872d11621ef43f588cb0eea142455985a70982054c3bd8ab713161cf40aa85948eeb1ec43d683ed07d218bc200841b184207c4289851518922ec417f871e8dff06ac0be83e90c32182c1f686ff0c5e100420d852b003e07c237fc7b10f5a2aec3d78abd02fa0fa41f182cd149a1b245ea840f802630420d5c7b10f5a2aec3d78abd02fa0fa41f182cd149a1b245ea81ab13f10d0e7cb852e82f31a8c0be8bd10f5a1ec455d87af157a05e455986c7187640ac1a141798d4605f45e881790687004c60541798d4605e45fe817d17a21ec43d68abb0f5e2af41658a4d0d920a9461d850717190b2e1f483e3202a0b2a133c41b0801078e316908083a31ecc3d881e30ca505e613381d1003e00740bc41d18d462c6c0be8bd10f5a0fb41f481d082f31ecc3d68ab90c3a0fb41f780b1121609b43d184a90d56226c3e08885107622643df88b30d462d9c57a87b115761ebc55e860b07d20f8c1ed8ba92016065449489d90a7e0c540bc81770e5a180c3ba83d084cf083c021817d0d461eb43d887af0c32182c1f783db0046005c00a884f17522d9c0ca8c3b13b218b435a816b0dda1bac5de82bd210a24a406d80dd01422ad4146852b09920502107c17d0d461eb43d78abd0f662ae43d186130c160fbc1f683e307b6090c50a82670cde0dfc1078af503e61bfc485840f0952262c3558165112a227c08f87c70f8620c43e988130046005c00a87d5013a2ea40ca828306ba276454681770685204e0be86a30f661eb455c87af157a0f8c1f68243142a19bc37f890b16962f441f48b1b01162d9c00e81d183e22f840e889f88fab2ff41f483db0032005c5f0830117521f1616c80a08dff0fb430e83ef094b02cc19ac015015d0aae3e287d482fb05f483587b1055606cc3d9817d0ca50aae82d817d8dfe010c0d487ad0f621ebc55e87b315721e8c0be8aad094a0aac50a81b10ca10aae133866f06fe086c3558fc1102905f637f804303521eb43d78abd0f662ae40be8023007a242c0cf826d0952027c3e687bd102a0aac52681af142a19bc1bf821a85571eb40be803f125200f448587b115761ebc55e86c9055505f637f86a30f5a1ec455d87af157a1ecc55c861d0c320fbc1f683e902fa1b243638a4d156606bc50a866f1636018c066811d171a24a408080611752006c058417d8dfe010c0d487b10f5a2aec3d78abd0c320fbc1f48335121605f44c580630b5e0e040d78a4d061e204c05a80b911f1204e0cd900882fb18741f683ef0162019c37f804303521a8c3d687af157a1ecc55c87a30c32184c1f483e300aa2854133866f06fe2bd461d8b1b043618ec4098817037a1f1c3e082c90fe6234408e8b8d02c61dfc4948101023e17c45d4817d030a276219ac6ff011241043d987ad157212a4136819f0dfe010c0d487b115761ebc55e87a30c320fbc1f48a4d06f60c3c1558929023a02d4157882910561ef43df87cd106e1fb404d83d1066a312c4c5433580ce1ec43d787ad07de055406481930ade27640b88bc285571ec43d68abb061e1ebc55e837b0f662ae4136819f01121bfc0d487a30c260fbc1f1853f11ea02d405c898b02c6018411189710f7a20a446582ab066a269e1e888390f7e22cc396433585061eb43d78abd0f46269c4ec813102662a3455b83350b421dea4d3c7ad07d20f6c1d283a1146602840e3907b060125c63d887ad15760c3c492c7a3120722c439648f58f621eb455d853f061e1ebc55e837b0f662ae4254826d033e1bfc02181a90f46182c1f783db055e20a43de87cd0fb220dc04d810507a2019c06c8177032a276237fc6a30f621eb455d87af157a1ecc55c861307de0f8c37f8a4d120624940d788f5142a262c3378167187603343638ab2924b18c484049038f5a1bfc52686310f621ecc30983ef07c60b240b3898b11ea194a47cc11d125123d63d686ff149a1a8c3d78abd0f662ae430e83ef07da06bc0f68a150166103c48548b78c621ecc3d881dd0ca51bfe3d887ad15760c3c3d78abd06f60a7c31887b3157218741f783ed07d20f6c45b89ff0dda1abc32981ed03ba02cc181890b0142067c13684a90dfe300c5f582d71f9122de3d687af157a1ec44798aba8d4723d435187af0f66196c3d888b7035e06cc32948f58f5e1eb43d88abb157a293437a88f38d92310245bc7af0f66196c1f683e3047218ac83b46f58f661ec43d786330dda189c34c46a380861ebc3d9865b046a1a8c01186f5109f1ec43d68abb0f5e2af41f483e30d8a1b243638a4d15660b4405a80cd0196262c494819b0b5e0e040a9853f062a0424425c7eb119a1f62351c7b10f5a2aec3d78abd0dea1b243518a4c8deb1ebc3d9865b0452010c33587ad15721e8c30e860b07da))) (q (q (ReplayFast.packedGroup 6 0x221483746ff98022f9c1f483db0f8a2ec2099c7b30f6204cc31586ff0ca11f1618087c4826704cc30c861d083a1ecc3d8876e937f187483649b78c3a0fbc1f6807b015d24ce30189138fb622d444148178f821f422fdc6190c160fbc1f483db01d23f94271c015032913063d887b3006a00cc32c4133902e13643d887ad0c3a0fbc1f6863508d6100c4db8133033a067c4998913007602ca099c7b10f5a26dc26c86350806205c235861907d204cc2f985fb0a6214e456f893309c6047c26080351fc926863f9818089831eb43d887b315d21e8c30e83ef07da036408580f301da02cc05089ef12260e8426044e38f5a26dc3d881330a622b7c29c89330bf617cc26c8635102e11ac22b86130c160fbc1f181651342138c2c98597099a2f62271c7b10f5a18643058ae709c614bc29586b909a9138e3d687b10f662ba43d1861d07de0fb406c810b01e603b405980a113de244c1d08123098309b4355817f112a23643f941338f621eb44db87b315d2205c22b83f30b4e02d43d1861d0c1627642608133137e180a099c0b5102e0fcc22b89b713b2136431a840308d6184c1f783e30bea04cc0b284e282671ec43d6861d0c1627d4573813313de175c4f941338c320fa409980d113f300d40748fe493eb1ec43d6861d0c1617242e68acd13de020c24744e38b4e02d43d887ad0f46184c30589f515ce164c2cb84bf0e7a138c3be8bf310ed27d626c80b50f621eb43d1860b07de0f6c81385cd15be27bc0c880ed01a127ce2468acc8983169c05a87b10f5a1e8c30c86130c1621fc44088830f8e1ef43df87f30fd621d446587db09ce138c3be86cd097e1cf452e859115ce1d0c2b485650982156c555814f17762b7c4d081310a56031c4f780d9126605fc1e0810493b31ec43d685a70f46186430583e3077e0e041bb837f13422aac5139029023e04d40988ae713de17344ec8603204e21fc4408adf0f8e1ef43f9887502fe138c06c84bf0a5527663d687b10f662ba430e860b137f12742548acd122601ec24749b787e6169c05a87a30d8e14dc273887510ee1ef43df88b1119e1dfc1e2872c902f13644d8862b102d26c631a840493170424425815292e3130c37acf99050d05f63d987af0f5a05f437a8aea92531ec43d786b5057a1bb2485c6270dd523360598910908b18ec0dd47d58f621ebc06480c70add078e0d588f902f21ec43d686190c160fa41ed8019002e078c312863312160c04050871b0faa211429788f48fab1f543d987b10f5a23343368ae892171ec43d787ad0c32182c1f483db057a0a642b7830709f214ac38c48cd802e00643d987b10f5a186430583e907b60c043ea80a10e3619b4422852f1215078e00b801903c605e43d987b10f5e1eb430c860b07d20f6c46686270d5e1acc35a86990a520c1c3ea80a1108a23d43368ae912171c0456d48f58f621ebc3d68aed0e022b82466c7b10f5e1bb406686ea83c718b40f190808deb19c451441e383c61ecc3d880371879103e164863b019e00cc0dd41e3881e06ac3d987b10c3a186437a863b03c51bd60bc88cd00be1ba437a48cd8f621ecc30e86190d3e233237ac7af0f5a1ecc575861d07de0fb41f180b304862454514804d0ce22d2a207c1ab0c3a186420780d101aa0b2415e86f5083a426237ac17907da0f8c016805f0dd21f54121817c8dd31ecc3d783ed07c6196c31990770471103e0d581790f621eb430c860b07da0fa41f183db09f21ba437a80cf11ea23e400b8033005a14ac02f840f0c4a18ec121817d0e321f54183829882fb1ecc3d6817c881f1ecc3d887af0f5a0fb41f186ed03761ad420748f98f661ec430e8619083a30f247ac3ed07d20f8c1ed8019003e402a374c1ab0dd2205e40b826a919b107432c484f8f661ec41f683e903e2194a40bc7b30f62205c328484598063e4c5f548318f661ec432c48178f661ec437fc0370ca5103e3ea824302fb19b43398a2282f31ecc3d881790c5a05f40d586530c3a186484c8037083909ae3d987b10c3a18640f1c41d0ca106ae283902a82fb06ac0bc86c5041e010c0be87b10f5a2aec3d98ab90f46187430583ed07d24214494819d0a7e1cb445987bf0f9e078c34f890b04da12a404f809b0046019c0f881c7092a21120f1c1e302f106ae3d687b103562aea0bcc7ad0f622aec0bc81ab8626103c4fc41798f661eb455c87af157a05e43378a15041e09ac02a890b095209b40cf86ff02aa02d40d5828300861ec455d87a30c160fbc1ed8817156614dc36388130e5a2f0c52688b31172031c3df87c312521f3c3ef8105013603640b5819113b109ae0be87ad0f662ae43d78abd0dfe02d410780430f622aec3d1861d07de0fb44c5805f033616bc1c081530fd61a7c3de89f90cb220dc1358031016201e403b8a3313b20e9418983d08dff1bfc0be87ad0f5e2af43d88abb0c32184c1f483e305a242142868a4d12522acc3648f948dff06ac141817d0d461eb43d98ab90f5e2af40bc866f142a0f8c1f6823b0f622aec3d1861307de0fa436086ff0c5e101427b908505a224a4526829b0a7e0c541ae881302c602e44c546ff8f5a1ecc0d58283041e1ec455d861d0c32184c41889f90cb20c4c37f8ab30a1e205c02f80310839205e05a87b10f5a2aec3d78abd0f46205a418c17d0f5a1ebc55e81ab0506083c3d88abb0f46) (ReplayFast.packedGroup 6 0x33452c44218f661eb430c860b07d20f6c297830702672b6c06f80a080df112405a87ad0f621ecc5748097125e14fc0ce80430f46187430c86130c160fbc1ed819513d623e403787c501ba2b6c247852b0a5e2b2c35c86f711fa04cc48684c909ee2b942378179084227cc6148b65205e05f4035899f00aa2442486c0970f5e1eb43d98aeb0f622ba456a80d10d8e05545e1816b16d904ce05a87ad0f621ecc5748097125e0c5429f819d00861ebc57587a30cd6031c0998023121a2b5247ec61d0c26078c7c686330c7211ba3e2c0b50f5a1ec43d98ae9012e24bc18a853f033a010c3d78aeb0f46184c3058ba5020a243c3ec86c50f7a1fac465869f0ef6267c39e81550b2e2e5c2b58ae480df1eb43d9860b08920f6c1f7819513d602d43d88ae9012e24bc18a853f033a1ebc57587a3125a11640378adb01ba2d74082890f0fb21f6c36287bd0f7e1f1441c899f02aa016c02b8b97144624440b8826507a101be3d687b30c1602d43d88ae9012e24bc18a853f0f461864295852f097e1bdc03786c509f21ca48418ad480df182c3d687b307b60fbc0ca89eb125a117c30e88fd20da01ba486c1090d461f64364890c80df1ebc3d687b315d60fb41ed8acb086e3f54331825b147201bc5b68b670eda2dc2496c7ad0f66182c1ed83ef032a27ac04b892f03c6243c06e8adb137e23f4218490f816a1eb43d887b315d2025c49783150a7e067402187af15d62ec408286c70d921f6456a890d94b21ef406687eb0d3e267a47ec7ad0f66182c1ed83ef032a27ac3d78aeb0f622ba430c852b0992162c56a86c717862db40b58bb091f31eb43d9860b07b60fbc0ca89eb0f5e2bac3d88ae90c3a18642e685d70ba62b945658adb0a56123c264858b08522b540f186c7178605cc5b64449816a1eb43d887b315d2025c49783150a7e067402187af15d61e8c30e86190c160fbc1f683e901b2007c00b801b020a1f643ed87bd0f7e1fac42e88830d3e267c0aa819313d6130430185cd0bae2b94565848f0852107c0bc844907e6107441888f383e218c432844c18f5a1ecc30e83ed07de02c448886190c16127c25384a315962abc0bc848f08b2107204bc0430f5e1eb43d98aeb0f622ba43d1861d07de0fb426090850bf6005c07780f10036226c05a89eb01421c7c56d80b1133e066418583a10a66174c38089110b5e0e047e6902f012e2c9a46cc7af0f5a1ecc57587b115d21b1c3648ad501962962416c8d91059226e3d787ad0f662bac3d88ae9210a03243ea8ad50d8e226a260c3ed07d20f8c1ed84c12015226e3d687b10f662ba407780f101421c7c56d8701189122662ca873d0ef51f163d1861d0c261fac465869f0efe010c3b7c66b08f11c9e6108bb10f661eb430c860b186a14ac392c51515b51a8e18a87290212133645c844791121f7a063c7b30f62187430c80c7083a1dba063c6350f661ec4328863502661ecc3d887af0f5a187430c86130c16031c56b900309ee05e434c865d0cbe12342c88acd15ce108461643cd803a095a063c7c502661ecc3d687a30c3a18641f783ed07d213341e684470d4611ac80180b315aa2b44487819f095209b435588971132226c3de87bf0f82232c3ed88b310761c9c52988f30e4a031c18a830b125a02840798fe4818f02d43d687a30c32182c39586f70a5e036408280c712591c963d687a30c320fa429f8725125a3f94063c0c701da03cc4c889df01420e041d083d091e71eb43d1872714a623e43bf83c507021cb44c8853f11e523e63d687a30bee16bc3968991062a23ce063892c8e4f1b2418789ef0bee1cb2223c63507e61f143d987b10f5e1874309860b07de0fb421c865b20d21a6483b84f70cba197c24686530b2227cc22387bd112e2bdc39380b3201e23cc3d987ad0f4623f453d8a588e4f1ebc3d984390cb616ac05a87b10f5a1e8c30c860b07da0fa40218235089a07c442f87c10fde23444f7869f0e4e14ac29482ff0e351c9e52a80cd13291a7e1c08152879b04cc3e284cd0c6a0fcc3d987b10f5e187430c86130c160fbc1f68727200613dc0bc865b0d3241dc2d5865d0cbe1234329859113e6111c3de8881112e0f3405982350d3d0f3629987b30f5a1e8c47c85cf0c06067c1e686ab122123e6564890d033e23e2223c9f30b561eb43d1885d119627bc4ec844d088e010c210900f14a127ce3d987ad0942126456549d98f661eb45728a570942403c021844c8e4f144405a87b30f5e1eb43d1861d0c26182c1f783ed15aa26c422b846b0166243c0cf84a904da1aac44b889b0f7a1f043f5888511f22b4c26985910b2619743b0811f026a26442d78381029d133631a87b30f621ebc3d687a30c320fa431386530d321a6c7ce9003211a2b54487819f095209b435588971132226c3de87bf0f82232c4598885099a2b4447c89d915a61cf435f875b20022a6452983710d921de2266c7ad0f46186430583e9099a14a437b86bb0e2a40040508a5306161b2439344cd8f5a1e8c1f484cd0d822b4c80085a114a627be364909e93b31eb43d186130c160fa429988f915a61644360900114a61b24187872c91f3168483747c582661ecc3d887af0f5a1e8c30e86190c26182c1f783ed03c618cc47c850708ae11ac56a8ad70dd602cc35786b10d66243c2948591033e12a413686ab15a22b4c44d85a10f82)) (q (ReplayFast.packedGroup 6 0x296445887b115d218641f783ed07d20f8c1ed803b0232402c0658ad50a6e023c189803313f5023e1f783e90c32046446c87ad0f621ecc574808d8f461cb201dc0370f5a1ec43d9861d07de0fb40468911016600e401d8658811b1eb43d887b315d203c456d853311021fd43d78aeb0b5e066c01b87a3011a0f0418580a1210a03ac08589eb0ba6180c0c18093011e2c02046c8b10f5a1ecc3d88ae901e22b6c29987a3210a2364394870101de028201fc8370fea1f643d787ad0f662bac1c0819b006e1ec457487a30c3a0fbc1f6830f0fa224bc40085f30a6614ec56d8aaf011a03b407989eb01420e841e8818300ce02bc488803f012102361f683e907c60f6c01a900a807f1ecc3d6861907d20f0c134808d13f6060c01f89eb01da3f92048c7ad0f661ec457488010a762abc2998adb0be61f643e8892f061e20dc3fa87af15d60e040cd80370f462ccc07680f313d602841d083d1030609a404889fb007e2c02400c7ad0f621ecc574830f0f5e2bac36489248fe72b6c38080a08fa30c3c0cd853f017204123bac19d0b5e02e434f44e18f621eb417a84e089832274400439f833a262a1bfc7af0f5a1ecc57585af0b4e267c0668ad486f71ec43d6903e86671ec43d784f50d661baa0c0c3d1020e20e40bbc8b50fb5026641c83d0812f1d0c572406f8f661eb41f683db00ce092412a8a38806f00dc042801b175a1eb43d98037012e24bc042807713d601ec56585d700f228e41d2801d0036019c03787b115d20c5429f819d00861ebc57587a30c260fbc1f483e307b6108406d86f701421cac18088af11621f1c3de87f30fd6060408f8163133e16bc090869f154e02e41468a58810b1ec43d9861d07de0fb40588031005e196201bc06f0f5a1ecc04b892f0f62186430983e907c605dc1998085006e07b4328862d0c5e0dea042c7ad0f66244404b892f010a2abc0148b1e810b0ccc0bb87ad0f66244403787b115d2025c49783150a7e06743d78aeb0f46184c1f783e907c61304033801b003a0214565849f073e28e404089eb0bae02641e18265144641cc52c86c901721cb44cf88af02c61f1c08f89a081331eb43d887b315d2025c49783150a7e067402187a307d20f6c04d87cf06fe1efc1d08098873f1eb43d887b315d2025c49783150a7e067402187a307d20f6c130809b0f9e0dfc3df839f013322cc050872b0dee0c1a042c4c1003a019c19987ad0f66025c497891102ee1ec457483150a7e067402187af15d61e8c30c8083010a27ac51c83a504c20dfc04d80990bea128c08081790306400c3f98ad50f8e1b1c457872c86ff1eb43d887b315d20c5429f819d0f5e2bac3d183e90f9e1f443df87c1116620ec39683d10d920dfc52c90731445130630e906d06661eb43d989111596130451c806d80da2daa260c3ed07b64112199c7ad0f66244404b892f033a010c4fd802704d20ccc0e987bf0f9e027c04c80670981074e13480270f5a1ec43d98ae9062a14fc0ce87a30fb61ffc459810701b2074c39581bf0dee1082199c7ad0f6624444fd8269012e24bc013817700de1ec457483150a7e067402187a3002a005c00c8775013e1f3c3df87db11660ccc08347758f5a1ecc04b892f0f62187430c86130c160fa41f184a3093e05e4565848f08b2194c316863106f70b442878a5901822b520bbc7ad0f66244403787b115d2025c49783150a7e06743d1837b02ee128c24f84a702f22b2c557890d13f6009c0848b070fbe005c00c8774921b187430c860b006e107422c848c86f701bc3d687b10f662ba404b892f062a14fc0ce87a304c209a41328a3913f6288c0e3837b02122c1c3ef80170eeb1f0c5ba88b90667108437b872a82ef1eb43d9891100de1ec45748097125e0c5429f80430f5e2bac30c861307da0fa447c80230052009c55789fb121a07c41bd8a2300c201740bb86c50d8e2b541fc850e82ef0f8c30983ef02c61ebc3d687b315d60dfc0d487b115d2025c49783150a7e067402187a317221cb44ff88b1116605dc5c287bd0f7e27ac40a88390262085c1e88333154d0dee01183e907da1eb43d9802713f624340f881a90f622ba418a853f0f5e2bac3d1837b20e629643648775055d24363d987ad0c160fbc1ed801d003e071c5ad8195147201a44f5437b8f5e1eb43d98aeb0c260fbc1f483e307020dec1bb899f14b22a9c0b19073026200740e389eb16b601a451c406f8f5a1ec43d98ae9012e24bc18a853f00861ebc57583e3016a01bc1e3838106f60dfc4cf8a5914460554066902900aa05e448884a311f2008c0148027155e27ec834864704d501be05a87ad0f621ecc5748097125e0c5429f80430f5e2bac3d183ef00de17e42d785a70b56267c56a817902aa033402d805714b2288c48886c904ca11240c989eb02ee1cb247cc19d0212027c409c7db116a1f3a0bbc19d116622e43df87c30f9e20e43ef809b07a205dc08244498f5e1eb43d98aeb0f622ba40668a590d9224bc30c801520062abc84c8029164501be3d687b10f662ba404b892f062a14fc3d1844900de0074409872b0e5a1bdc3628421121d204e05a87ad0f621ecc5748097125e0c5429f819d00861ebc57587a30c32182c1f783e907b622c445c87bd0f861fac3ef869f020a267c0aa819113d6037406d8adb014214ac18084bf0506422c40987c595aa) (q (ReplayFast.packedGroup 6 0x10cc4db891100962cb400a801d20162c040f88533125d00fe20f87b30f5a10a401f8aca80a700ec02987b30f5a00ec30e83ed07de00dc057891102d60114596405381b21ecc3d683ed07d20f8c1ed8015003a402c49780dd01b610843188adb01421c54314403f8f5a1ecc1ed860b007603641f7819113d60484553816f02d600dc30e83ed07d20f8c01f88c9119e1f1c3df886500a6005400e80b3201607c4488892f03a627ea029c7ad0f6600dc30e83ef07da02bc488849f090900fe3d687b307b6182c01d80d907de06444f580370f5e2bac3d88ae90c3a184c1f683e3007e19ac1218479144601bc0298a590d922f5410a8b5080a70fa41f1805305a101be1c085af0f46184c30586c50c720ccc44c405381b21eb43d9861907d20f8c166828d0142036c4978fe5019600d480b403f80761ebc3d687b315d60e042d787b115d21e8c1f483e313de1dfc52c86c5059a0b4414688d90142036c497403b8f5e1eb43d98aeb070216bc0cd87b115d21e8c30c861307d20f8c01d87bd0fd6232c01f8053012219ac4f7877f0efa296436286c705a22b5405a88d9029e24bc29f8315020a1f6c3df888300de288c3428695012e3e742848193085213245658adb0b9e180c24f849b12222abc01880c68327014c3d787ad0f662bac1c0803b0f7a232c2d787a3012219ac3be83e9007e1ec457489ef14b20f8c3bf86c505a21b1c56a819b0fd602d40a78097023e01bc511868507de2b9421b812313d6020c0c94097823e1cf401b87b30f5a1874309860b08e2165c27b8c2715c901be3d787ad0f662bac2d7819b00761ef43f583e9007e1e8c3d88ae91196024433589ef14b20f8c1c0877f0d8a0b4405a869f006e18741f783ed009201ba048c05300761ef43f580370f661eb430e861308f2025c5998017011e024456a83f9155d025e1fa87ad0f6600dc1f183ed007e090c511861d07de012410a8911012e2e621fac7ad0f6600dc1f183ed007e090c511861d07de2ea45a580491222025e00b80b280a700fc01b87b30f5a0fb41f18179012e090c511817d00a62d2a04bc179007e00ec3de88cb0fd61ebc3d687b315d616bc0cd80370f622ba43d1861d07de0fb41f483e30cd61ba44f78a5905a202d434f804b00df1294488403f80761ef4465885d0fd61ebc3d687b315d60e042d787b115d21e8c30e86190c26182c01f806f0ba619ac31b89ef0efe1df452c86c50d8e2b5438081790d3241dc32f80970a1e0fcc24689f307ea113204bc73d0f5e1eb43d98aeb070216bc0cd86130c160f8c1ed80b50572053c1b3811f154e165c04b47018f661eb43d78aeb0f622ba41c0803b0f7a232c2d787a30ba619ac3bf86c715aa1df439e86c513de296431b806f007e1fac0cd80370c3a186430983e307b641441fc865f0a1e3e7c05a82b906ce053c553801706822e7a2e9c06f007e00ec3de88750f5e1eb43d98aeb0b5e00dc3d88ae90c3a186430983ef07d2174c23c83f307f22b54363853709ce02d405d90a9125d174e01f806f02f200dc29d8017166514ee3d987ad07eb012c0188910866b18f4202406f80761ef446587af0f5a1ecc57583810b5e00dc3d88ae90f4618743098aaf00de2b54363877f0cd6085c23c817907ea05f46088a2d0add085e31e840283b711d40be817880df1eb43d98335016a20c40378a5901724214497406f807e06a401d87bd102a1eb43d981af03b6288c00a87af0f5a1ecc5758381006e18741f783ed015e244402482651676085c59681f300dd0cd601f81a900761ef441487eb0f5e1eb43d98aeb070216bc0cd80370f622ba430e83ef07da1a7c1578a590127024c185c3351221024e3d987ad011201240498a22855f1b2418782ae812706bc8528040807f00ec3de87eb0f5e1eb43d98aeb0b5e066c01b87b115d218741f783ed0166244404986c50d922964185869f0092288c0d788310f5a1ecc01d87bd011e00fc56a430b8f661eb40478ad50c3a0fb41f780370166244442e87eb0f5e2bac2d786190c260fa405a830b023a143c49783f307f205e402584a30a761132049c7b30f5a00ec3de808f15aa232c3f587af15d60e042d787a30ef61dfc3358093007e0c2a29dc17d160206bc299c02713f50c2e3d687b307de0fa430c80b5023a24bc05c8a590c3a0fb401b80b312222abc4188091035e012451140938e7a1eb43d9861d07da0fbc01b80b312221ebc57583810b5e066c309860b0d3e053c025811f041e11e41fc8aaf0126141c27b8595186a15a457240938f5a1ecc30e83ed07de00dc05989110c320fa408e8b07005224ba047c7ad0f6618741f683ef006e02cc48888cb10ea1fac3d78aeb070216bc0cd87b115d21e8c30986c70a6e1dfc335808f0d3e139c02583f308f2083a047c7b30f5a18641f783e9016a02ec04740918f5a1ecc30e83ed07de00dc05989110f5e2bac1c085af033618641f48153160202d4014808f823a24ba01fc8b70f5a1ecc30e83ed07de00dc059891121120fe40bc804b1ef62cea01dc7af0f5a1ecc5758381033600dc3d88ae90f46187430c861307de0fb43ec88b1007e296401d892f0a7e0c540838105004602d405d80b315aa2444013802913f62abc04881a9035e288c0248093011e143a049c26507e60fe40bc84a3203d02463d183e907c60b44047c6c50e5900ee3d687b3007e) (ReplayFast.packedGroup 6 0x1eb43d98aeb0b5e0e04011805315aa01bc047892f0f622ba429f8315012e02d430c8613011a1b1405c8a5907d20f8c168850f0c7a0fcc3f787c110be00fc21c8401026614ec30e860b089a12344f941338f5a1ecc3d78aeb0b5e0e04011805315aa01bc047892f0f622ba429f8315012e02d430c86130d8a143c1f480b914b20f8c168863d0872100428682cf007e00dc1f6866b0eda05f4099853b047e2d5c332835d0b1a1d92046c7eb0f7a22c43d687b30046014c56a808f125e1ec4574853f062a0232099cbbb08862cd204bc19b0325023e037803f007603643d787ad0f662bac1c085af033600dc3d88ae90f46187430c861307de0fb41f483e30232236406580b514b2053c3f687f10f7e1f0c41588d3055e1dfc0d4866b0486076a037c03f0076036401b87b30f5a187430c86130c160fbc1f483db023e06444f5812102462a9c57285970b261d743ad8097125e046446c88fd09ee2d446088c2f08e211040bc4053807e00ec06c87af0f5a1ecc57583810b5e1ec457487a30c32184c30583ef07d20f6c363853700de047c0c889eb02462b942cb85930e7a12fc3bd88cf0f7e21dc27280b50176014a037c7ad0f621ecc57485370f5e2bac363803f007603641c085af033600dc3d1861d0c32184c1f783e903a624bc08c80b5029e1fb43f887bf0f8621dc46984e70efe0fcc238817903c611145a8403f807603643d787ad0f662bac1c085af0f622ba430c83ef07d200fc08f808f004601bc56a81d3125e04cc08c41d38a6e066c18a80bb03270424425814e82671eb43d887b315d201bc56a85370f5e2bac363808f007e047c1c085af0336050c3d180b5029e03443f580330f7a27ec45883130e5901be047803f0f661eb40378ae50b16047c01d87af15d60e042d7819b006e1e8c30e86190c2604cc2858509016a1b140f1814f08f21fc433587c311a61dfa099c0d90f661eb430c860b07de0fa41ed8015032a14ac4f58adb01ba24bc08c88d90a0e1c9a047c7b30f5a00fc01d806f15ca162c0c987b30f5a023c56a81d30f661eb401f811f042a1ec457483ed07b60f8c1f4803b01b2402c49783150a7e01bc572858b0b1e1ebc57583810b5e066c3d186190c1604040a787eb0f7a22c4396872b0d8a1b2437b8a590d8614b41478132811f1eb43d887b315d20fb41ed83e307d200ec06c900b125e0c5429f87af15d61e8c363808f05971ef448142158f5a1ecc1f683db07c60fa401d80d9201624bc01f806f15ca162c30c860b0a560fd456d80dd13d5074e3d687b30c3a0fb41f780370166244430c8b010096400c10741938f5a1ecc1f683db07c60fa406c900b125e18741f780370166244430c860b155e00a458c852b0e4a2c52037c03b01b21eb43d9860b07de0f6c03785c90b9a2b2c0e989ea80df155401f8143027e155401f811f007603643d987ad0c320fbc1f48193042a0b2c08c806f125e02e452c828d0522028406f8adb0f621eb430c860b0e3614ba165c555007e050c09d811f083e00ec3d787ad0f662bac1c085af033602d40a787e90f8e21ec2b684bf0596189c1fac60b01b20f6c1f781950f661ec43d686190bf60074497852b0e321082165c60b007603641ed83ef007e050c09d8195010610da10ac03f007603640a1860b07de0f8c1ed83671faa04ec0e9c0830329031e33580c680df00ec06c80370f661eb430c83ef07d20464598806f125d064e2aa803f023e107c01d80d90f5e1eb43d98aeb070216bc0cd86190c160fbc1f483db0e7a0d8433185710ebe21ec35b86bd0f8e0c1429687e901422b6c0a780df016a014e08c892e807f107c01d80d9006e1ecc3d787ad0c160fbc1f483db032227ac01f8ae50246173459a8053125e036c050806f017229640c98bc50cc61d943af828d20a5064e3d787ad0f662bac1f183db0e7a1d0c5538091851a0da2037c7ad0f621ecc57483150a7e1ebc57583810b5e066c01b87a30c3a0fbc1f6814f0fd61ef43ec88810212180c01180951199014e3d687b307b6182c01d80d907de06444f585cd02461ebc57583810b5e066c01b87a30c3a186430983e907c6046405a88d9029e2f0c3f487f103c61f1c3e1887b11a615c43bf873d0e8619ac553847906d218e4494403f807603643d787ad0f662bac1c085af033600dc3d1861d0c32184c1f783e9007e014c4978119016a23640a78bc30fe2078c3e188d30efe01bc3b74053807e1eb43d983db0c1600ec06c83ef032227ac3d78aeb0f622ba430c861301ba036c56d80a100a6024456a84c90b2a14b433187150ec1024618a853f070216bc0cd87b10f5e1e8c1f483db09b21b1c05d8bc3029e2de42b782bd0fd60244182405380761eb43d983db0c1603641f7819113d6036c06e87b115d214fc01f85550f5e2bac1c085af03360cac029809715aa1b1c05d8bc3029e2de42b782bd0fda2ee43df8f9b10ee139201fc7ad0f660f6c305803b01b20fbc0c889eb02422a9c029803e812f1eb43d983db0c1600ec06c83ef032227ac3d78aeb0f622ba43d186190c2614fc18a80dd01b62b6c05084c90a5a165437b87150e7a18a404b86c50d92142452c863d051a0b2a04bc3810b5e1dec848872881231ef437b88b10e51014e1f183db0cce198c1b5403f8f5a1ecc1ed860b007603641f7819113d605ac01b83ed07d20f8c029803f02f2))))) (q (q (q (ReplayFast.packedGroup 6 0x12447c45338daa1b8c314451984f202ba08dc0330235139e25e82810161138e1ca8788894b12ac823449b896616cc310444d8f561aa2076c1a501da0652224c6e70b761e1a210c7af06461b7c39d41678346059a1fac3810ef9099e317826687df18d4200437f8c0a182423a43438a86178c25686208667185430283af09c50c4e34b89b08617067c02585ad02a50b2e0cd837d0092054a0d8c6b309f21352049c3150a7e180c489810480db024c03687b30f62187430c83ed07d2005400e841d11e61962080c6b70ec1024e04987ad0f5e0fbc1f4806d0036186400a811b126a00740d882cb0c862e6c0808b0c85972e8c0808b1483632e043218b8881270fbc1f4806d0036186400a811b003a18bc3d987b10c160fb41ed80b50596024c18386bb0ca606c40f8852b057213dc06940938f5a1ebc1f783e900da006c30c8015023624d43d88a8301261ec43d686190c1614ac29786c10e350b2e3d687af07de0fa4036801b0c32005408d8935003a1ec4576860b07b60c0454182cb01be2b841a1852a859714fc18a819d0f4604145d08b9b0fbe0b6c44488b90e5509461288208855f0c4c0ea421588b2017a107c0bb0b520e7a0edc3010d761c62036c7af0f5a182c1ed806d003218741f68085122a125410a406d8f5a1ebc30e83ed07de02c448a81db0f661ec430583db0cb21254822806c83b726fc3d687af03b624541f683db041e007c10ac25d00db1ebc3d68acf00da28fa107c7af0f5a2b3c0ed891507de182c1ed819513e201ac5b541e391121f4a0edc3ef0c3a0fb47c441d384da12a404d41b18f621eb438c41938b1610d20bec5070805024e38f809282f71abc0a7c62d0c5104ce31d8a30818f16bc34f80c70efd024e3d787ad11ea024c57040c791a6025e44487f08127037c5d9408f8c7218a2029c053133a2614093895280a7014c4e98123154102361fc847880ff18cc34d406f9f8e1aaa029c125024227a201fc33f1f3500ee1a081fa806f1eb43d887b315d20f8c01b861307de00ec4cf8167016a01bc02987d5125e067401f80230f4614fc35186f70c32182c1f483db0032005c183852f0fe5014e01f806f0c2600dc1f183ef0f5a1ecc01d899f02ca187430583ed07b6005400c8017015e2db437f8727032a24444f5806b00d22b2c51c8255091e0d742c58140807f01bc01b803f00a62d4201fc03f006e1eb43d9803b133e0f8c30983ef02ce1ebc57587b10c3a01fc2b78507018e11e203fc7b30f5a0f8c01b861307de00ec4cf8167019a2b541bf87b115d21f5449783150a7e00fc03780b50f5e2bac3d1861d018e11e41f984e7059621d2029c7ad0f6618741f683ef006e02cc488806f1646022c5b687ad0f6618741f683ef006e02cc488806f1646184c1f1803b133e014c497802713f600fc0b383e9003a112400d86ff03e20ae406940538f5a1ecc01d899f0c320fa4029403f8f5a1ecc30e83ed07de00dc059891100de184c1f1803b133e059c30c83e903c62c8c01f89fb004e24bc029c89b1fc900fe1f180370c260fbc3d687b30076267c0b381e300de2d4430e83ed01662444591808b16da00fc3d78aeb018e014a037c3e3006e184c1f787ad0f6600ec4cf81670f5e2bac3d88ae90d8e1b243e240538c2600dc1f183ef0f5a1ecc01d899f02ce078c5a8817907da30ec12184450362304420284f700361c9a01fc179006e1ecc3d787ad1446196c0be8fa0807700dc3d787ad0f662bac3d88ae90c3a0fbc1f683e907c60f6c01d80d900a602cc8058911125e00fc0bc804b16020404014802716622abc4fd81e316a21b2452c806f0cb605f45a5406f87da0f8c0d7900f0c8e41dc121403f8f5a1ec43d98ae907da0f6c1f183e900760364029900b125e0c5429f861d07de00dc0598911007e1ebc57583810b5e01fc04686c70d922b5452c806f20a22abc41880291602025c02480b517ee288a046c61d006e00fc30984750cd61eb43d887b315d20fb41ed83e307d200ec06c8053201624bc18a853f0f5e2bac3d1909480ff187401b803f0c2611c423a86350cd61eb43d887b315d20fb41ed83e307d200ec06c8053201624bc18a853f07de02cc48887af15d60e042d7819b0f46186430586c506661dfc46587bd110222c439486f70a5a2b6c28b851916922c6404a860280a700fc01d80d90f5e1eb43d98aeb070216bc01b87b115d21e8c30e861307d20f6c011805315aa01bc047892f0a7e0c5404b808d0d8a01fc107905108ea2abc335817b0efe232c3de88b10e521bdc00c830680ff066c3d787ad0f662bac2d783810046014c56a806f00fe054401b861d07de0fb4025830a811b066c3d787ad0f662bac2d783810046014c56a806f00fe0544047892f0f622ba429f8315012e02e452c80b50c32184c1f483e30a1e0b4431e808d02f214ec200408d8f5e1eb43d98aeb0b5e0e04011805315aa01bc047892f0f622ba429f8315012e02d430c8613017229641f483e30a1e0b440cd807f02a200dc30e83ef07da0fe4049407f8f5a1ecc011805315aa023c49787af15d616bc1c0806f0f622ba429f8315012e02e452c80b5007e00ec06c80370f46187430c861307d20f8c3f587f10f7a1f0c42388d3011a1b14286850f059e0fcc099820f07f211d4557866b02f61df41468aa70e862b942648adb01ba01fc20841338f5e) (ReplayFast.packedGroup 6 0x261621389539fba131249ac305039924be6f5892d86561f5a492c13b0346056431049158d62053a43fc56710fd244e00c890e9223106c80b490f800a3422486c64112191d963dd81f88ec71d943138762921b18fc760490380ee03a40ca48fd8ff20f4247ac555084d23ce35f88cc91b3151439d47fb8ff607e2466c62f0c51232e00980051995230e2aa8424917b09240fc48b59f463e0c459c567084a1314458c43909b20cd2457c287104e224244ec34f113922b616081d91089228e25b80b0913b0d6c1f8489b8aa6034a44cc2c50379224e3a68628911f1b44445c829103922262348404910b0ed40ca4883853e0a22440cc9b000e381243fc4271fba211a43ec5671fbe211a43dc3930f1521de19083f090eb0cec393482b905619ea047c6b1011d219e19d828903f60a7c432c20b0379217e1c2823e8887084c221867a90bb1afc1b0829a90b31ac47dd47d782aa04fa05fc0c5017e0a1c3eb80e4909b209c42d4849801e3772423c567098d21060aa80d4907f1bbc411419b833640ba29bc4a70a6d024e0ce8092818f066c063483d8f4e4252107c539041d20ee0cd8fcc8fa73e5c3e9453b8a7214ea08dc32502351ba6374803687eb1e9c1fa48398f5227ba34fc19b0d3d207e18f8ffa8f270c6440f472d8f521cb2395c7a90e5505460cd815082a7066c0a947918f4a1e423bcc7a50f251ca63d48728833f1e9c3bc409f833e027a04dc19f013504260ce8108820b06740824103833a040a083c19d020d1dee3d3877a8eff1e9c3bf47778f4e1dda3bec7a70ef91a9e3d586a69037210440d4833911221323fcc8890ff1209e41988268fcf21f43f34837913a219a41ac89d10bd20c645a8848905f22d441747e591261f92415c8ad111d20a645e88a28c07222c3014823910a180a40ac8830c05200644086028fff21fc30143d1907a0f420ccc83b07a105fe0cc817e813b067c04e41838332060a3eac6630fa903b62f380ec894b177425244498f5e1122271c7af09c514660d3851883a7067c0e947f58f56428a3f9c54920051fc618f90728fbf0c7c80040b3834e02ca056c1a7015902c60d380b082c7068c0b140af834e02ba0b0c1a302c1057e0d1815e82cb068c0b24195834206520c8c1a103211ab63d986ac823b069408e4119834a04623e8c65f1f391e2e3d7878a8f431eb43d0473b8f621cea3cfc7ad0f3d1e763d6879c8f131ebc3c447878f5e1e1a3c2c7af0f09139e0d384e68f7b0e44814475f916a1ffa393c28b06f607ea382c3d10c0640cc41f44e1906a0f4224bc3d1108220fa248c28b03fa0dee7f8882284bf125c304849084b309641eb825e81f7187430580fb09c21eb41bd86b90cca1ebc3af8589091a1c147cb801d0c5218ac309862f08de0f8c0bd83e90c620b345ff8c2d16d62f4c61c8c0f18820a9c3b7872689c31ec41bd87ad01f61ae438d861d0c160f8c1ed87bd0cce1efc270801d092a1f1c1b481cb04111ef63d8837b0f5a03ec35c871b0f661efc3de86230392194a3dec37b0f7e138445b80fb0d7205ec314862b0c5e184c30e846f07c60fa416687af188e2ffc6168bd31872303c62082a7087e1db4525426b83a209aa393c43f14910286305861d092a310c5b5876f01411a8e3ef8be481f71ec43d686190c1603ec332870506f61adc38c871b0a560bfc3e8437b8fe6306207dcc190f621eb430c860b06f6189c07d86a306f6199c3de46a38c160dec3d886270f5a186435180fb8e321c6c07d852a8d470074033837b0cce1a8a1bdc61d0c161fcc3df801d092a0dec219801f0fe222dc37f87b30f621eb430c860b07da0fa41f183db0a561c6438f86250ca60744135881f08b2090c102437b988e1fcc3df872705fe22dc1bd86130c16164430e801d092a1bfc1f183e9059a2ffc6198c2d16d631045e9856508fe0a9c52747278c26182c2c887bf003a311c30c860b0a56187424a8c2d16d61c9439347f38c7e310a3f8c7b30f62187430c862b08ae19440e8841c8f7b184c30585910c3214a462187bd16d51c563218be48d47184c3058591188e30cc61685650d461c523dfcf7b17c91bfe3d887ad0c32182c3df40a181421ec43d686fe8fd73f6c42c47e98cc208a410346a380362daa080c7af0f5a04022fdc5fb0d521ebc3d686a28fbf2ffc16d8c428fb7155421a47d58f5e1eb42c786b70ebd1f4e3d887ad0c32182c1f483db060214ac38f47d18f621eb41f483db0e361c6407d83008f7f1aec7be871a8e0b1ebc3d686bf0f7d1bee7bf8bf481431ec43d686fb1f0e028237dc6fb0e0a29aa3e3c58b086d1f1644988c28dff1bfc56247c38a26310a3b7c76f18311f065f2824917e91efe1af876085bf2f7416f8ba28f7b182c30e8067092a311c60c8c2d0a261c9e23f87268a2730642898c328edf11fc61647159866310c5f286190c160fa41ed83070a5a1c545d6474b8f661ebc01b8ae30e822a6a393c7af0f5a2b0c562873f157d1c96619851517591c5616f851714e11c062b584268a37310c28d8bac8dff29a437e8ac08dd31ecc3d88ad90dfa29ca355c74b1f7e131a354c7450e8601b2351c5fb15921d0456345fb8f5e1eb45478a930e7e2a422e7c61d083e184c23a85cf1421174e5a782131871173e5a78443187115c65038741143915b65e08341188d14ee0cd80bb0622042229bc02904ca)) (q (ReplayFast.packedGroup 6 0x186430583ed07b614b407c80f301b20bcc4f6893104ae2f940bf830d1476091c47e430382f209ac61986b3188230e407d817918662fd462386c117fe0cf43b683e307b603ec0bc8c330d820d9c35c87af07d20e9c45b83030d4629821d3c3e307b603ec0bc8c330d820d9c5fa826b0f5e0fb411d8f7f14190a863b68c4083ef2adc4f341f58246260a0bcc085154e3f5c1358c39188e2a9c15081790eda31044ff8929090a2f4a0bcc179010a2a9c150862917ea09ac1f683e303ee08ec37d83a7087210ac0fa43a7810a311c1d384310aaa1d2446387bb03f50e9e3d78a13154e184c1f183a711ee01845a784450096303c4ae840502ce13dc37f87c2874f1874305826380f612520fbc8b70f7d07d603687b30f621ebc5128a210cf6285c448849d0f7607dc37c83a704c619c42ea4179954e0a843148bf5188e09ac3d987b107da0f8c195829b02f20a8c1958085154e18a42b6829d188e1aa43d785fb0df607d40dc81c91f6628d421689fc8bf701b414d8085154e18a462387af0c32184c2b8842d0b1630cc2fd89ff057231042868b8f09be28622fdc29f17a617ec62087b9154e136426e8405181d17ee5538929090b003c5c741798d52021413587ad07da0f8c3b68741188200dc0bc89ff143d0a865538629188e0f8c1ed8367090a2a9c13587b30f621ebc1f68bff17ea0cf4150876d18821bb42fd82a3141117ee0428c4705421db46208bf517fe0cf41f183db06ce12143d6866d0bf6283c502873f085a281a2fdc7b1154e1ebc376826b0f660fb41f182a3a12e08ea150c08517ea311c5ff833d07c60f6c1b3848504d61ecc3d783ed154a283411d823f05462a7c2178a91093a0a82151c7af188e0cf450687b3154a17ec54584a105431ebc3d98aa500da021457b8aa70f62194c45b81af1f662f943768a47145e091c62082a105460e9c7e445fb80da172c2aa87af141a1ec455487b3154a02146238439085601642fd8907093a09b433d88910f7607dc37c83a70e2919c6535844c890b02143d987af15721bec5ff8bf5067a08343398aa50ce210ac21685fb153e172445b87af0f662a9424e8085083e3ecc51787c110e21212339c0850f6619bc339803715121cfc216874a95732a9c3144a1f847619bc2168a1e955b209c14446fb810a199c37d4aab88b2099a551c6c109ad29d62ec83a920c926ae3d987b10f5e2aa43378aa293531d7409c491b9292036c48d49398d7a3f62427c6b71fb11f4e4c489d702422a1a3b7c58d02751ba649c89ab024a26a22e7c66506c6081a28dc5af02a505e6556817885bf1b0414d41db9f461312042c0851555074616c8286814313dc20240858f7e07cc1f183ed04d6021445b823a810b2a9c3df801f010a1ecc3d887ad0c32182c32981c90142410c29740a18f621eb438f80a0810b021455386190c16007400d80150b9e06f428d81db0a5e1f4c15c81d083b7076c621863f07d20f6c0ed83070dd209ac3d78c1505be19bc53a45cf954e213a28dc01d003614440ed851b18310216042801d0f7d07460e88643162a000c5c441d187da0fa41f183db161a000c5bf408583e61874305848f185a09ac5b5876f010a173c0e8806094e3199453841db8f621eb41f483db03b61c7a55bca9f0242266a55ac33d09212ace0b18064954f18bc5534ab18ace1312557cf850849286e0aa80628f871ebc30c860b0a521f0c50d47158e2a113201fc569007d2ab601b866d00d9037e4e489b901be247a4e9c73f13a52aae07d8bf4954f303c318801317a52a8622c84328ce319c43378a8a83a31874309826b08de10e45fa8b6b0eca1f0431788b703a22f4c0028b1e9533088c0dc4a938dee1e42546cfaf08452a0e31f8c188fab0d8c3f447658eca108a080c3e307b604043ea836495031f144064a7d8cc208a41024a7b8c6e18a253bd08f100129ce2b284c694e30d8c10444298852164244ac35d04111c5644a88d71f9d1a6e7d2828684d7306438a88b717a618ac135869b0f621ecc32980fb0f5e0fb41f18a71047211ac34c8627003a1ec43d686190c16072400f871b0a5e0282538c7b30f5e196c235800b169d29be3218bd694d71bbc46e47d18cbe117c219469b8fa2197c07d87b30f621ebc30e861907da0f8c31586510d361a64329841d08be07b411c47d18c6a1f42534c65f086505860b08165071a034a533c5b10b2d29961c8823e94bb09d43564a598372082c3934a578d7a163426a4a5587660c12529c1b903762946105829f13d5293e3bd908f2099293628b84c29497193c3784a4985720a6a441c8830379290631e820b037a0a7c21c8673066a13643694a3f8c6218a251ec58d134128e61c5826f07e128ce5a48b4707e1121e243887190e21132518c4dd0da528b60dd81b9053e082c143837b03f128ae13d86ac945307b40dd4a278ee616843824a23841606e250ec2bb05310b060f582c11089285625b8518942322d4501c80f104a219a500c00719a11d4e3a986f28ecb1d9442d49fb867612424fac007196d27ce1c7878a93e30c7439d49df93be017a4f7c2dd051527ae0fd837b0511277e1c8823a93b313cc26a45758aea15fc31049bf801e37524dbc4f509a5268635e84d6933f028c02e487782aa1f5c09d80d101aa0d3c1ad81a110ed267614f8286932b12d4356499186c21f5a4c5c4af0d59) (ReplayFast.packedGroup 6 0x18541f0873d0f122a7c2d783810342272c2ec83a9034a249c0d389050f4a065c47e849711c23f3c5968a9b0df22a743248a85094e14f43824b2d832e125c45081a71506241247ec1a1139617640d28927034e24143d2819706220c544fb8a9d0c962a6c254864f089a2a1444f853d110d060e06d830911fa060a593c1a103461d143a081f6964706840d1873f03eb07d44e84b1f84de090a58dc5b702c52c662db85fe962b0d2414d411d8642032c2a6811c961b199c21940b384f202ca583c54d0a112c0627d850101e52be622b843495ef1adc32e876895eb131c2b4901895db10d4255843695d7197435887810ecd028631e80a08d470d7415c82950536189c3128895040e06ec13783b304421a8a574c82110da0a24262829f09b20352573c35d0d952b963e3858b15c7189c26b4ae184a609340424adf85360c5c14e49a188b210c243bc6610c6e21da37fc3ab037a1bfc422461989561af41b686bd1342186426a4add89d2405a56dc4ed0a3e134256cc35505e20a7256bc4c51f7e1d2256ac5130bba10d24ffc66707a60d644ff89aa95a7077432a4ad18c3e18542378ac4879b069c0d083eb07b20f340434acf87c20fac11d8ac68f731db43dc4acd8a2a0b647cd4acb8c3e185446686290c5611e2564c64317c52b1e0d381a300b92b160d381a300bd2b0e3218b3895831cbc3764abf8d7218a254bca9716712af61f383e107d60f64537ca6f17dd2aee0bb809887d30efc1e083e902a52ae61c0877a955318b43978656954f1ad414c4aa5834e06940e7802700822bfa54bc64316852a4611a81bc95170ae482d44c78ad2131a471c1390b6e059a120c8ef01b6238a11ec23d07be0902544c3e507ba0c5c0dd81b50c6e08fa541c26d09521132409c3150a7e041c409809c8e530c543944a7f8bda0652535c569098929a62db8594846708cc116808494c308ac118808488930e3c22447618f021d8252ec66320090c4e189856e94b714542614a4f89b20342056c1dd0032139c05684bb0ca9291e0ee80190372139c1158655097602c251dc4b11473177424a4a2f896a2972512c45f046a0182510c223040d287e78d847f1e2528662da8788941f08745074a17840e0824110821d049e0212509c1dd0c620c8c0dd4a0f8442077431881ff039a0eac0dd8317010911de31884769413088c5044a0b8c62213a504c205040e0dbc4384a058446089423c49ff8cce27f61dd83b1041127b633383b3075608224d5c7630ed21ac43c549858c7a199c40f81bd0372081c1c1889092bb199c494c929086524c62ed80f30a86150410b492b82f2178c10b854101e524a631e8335086a10042a485dd0b6212b4079478d8bb61e32438c22315321f0c43881bc924b15944c249078ace261245bca770ef521de1038205037206f440f838310ed21c61c18870913b0d8c09f48918cce1b2c1028877875a21c61388084909717040b3481f837a0c7c0dc47db83d206ea3e1c22315320c7c0de47c18a8214ba3dfc5b901e51ece0dc838b037511de0ee81b888e711dc30884728f6308847de838d03791ebe2f487a08f5b15943a547a38bba178c26b478f84120e14102478d8a8609aa3a5c4270e4b3f7426347158cc218a21a6c34d040d1c0e11480608dff0c6435446fb84121aa410246cb8cce081a354c277070a0212351c319010919ce0ee86568ce3068c0d28fec8a171424099850a8c8f0a3409c4645834e06840d2892b11c601ac49046218d82134a30ecc130c862f7a30cc5410c27178c079460b875e178409b81908bff0e440b145fb8166175613982048ba7198c21a457593e21c2c7fe456d8bee17f42ff8741073a293a0a8c5af211e3f2c816877d02a20d0410c430f861e1b24394451388ae29a224dc3930d2e1e22242c5530a8e1c7a222c6470c5110ae32286290cfe1ab21f8c9150f150fb60ad80ce87d3212c08243e38c6206da1edc58908690e9e235840086df08141d6820686db16cc2dc84d48687018c02f827901610cbe06a80d106423f9201bc03714710c0e01b887685e700dc49242a1806e15d2149c037113909ae01b849a82f300dc1a14101806e412207dc03720ad03e601b881e81e700dc3104085806e0fc2036c36d07a60dba01bca83010a00dc33180fb00da0404621406d810a00dc3318aa71fd100de07d8179188e09ac3d683ed07c60f6c079803700da03e435786b506ce30e45fa8c4317fe19bc19e86410526283a07cc0f300da311c13582a1187103ce1f183db01f605e407986bb06ce1abc18184bf188e09ac55387b30f621eb461c8bf518822ffc3b6833d0ca60bcc07c85110e3e3064392864305fe2f92179c7af0f622aa46208085154e09ac26c84dd0d96303c5238fa90fbe174c50640f9954e1ecc3d887af01f62fd4623817901e61aec5ff833d07c60f6c1b3826b18721abc620876d0606194425f8627010a18643098a970986142443683f911821f6c3a440f398861be40798c4304d630e407d81790f620fb41f183db01f2310435a83671356282c3208293847622dc5f240f981e6310c1358c39060612fc62381790f621ebc362876d0d862aa414980f881e7311c621878d0f1e03ec5fa87b10f5e1d041978341067a2ffc37c80f301f31c0c53f40f398860c0c25f80fb02f21ec43d7828f14b603cc2898adc81e72bdc3d887af0f46))) (q (q (ReplayFast.packedGroup 6 0x173448c81a1032e0f8430a81a507321c344b480fd12f6036c1848ba70a6a1cbc3c58baf144e07d20e2c1a307c218542d0859d130625e4299878a829b069c0d18147024623a448c81a107860ea40b8816d074a0e84029895f12d22d3c1cc897f166a12a44098027038a25520a3c2a30c3e0fac0a386ad1535051e0d282a3124e0abc54e853f062a0fc40d1897d034e24140d089cb032e0f8430a83eb04da12a43af8ab70f121e2c358814d02920de41be81470296291450388f90dca009c4fb81af1fb208ea0a6c1a11396068c1d4879d00a5052645b84a904da1c141e88149029a078c22381d302d6041245bc26d116d1d7e136853f062a0e043af88b782ea05cc0b783d103c6111c599475f870216bc254826d0a7e0c54382860302e205b415581d3028a024a157c3f10546069449381a312fa069c48281a1139615c430d83e7032e0f8430a89f1055e0c44184830d13ee297c522864b07322a6c02984a90bb21d7c3c5873b0c9e2adc37b8a850b5e14f453a475f834a249c0d1897d0342272c0cb86c50dc21b7c54a8ab70b5214e445b43f1854606844e5857103460f8430a87a50f4e2bf40298ab70e9e0fc2157c2a316ba27c415781a5124e068c4be81a7120a06844e58571032e0f8430a83eb07a2413404c81e3088e2bcc847875f150a2d2c4fb80270a762a544f2878b156e19242d783f503aa2a6c0d484a90cde027c503804304852d2e1518b5d13e20abc5a54b5d8342272c0d183a90742014c1cc8a5e93e3068c151897d0342272c1f0861506f20e0452289f1156d2d2e0d28927034625f40d38905032e0f44579864f15092bce22381e30a7a2d5a4f2c6c50dba2adc2d7877a855f069c482826904da27dc3258a9a854715c40d381a1032e068c49182a302420dd447882af0be617f42fb85390a6a14f429f89dd13c227544f284c10e1a014c1a28abb092e09a413689a50c9a278a55dc1a10622193c4d243458c360f9c0d088e111aa1e4437b873b0d8a1b741a2470d8c1a0f6438687a0898306840d18397073a26f4170c39900a50abe0d082a30242069c478837512460f9c0cb81a307c20b844d2802704d20c4455d8053169e278c3d584a913320e5c4de839913ca130447c809f016a02e43e789b520621d7c39682af0d8a06a416844c1862209a401381a103460f841f5804300920514374810904861f740d484c1055d26661888269004e0f444cc81e316952aee4918311034e068409088f104d2009c1ba81970c3e0fac3d2839d13320f440a281e3013e12a455d42e183420a8c09081a711e2248c2b8819703460f8430a8af305c20f041848315061a26f44f289b50c96278c254839900a626bc37b871113c217443c888df110e2cb44f8c6df0f1526be0d08121034e23c41ba861b084227c459689e70d8a1dec46886ef15050e6630683d90e1e1e82170c2a3024206840d182e107320e5c1ce89af137a014c0e2c1c516ce18341f583d916b92d9e1f086150f122d963ce878a96bb1e843cf82570d6e19943b342e1854604840d381a111e2187c1f582e104da2aea170c2a302422bcc0d381a111e20dd4491819701320f440bb81e316ae2754170864f13c90d163bd89e685c30a8c09081a105c226d449181a711e2065c5798375013205dc1e881e316ae275432689e309c23f4c24b88d507c218541a2878b0dce2d6c4ee42e1832e0a8c0908af306ea02640bb892301720b840844b5b81760094084434585460dd409085710342068c1f083eb165a279c1fa877b0d9219bc36289b50dd21f7c0d78283047607cc1a24b578052129c5a8c1091697051404f4af383421eac3d489e30c96279255dc6ad13c50b8615181a10242248c0d3802511e10a8e49181a70342065c0d183e10c2a06944a588eb07360b844cd878b05461b7c36e896701ae263c1b8830d018214e4579899912ae192c4cb826d013205dc08480290c9e261a4ccc02704d22aec08442a383460b844cd892313320c5429f82a2968f1be43c842a3834626643d4861507c21e243c586b10d8a06844a5839b034e23ac0cb861f07d618b439686ad1176265c136849706e60dc44ad89670f3a1da433282a28f3b18341ec874f02f61e82170c1a10346252c1cd81a711d6248c30f837705c2266418a853f0f3a2d1c3b587630a7e0c543d3860d032e0f6424b88bb0e561bdc3d0479d834606842b8860d07b230fc5a5879d00a606840d1894b0bb21e9c0d388eb032e2d3c4cb826d0952125c38288bb0ee21cb25a7c61f07d61ab25a5c7a70346069c47581970c3e1bdc39588bb092e2d1e132826d12b628ac4cb42e18ed6248c1708763168d2d26370898e968f15c40d181a711d606844a5882d165200a401389870c9e255a416c015002e2dbc0b58bb485c318341ec87a106ee1e9c3b581a10346252c1cd81a711d6248c2b881970c3e0fac0d286f70e0e1c3c386896f01fa036c1848bb50ece1ab43328997173a09b419d84e1105a0b822b8c60d07b21cf43cf85709677069c0d088ed04da273259ac1a10346273c091898083eb06840d181f4923306840d181a51232048c48f4b3383a605140824b31933204844f24b2d824216bc4f349238342068c0d289230242247247ec7a9062a14fc83045718c2a0f8439e8789034e06840d1861f00a62c9c591890511fa0994136857114562a6a47ec1a312fa) (ReplayFast.packedGroup 6 0x14c2e587a5034e23b42d189190d8a065c0d286dd0dbe035c4e389b30a7202ec1868094855f04f42e48919011a2bac362866b034e06840cb81a3034a23a449f82a30b9a014c3d2851b0dba1b7c06b897912ca167429c830d018202565ca856b0ad22e2c272865f055e21e48118b2f0fc2200404a81088a37068c0d388e9123206940fa8b230b421ddc46886ef0fea25fc32586490a3625522e4c08d15d61b1409e866b034e06840d181a5024a049c47289170546014c3a285c912a20ddc0cf88d10dde1fd44a6864b0c92146c49b45c9834206940d189170dba1b7c06b8947127603045ca45c78342068c09e808d15d60a8c029894b0736248c362819706622c9c19f86dd0dbe263c4b3830d0182413480e82ac8ae306840d189970242278a015c13d1246069c0d2864b0c9201042b88b1d004e00ac48445718342068c4ab8121134915b60138311013e052c24b455d834e24140d289270c9619244fb851b8082009c58e444d827a113454e41f7827a06840d181f688eb186c1f383e10c2a02d405d80b9059e1434521444d8342068c5984447827a06840d18a5f1372048c4b443f1811a19743b38769074319743488892872f1d9c3b186b70f5d04f60d081a3027a2efa187c65f055f117c21a42a38c1a0f643cf42978c5a1cbc32841c58c5a1cbc329408d8346068409e808d177d05363928424828f051c3a1874113d1051e4e989ca811b15c41f08615038a1e2c14b81a3028e023409381a1024a0a8c49d861507c21e2c4a883770b4205340d388e5169e2534254826d0f56069448b85710c1a065c30f83eb07b21e843cf82af0d6e1d9c40088230cc6199484788170efa19b433789430dd211d411d8043035e027c0138936854702340d08147024e04940d1861507c21e2c4a883770b4205340d388e5169e2534254826d0f56069448b860d032e0f6418682a30f421bdc15788150e0a40c41cb830f127a0e644a742af834606840d289170a6a14fc4a4870d129d0a8e30a83e10f1615c414bc763188907160a681a3028e023409381a7034204944728b4f129a12a413687ab034a245c2b881970d8a07144a885a106ee1dec46988870a7214d429f89471292253c370870d1276014c186856c838b1b140a681a3028e023409381a7034204944728b4f129a12a43d581a5122e065c0e286df0dce253c4a383150a7e167440a90310e5907160a681a3028e023409381a7034204944728b4f129a09b43d581a5122e15c40cb893b06e20c340e28053073a125c4708778838b068c0d0861507c21e2435881a711ca12a40d289170c1a065c1ec87a10e9e1bdc31485330db6251c4a7859d11f905360a3808d024e068c0d08125034a245c30683e10c2a0f642e385cb0b92252402989450f421e7c38b8713038a24f433186290ece1e2c37186e5128e24ec06b829701820a145c1408d834e068430f83eb029a23b404684a90d5a2732046c61f07d61ab40a38919011a2cd429f81970342068c0a6893f0b460abc15180530b96221c44f81a711da2a0c4e642a3828e24640468b350342068c0a6893f0b4618340cb83d905461e8437b88fc86f31f841558b508547051c0468b350342068c0a6893f0b4624642e3855d0b9227244e2853f0342068c49f860d07c218541ec87a10f3e1bdc38981c50cc61d9c314878b0dca1b1437189b30e52271c05c9082838b183430f848c811b0abc0d0814d028e068c151808d038a171c2e589c90e1a014a157c1a1029a15c40d183e10c2a1e943d38afd00a62d944e8408d834205340a389190a7214f44e389c1011a192459d81a1139a0a8c0d388ed0c9e268c013809f03c6227c226408d8342069c47681a3127e187c30a8043009602344e142a38342069c47681d38952129c4e68649138107160a381a10346053449f85a3034e23b448c8197110e200430188d310063f2c15587e1038a2734325864913462704134831116ad07160a381a10346053449f85a3034e23b448c857107c2187c30a86a504da0714362878b03ea0fd4336866f13861ba40e989c7054626cc186877516ae010c04689c0854706840d1893f0702069c47683e707c20a8c021851b013e02d401382d1035e268a151c3e10c3e18541f5824308f218c40d783f90ca9074e0d081a711da068c49f83e107d602ec366869f1366010c12181a9035e268c013831103a907160d081a711da068c49f83e10c2a2ae44e8878b0dba1b7c4e389b3061a2d6a0a6c1471232069c0d0819703460f8430a81a50246173447481c500a61e945a7897f095205343c4878b13561b1433181d3166a1b7436f897912ca035c2ce8539018220045c590230ace13920e9c1a3028e048c5a785cd0342071402987a50c2a0f840a6878b0d8a1e244d5866312320c5429f86230e46069c0d188e912fe12a40cb861f0c2a194439688b9110e167c2ce8975146e25e20a6c1a70346051c09188e9169e25fc254826d0342071402987a5029a173448c8571032e07d43b185a1187e074c59a83150a7e1c14443877311721cb20e9c1a7034623a44168b290052009c4b9864f12a907160d181470246187c1f581c50d5a25fa0e2c14d028e048c30681a307b21e843cf86f703a62cd415185a113061d3c0e242a3828e24640d381a3024623a425485cd032e23f20e9c60d07b21e840d381a3024623a4254826d0f56)) (q (ReplayFast.packedGroup 6 0x48404b814b00561304226853f0342068c1ce8053066e069c4788375011a19ac30681970c3e05442b884a902e21ba434b89d7009616b40ba889f03c62184443809b08961204033841f0926276a0bac1a7034223c425486a682e312a40248219205a225c35341518342069c478860d03460f6434586870d1a275c032879f0f42012c4278b3c8297069c0d0813d01760484478808d03461eac3d3857113ce1a2c34689d700ca012c5784097834e068409e80bb024223c4046860d03460f64132826d0dd215c433f868d012e1e7c3d080c78d6e1d9a04bc1a7034204f405d812111e209b42b8808d03460994374868f13ae012c3468b2d03ee1a2433f8375124619ac1f383e10ec6051c1fa8b5511a61fa411a809717f20c2c3ba833b0c5202d44da8c050d6a0b42015c1a1027a02ec09083751246065c0d183e10c2a00ac2f985f70a6a14e429f853d13c2277422689d50e1a2aec0298497068a1cf459386dd0f0d00ae0d0813d01760484491808d0cd6068c0638309062a0c344de844d136a0e64029814903ee2cb459383f511a6052c2e889e10e2200ac4d785708297069c0d0813d017604844788197110e12a401585708293023430d83e10c2a108436f8af70f0d031e0d381a1027a02ec09088f106ea248c0cb8199209a0f443778af3018e266409e80bb024206844d289d5011a19ac353864d0ae1031e0d381a1027a02ec09088f106ea023433581a3094612a43e985710d161a3c0fb86e90092054205dc13d011a069c0d08197034606944e58927120a052c0ba80bb018e11343d4853f02e22bac1518053075205240cd8a9a82e3069449380c7089a14fc3d480bb0296069c48281a1139604f4046819703460f8430a821b15361d7c13684a902922a7c1d4817102da1e1c02988130cba1d34013802913ee1114542421b8342272c09e808d0c1a068c1ec821b0752014c1e5c79f0f420b2e35b8ffc8437069449380c7089a14fc05d81750296069c482808d032e066e3d4866b107a1cb454f88bb0d1a125c1328a06818f02ec0ba814b034e24140d28927027a0234335819716ba031c57d806f1536192c32489f70082009c59040c7827a2d7405d81750296069c48281a5124e06844e5808d0cd6065c0d18aeb0546014c3d2855d153609b40a484970bee14e446a8a950efe1b7454f40bb82ea052c0d38905034a249c0d089cb027a0234335819703460f2c1848315061a111c2268a450732014c2ec819b0dbe1b840fb8a950b5e14e405d877f018e234c024804b110e281c3e984a90d1e2a6a0cdc1a5124e0c542268309088e0c444fb83c9011a186c1f086150c9615d454d87870ada07da0bac1a5124e023430d83e10c2a1b140ba8a9f0f0e066c1848315088e15d4226419b811a0f8430a86c502ea2a7c3c3865d034a249c30d819b016a02ec54a850f0a1a18d47d6419b834e24143368a0704ca052c0d28927027a065c0cd85fd0bee14fc165844d012e2d741e8419b811a0f8430a86c502ea2a7c3c3865d034e24143368a07009209940d28927027a186c0d081a30a6e2a140cd85f90b5a16a447c87d3152a009c1fc89f70a121af4222419b834e24140d289270cda281c29b8a85009209940a581a1139604f40cb82cb073e1fb404b802702ee27dc082864f02da11343d483d082eb069c482866d140e012413281a5124e06844e5813d0b5e066c226853f062a05d405a883b02da0fa20bac19b089a1b1c54a86c9148a0694493831502ea069c482866d140e012413286c5029604f4046866b0c360f9c1f0861505a2143c0d483f904362a1457988188337069c482866d140e09942b68a9b0f4e052c0d28927027a065c5ae864b0c9227dc542831115e60f420bac1a7120a19b450382650ada2a6c02481a5124e068c543806502ea11343258649154a27da0bac1a7120a128c3368a0700920994362814b034a249c0d089cb027a186c1f383e10c2a1b24363853f062a291454a8175016a0b4428781a907e640820bac5af0f4e20ec0ba819a8cdb1b140a581a7120a069449381a1139604f404683e707c21a440fb87a70b5e19b41e4826904da27dc54d864b0d1e113454386c90a7e128c0258a45035e0b4405a815303361fb40b78177020919b634881f70b5e069c48281a113960234335860d0c3e15b454d868f150e128c025869f102e20d404d844b00ce01ac336469f834e2414046869103ee15b454d868f150e012c33f868902960694493861b07ce0f8430a87ef06161dd405a80bb148a0b3c54a90750a1915b62d787a70296069c48281a5124e06844e5813d011a19ac0cb81a30ebe12a42268b5d0fea227c45086ef03c6125c2b6830913ee111c3278399150a014c29e85d910451a460a581a7120a0694493808d07c2185434686830d2e1e1c3498a9b150e012c2d686910fde054c05a869f0172291234fc3e707c23fa41674691834e2414254826d011a19ac337c6ef0d4d19b620f8493151d052e09e808d078e0df40a58381140e2a7c3468a9b0cda069c48284a9011a19ac04f81e3113e1a9a336c1a7120a069401289268b931dfc2518a7680df09b4254806e81af068c0d388eb12fa04f4046826504da256c3468570818306940d1891d0d6a1b5436b898f12ce035c0608b828a371a2c59144e5895220fc3fa40958342068c09e808d15d6172415781230546) (q (ReplayFast.packedGroup 6 0xe043bf8b29119e23540bb9007092e14ec1d189c7088e1b844d980b9055a040c14180d900320c02035c13d005601a409281a50342048c48f81a711da009c13489cf011a19ac30d83e703461cec0e9806b013e010c024804b0dd2270c34b8685159607d4383870b0e121adc0a380df01fa2ed2035c1a1034e23b430d81d3034a247c0138269062218543e781e302ee20c444f853b0d4e271c4e68649138214f42089063021101a6015813d011a19ac0d381a301360abc03480bb123223a403580d70952129c4bf864912e5035e0d381a311d22554013826901ae0272035c1a7034623a40d0893f00ce01ac4bb80dd8c1a187c24a40d7834e068c4748955004e09a418881a1127e173430d81970c2a06943e781e3055605dc418889f0d4e25fc324804112e62bbc29e84110c0604241f9859d016a143c4bc40bb805604f40d381a10346069409388e5122e24dc01380bb129a19240208b1c817706840d281a3027a00ac0938917034e239401382690622023433584a90fea227c45081e3100a027c00581d480d304f4015809b011a19ac034864f01ae069c0d1891911d225fc05d897281af00ac09e808d0cd6069c0d081a3034a049c4728917129a250405dc26d09521fd429e8029113e078c419809f001a104204dc1a103462cd4093894e80d3068c034864b130101a6015813d0342068c093864b129d00ae09e81a7034600ac4be88eb00d209a413689570ae20484046802b00d204f40d1897d034e23ac13685710176035c0fb826512b61a3c4c485ab09461a2433f826912ae09844b183c9079e06844a581a5123a19ac0cb83d90a7e026c08380d901b605bc4b788870f26234c41c817112cd026e015806901ae07dc0d181a711d609944ad808d027a25f413685710d1e26242d583c70cd61f64847809b0ef903060b581731266041a05dc1a3034e23ac1348957034a2474014864d130d01a60d081a30056252c0d2891d034e23ac4be813d011a0f9c1f0814b01ba019c0b5806b131a05d403483c506e60cb41b8895b12ce1a0c0a4844d0a7e02ec0838105004e00a405a8957130e06bc16880c1088902ee04681a30056052c4be8069027a0dcc4ad868d0ae202ec33580998cde1f72034c1a1034604f4046802b02960374033894b034e23ac035898d02ea014c3d2819902e605ac4be839b034a247430d83e7032e01a40c0844d02a2138404c88d702ee1e4408386f70a721cec36e898e830314fc18a818082eb183430f83d90f3e124c1d0865d086901a60cc81a3005606844a581a711d603740348963027a05cc033814b12fa0e6c0d2891d011a065c013802912ae261c327844d0f520c54270809911ae40c40ba865d0336060c029419b83460fac1ec87910dfa417c4b74199834600ac0d0894b027a052c4be839b034a24740cb83e10c2a066206ec14b034600ac4be813d0342252c1cd81a5123a065c1f0861501ba066639e83310f0e1b1415180530f4a171c226853f062a269a06ec1a30056069448e81a711d6009406e41838e9a11120bac1a5034600ac48e8957130e193c22683150a7e0f8430a87870d8a1cb206ec14b0176068c015897d0342252c1cd81a711d6023430d83e7032e02740f180dd02ea113439d815108422bac4b38afd06e20f420bac1a3034e00ac47580bb013a078c0a5897d0342252c1cd81a5123a02341f3819707b21ea418a881307a2036406d837306e225bc4ad8967060a1a0c3498171851e18a206ec1a3034e00ac47580bb013a1f2c46b81e312fa06844a5839b034a247409e86f702e2113440980db01ba05bc4b789930f221c5c02941718296068c015897d0342252c1cd808d032e05440b883d106e60dc44ad89670d061a4c0a487070c5105c60d1802b12fa04f404681a10f561e9457e857100a619743a686870c5105460d281a300562474184830d12de259c1cc8148829702ec0d1802b12fa04f40d0894b0736069c475814b0be2026c0a8805302e2060c04e87cb02ea235c5494183834a068c48e81a7004a23aa0bac09b034600ac4be81f706ee1e9c0d0894b0736069448e808d0cd6186c1f381970f9a078c84783d1033e0c54362873b089905c60d081a30056252c0d388eb0c1a187c033806b092a26320a8c1a3034204f40fb814b0b561f4c015860d07b205444c687af0f3e1adc1f84151834600ac0fb814b0b4e263c0d0813d0b561f4c2f8897d06ee1e9c05d894b0736069448e81a711d6065c035818312de0e6422683150332205c04e802300521fcc4c3414b83ee052c04dc73d0c1a0f640d081a3027a07dc015809b12f9052e0d1802b12fa0ddc3d380bb0342252c1cd81a5123a04f4046866b0c360f9c0cb877d1192234c46a88d7092e0c2418a830d12de11344b3839900a617643c888870dee14e45a4873a8177068c015897d0342252c1cd81a5123a069c475813d011a19ac0cb86010bf2128c25487d30ae21a3c34581f720e202ec3be88d5092e0c4418a89570243192c22640bb827a18340d081a307b21cf404dc741012f1e7c029402b827a023433581a10176248c0908097029600ac1e083390982113429f809b03ee2cb41fa88cf02ee054405b810882a304f405d81210342069c4788923012e052c01583c1011a19ac19c809b165a07dc1fa88d315e6275446886ef004e269432687f50ae1026e09e80bb1246) (ReplayFast.packedGroup 6 0x69409389170a7e069c47287a9011a19ac306819707b201ac1df8097005225443be88d3110e128c254849f128625344a2867d072e1e7a014c08d00d21ea409e802b004e049409381a1034a068c48b853f00d60efc0248053012e025440d83370786069c472866b032e00a441186ef0126250c04c86e90d1a1fd44a64099809a0862049c66b0342068c34580931299025e0d081a307c218542d0859f0b3a25444a189470d020e8429987868127068c0d381a10fea2392035c1a1034604f4024805300d200ac0138125034a049c48b853f0f52023430683d900d6024c3748373012a16842cf895112860e843cf409591aa19ac0d081970346180c3be802912a1024e0d181a7034223940cb80930c06128c25489430d1e2532049c1a10346024a035c069027a00ac0138125034206940d18127122e0c540d388e50f5202340cb806f0dd201ac049c5a10b3e254434b894280d704f40d181a10056009c093819700d21ea409281a711ca069448b831500de1ba40248053011a18341ec806b12a21a0c34988930f3d01be1b98265092d01ae034813d0056009c09281a1034a068c0938917062a14fc0d388e50f520234335819706ee1df424b88d304da0994443894d0dd2128c3478942809301a409e802b004e04940d081a50346049c48b83150a7e069c47287a9011a19ac0cb87450b960e7402489510b420ddc3be88d311aa221c24b84a3095209944a1894d0d1e1ba2024c027073a00ac034813d024a06840d281a3024e245c18a81a711ca1ea4046866b032e01242cf89430d161a5c4a686e906e601ba024c08d027a00ac0138125024e00a41ce85cb0e8a01a40d081a50346245c29f87a9032e1ffc46b8b468053068c0d381a111ca128c25489430d162532013c0690f5200ac09e808d0cd6069c0d081970346246429f831500d61b1457580930246168c47682a300a6172c0138029094e035c04a8887078e0994469877f0dd21a340fa4027805606840d1813d011a01ac575809302460a8c02985cb034e23b42d186c500d2246429f87a9032e009c25188871172025a013c02b027a024c09181a103460234035863315d60a8c02985cb034e23b42d1806912320c5429f87a90cd6270c01380950d1e19f4374837d00920e7c05c89b3041e18a436c89c6812b06840d388ed032e273459d84a90175009e0d089c1034e23b429f87a9004e02544d14093827a00ac48c81a7034623a40128092812f1be439440938342068c09e808d00d62bac1518053005624fc2e681a711d21b140348919062a14fc3d4866b032e025c04c897f01260f1c13289590d1e1a344ba85c903e9024e0d181971232069c47481a1127e173404c897f0752026c25180930a3625d204cc26d0952026a04bc1a3027a02340358aeb005624642d0859d0ab2155c0fa8979186e1b9c0d88965017a2e52035c02b027a01ac0918919013e023409e802b00d6048c0d181a711d2025c4bf84a904da01a448c83150a7e19ac04e816b0132041a04fc1a3034e0094474409d834e068c47484a904da02740f1889f0fe9025e0d1802b027a01ac09185cd00d2246429f87a9011a18340d0819707b2037c0608955020a180c44382ab0fc2234c0818959013e25d43458121012e07d2081c0df034e068c4748919062a14fc33583e707c21a340fa883912ca06bc16880b50206042204fc1a7034623a4132804d013e040e01481028243037c33581a30d1e1a2c838877d03e90416015813d00d6048c0d180c112aa069c47484a7020719344b940c1811a04f4015812301be069c0d188e90b9a01a448c83150a7e1ea430681a1032e0f6406084a312ea1a2c0fa8103012f1cf439f80968207048c0d181a711d2065c48c85cd01be030425189750d1607d43479071004e09a433580930efa05b44678177020d037e0d185a10b3e07d434589748183009c134809b8182180c155809c8127069c0d188e90cd6065c2fc84a312ea1a3c345907103ea125c46a877c80d701a409e802b12320c5429f808d0c36069c0d081a30c2a23b449f85a300d6268c013809b00a6024c08184a30952270c4e6868f0d161ba43b1837d00922d54107839f08d6298c4e3409b834201ac4d181a711da01a4015813d011a18341ec809b094612a44e189cd0f421e7c33e868b018d026e48c81a1034e23b40138269034624fc2d183150a7e1ea4335819707c218541bc88d50c06158c1fa81f50f0e1d347fe406b8342069c476813d011a068c04d8b3b04ca1ba434789c3094601ac049409b805606840d1893f0b46069c4768069027a246418a853f0f52023433581970136014c2e580d7012a2702049c13d005606840d180530206172c49f85a300d2246429f87a9011a19ac30d860d07ce065c1f0861507b2069444388d307ea07d43c3865d15ee1da435f86bd08ea024c06c83050a5a037a081c3e10c2a1cf43c38b22812b06840d388ed032e193404a40d78052129c05dc3790c05026e035808c812b13944e6406b8c1a0f641e54069805604f4046866b034e06840cb81a3034a01a409185a3024a23b448f89cf00d6193c32589c103a6273459d853d0f561fd444f8af3110e0c242e582e1088d01ae015813d00d2048c0d08125139e069448f81a711da168c046866b07ce065c0d183d913460c44134802700d61b1457582a3012a014c0fa87a51646)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39c2377cd8b1d0a342c0f681b91532082c43a8eee8d2714cc37786930c62004c73f46938a661bbc0098e7f0d263af400c80071a051a4e16c86f90676001c3498d028df3213c77346ef94ba18c437346e9803a36f2373c0131d051b9616486e383da416a301c33f14d614ec439882705160b646d086031b5514ce7af86e30c5a1b9437484dd0a651b9634586e48dc73d7c373833f0ad21b8c374c53b003a36ea373c33f0ad21b94371c4d909ba1b8c7ad46e5867e29ac439882705160b64760453b867e15a429d46e38d5e172c348829f0ed60a2436fc4450e911b7600c8d0a8db7006468746d98d5e2b0236bc6650b391b561648d3e8a7b198c29e449f8cc6127a364c2c9145117de31f86430bed1b1e7428c1d1412362a362c4b504fd1aae2b2843f155d1a9e32b827f84fe1ab234fc2c903ba06ea2fbc5f71cd51a5e76b8ec91d3e1abc7eb46938e4e07b451146918d5e1cbc375468d8c823c5a2b8cf8b0f8a15c4144468b89ba3d6a2b8c5710e910986130830e8d132434762837d8c823d720b7c65f0d5905b635d8fd682a715a41a084c715ea1aac436816d02de1f8c4058fcf025a07ec00688db06fa3f2c0a9468783da014a341c5691e9119f611a81328cf309f405846738c823bea337c6b11ff919b62f98ff50109192e2c980268c9305ac09746198ace254c10c46138aca0cf47d8460389ba06020c1c3d90c2a0f841b481828c03159c76545ff8bca1e7a2fec6411ed517ee3208f008bf319047b945f797d23a8c5048d6a8beb2d845048d368be7088444c45f19616282462b45d98c2218242598595086117462b2833d155d0dde28b837713dd173635785cb8e5e1bc22e4c1590685171e535859990da166443945c1844604ca2ddc2c9026606ec105867b0ed6193c2b745b58c823bda2d7c223037916b6357872f0e3116ae33282088b5315ac21240978e5e06f437880970dd9169e0428ae106ae080a2d1c19701e615e421845a183761ecc167459f8cca21622ceca0904462b1a2cdc221058e06f22ccc80b104e219a2b8c76b0ae115d63318fac8ae30a7c37945378c6214da2b6c383059d158e0a181288ac3182423744659f6a19e21e5c4650795157610881f88ab3163c187455787ae08ea29ec58f086914ee0b5901a8a730cfc77945378c5a3a1229ac21108d914ce3168f5a8a5b159c7c044e1887e13820c8c3af0321101e4238407084d146e30381948a1f1454423437b84220cec236837b1f21139623f887e89c70cf40fe44e18ace3f7c266c4dd1561130610981fa8953137452d43918722081a253c7e71049128e00980111b99127e2c784368937190c733449786762ab2249c33f15e907a60f482bf036911d63b68a3088db0cec0fd444d8c863ae2225c62f1cf510ae27e842a888f3e2c0cf4445904e231a215c41907fd10866798011191910461af820687eb145443f43f18c0a184424643e9800a003c64543db8c0a183c29543d180ba01842e08162879f087c10343cb88da03ca1e4c15501a10f1e30885b906850f16312862306a20a741d9820887870174451806287830e2c11d43bf859a0e34068426188be09843e843a98642151c7f243a7800e320a1d1c383210d0c561c6838b062a0f7c1c6838b016201721d0c5410a1d0e7621a84330bba16521cdc2f503990e662b287b8872f0e2c1c186ca870312dc23743798eda1d221bbcf9909850dd61d9803686e7190c6df437188da0574031434d82b6089c02e43458c2e14ba19cc617066f11bc1a1433187761c6a18ac063096e0172188c3ab0109065e2298196861b17fc030430b886e2bb430943098c0a181c28742e18c22185c28742a389a60a8c26b42af87720652156c1a50346033a155c27301610a8e2d8850e84eb09d412d426d8272165a134c6090b2d099611b822f010909862ee87030962125212ac88b0da5086e2b3833b1f4d08662b3842481cb3eac0724109899a0422107c5690eda2b5a0fbc2f5053107d62a680ce83c7190c6dd41d58b6216e421a41d38ace109a0e8c35f05bd041e2c481070c3210da0cfc2a703a106761ae829a8337082c50d4199840e0dbc1b44095844e02520cbc45d01e5060e2ca802683030a9c0bec33f0ad23e9a0bbc275085505d60ce88fc82e718ec37f40ad948e02b20b8c3ad10e10236255808c82a31acc4db402b870a00aa0a5c3191511052622b8ad4828f02cc2fd40298a7e00a209ec65f15f1049e31c817c824b105c56e4123844a21da090c6b915b1046e3188672820f198c1ed410586ba0502081c6c11491037e0d2811a81af199c21a40538c6e014a026c3b10099031e31b8a9081830ef453f40bb8c6a0e9a05cc5bf0935027e3338208813b18f4200409b8b86138a04cc6b51439025e1c985bb0f110256332834c81270a741c182d0811b184430b84ad08020ffc31c850c80df166c302859880d71ad437840698b6a1e1a032c26f04a9014e11a81b8809b1d64024c5df0f3d00ae3ae820106cd00a618a872a804f18340d081a307b2023409e804900a6009c3cf87a10cba031a013c1a1034604f402480530056009c0938125011a01ac01485610bea17c403481a5122e0c540d388e50f5219ac0cb82a30cba1d341d0862912861a4c3748065009a2d1422586cb10c62cf419b806e80d71cf415140298342068c09e804900a601a40158027024a) (ReplayFast.packedGroup 6 0x4620fbc6bb03ed1ce6318909c8d071cb472586831e7d1cb63968f530ad63932396c5670aca3952395c62d0cad1ca631e81b88e4b005c0ca47178c56195a2e1c5c30f151c4e11182028e1b0874383c1e503711c1613b8a648e0709e40dc44f1851a1ba4066813e871b0e340b3427589e209d2188c31706210dd618b82dd06ea3f42174c2e905660a62232c46503f1059606780d30b7a059237fc6b505351bf631784130ca91be60ef81cc8233032c08c46f59d2238cc2b58e868ddf3b6471e856b1d9118063008ed11c7615ac76346018c0215a42b28e388c03180471f46e98d8213522fbc1d50bed1b9e333820485770ac417486c8836f0aec31d81b687230e4409c46dba09e165236cc139076a0a7236ac221056a081c31181bc8d2f075c34b46c98d820a62363c5c302c91a7e2de81628d2f087434b862303711a5e10e824b040905ce35a82bb053205cc14d43bb8d66134c31c853a84eb1acc26a41cb8e5e1abc00e81cb038e1c6c0e283bb04e91a460ee905a8c07017c258807b068517de2a0830a8beb16c42a085db01e514ee29d84028be30b4c37a45d991361bc22e5c3af06cd16ee1b38563875e04ea29fc78d08aa05e421b453b880a1e3426a4537819a018a296c403080215043df451788b21002287c2491d9d13961e7825c89b707b454544c78026001c26386670cc60b643218e831dda342400a864309b6092431881ed1459136e6e0863103da0cf452c44c7898e001c00682d90c86305c6c48d090c6207b400a8a091dda28b41248dba898f190c373449785922112249c083028110460f6802087eb05541e1439f895a17620bbc4b902ed041e3318106815b18c4056437d8c860df21bbc62d0d210cb635c81f685bb199420841498cbe052216ac31f03e107d60aa81f510810a1600a8d0884a3055409c412b86420b32084c6411b19039e2c787d681c70924248403f897228aa014c03f0a2a00a40068013000e038c07340ff88fe0fd2071c0e3000e004c0068029007e006407f81090c6207740dd81b9053e082c21080070c7e338a084c63f198903fe333863f0d91038e0038013001a00a401f851501c6039e08480e701fe18c40038ce1092e345207fccbd10fe007423f8c7281cf1454660863103ba2a6400e8c5f09ca3132071c0070022004c014801901c618b4660869f1929038e07180290026006400e800701ce29743188cc081cf001c009803f0a2a039c0b5849319ca34cc1428cc681cf001c009803f190a31d41428c7281c700fc28a8029001a004c00c801d000e0044333817b0b961374254886b10da21a443988bf0fc620a4413825102d614ec07380e305aa0b7435b8a0b1ffa321c65f80ff05121b4c368832b065a1dac3b8853f073e1d9c2aa812a85bb2ca463585bb198d09465818c4d0b7631ca0a9c6f10e721cdc7f280d282130064014c03f0c8600a40068011000e054c318837705ba094408443778c62001c321837703da18fc66c4377837606e414f820b084218fc75142dd8c62004c00681f30cce17da0a9c0130c7e39aa014c03f0022001c321802902a60b7431884c703da06ec1bb82c91bb2125c6e944c7999e332424bc5990a1d0dde00681bb03720a7c105837708430cec1448821101611b21bbcd5b1d423a6402984e11d39054e01f86430dee145420f81530c5a0b7452e86971db2166426342dd8c86004c7334153805200fc32180070026054c6648cd7196e0a1636c84a882a700a401f864300221bdc28a82850c6207b452e81bb053e0b7426e84db1d42054c76d42dd94b605f443984971d490a1600880130a2a39a47308dcd09520cec435886d10e622fc3f1882705160a2407f816b002a368207fc0e301fe0a12014c03f0c86001c0088013001a00a4084862d1cce094612881ed18ae1704644425195321b540dd41098c86001c009800d1cce18c40848ccf18ae335c270859d0cc2334a084c63103da06e454c82251ac235a42708d64805300fc3218007002600343338029002a0942014c03f001a004c321866702f60b742548869105221b43f1886b117e137400380110dee14541bb86311b4237340b580e701c60b5407f82850da200a429f8108850b0a7c1428563019d0dde42783770bea167429d8d6c86ef180c73642dd9ad21a4c7344251996e18c42f8403f800e0044009800d0a5a1084374803f0c5a006465d869f191900fe01f801906ed00fe28b82dd007e1b6c332825102d6039c45f886b0986137429b86c686ef342c66e84dd06760dda374c0191a19094637484dd06ee1b6c195866504a2006463d46dd8cc6245236cc6310b311b266628c690d2718c42ce45cb9986319c59085bb8c622822299c599099914b634484218d2614cc2e586d90026001c397862d07e61b2421f852d0032186442884211976136444685bb02351b2616586c88db3172c2998693000e0b2c36484e10db91b2600c8d068d370a9c10d45cb8a661a4c0098011000e1bbc2e582d91cca375c3728ccc8b9718b435b85670d361e04364843f0a5a186442b84d91f1626742e546c98c5a3a0468386c91be11a6e31686910db2136414f869a8ddf001c009800d0d261be43778ec31abe399466684e103da014c75f46f98c6218ac29b84e11d011bbe16c80070026003429986930dde13842668873104e0a1c145829f0676213c6b88eeb018e)) (q (ReplayFast.packedGroup 6 0x9405b8ac7008a011c0d181a7042a18341f383e10c2a06943ba80650b26009c10082ad01a2141c1668291119902de0228025008e2b142358ace80cb011c3ba8364809701140258b09001e2c12025c04507ce0f841f583d9000a000c5be4045804a011c0d181a7042a3ef40254025808e1e4c3ad861b0c1a0f9c0d081a307c2009406d8009001600045bd8b090eea24445e7877d0a56005428380650a2a0ab45af80b702d60b340228647176d036e0128b37000a2bfc00c8ac30ef90096023862f07ce06840d183e107d60f640d2824104721dd433880e1167e28cc012812701b603740c180ce81b7186c1f38b530e76190408d8b38804b0f641f38047048208e43ba83e107d603845198793168614543ad860d0c3614ac012840b0ce22cfc0d181a5019e034414f84d914b6190c43588731672210c4138409050e007423d80db0c8a2caa070c2410472011c3ba87930eb6186c3068001162e0384589852b00ca145405b8044847308e43424241808e069c0d2841b085903860d281a301a21364067829f0ce2011c3ba87930eb60f9c1ec82d30602006458b8b0f050e20947d18a5b162501160d381a312da011448040b78f26069c0d081a3034a038448d8045048101963c9875b0c36183428a852b00c900961ec83e707c20fac51987930eb6186c306852b168614540d487930eb60f9c0d381a103460f640d2894911de248401280b715fe1ddc00c8b3f06022ce416c89ba80cb069c0d081a311de01144a44047808e3034032861f0c2a11c4563847888e311c4023845f008e30340328013001a001c59b873915fd11c60238c0d0c2a187c2e984708f4b1b0427c82bd0de51e863ef80408f3b1af47fe4047981a003402381a703460044009805f0eef2cbc3388b36808f011c3bb80070ba62bfc00c8a968eef0034023c7930eb60f9c0d381a307b22fec3bb830117b60b6402f8b41008e23fc022896a808f069c0d1804f008e239a3bbc1a70346017c00c8777168109b613684c48f271d6c5d545d38ba62b120c1c13902760cac2aa81828f2310e419a45d380ca2b1a2c4c58908ae174a3c5c6bf06be0a723bfc35f210d1df65a1800b1795012e0258ac68eb71d6c60b477b899203f23bbc00116211a163428b048eeb068c0d284f701a11d6e00f8ac88e17115c1f7468580022cba0c1c28307ce068c1f081a5053e0b3c5278fa681bb060c4278a5d01b909b62aa813a830718340c142398006002457f404b80961d6c11c8019034e068c1f0861f07d60f643ba825b0c62077430e839b0e1609b43428ffd047e1ab402f865315a61c443f984d28eeb007402547738d6e1a52385c6b90d6e1c2a3adc04b003a1d6a3b2c59102751d6e60b82390eb619c402580190c7e2c940018b928eb7012c00f83d907d6096c1ec83e7060a08e4025861d83ba07321e6cf8311e9095e21c8aae80972af411c875b046a183430f848d079a0fac1ec82570416069c0d1861d0eca305c5f18b69169a11fc1248961009623ea3b2c775182d1d6e1f083eb047e069c0d1805f0872183430f848d079a082c3ad877717e11d6e60b877518551c2e30683e10c2a0f641b38591004d037630683e10c2a0f6406e46958cba29ea342c23907c20fac3428a7b0c5208fc31e8ad08d0b18340d081a307c218541f5865d047e1dfc4d4859284db18340d081a307c218541ec836704da009a325c1f10ca908e632583eb07c22b1411c464b80ca0fac1f0823b047211ac21c820b0c962c4400c8c0917da00545b18765180d192e03283eb07c208ec11c846b000a2f221b2c60d0342068c30a813b02720d8c2c840dd86ca192a032c01307e6187c30a8065140a1de400c806507e6187c30a8a05000e004c584406580ca0372216c1ed00810a3e1f383e107d60f643ad40dd801a2d32032c3f303460f640d28685046a2b44216828f0d2a005403280dd0e161dec156877301a11dee1f98ad10b16162400a83d907c20dac1f383eb002e29bc00883e703420f841f583d916b22dfc5ca8b7316ee09241a0816b13591c2e1f983e707c20fac1ec870b00221d6e5bf8643170d03761f9823515a2005406e84368d2b1a54342823507e62b44216875b0346069433882ad01a21dfc3b9c1b3099618a23adc3f30d2a1c2e30d81a30c2a069415680d105921422147c01d051e0fac1ec825a851f1a141f9823515a210b4318828e8d2b001c0088b04885b186c30681a107c2187c1ec842d0cc61dea147c61f07e6186c3428019083a0f9c1ec81dd023618a40dd81cd003e1c2c14783048d0b1a141f083eb0476117c3b9468587e6187c30a841f08de11c411486850d2a18a420f877d0c1a06840d183e10c2a0f643bf875b0d7a0d9c136475b8c1a06840d186150b2616443ad81388eff186c30681a107c2187c1ec802705e60d923bec61b0c1a06841f0861f0c2a0f6435f86c10b221dee01382f306d51de65e3864317951dde60b8abd0eeb2da43b2c47f0eca09245f1477380262f323b8c10f09fe03423b5c4fd0a0603ca3b3c3b106d51d7e2dc850c8eb30764158875903751d7631786568e8718c43a1406b8a0e18e403547598c4a0a62381c63103ce1c0a3a6c54d01f91d0e3a1905a8e8b41743a1c6a903790e8e17a83a306591d0629782a2839307240da42758f0a286413a878887130e241b5473f8a8e153426941198a9a) (ReplayFast.packedGroup 6 0x233e1ea83dd05660d9a464c403052e12d423848c78d7a1a1245fc5e70f9522ee7d484591173188c21948a38806228631284d2913f129421945d38c7a0ebc2e9486d857a2a9a2d1c2b92071101e16c89fa874f0af40fb41538ace3e0c7d18406829b0c54166412986763ec2081c103000e004c6604103912e001c44f810302a604a4318869108ee3fd415c822b07d6339c450814c8253040c0a9812909ba296c439882710da202c2d18897000e1a4423b829f0572082c67681f9050e0914169861c82a7007c44b889f0b46001c318869108ee3fd414f82b9041608ac1f58c9f1142108464c4103820600741d34103912e227c0038153114633b415c81029147228c34847eb884a1fac1bc48b79ff206e2451c897057e0a7c44f85a3000e11dc105822b07d622842108cb291430afc0aa81c90c3a1f8e1d583b5027107263d383b90271054e0338897113e168c003815319d61a4414f82bf08ee082c11583eb113634942108cb102aa068c3eb81390b0e20141dc861c82a70ae43484129912e04a41648690829b00a465641298d2204a40038d2102a6019c44f85a3112e0a7c15f82b919de007c6858ca90a2a00a465a815508ee02b4105822b00be226c21c8d3303461f5c0738555029a345a0a9c129000e054c00e8c8482a7227c44b8007115a0b2400f801d004a3fbc6378c7f18ee05540148c708253225c003801f003a04a40a98c8482071d6408186c907560fac0e44129913e04a4318847703ba195c3298235007d04a644b801f113e168c00387cd0d220a7c15c82c919de32a445080d10286055465a816b067604a43f188210511228600e80cd0c6211dc056805f045608d43f9899515a5054e31d82c909f21acc0a9489f800e0034632489b867a27aa2d1c007001a226c62e8007001a226c62c84770b4618fc63445a38d2e225c44f824f0c62168a44fc2210d2e227404282fb0c3922760ec82ed0399226e00384770446338244bc011000e3252449c08507d622460f381b89117222c008800d000e313a445c88b191600046a0488b8012000c62d4887860a0f4c167475985ca1d62431c2b1006d1b1e35f886285cf0b9c1598294826b0e1c09a86c686230e0c18848798bba12ac0794877843a27f404248758a9e1cea156c27107ca0f5c33282ac90e30eac0de81bb06320a4a435c663011d21a6331847107f2160c21a486788d6099a431c35f10c30a6c430829c8a7f13dc7e286270c4a10d429f8402909705ac28a8af48e17179c2f58ae48de3050409d8387109514fe1fc84d509a2189c29f43298d6a18e4378812701a60a6419480ef0f7d023618787d10bba117c3858635011a26c42a4904f01e5218618b809f0d9627b401b48598be606ec0de82770109214617682fb07d50efe1df80d2908f04ec3e5813e907f05544208019075120f61ef83e5059920ee2c7889c8beb18942c585f509ad20e6052805e906b118c50d48338aee2762418c36d070105860b080d087530ea406845f58c4a188c2c585f509a920b62a380d0894b0554301448f8bba12941ff8405095a1894247882389a615cc0bc481b954617d4374481985362b7c01b48178d7e41fc1ba819c902b03ac0ca409187060eac0484813897600c4058480581ea2212401c32503e1127600d87cc890f1274243480186d201b41d682048fff13bc20284ef0feb189426a47ef87560a4a3f6c385010a0d6411f47e180da0da41d68a7c8fbb1acc27c84d28fb3105c80b47d3802e03023e7c62312151f3619485531fc91f2e1d781948f7f00d47f347b981d203023d7c5b9096603ca06ec4b701b911ce13d868f047e08f4239838b20b91eae2a983290e751ea635c852109ad143e6d3850f1d351e9e1c183ad01091b367c5886f0f8a0a2426286cd0e911e4e2898635027a0404385478d89d203ca3becfa90baa26823bcc459034d1dde27485510e7e189420143bb89ea0eea3bac007001a31523b5c3df07a60974101475b9daa0a9c75747458c8233c23a1c33b067a397a37dc5f708051aa640787e702591a8e1ef83e5059d045e19081168d0b13dc0b9467182760e1c1b3466d8bc2179c55145ed8bda0ef4323c6650f3d19161ae829c87230d2c1c8461f995e344c66f8cbd1a2e0dec674461b8826100230ac3dd063e0592306c0cf01a20a7c26c89708a7711fc3d641738a76134a012c02502e514ee012853a8a5b009429645f7804a1daa2fac0250bed0c2e012830a877700941dd4375804a0dd22eac0250be90c4601283108ba700943a2453f804a14fa2d3c0250e85168e012866c879700941e54593804a168a28cc0250b4d041e0128106832f00940cb4265804a0992238c025160110b601286a287d7009453043e7804a285a119c0250465048e012812287c3009457043d9804a1e321b2c025141d0ab601286fa854300944484293804a1aa2147c025126105c6012817084d700944954241804a261211cc02512b9069e0128928806f009401b41a5804a0a820d1c02505250686012826a82f300940bc4101804a040207cc02501f103ce01280f2810b0094042418389ba3f82070c2f720cd037602c80b281b71ca4318809d0d1e1952057c0af0a32175205bc65d2009019623f842280970a7c80840478d762332022c4570cbe1a62013c5650849009601380250032012a013c0450ef20094007828e804b))) (q (q (ReplayFast.packedGroup 6 0x5dc82e87b307760b3a4c6c6e3122204640f682670836036c47e837f0f1a12dc0204989857225f2070c0e11545232600c81dd077623224c3c61d123211da4c2c72f13031b04314875788b6421c323c71b07621d5c323876692ff0c24533497d8d9221c416f4419857e1f6a20ac419082925ee1ea897d07563edc553897a92fb0f5481c86ff12f71eac39d854b01a525e619e8ed891cb190c7aa48b98bbe1c82338c671028122861eb83df06cd1a761c183668b8710e426c84251fba41e227dc63909f63ea2257c3df04b912b6571819282f312bc28941518c7213d40a8817907f9122619f828880d3228427b817907fd011631a865f008a04f4034869c861713bc24484f706160e3c46984bb096222e4200430b89d213bc551830b134205e44b944898b1617d455188e513410d1e1ff8405095a0d1a1c9c4890b8501a61c98068914313dc45084048a8715242a186208a1b1814303850c92ef0aa449847ff8ae61ffa4bacb0d0202035a4b9c623080125ae31e8a98914713dc451478d8b721e32430c6c110c10aae25b82aa871f13a41db40b981721e241c790108a7325ac76e85391c8125ae4b9896b06823c624b9ce45067a39524b7c6a312db0e2c11f44d189ae134435983088adb404440f856c8de3116440a86f092d70cfc19d8ef292d309ec32c49679ebe3d543b68f5a90bf09dc42f496582f2145a149c2930541258e079862f12bd1fd627787f512bd25861ef82771565257e2778888882b105407948698c7221a2470c45511c1257606083da92b71ae434249598c8233fa4abc00900160004643445b853a0e0c14c43b78afa0eda228c45b08a203ca48fc33d123d25564aa800b000232e24aacd55000a316a3fdc891010906b610887fb0359208e0eb81d901091e9e16380848f0710fc33d428b888a0a2a3a6ce2b09ba389237fc2bd0dfd15062a0874c8ddb1ac43c186ec8ebf100c3af84008f4706e40dd848d84160a7c44d43478c4a188c3d1848d068e208c26a47a38c4a1e8a1a3c1d50a9203ca126c24d04a600dc3d382068213359c3218108835b08440d6424b84960d1c04249538a9618824a8c62b1b29253e3218d78929b006408142db85b60cec07140498092135a194c2bd065124fe15b8b14922f0a9c49f48198c4a188c1e288188a8f151c48b4039864a00e47f2494b863e1e9a4a4c2270ed5016602c8a14928f00b418d8fe483c3189c311801f03c21cd438e85e50cae14ae2a1852a82ef078431187350ca6189c23b889d02ee046a4a2c0dd010d250e312831b06420a6212bc05d00be082c12b494186a20ba40424191810e006c0c8813100bd170e24580f2899f13ac28e84ce872b0e542e1493f8422226a324c33b0c9118660028ca0823b10e430c41178c7a047408b82bf1fce100a02ac27900aa2992362c6570d8a1942353c6a70ca124f66da8ee304923ae249dc3e507ba090c0cc43a9875203521dbc57301e5012639785ad0e3a0edc024493784de09cc1e849338b5602541f04931867a1db412a492b853621c47db49298c621fbe15c85a315163edc3f781bc91931cbc31681c50cae12e420e488789ee405a0e4c3d70391176627f85d890f30c5c4434877844221da294c6090a510ca628383288db30d4c36c44498c7a1122214c4290f5d20562c5853e876b0ed440a477580261dd2022c635008901ae15e806a8dab0d1c36a45cd8c5a17323f7c3190fdd1ebe2d988788cb715243d7464d8e5e1abc31686eb071e17320e5c1cb0399179638e85e50e35112605d846b046a014c063864d202611222eac23d04ee277a01ec4bb007a19e2224c72913620274224864d0cb50a5e04283eb03ce1ca213fc40111920a5c397860904fe1d722a2c7cf0ba90f6e390871b07b61f3c2f3854501e50dbe3338aa084b30964139836f04b9248e3218ee09243190477846a986761aa40fe416387be058a416c541105914a630b87cf05fa14a2152c2a90549247e16c80e2923b190c78942a5854a3a323c0c7810dd9246e2c380f292330eb401b49178b66176c079425584aa0a2248ac4f70d8205ca486c58101e50bde20d89110dc607b4065804081c30bdc0708525009a1dfe36087208b2f176c297860f0b2d07463bf837503a120661ae88951032081a0abc157069204e21d4c3a909a5242e15382551f2124266a78d8b1aea361c6b8837b1aad241631a84570a26052447f490180760d0435448ff880a100425685f691fb099c488841b0e721b8c0f6805911f3010408cc32102310796029802f144906d604283eb03ca06d20b8c6370fd205c453e48f191f223c470948f98026380c0038c9d0e7200446e480131c0623e415c8e0d0592385c15f829f001a351c105822b0446382c44d84211c3237fc0d187d701ce15542c68e0f1c2223ee21f818291f3004c70180070dc63272478c007001a004c64e88f11a8d0d661ac808491e31a1c70144a3894626fc73148ef860a021413d81c491db16144d040db83da106c06d48eb82aa0172474c4b30a9f153c20e407f8f0201fa214c6070c1e10a2473c3b501091a062df86810f110f661ec85db08c614b23e7c6090c2e14aa3a8c7510f9d23960bc840091c3113c07948698cc62a8428b8fa9095a21a246dc71d0e360ec42ff48d78c5e1a12067c155019d235631e82b910e20a62469c05f16320182468c2f520fd) (ReplayFast.packedGroup 6 0x78230ac3df126d16fe35d892a83930f540e444eb864a1852267c4eb099d02e62df80b88de3162c37844ad8b1612b23ffc4550ffd1dd63ba8954928f03bc4a3407f8cba01fa2a2c4c90a891e962a889f88aef18b43d244938c622b4a07ac49301e9130e138894a85d31aec17440e38352038a04bc631012d0cde2bb86e90b7a211a072c609066d02fe30281590aee211a05ec0bf12e2130c05e80e4936f0b0c3df49b5801e001464741c5955200fc0e249ad800a33724a7c00319e524ce0028cec8ed300143218d0881c7190c3b480e2925b190c77648bf8db209944cf808489cb161c0c6813a888f40141be41db89b2076a1acc63f1ed509fe316841b04fd086604a83591265038e32180e2833f02ec235894e81c736ec3218005001e002c0cf82190de626b44da86411a1207cc31782671222106c6c48867002e118c07184e504fe38a440684471eb5038e6fb88bf0bee0b642c3892d01c526d64d68005001e002c10c86f30c8226d43178cdd109e34324dac9b5002e26dc3c58eec936f18bc6f0884f1bed26d63178d71109e36324d6c0131e5d253e209834291873d3446b8df2917f38b400b8d0c8f170d8c4a78a708b1b05542c68a3d0ede1f5c07b88be8e8b13641e4419f8f1636c40cf82190de61e2c4618005001e1d146f48f1b135a09240cf8ced04ce244421c84630bee161c3eb832b143e2a324d7c0bb08d600c402f4745918600140078de90e8a26b24a7c7d7135e09423a2c62f129e19941b18a71200a1f5c128858707721c943a249ad801635da4d1c36314e21f5c128858707721c92461c0131e151e2e10c86f30f1641fc1b088c3135a003c6ce48c3801634ea3c5c19f04321bcc3988005001e002c009878b134623942ae880f1f06190c6c4890f1be610e446189909367004c4d549a384321bcc002800f0016268c40b8ce11bca35cc13389111322118c2c385f6935f161c15749ab8c863cba4d1c36120fe205c002800f0026268c66d89ab1bbd26b64c882510b0e20124d5c991002e26a612889a78b0e22124d2c841019e11ac583494f8c863b724a0c8d719f524be007800519191a2631a868484330864497864300261af4344492f801e24263218df28e63190c7a141a5834a1ea2344c8d71e5d15661ef883d02c9086610c8dc50432001464186430432067c0098db3023a36da047c6bf0e62023a16dc41b024e3d3a10cc6431e9a190c10c4129849204a208ec267023a244210cc2190cca004c0df8f2f0c5e4014344421985b61adc0cf8f431dda08647fe8f5485b70b6c484878b1eaa156410cc005002615744078f83043210e4487cf2f04ce3422484c19f1e8517a67c181d28ab30d7c776453d843e02121fec63507f913967aa855d1dd9047626c811c833f041c0cf44918c5e105c28b419f833e0a163218f4c833f190c248819f050a14f422c84e50926006c73c85e91ce91396248819f050a14f422c8e7b092213942ac85e9898e381a2acc491050a03d473a44e5833e0a14248853d08b239e42488017000e32ea248c643033e0a1429e845909223cbc00d84931e26131c7144491833e0a1429e84590b1e03d448484e5002636cc7848e1f04920b64248800f125d13960df819f050a139429e84590bd2248a272c53d08ba163c2ac866306c629c44ff84e48bd3242414280f5033e20ec2f44909833e0a1400b853d08b2004c0028cf2907714f441d805b0b9d067e3218e830c86067c3b4c015121d124e2c7849f06c2124a2f4ce1b098e3b72142c2850a59067e321819e81eb163c24f866301ea17a20cfc94f0ed200140058283033d1da63318769093e163c4a085e912111da6142800b1aa117a635f8361134a17a43b449a5a0fe0d844428140929f004c005894e928303d4484c00b1ae903d62c7907f06c203d40a048f39ab200246e8486b92ae31540018d3c850b190c1428e8282c70d0c0b180b087d3004c1f446c78d7e2b622c1c66311e50a16321828484b30964102455d84921572142c9410cc6004c005800f000a0a14363886b121232346798459154210d42c1862f11fd24264a080130016001414286c710d62aac797486b9af2067e62e8d7510d6005c6c58d49033e209431789111f46297426c8a4d1b190a1600282850026242433181011e5d2426002800b0026047c6bc8c5d10d6198c479826708ae2422080c459154210d4317810108010b6e7898f5d1b760b6c77649a38026002c6b74941820e3d3237cc6411ea1092e0f0897b1f6e116c14e82d106a2092c37c894092f718bc4bd499d8cca23324ccc6b7119925ee357872f0a551f3e2aa8fc48de738cc3798019000a32ca3cbc5150a751e2e35f8ffc87470bd41d190870e2a0d4439a80850496077c1cd414f8d66053a3a9c1fb0e9f2a041bc46f38a5a38f21c4c6af0c7218a481b87970e9e11c4375406b8c72141c03582bd0dfe25ec1c486f28ea311ac4d847318c72141c15e87530dfd133e35c84cf0e621d422e1c9110b86099a340c17b0356141c326868106ed1c5635d88db0539012635c85250091038629280e08a5b190c727435f86be1e2a1bac6350e290d7e35f835f06ea0a6a0d6c29f03590c4e16481330a0e0c4a0dbc759046606da295c71d0bca007c3e7852b0a59265e16485070b99168e35d88d50b45191e2f2864693270f747f7498f8d7218f4314895b03ba)) (q (ReplayFast.packedGroup 6 0x3242378c2110cf51a9e0028cf68c371d3470f45e78026001467a45e388d6024a2b9c00b001e35122b3c15310490fc60c6859087470fc41d1453f86ce0e0c4c944af895e3c4a278c63f1c61134643a8654895f18fc792420f8c5a083a24dc6170e66105c35344458d3e1ba21d3c63911120ddc3268788874717742c843699b9e000c65d41df81863a0a0c9c44520690586360835d0c8a067427882510b022012061c0c300d60d7c24d80c306d201ac1d189da818712bc035836901861af44ce40c39cee3a440b08e8706d2064c71986f5067e1d2c6d2847f0e021edc42b816b0fca3e2c704812d0912050c14f80c31ba2005c7c789cc83270da424d87cf003a00641dd8cc10002000c6ac81df1ba1053627b814d1f1d05861b4810702c20fcc257416180d60da473d849b0cce00641d3801d03260584268424387be090a29dc66703251346435845906de035c46984b10ae6058a23cc4630c35058627b87ff0a7e123c2be836f02c10ff609e814908ae15cc22884e9082e0ff20c9c58b0f8e064c57684950c0a1c2c2f186f1027611e40aa84d0895f159c4e6436989360da41f987ce889717fc38d43699d1201ac1b48e870bce382428a874b1b4a14ec748844b0c7e213c74743699cf61d2c24d806b00323304333810100023562121c4af163e090c04f83d706d11b1620b87330d8905e630786070b210116022817909290f7e33383d307be09743c748878e661c7a41fcb0d1faa161447047cf803227323e0c6e90f822a8a3d6c58b02aa2b6c09d870b01ee065c256406b8936006403589cc8e6f107435341298c0e211a035c5670252330403586c10006235c6e8406b998204a4739806b1cee179c704873709361bcc19d8e870006374400e8da508fe18fc0b58e8f0f6e1ae43e74737893604a42f38cc1000600046e88d5909ee20fc1e4884111460c847f3456d8aaa15b2094ce890252159c0358e870e6e38cc2f38e0901fe36943a5c01d09351cde660806b1d0e179c24d8e090a2a000c0008dd11ab2055400e8da508fe1eb4748907f1322269c83e41299cee04a42b3c019093504a67448e7300d63a1c3a58e330676159c0948e090a2a2b3443f87371ccd04a62b3801b1b4a11fc094801f1ccd1dde26c843913611d2e0358e870bce126c7448e090a2a330439b874b0f5a1554748801d0c7e3a3c35b80011ab2000c6e88155108e04ec303895d05a60bb47f2860c8e6f11fc00e8da48bcf007c24d456d8a4a3f0a17fc5450a5e179c09d42a591d601dc12841df89ee21040a6c3c906420532046c6cd10ad01ae035849b1cee39cc0ef8e8b011a16241d3408d893601ac73b8e7303be3a2c0468d5900020bfa0efc1df054a3a4433186bd11990a9615282ff80323302152c1df054a3a340008d590c5e0bfc7d48dd109b225da152c63909ea08f47d488f283bf00640ef8e8919820a9474886630c7e266474742a59d1a0cf43b680011ab218bc7d484d912622b5c15285691ba2164c71941df8dba006431c8cc1000235647d484d90c7e3a3c7488e8903be25ec70482d314b63e6481a43a782a2144c0a4804502f2007424a408d920a023217fc887024a104c1db853e847b18e43598684841f1cdc35341df85fe25ea049c5071361022e27b89b080d7024c4ed86bb011601ac24d82f5119a0a7422d862f11ae198c32f832b0ada0dac1d6839b0c9e100c26c8e331d123a34748820f1d15022e04989db05d21aec07a893f120a126c00e801905ea0e9c367829d0f0a08f41a9808503be0e6c1398e731d1a3a447458d591b4a33043b68213011623da2e4cfb70b921c522c9c62f08b22aac24885170d9e129420989d90b25024e24d87770c5e276c35d82f503ee3ee40f0897b0125276e31f8e8e93b3122c47649738c5e106c133827f0d8a1ccc3af48bb8e5e236a3bbc34711e51b3e22c8155094a08541a18aa1097625ca0a8c4570ffe05422e4c29f0e461b3a0b0cb0d02c21ddc470415182a2144a1a3c45906160d1c45d44518cbe0e4c228843288d311a42e449d788c617da441c20b1f16220a4a5c2c9129516ae1f085aa911f223c14449b9802600346a94801800e26e2365c22304b23ef2257c6670dce1b2c1d684af1001275615f808493a7001c0068c5e9037162c40d436d86da03ca43ac8750ca5255e4ab8003001231924e7c27d0785225e44b89ce92b300144ac497f954625fc31049d19bba004475c49cf9bda000c67d49cd9cf6001c66049579a8a000464a486b90d6255c002800f189d2206731800b1ab9186630c88809397225c66580031ba9272673e80051a01271e4dc80011a9927164b880011add25864b08ccb000235724e1ccdb000a39ba4aac8cb12a927064e08c73002631e24e0c005000e368a4dfc9bf18e6003c63649bf800a000c6cd49bd937a00140058c4c937b31cc0008d34937726ec680800d18d526ee00080071b0126e6655800d18a525d64ba8cff001a31a24bac001000e35fa4b8cc59001a336a4b0c007001a040c62b495593ea398a4a5c0d50e0b06ec38281bc91c70afc82d4783845e204a323c76d0f050e8602980c7056a208a082c35d085a041436a88e2817f02fc1d0404b904a203c19e81fb0512082c025456d8c4e191a19bc63d0ad9025e3578096811f181419b406b811e01aa49bc27d12c124ae4ba8400808b115c02241e185da) (q (ReplayFast.packedGroup 6 0x3e2c22182891b0a0a7c3eb81550ba604ea1f4cf7506f7159c4cb8643049202d41f4856507360dec19e804b070e3e0c7d18c1f18360f321bdc1f31e2a339c1c3832b06f614e21f4c2490c7a019c0df8f190ae239541f48e2f05b2104451643e98c7a005c24080671a1e00046c781550ae6082c1f581f9030e202c09d81390aaa0fa22b9c1b903ce0fd22b8c63d1421159e32182490c7a0ae40de905d0416073c32081f91012203c3fe81c305a60a542d182b909220d4c7a888b51ca50dee20f8067004600046ba846906f5083e30b820e8a6b1ac43a645318c5e1b12234c61108d114ae4e383f3100113d64dc888089e315cc479430b88b20c2a248c4810b4d123e2788e28890307ac47140ad815a024a23ec01d0125119e2f2875681cb1814072444b81863992186c6350619076e0ed85cc87d30cac57443cd8aca184c212907914e6120423e85a50a620fdc812439f817611ac0aa805f0f06286a1b0c36120fe26a44c8439b8aca170a1c3c74f10210dee3eb81e104a10c362338503080908f6330823c84eb0924271426186962522125c47f124908f631a846b0fd208a420280630d4216f41c3878683ef113c22a819f8bee1f6407940938126077a07fc0131385024e04980ff00321b04009800f000a250464a4163814e23aa07fc01301fe001400c8cfa81ff244c00c80051a3e0014641809302c603fc11e896303ee1d44066819e81ff024c0b1826101fe1aec1258669119903fe049801f11a21bcc002827501fe329a13ac0051a290986049816304c2160c17a86bb047a18bc4bd84910a56145c327829d08b63f8c1cd42618cce011a0b1c00502c5092e35d82f50496011a10dc5e1032907862f085908127228c06180190125053631f8dfa81270014641800519da00140098093114607840a6877507d2007c2c6815513921fd436f8cfd07ea0a9c105889b19b608a4130822719f233d4095876d08fe1364369890b11520cac7c188f50fad053604981e1000a003c11e814d192907860f08005002633ea0f0c8a30436001413a8005001e002c04988a30c7e319464a8d2d003e055435b88f7119a1b7c0f083f51ffe3fba13ac01f1a5e347c3cb8ca6847b00140058c6484370014007800b0126345463286cf19290306060825083031cbc35986eb0c9a09d20b5c44b0e39058e31f8d2c82a709f44754093812624ca05bc4570115024e4518977000a1bcc04989bd137e270463a80b718fa058c64285e3047a320463f853502a6203a0b1c33b06f63e4464088250ea2054c27b8c7e816f0cec4e089bd000a003c005879319020dec29a8c85101a0c3443481628127004c4bb88a30126266419d80b703020eec1f485e7036211fc2aa87b702d618620c0c0050026060435385e7003e03fc6504181891e001400781810bc6323c37a80ff003e329a0c0c005030211fc27a86390676084429a8feb101e10e47c1840503a6141c37a4181800a26d468985070422108431f829f0b9a346205bc005002633ec05b833b000a003c00581810c6a086c7c888251f060e7c23589b109ee32521cfc005001621ac3c488c712ba31aa10dcc67192e13dc3a84181800a003c30f847f03021ae431f8d3106f634a20c0c18111ae324a0c0c37b0a6a325c40783cd1f8902de19d80050026123c1cf80b70d4e179c67e85671f2102de19d863508d626c426c8571016e06046908d111a4a3e44426895c8303060423f821b124a0a9c69941819a36060468b45718ae218fc69145718c7e346434d8d30873f0e7c30f84f59a3a03fc00f8ca4891f007c4c9439f8cd60dec29a861f1a42203c23f85e881270014007800b00262664247809319f60c3611e84f5189d024e247833b000a003c0058013061a0e7c425863901261e4c7d485071925024e435809318c50e7e1cf866f19f10e7e434866f18c50c36247833b002614d440686dd1096058e31c857108b23ea428b839f0a0e14040b1830d068515c631c8005001621ac3a58c6b0a0e15a431f85710d5e31a2247c005001e002c0098649091e0dec4d38cfa891f33f46338c9712ca116455084f7091e10d2324c64906760014009899d134e212e35389c9109618624d3c005134d26761bd8d2a8c93198c002800b0026267419d80050026269c3ba8cfd19f20c3c7c88555104a1f9c3248619803e18624d3c7931a4d26761bd8cfd0202319a4ccc00519c125de0028c83000a004c67d88a312c625dc002863f1a5a18bc4ad4977914625dc379801f1331264e002800b132631424ccc005194e347c07f8d1493271d2c07f878892ef00140098cfb000a002c333810118c9259631186270d09258e00780051929257623f87008ac7158c3eb412b879204ac42048f78a0e049c42089b707911fd635984f9075105360aa83bb0299066e21c819a8eef41e43bb8424807b00f403044f58c7213d47d4470b82761c2c42344ad88b2162c2fa84ad0fea25944d0475f84760f044c946df87ca20f47f744918d9e1244317875f1f52104c23490548a771b7c7c8426184c214ea470c6030bba29a2049c4570125228e4898e82817f28f405f8a5690eb0014683484f801636223f2c58f093e04ec2f588468f9f1af446b47c7824a258a1acc3591e851e3e05183d08f13002c0028c5e8d4f004c35347818016001462e474d85861e023a5c00b000a318237ac00f000a) (ReplayFast.packedGroup 6 0x181c2458fe51faa178404383bf0ab228bc3f9864a81930054057c0330422199c13680af08b20dbc21a85dd006a1844054859502aa085201ac5dd085617dc07d83ff006a0342057c033042209b40238905037e0f7c12186670836099c48882a7089e13f42c280af107e17ac25081410276032402081ef052509b6108803303be09b4321884e854f18bc0fb892a84db199c22c836f086a1b3c470404780660844333804681af035c586848b0db50936126820484231cc410882848473190c7144211861a0e6c1e64047808e0df20d5c357019e04440424033835608e401941ad8d020df20d5c6430066077c427846b07e606aa019c033020306a408088e48067077c0198643035a213a0e7c76d0de106b632183f308b206ae002890e8067077c0d680330356106c488812709b2190c7758ef31dd23b9c76e8eef054e0e620d5c03303be190c4d64033835a077c0d5864300663d647a0839b1e9500ce0198f0f1ea6245c16d40338836049c189826708720054019826d0aba203c7c1800b004e363a0d5c1ad03be190432188750422073c0d5868108723d9478b8f470ba23d420e7c005039d0c4e7868f49122e3d12136cdbd1b5e245c6e041cf9a16339c48b8d0e835b0ca4496862f035a073c20d826712220dfc27e8503033e12d432a865103de09b439d41cf835a077c3218780835b077c321830d1e9a00cc7ac839b1e8100ce1338439002a08440198db71e923d142ae876d0f6900ce00a811d0de600cc124839b1b8100ce10882670872106c31784650d4a19540e781ad00650c363b481de84db18bc3348fb884730c34136819f0292036c22482390c86156a11cc64304723d0c7a68f131ebe15940258f831f461dda136c46108260fba120c127092e193c18942398b460df2106c6410c863d5a0f1c2b90419064e3208f06820304040ef866b070e064c31e848104da08e412085f303ee087404281e307c2122c0c78015128909b633583870326078c142866b070e190c1e68f5b0902006c00a866b04da3c4c776801b067a38a416c90351042202c46081c106f215a472785931b1109b631e82b91fde1c1422c81a70c4e083646a829a838706f482e870510be04fa0e0c33d0981064e0e1866b0c7a064c2f9878509020f34106826d07c20054321837300de1a0c321866b1e26259c32181bf146a070453c830107562a7c19f8e4e86e7190c240863d0be61044145ca990446079c28c426d841a06fc0fe8020841b006c0f141c3832618f42f982b9037a0874216905d0b5e13ac0428351052a0ecc14d8627041100ce01980ce83270dcc0c981c31eea190c79f8f4f1dd23c3c712876d067a012c16c8f83206a1c9c40e8821041a223441488c114821d2421186750abe121a0e1c4810cd618f415c84db037a3fbc10581430e0a05547ba86431dd23934341890083270dcc0e184550c86064c6d68eef1dba3b9c70d876d0aca0b64136853905161d22136c01504da156e2b38cdc83270dcc0e184550c86156c2b786830a72169c7868f450326388a2d3c5a70ae238040c98e508b4f3c5472285a586f222d4462456f890200542b78d031e1a388c16c800104da360a2b7c5650ade012c2c1cf831f46109445890788adf3c5467380011aea05547f7829f022e1d141cc455b83fa156a22ac3730386190c7178dc11e923bcc78c82d90ae2395400a8d0f04da00046c7426d802a12040aa8fef053e0b1408b8287052e0f24412818b09b23e8c13641c3890218f433585a30572136c0de8fef0416050c38281550386190432185fb0d062404729437386e6006c6e24373802e11541b986430036156a2b3c0011ae1156e31e81bf1b6e36b46de8c7b1b5e15943b6833d0ae22b5c0008d9f09b21e8c69c81550ae61fc406a43738036168c3208372894f0ae41a9849088ab006c6e3419385b2064c1bc437b838240d2096c12d013a10142818414825b115422784150df504061be81df025a040403381df03fa190c3988d09047211641bd44a18b0a0d5c0a044838c863d12080c101125904b61e685a300ce04043218f13025a3d32221c21d05ef0d5c042412d8c86168c0fe863d037e159417b812d082334241bdc0011b1104b654c85af0446079c14f8573078614b40a18489067e129c09642f78aca107c0fe866b070e120431e8eef19ba1db40008d7105ee0fac118878506f601bc29c806d153d0dee0aa8021030e0944195837911822ba217bc1bd0ae60b14037853900da1e1454f41fd84ce1ce402c82f683f3088c2b9410186f619ac080838703f2247432081fc870f141c093849703560b2405cc64f017215ba0fcc411038719043218f64820310441bd824903e618f4033866b0572009454581bd039e082c32081f910121ff40e182d305320a54313832b10be124408083531ede3db47b48e570ad20e1a208c5a3132e1bdc1bd83cd123a07f63218f4d04920cf40fe880d1f16247c31e8289156a0a7c16b81bd04163d6c1f4c24903fa20343e28807111a20243e4876d070e1d1c33d86770ab615a47e784a111ba237c41b87f9090605fc03a43cd8c863d7a1bdc64306f61be4321837b07d2092405a85650822190419e804b184a308c1c38f831f460f32208c6430ace0dec34643e98c823d921bdc4810ace190c124899706f60fa47878f4f09c60cf43b68387100e20342aa872d111a))))) (q (q (q (ReplayFast.packedGroup 6 0x3ce4097813300a208d431d83cd0416025c7ba8f691ee20cf40cd843f1cb61184557412f9df201a601380510c8204bc0338133046a18ec1e6820b059200cc04b81751e523c8c7858f1d087e1aac223832b00d2391a0bac067026608d416480970dc6190c320820b1e8e05d47b2833d0d56001c69441758c8619040198f32825f019c0998235059200cc371809719c6001c7724069908210ac128850503c101460138051059200cc37183df1e71014602880270266082c16480330dc601a4320812f02ea060e785817d801a35da0bac565067a07ec4ba81db101d04be0338d990c8600342164069804e0b243718033054e0b2437180331389014601382c900661b8c4e98d7b000233d2013c631004d010e15c862505320a6c1d58155127e033c0778943036a3fba01cc841019e153428485b10b7210ac1188a1a804f014402180270fde17e43f78373007219043218f6080730ae406387ef0072159447d820c8073190415c80c700ce3ddc47d84e10aaa397c25387d6804f009c01c86431e9d00e60138f1f008605f40c18027032601441e6806700660dbc11a805300d210ac50d88eb06e2155421c8591084a181c42d85090f760f2413a8dc5003600e2034c051008605f40c9802703060dbc063864100ce01bc0368e59053e0cf4501856b00d21f9c7c1843b087a0fdc0978701152a223c2eb80cb02ea249a1b7c643067a0f34033819b1c9a10ac2aa8f4b087e1faa0cdc643140615ac7c18425087e3d2a0c1cf67004f064c0be80510086113c0c180270c863c52013c565067a190c1b78e5102aa2ba4405885503f6066c013436f86de280c1fb8f83004d060e2b2837b046a190c22a8a1b0872060a22ac0c7053e019c26e80d086f713741bd856511f6190c788444f808605f40c98051089e120c063829f00ce137478d83cd067a171c2328fa6889f190c7a286431e1a010c26e817d032601441e6806700660cf42e38e57085615543668fa715ae203414f876d102206f422a8dc28327064c0338f74832705f4021805100ce064c2278f271ef208d440f8053079a14cc72e8155143623ac21c827d030602142aa8562889f0144021819300ce190c7b183cd0c86019c7ac806711f6155421586430d05064e03386431e9105f6021817d0fde064c33980510572031c2da85650c823bf447d8f048327064c0becef9089e010c0288ef5090e08d4063829f1dfe3b7c2b284dd030605f421c8a1b1c85121e2b286431dde23ec77544659cae11862aa842a889f019c781442b82aa16ec3eb43cd858a412a021c6430c8200cc02187ef1e65010e2158643079a118402880331e5a190c01980430352113c14f82471e11113e3218033037a082c78485650c860cf40fd880d089e3cc2123c565067a0a244f5882510423e0c40588c1004e109c27187490932091c81044618066248a22ac841019e055424086e307d6062c7f7810f0a1216c409d40518c620142227c33d0d99111e1a0856b155d014602887ef0066190426d897486e71fbc2fe41938fde019c0c940518c860dcc028800d1ae90dce028864306e6111c227800d1b25113e7a28d8b0882113c19e8565004e2abc4418856889f019c7b1444780a2190c1b984471b0a0034028444780ce1374223800d1b1e0dee19e856520f21b34439880d104e0dec2714447801a360a1b9c00d1ae1014602880331e15014632180331e6200cc1b98d7900660144796442d8066019c79a4051806610ac19e8f2b0aca1b3442b880d004e01440fd442b8066019c79e437380663b82149c3730fa201ec51240678526019c318857480cf0a4c03384238c622622033c63105261af401986410c8624e434a8f130e623bb47978f5500ce36ec00a8407800e3422033c03305263cbc21f8f5d00ce09240068d890b1a393c5018f83080e10942b68e28882702140d183ff831609421efc00d000e31821e6c0331e6d0efe1f581b8870f1fb42d5437f8be61c3420c808486e71f445128a3b061d0ca62a0850885270a4c33782930c86190401983291eb90dbe2cc8ab08653125c0f381ed0592120431886b10b9a1cbc27f86ed010a1e642d6871b0a521cda189c4810c620eb424884c3123206e2186c03313550b6e14f86e2854f001c4b842938c620a4c331844685270a4c3b9837c8527120401987310c8626ac7ad8f4d1eaa138447d800d0a5a15546c480070fae34241ad81ef87d61ce2019c0330f9e00cc0f780e303bd07be0f7803301f624720f7c37d006607bc31e8a5c83df00cc31e82930dae190c39881ef04220a9a0f7c0330c7a1b5c32181bf03de0a9e7a6852d0ae23bb2149c2930c86005420842938c8607f4208426d8cc61de2121c75108d608d429b80c68423006c0aa84e503ee00542fb80d683ef118c41c41ef8c7a12040fe85730042078e11583eb034606b60c38250828f1ac431e8507024e125c1648a4a825b18f4096410184661fea07dc6bf03c5035e1e4811710810326135808680d316a44268488808f1ffc4b2845900d22a82019c0330c5e256c1be40338066011c09180c881a3393c789817d1ebd03260808046815f08744484047835a00cc1088667015e011c22c836f086a0054301889f091629a2023c211006602bc02381bf019218bc06880d703ee23fc58640d78c0e122c41f40d18c5e006c48286671276035c22781f7028e) (ReplayFast.packedGroup 6 0x36244b3814513350416082859d0c4e0342082c70d06ba041436a82710c4e225410383b910c61f6c04240b384461b5413a862310320f1410280b30c2a069213ac6d5044616743e18a990c4e03441e8827d010a0d4438983b3053909c61ae864515be239a0d3c35d027d048601280271212092409081a704d300444d54263804e225a124c02702cb190c0b2420d804e24220fcd03b0529069e06380270c7a3ea428b850d20aa184482785bd1342098c10a41218242069a0f7c2b10fb507ae31882b103d606ea090c1210c8607bc0b58cdc83df009c0018de0824300940f780170242190c1348d02824307bc00b81f90c8604841248003001231720f7c1f90c8608340f7826911fa340a134c027000637ba0f7c8fd0892009c32082491bf237d46f88df70aca07bc6e583410b49092632084490492094e0018d0e849315940018d0b1a0e343426f876d03de2b5c1a08cac841b05ac3218027041a000c6f9420d98ba002464641f98c86031c7a641ef8c7a1aec2df81930562083414b416b802e00540b541e5a09e16420e8c0031a11064e15a8b14818f190c0c986c1018e12fc6c480091185070e00b816a834b0ac4042419982da0df20c9c0c7004e190c0c94121804e37ca063c6c1018e0484068c81906ba1b543e186450e2603441d980848243031c0e1828503de17ea063c027018e18f44be82b5056207e4090822312d63ef4017827d010a0f0c1a882530e25048613a80c7004e066431e897d05620ad4360817309d2257c090808507d61ca449b8463034a1e320ccc2690331031e01381bf018e0744059886104461b9c1cb82b106a20f8430a825c83a3031c01381e50386031c01381bf049217ea063c0250d82009c06382710166005c11182b503a20f440fc897f03e602a4031851d0a420db2138c1c3004e248c32180111bc1031e063828504460b72063c271004a1b04013897f03e6148c28f80c7050a02cc11182b507a207e44188062818f031c11a83cb056a07e4031428584e209d60e185fa84e3070c360863112fa0ad410082f1053a0d4401386431bc2000c66e41e5802e09a401286c10c6207b439c822b04e207942be87410c2e150c0b7862884e31b8c15a820103f21ce411581ed0c62005413480250d8228fc17884670e660a8c290819700be02a4409816f82de1952134c6c10c7a0c2c0b94249820e1b04318897d056a03840fc820100420bc414e87150ece1ccc3bf8521032e180c02f8431014a0eda0f7c2bb03de091e360820d85e206d2100c63112fa0ac444941f9963611120f9c1e50b2e25fa0f2c6e906121f020f0c3eb0f1e02120ccc4490c7a06620edc08507d61c1a0e1c631034e070c4be82b1056a0df40908296838718c40d386c102e618a418581f3089219a20d3c643004e069c4d541b586a60a720d3c0111be50666360903c8327064c6a180111af1064e00680091bd505d60f681c50e7105ae0f687390dc6106c133891100b223e20b2cd89001237ca06dc0db12e5031600482470aca031426240678ffe162c0e1896f071a0cdc09f40398cbe115c0d34027804e108c01989ab0c62190c789816b00ce009c01c803302ea00540348193033207b439c86e300a6082c14f81b503b607b4029816483b7190c3208e2d1b7e247c7b241658cd205920dac6431dce3bcc7778e1b1dd60b64457864683270f340198067004e05ac0348643032614e4496819b8e7229443714199802e05aa01cc63b0071034e4c58995161900e601c80d282bb05543654069844607a40b8837f0be62a642d7859d054200bc03486271f7a01840ae80cd08de09a426a40d389f20b2424b86b30bb2037c06941938b1610aa0bac64302e905ae01989ab0c86101a0b2c6b9147d050635c85250e4100e627c82c90fba03c4069402780720a14013830c81a308740dc8271040502ce31885ae804f009c1be40af844605544cf85f30f861462034c35702aa0724389402780d218c400a80270be6048c321806700a202bc0cd859d033202cc0dd816509d621641f0887704120eac0b540b380ce0a7c06840af804e17cc03380af037606f40598481028101a63188069004e190c0f68a9902e901a60138643032616bc03441938c86009c0c98067053e0b24068c68b01a1066e3338f551c9e3d6c2708f428327190c0fc8175801a36220b5c485212505061f081408167189c05983d5064e0c640b541418412110c10240af857e0b1405740b387c2050410e8223040202140c580b282831b9c221809e815f0f84057828b010a14641ab818b013e02ce0a08139074616dc04385910c1202ca097c4b90ca5009e013803992520df2013c285061a009c01c86e5002a190c033812f1dbe36bc78a8f190dc61ce414f820b117a00344038d751052079423a8f10825f190c0338033098e04bc0ba81e5002e389c715861b1c5e0b6c49841758c86131c00b800d1a9104be00b8e1c807300e403381330c861904097823500a2001c68640398c863c4c3218027098e38a4013803300ce24b409786430c82006c14981751b7a37046dc84dd0c6224c42e3829f0072367a0bac4c7083e09240038d0b1a1e341c26e833d156a24c416b829f07d218c4432412f8c8601a6006800718b901461648096804f009c0128027059204cc0338051046a01a4320812f012e3c82097c03300ce009c16480690c82)) (q (ReplayFast.packedGroup 6 0x3a921b6c41f07920adc15981550c2e13f42a5854906860bcc23786d904ca0214475836b84fa0a0432c434d8c1e181c19bc591108d0cc60aa832d81d204ea193c327032903ae0658155051a1f5c12885b30bc203ac23788850c2e0c9e00a832e8633055402f827914350c3614c80cf063621042a6829b008603ac7f280150666026c082856107690bce0aa86bf0d6a09c414883531082033c2a685090c0a18442d885b905e6240c02f427182aa1f5c12885e10b22183c2d885b30792017c074802d065d06760aa881706ba069c12885e10b2216c42d983c91082286c19082b7043e09c40428627039222520b0c6c102aa1b640ce81608617010c23e409789da05542c581590f5a2a8c04b82fe861313dc730830180263a520a2c84107920c840a2812b1ffe0bf61c182a4858318c41604207840e11d2151c02d11d5042e095815510820f241e98383062a042c09c429582aa1f8c180831b062e033a10dd04f1235067649f819d06ba0acc29e82a4828f0a8c7f240bf8b1a02fa05cc631028e02e209fc76d153d010e0aa82b9008606ec06781bd064a0fac1a987e3052904e609f821b02710bd6760847f1d910ba67d38f0885bb185c39d811a836f0a1404940998132077417781b685b708d423b42858eb20bd435d8fb7130e0a72093c6371fea08cc14281b88173125c1648507080a02e409342d982aa2104067854d0a121814308857905e603a442342d791b2254c39d42a7804a024a112c2a7131d04f60ee82250371019e2c583bb102a04f4256806685830f3421542bb8c7a07bc3e185af0d0a034416742ad8dc6123439c42a78eb20bd41968987210d098e1318e96850b18dc14242a386420c940dd42a18eb20764456889d1fea0734149c879037505461418150851706447334285904608cc44c427f90f627cc8084275809615942c142698026077a131c0271ce2038c779425980261132129c435147210ca014c44d1c2a00a471e4249876e1ea2030c5d500c106460d4847d032107860d4847c83230544757417b8cc21fa41148259069a23ac3f0415182f6054476480131d722414424417b82a23b24333819102f61adc0f0423d80263ae20bdc8491da63b640098eb902a23b243338191119a05ec35c8ed51d9e1db411e8e3d0b26069211ec33f0ad214ea0a8c19102a21adc33281e18026233475c41518322078476c81911da6004c75c823d1d9e0544340827f048f37740018cd4847b1ae446b8848841b113475941e180263ae4330817b047a06960058d6682a31d6c76a839909b224440a4c00519a9011628981490b1205441fe8044832306a423e81659d8218fc76b415b88c603ca06ac84102b6035205ec0bd002600f20adc15b06d505660aa87ad0b161c2a0a2c155002a006c3fa409b820a055450d805f014e026a09ac077014a243409d41318dfe0af42bb84f9036204d406a4105820a0acc08880ce817b02f44d54105927e055436c808504ca058a05ec033121202ce013800f03bd026e11d83c12019025e17486b90b16091c49f815515461f5c3d480850276147405180810106065c0c840918cbe206a024c0e3007b077c013c37d004e0fcc059824902620f5c0488293037e05ec0ba80bd0cc6025c0d781050786026c1bb85bd007a142c2a4820e807b05ec33180490041009e1be80b3049204c41e98091052618ec013817b017a198c04b81af1356051422c803d0a2d051622c8fa909f611e42808063072611c4476869e82430bf4390409181220832062c3b3066102460488730817b18ec0e281b8812302cc048866f04d2190c0a2809102420df405981310c7611e406286b10e5e0e243cc85110e360b4c17e81591e9a000c05e8ca282b314843e34131858218ec1f583bf037a079c3d340c58e7207b43718911083628ac13140918c86059432181450242024411187391ebe02cc32083bb0892000c0ac40918122070c32181210892051405983bb018a3bcc77482851241031612983f30352012c7d18003018a3412048c643028a0484059863b004e06940f785af0f862a6416383e10e260244098831111760df2048c0b30c7616bc16387c307c21c4c195829f03de0eec14488251f063e8c1458091117619047a888b31ca5069600a8643034a048405984490cd205ec1be41599a0a0a14686413187c21c4c111817107ae09f44cf81e100c205640988274850b18ec23c86af0e5e025c1d3829f09b211c483c85f10bc909d623784ab010d098e3708658849b093410e82ad03710936332824d04420e1a126c24d0379081e3b6882b114d081631e82230b5e1f0c19b8203059e1ec403c826083df189c312859c83333ea427484ad0ffe11641c989a1071e029446940bb80a608d4235803d017502ce0cc8249004e02cc318826303da1ce437180530f660b3c1918653007e195a0d2c011129d066608280271212190c0e181d082cb00447974105802a04120a2c643028902fe00b80be82bf00bc02e414581663c4a090c0090c863622059c37d020a009c05986e3056a18c40f786c703b60592082c0270c86074448440c78c62079c0dc827b09a102ce0128121018e048c05940c7824218c40cc40b38166048406382230e71031e0638121016604140378643004e1b8c34182b50f0a057c32181451c9d041640c81048167048401380b30c8610420a2c6431212) (q (ReplayFast.packedGroup 6 0x43406787df06461962055c58d008623ac50d83f505560f2c1eb8a7d0b020624338409b8126006404d8127046a0f5c1fa409b803e0064049858d00e613e427684f309ee010c0aa80e501e60224111823100c60f543f18fef0fbe025a044c8eb096e286a039c04300e6051408583c90fba03c40d886b30e7e037c42083210f7e176c554852e80e701cc420815504463ef409982c503de05c450d82bb10660e02039c841053e0f241908a570086055403988eb14360a8c0768439096e094409d854706561a741c185550fba0f5c09583c3004e0074764842510ae3e2c1448eae80e721041e48321008601cc044801d028a006c24e87f103661efc32b408990820f2419081550112024c0d783eb0fc6025e0e481cc811301cc52b804310820e2c215855504160f2401080e901e209443ee832b0256009c7648da91d3e01ee0fd880f1f060bd4213407394ae010c420838b085616042aa83c902aa006400a8017005a044c02f83cb00c60f5c11d80271d9201c674f825712f23aba031c3670271010e185807101d6010c2c580970dd1010e0aa804306ba069c0ce82510bc22b9c04f821f044e020415783b905ce0212021c071061603ac02181550cbe1f4422f805f00f612c412940438616010c03183d307ba0adc0ab834907da03a40fc404380e20c2c07580bd01ea02ac185804302aa0224128815702760cac1a98585023e077c039810505b23b5414f82b3010a0c6421c809b041623ac05389548137026c0098eb70ea63aea082c155057a210408284ff032e017a08fc155027615e407a80150036047c0678fef01de0c6c436411f84a20d4c0aa813b02ae0acc0428319133e028c2148919010d03be4208b07019d02260aa80ef1082033c2a6808905b2142403b845d00bd02260aa86b50dfe041409b808900b903be15982b7057a047c1e480ef11d6286c03b845d0a12181c2a58549100a04a404283f5036a00bc3128656825303bc475811f07920af450d845d0a1215242a5836a81df047c1e482bd056e010c11d8089063209dc13d85790bc203bc284411f80860adc159815501d21e94076823b01120f5c13b827b0c1604e400a849d0cb103b6074815511d60a8c03b83c31fca0f5c28d40ab82aa15543eb813b06920d4c03180ab11d6286c076845d00ee01cc08282b3057a0214053827d0502047c1e480e902523f9208fc5090a96152432c41059082033c14c854d128d03be32d854b0cb103b605588eb143612dc2aa87d70692018c1a98155027611bc302860f0b720f241988326815701c418580ab01d702f476440ab8aaa02f4044c7d70692010c11d827b04ee0f941a98155027626440448015030a020c0c68fef086e1e7c15e8291051a188c1ed84d081131f5c1a4804304760c6421c83e50416018c1a9832b02aa04ec4c8830b03be01cc044829f057a3b5404d81fb100e22340098eb7039e3aea04dce9b1d4a3a741038e9481130c2c06782d9053203a407687b90b5a0c1a039c6b505220b62031c0710616010c0aa80331d921164031407180e20c2c05e86bb02c901c60398071019e055449f86d905320c6c042407380e22104067854d017a107c185804302aa01cc360816109ee0b7c364830d0656251c09d855504ae0c22039c41f00e201cc17986b5019e1aec3d5831910820fe40aa808900ba09dc3ae4089863221041fc827d0eb901ce038829b06560a6420f819d06320f9442080cf0a9a217405e830b02aa251c077805d1fde037c3df827b002a36a404482570aaa01cc09d40899d363a9474b87971c1501ce20f819d00e2210418683fb0ca901c620f815505660adc05580730db20214038831880e71afc148827080e30f5c055809b083e05540388607021e15442a98073032a267c13b896880e7181c307907d0ec901c604d80cb02aa01c409d8073002a061419740738566026c065841f00e2055409d807301d2055409d87d7065e211c19981050ac101ce3d2901680e310e420f80ab0136032c2aa87af01d617142f085df04a20cac146826f1222107c055819d0136032c18580bd00860a0c0aa811f065e036400d81df084a214c3e4807104ae001466440719b52107c04482f500e201cc1d2817f1d821fdc3fc863f105e237c1718fcf14d909be20f809b015603ac30485b3061602f4021846f020a2552075c5b301e616441e5846301d641fa055c09b01960adc15980bd0616010c0aa86c102c21cfc31086e910661b6407885550b0202141d480f3064e0c64151846304a210e40ef820b06562abc180409b856e0acc0aa83c901361b0427686d9010a0c6405583cb0cda160409d40ab856e0acc0aa809b0d821b640428319079213cc27b830b017a107c021846f015612cc02e82770082255204dc3c9056e0acc20f804302aa06741b6826f002a005c1b0827105220d4c04d8105010a0dcc05383f900ba09dc020436d833a0adc159804302aa140c2dc82f314360c6436c8265047509be1e482b70566107c0aa836d04de0bcc45f837284df0adc159815509fa07dc07984e5031a09c409d83530bba0214051899f04de021a1b9c2bd056e0acc0aa82f30a121b6430b808506e311bc18c436d883e06741e482bd056e010c0aa836d0a120e7c1b8837300c7018c18c823a86e70f240aa83fb08c603cc0c4825102760a341ec80fc86e30c2c010436f8732) (ReplayFast.packedGroup 6 0x1f2c040c60901023ef431e896b06fe19e2040c1df00e600cc021819080fb01cc02183c910820c8403e80e90f4a03b447b8217044e04aa03ec3c910820c840398079006600d4038804302aa094409d836306960d5c0bc80850632087c23188eb054619e415589470e520734145407980fa00d4038807300f209c41a5801b11ee05540fb8043031a01dc2fb8fbd025501f6039801b008601c403c8035003a00cc0aa8015027605e4197807d04460a2a03ec073008600740198a1b07f602bc145407994e20d8c040825080e700d4038815500e601e41e480cf01d61e2c53880950faa0d8c1f087d704a20b0c2bd807d0a12017c30b846e81d701e406783c9006a010c0aa80eb01f205141a58357022a183c2dc85b10a0a286c18c813b0fbe02141918128822b00d403c83c901f205141ab834b019e01c40aa811511d6286c044899f08de021453e82c300fa14240bc813a822b00d403c83c901f205141ab834b019e01c40aa821f0452021416185090c2e05e4237813b022301dc02f40f981d601e41e48073006a01c40aa83c701f208a4072833681f301c403c80cf02aa03ac1e483c7006a01cc1a68509059211f40218a1b011205ec23740eb80f2033c1e48073006a01c40aa801500320984138835701260d3428482c3010a087c0b140938c0a16c44234079806a01c40498079002a0a8c08889a304c203ac138407980e600d4038815500f208a407c878b01ca211c2c88179078e0cba07cc079044e087c01a8071026e03e408a813481f304dc07c8073012601e410f88030f9a00d40388155065e04a409d85b10b22182408f412980e60554197818d0251051603887d704a216c41f8413781f201cc0498079043e200c3e6815506c6139410c8251064204540948840826b05e404283570fad04a603b805f01ea1fcc0798127896a196208fc7cd00e205540bc832f083a032c2d8872b01dd01e6039803502aa23ac50d808901ea11bc53e8079055503e6039803502aa088c0b88a1b01120a8c23780f58c1e16e4197409382aa11f400e869704460a8c1e1407380e6007c049407380e6005c01a807102aa0f2406780f5043e089c11480850586006c1e383390a1103d61e48017006a23ac50d80890b7211bc53e801b0555024e039803500860554086809306c60d2c0428319043e02244cf817b08de16cc196409381d20942039c357035900d60aa866700e600d409d8fd515da17ac24a403580e6199c01a813704120f3c51083b90126097201ac5850af201cc3338071008605541c88035003e005c44f86cf032e1dc4416810f01de03f418b815d059900d603980f50dce088c049802104a20d5c333839101ea1b9c10f808500e6088c04981df065616142aa8071008605540d58111053e03e41e484d9020a2c3402f80a9006a037a082c0590cb6010207ac25106ae0cac33383910b0a15540398071008607fc4758a1b04e611640cb82ab010a006408981ab03d20f2414f81df09b2037e04f80130c860ba4796409f8026026e75a8fa71d4d01ce41d866700e2055400a801b113e01cc214809b04a2027c03c81ff00b9027e4a286e681370204305809e80e701cc09d40718086055403881070b1605643d687d7027600541d7853f00e7020c7ea40718086055403984f309da13e40388015003604d402e805f0136062c0c683cb01be055403984f309da01c409a801500ba007427b822312aa01c404d818b02aa01cc27984ed026a017407a87d7070a087c0428363003a010c00d829506fa1ae439a88da81eb055403984f309da01c409a805f013606341e5818b0102017400e804300360a5400a84f90996132430580f5044608242f6872106fa0a2a07ac04302aa037e055848107d502ae36f875e8137055403984f309da01c409a805f00ba006c00a804304a21dbc09d87af010e07fc1d6853e80e301cc27c84ed09e6010c0aa858d015601c407a809b00be0c6401680a9006200bc06780f307163ffc2c08323085608a43568658813703d403881df0156005c2c6807309da010c02c80df020a064403980ab002e03d427680710b1a016406f809b020b16340218105070a172a082c1550fae04e42c083d307ae0f2c11d409b815601cc2c6807101ea016406f87d309ee13cc04d801700860a540aa822908de182442384cb09921c841be40df89f213b4021815504a204ec1c2858103420f2c06f821f0356032c3d040f580e202ac00b807309f213b4279804302aa23ac151808902be00c406780f30b021ea43eb82ff0706135c166862501e30c8c32b4071815601cc279815500e2286c044815f116d01c604d80271d9202ac2c6807309da13cc021815504460b042aa858101e602a403840ab8136163403984ed09e613dc0218155004202ac07280f30112082c07880271d9208ac11182310582155407a80f704a20cac03d40f781d2061c4ea80ce81eb3a540038cc880f701ec6d440f180e613b427984f702aa026c05580e501e60224010858d09f2010c07880cf1ffe0c5c1ea80f501ee0c8c0ef879f0e3e004c4ac88ca81eb1dec09d40f1808604340748251070a037c075c21f05ed037e1c2855706cd02ae010858d09f213b40218155015608a411a8237045e10ac2c084cb09920f2c02f84e71026037c1ea81870fc607c412880fd07621c843d5865881bf08bc11b8043010a)))) (q (q (ReplayFast.packedGroup 6 0xd41b3804902aa04ec2c78ec90b0e15ec2aa832b002e077c16680850ee20c6413c80f304ae118c07f40378036014c1c5801500a200d4021815500b2094429f84e5006e07dc47b85f7025500de0aa8059027600d400a804304a214fc2bd807100a6017400a8617014a0cbc02f850909560b0c01b808680bb055402c813b006a005402182510a7e15ec272858f00a211f402987f1071603cc02e82650cde0c8c09585490e2d016600a815500b203d40884059831a01c4028847d002a014c3f8815500b20c9c07981f7014a142402f86e10fe6049a02cc05900c6014423e8043002a014c3f8838b02aa185c02e82650cde0c8c0958549022201d6347865880bb014401a804302aa02ac1e088f706e101660c6807100a2010c029838b002a00d40aa842b0b2201dc041805f0fa2065c05583c109fe0b0c13d83c90f7e154c61e4053802a014401a804302aa210406781f500a6141400d8fef0f9a0f941ee823b0c6614d41b38251028a0634228405380360054028803500e2010c0aa80ab046e014c07a89a480a7210401a804302aa017c05280530bee01dc272836704a1014e0aa805f108201c40fa85090b6201dc09d4051806a01c4021815500a2005402987d70276062c0c2853f0422016411583eb06060afc06781f51fe6211428480770b72017a02cc0530fae0554028813b031600d400a8043030a14fc1a7821100e2286c4cf813301ea021415f80ee80a701640288015004e01c402181550aaa014c02e86050c0e161c2f08251065601d450d813308723fe40de829f003a006c7648ed50102090c03c842480eb01742f082510656161c303855500b2014400a8027006a01c40218155041608d4118836707aa007400d8ec9065e3fbc26c829f05923b5403e81fb00ea203203ece9b06de3a7202ec051002a055402e860f0b62006c197407990ae01d67c587c50119017603a8a1b00a20174051805300b201c42c880f303ea0afc0d183ff07d501d6028805d0146014c02c801500e216cc7fc80dd0b220f3440f841280bb014c02c8051002a055402e805f046a16cc03e846e80a7014400a807102aa184430b81f7014a017c00d84ab065e014c28480cf1fe6125a02cc05102aa01d42c2805908a620e202cc0750af2016407982c503e901d602880350086055409d82c100c7020c24f405980a20074021801b052a005401381550af203cc41681f5057e016402f8a1b113e01dc1f5862704a20ec4390816480b3014400e802703ea163c0218071057e0554416801b052a10a402980a300ee021412883b1110e0592029c15500ba014415f83eb031607240434051806a01c4021815500e601d4028805d00be08d4118842b0b66016423780530b0a103c0cb80ef022606bc08283c880b316cc30484530b21014e0aa805100be00d4021807500ba08c421585b3045608d4039846f0b0a065c4168053021e03dc0678251062203f2029c15500a2017401a804300ea08c4010806307aa1f8c7f781af012d014603c805100ea010c01a82c10b66016425b807300e205e4237850b00a60f241518678810303d4285832e80f3014402c8133096e01d4039803500e2010c0aa82d9058a01e400f801900c60f5c058407980a212dc03c80170e0602c203cc05100b21ce4010405180ea009c01a80710086286c18c8235046210ac03c80b109ce18443048617097612c42c880810866007c311809500a2059204ac07300e203bc0d78654811b0a240754079806a010c03a8a1b046210ac18c807300e2055400b8019081e02a40168031005e018c14a83c9019e024c284854b0a8a06cc0bc80790e3e0ec406040798d8601e40b7843280f310bc314407582aa01e403a805f005e025203ac079002e055403a86050b66211a03ac439011a08ac03c8155081e009c00c8ed51b52005c70a8073006a01c407782bf03461f5c12880e70aaa05a4764842510a6215c17a87c910de01d4760893d0952143a04ac08d00f2005c0aa840f00e601c401680310792033c04985090a9606cc32b408d80f2005c0aa88eb1436022415181e9005e029c1e481b90346024c0738ff880f301cc0aa8079012a183c30b8343011a211c2c7846f046a014c4e788ea811b055404a86170686183c03c808d03c623ac33c81b91ff2125424f409580f20554040808d03c6286c04480f30b7216cc1e480ed0275023608682bf019d0206039807102aa0cbc42385b10a120b2424b80cf064a3fba03cc07300e2055430286070b0e04ec0c485eb065e127c284867d01c901ce0aa863d079a01cc03c846900fa181c2c387d702760d6c0c48147019e0afc1f5808502a60efa03ec15500fa17dc07983c9021e035a03ec46300be12ec04e40798c7a0f3420c81db06b61f5c2bd8587082a100c4eb840080e718f41e68035008610ac03986cf0b0a04b2039c1fd008618f41e6803500e209c41b383d708560794304832b0aaa009c0aa8343016210e403c884101ae0b2400f807280f3010c31e83cd006a01c4138836707ae055421581e50c120d0c21c80b1075a1f8c1958555004e141c30e80739d923b5412b84251d363a4c0468ea4806b01c40aa803500e601e403e8503012a094409d836306ae02042c840eb9d5a0de47584095808601cc03e8095031217dc41a8223006602be0c881de812b01e4039803500e205543c5827106ae) (ReplayFast.packedGroup 6 0x540328441087e3b4c3438d6680cb36a4032885b0f7600340678d6707e61ce45058093041602fc74f8e3d08da004475784db1bb9033e0678da900ca216c3dd80111bba1ce426d8a0b04163a7c757846d1c79033e0068da900ca215c43783f303da004406889d1002e125c06788f081a3358c0158dda819f12a476a40cb8dae0932034c6d700d1019e2fa806681831abc45d40b9808e0662058c2f51b5102ae12080b8814f18bc24d40a5925e0da2051c6370279027e0f780d0813b009c764409b803a06da04bcfa908b207541ce409586be0642049c2cb02e902361f283dd047e207a044c02701c6030a041c6431d9102063b682130f6a070203fc6970c62199c09e80d308ee0774329836514260f9a03ec7b300e901ee0eb81b880f3077424988e90ca501de249854f0ca501d600e81bb04b60f54167407183ba187400f829280c708cc41181b880bb049435c88cd0c7a0ad40b98085020213bc0f381b904f6087437e80f304921ea42bf866880a7235c6ee40518006003c66a898d03bd012e4638ddd001e077c463841f01b2009c6ee80030093263466a4043918e0eec35e8477147e07743ce866520ba1ecc4b786a3059e11e435680379426194a01ac4251f06012a018c38b07061daa017c0bd1d5100b61be81648057010c01a802b11d6022401b802d005e033c02e82a304a22284058803107aa01ea018c02f0056033c15188eb02aa01740448043006a00dc12888a10162006c29f402f805a00dc0158089143623ac01a804300ea16cc07985e104a2233c34e83d7005e0a8c03d80b0805f00dc021803500ea00ac044802d143616cc07985e104a21a741eb8051119e0e0c166858508fa0f2428386e108de00bc00a87f303e21c5a017c043006e00ac475802d143601d404485b301e600d42f082510d3a01444678383059a0f2437085850a0e11bc1eb83f5006200bc38b402d806e00ac50d805100e2010c307860703ea01d40bc8459009200b41288063079213fc41e80530e4a0fd2031c02d04a200ac03181f4805b012401b802b03ea23ac02880350086233c1c1869d059a0f5c27f83f5005a0f22024c037005607d403a8051006a010c02482a50792233c1c184ff059901d601b803500861f5c1c1842a809315440fa80cb00e20144021802b006e286c0bc845f054a0e0c107812a806f014423e802b0112286c01b85b30b0e03cc0fa8049002a05544cf82d50b1e01d423780770cb6152c38b407780a2010c0158089143600dc2d9858701e6163c03a846f0cde01240fa82fd025501d602480370b0e00ac04480510086006c2fb82a511ee0d3c09540498056022450d80370b66161c0798051008601242fb83c90216043c47b40498056286c038805108fa00dc2c780490aaa077c04485b30b0e03cc0fa829f00860554237866f021620f402984d907ea004c00b809b065604e201bc155027601743eb834f005600dc03a80510056286c02e80430a0e0fec1fc82cd063e03c202ec02b0112286c4758841019e07d42dc82a301e606340c480b107ca3f9201bc155027600ac01b805d00eb0f24031c32101d901763eb835b069e055409d802b0112286c4758051008616e402e8085059a0a0427f807f01e611bc2f5849e80bb00ac50d85b900e20f9416183f50a12181c392403782aa04ec015807711d500ae01a804300560f4c01b87d706b610aa01bc155008601c401a805108fa082c01b855500ba1784128832b00ea10e403c80631d9101e63988aaf125901d6015805d0bc2094419586070c121554028803507a60f5c11d815507aa01c4021805f00ea01e4067807b005a0d0a03dc015212501e626c829f1ffe178c23e80df03bd01d60aa807480bb055402e860f0c2216c42d980758792017c0168155065e006c1a1405d806e014401a802b07a60f5c11d805d06b61974128818b077a0e7c02986b10ec1014e1ea83d300a201c402182cd01dd00de028803500560f4c1eb823b07aa010c0aa830f08be1f442bc858500be1294258802d01e60f2406784ff1ffd00ae01a804302aa00dc0298139070a0d9c3f2802b087200dc028847d008605540298139070a00d41b380491b520cac1058ec905ea3fac74f402b805600dc038805108fa010c0aa805302720e1401a836700920cac0ef805f06320d0c11d8085005a26bc1e480cf09b2024c14f82c30a12181c4238555013d00ae01b807100a211f4021815500a604e41c2803506ce0124195820b0c22182430b88470aaa00ac3aa858f1d92018c21c805f063212f425d80a904761a641f7832f0c661422031c425155e21547498ae91d35014e01b801700a601d418a806280eb005c028803700e211f401a815500f21fc403d83e5021a0c8c161823b07920e7c1e385090c2e152403a834280f7014400b807900a6062401b804302aa0b340428771063201ec234815a80f706240cb801702aa01ec07983c701d20f2203dc05103be11f4308805d0092232a02ec03500e2010c02e407980a6018e07480ce80bb16442154053802e00d4028847d006e082c021815504a204ec195838506ce15542c7873d0af6161c0248ec900a6033c0fa810d01e6021403d831904c633242318059800e1132029c1550276010c1288385006a0d9c2bd803700a201c402983e5021a0c5c161823b07920e7c194405380a211f40218251070a)) (q (ReplayFast.packedGroup 6 0x6c0098058805f190c00dc04f0072006c0174039809e00e402f8ec1035200cc052405f809e00e4321814880b33abc027c1e10073013c23e822500b2013c23e84490c6a0eec01b81dd08ee18740dd822d00fa00e415f80dd0115016602c804f08fa112431a83bb006e052c52a81dd08ee01c426880b708e6022a02cc01f009f013c01e8ec0809f190c757801387e6004a023c6090689010e3218005801a00140218017802e3352021c0070027190c006801b00260524061401b802e0012009c00d000a004c00d802703863ae2009c013001a009c3188cd5000637744ad802c80271134006c01f000b001423e8013003a003400c822508ee02b4023804300bd011e318879500f1010e0098005050611f40ee800d08ee214430e86310032089408186b90f6600dc11581cb00ea09140dd8143019a13542aa8ee30d52225c0158e48801b001400c800d0c7e34b4001800502060a0c23e8013003a00dc31881dd08ee3cec02180471bce01cc05940478f46294c6fe80730e8500d6046872920ba1ecc4b6905907ae24d2009c013000a11f401b8631003207740228477011a040c0dd87b311162714105829f12da416424b87a304f6031c30e89bb0ca61c4451e84210a55004e002847d006e004c3b98019020608944e280e31375004e002800d003218fc69680011b2d00360068d89000a00d4009801d017601161dd82250089004e79780050032040c002400d801a001423e801300320004679404580a611da01ac47d0009004e00980050506010a009c013006e3bb2009c00501ca001400c80011a1d001605e80051d82004c01a80450cd6197c061800b12a22afc084404583be0384073800b1aca245c76a83bb09e900d601b8e9f0026001401a804501ad00d60098ec1000a0a0c01b80e10e7a00d41dd87ff1daa18f4033827f00da3b4c6b3833d14a60cf4109876d01022834027827714ca260a01acd67001a1132009c005020e3b6401a8065002601640ef40138026011c75c406580ca21240ef4065806a00140838ed900b30ab40734035800a01640328021006a272a032c0211d8200dc0358ec104b2001431780b880b300147608cd5008e016201ac63d0171001605e8ec1006a190c00280490c5e00b4061895b1091012622680130185001676480050092012e226802d19aa01941568ed88093001402440358c86039a002c035000a009c07340358106037c00280270006000402c863d0096024c6ee8ed90dde028421c8034800b00dc002806a81cf00dc74f40e581c611f2070c1071db1037e070894d01c2037c71040e383ba18c43d140438c7a010a06fc0df044a123a070c2391c29037e714864308fa385206ec47309a102ce05084f7024a1ef419740af83ba18ec46481810a922aa204ac0bd1d65021605e84a280ff009c0ef8033136500de018802703be00c44d98033006e02cc0184037921200c6018807f0246021406e803700fe021406e822100621a5c06f809481470bbc14e4085806202141b2807e810b037c05780a3006201fc34b81bd103e0e0c0428351059d037e018807f0d2e22b405780df01c2038c042824f0c39038e057859b00fd013602683b10bfe135a070c31110e1037e018807f01ba088c00c80a312ad00fe08d803f0ca50376057807f006206e40e3820281b30bac17c8084819f1ea429088b8819712e435640af8c6201fa051c03100fe1a4403f82bf058a0b24018807f0d2e0256042824f014611dc30e82fb00a501fe23e803080a700dc31881dd09a200fc16e8a2a80a3185c39d40378c6200dc509803f023500c6018805300a2167c76c405180623b04029809500a21134006802d1ace1a1c0ba405180a201fc1cd8ec8812b025466a405380a60a2a04ac0530046000c0578ddd00621704055896080a7014c018802500d309a410640538062009402881df000a014a018c03100a30144767403180d2112c0188223019d00c604a8e3d00d2112c76a80950196033c0f7817100fe02c4764887f03a6144442b886f099a2ac426c8eb90c7a25ac8088335042e22243e18031005a118c298864f01e60a5c3cd8718819f01fc76480cf01ae359c08e80d380023352067c0951c79032e0698e3d1d8201fc76480d70c7a404400d8123103e0a7c06580ce81af027c6b340d380fe3b240b88e3d01a63ae42708ed281a705c4760807f1d9218f400d90110dae0a7c067ced91da638541cc851509b21e4443e4095812a000406780691cce05ac66a40cf812a027e006820c812b359c76a809309be01a4760807f1d92025473382230b9e3b6404f824b1b51027e05a80151395025604980b500d2112c04f82048127359c0158ddc80a70d7c0298ed880d3001400980951db20834029c07f1d920e6c66a40519d82014c0288eaf089a27440498007001a18c466a80691acd014e028802d089a2744009892903bd0146067807f0d8200b4070805100a5033e01680cf0d72014a067c02d05161ae41ba80b507763b5431e8fd902e63b647698eaf09b21db41548255067e38f410280091acd02fe0a0802c80ff01fc05f403783b200da03fc07f08f902fe067844b002602fc10686670c5e3ee401640cf817e18c40b6802c817f3abc04980bf041a05ac04980bf041a199c31e859d19aa00046b340bf8126199c349800d1acd024e0a8844a80cb01940038cd480cb) (q (ReplayFast.packedGroup 6 0x366200dc47d19c234b407182cb1a5d005667680011aed004e0058411000a002c0098d1f00023642009c0330062002c006847d003e1a4414f82b9058a11dc82c861d05a6006c31e81dd12da09ec3298493082e005438786fd0416045c0098025000235dc6a580e30842294c28a8d991aa20cac010860c804b11f423b820b003e1a4408b82b9053e077431e8ca719da1454071842114a618346978cb3065600861ca821b0ec5006e67080011ae5005623e863d006600c482e82b90069004e31e80330062141c120894a801b00cc069800b0066359a005c00b08fa00ac0198e3d0016077c23e8033001a3b245558148801b001400581df08fa00cc767811d0291002e0158033006218f41e684790902112414b801b0c0a002c00e869108ee02b4164887b001a014c0ee86050c7a0bec3cd861d130e0ee401f825f00261adc3b1828f0e41004e002866900de28fc38485ee801b3ea406682148017001431e801b0c0e181424083cd052e112423c802b006600c405a80ab1daa05ac13f80151db200b42d1879b0016145c04b8fa91c7a189c26c801300420e4c3be87190e46193c394905d04160a7c36888a9114e3e8c4058a6b0076003200dc479033e17dc4444015805a09b40b584810c7a0f3414b844908f200ac35b8799014e005419a82171112067c009832f00b6015c39480210c9e063c81b80c5019100560198e3d1d92136400a80b1120e00147674015800a1adc3cc85f7002602ac281827f09b200cc07d816b1daa1204018818f003609ac2ed876306563fdc18985e5010e1c8c00a829f0da2223c45488b51d55006e002818f0d6e1e64009803301f602ac76a80310e4240dc1698ff707661c8c3b185dd010e005414f86d1115222ac7c18fa3104e22cc1438eaa802b00cc018901100aa3fba009c5270241002e002803100da3b2403786010016004c71a8e9d067e04fa009c005067a09d454f876d1d99002e002860100de00c4749803100da002c54f876d1d5900360028de300663a6a005c33d068238da004c63103ba28fc0bb85a0800b001400690870d92006c016800d000a002483f86c1019e002c3168984801700343608005019e421c004835520fe116c364800b0c5e24544c0873500ba0b42005c00d001600240448005210e0d54360845b0026080406b40138092002a004c009006e004c334800d0d8223340048037002619a400686c1001628fc321800b047a030a009c00b0c86003400280091da6009476a80e10e7a1db401685c90016001400690870d82038439e804d00123b4c0128ed5017e00b43bf85110e361ccc06780371d3e0cac36488a5114e210c40588c109820de46b38555068e065c3748eb90862046423d84090816103466a8015092a0b84054892900250096002800d210e041c060802c801b00940058043001a0064757400d801a002c0218cec801b0094005804300123abc23e8045000e3c2a002c0050016003402180251d5d00160128004802701840204005801a002c00280c3002608f2012c6430015004e005864300160014061800d0c5e24544244005801a18c4002801303d625f4012805d0059009600680250009004e3188005001a004c4be82b504020096178802c8027003401380d6800b009c006800500150036006847d0012004c012822505da077431882fb077e002c0218182802711f4004814f0026232426780ae8027002c02184af001b026c009400b8072002c017800d001500e600580390136003201cc00b001200941dd800b001211f401c8047145611da023c1dd003218c403b4039801600e423e804f063a011c1eb801f0609011e005847d009e002401280470095013e0ee8631025e046a025c00b08fa077400488450049011e35982c70dc2036402384d2804b11f40ee863100a601ec1f1831709a2009402886ac8073002c009c2e5002611f2012c4d10196195a009c0090c6200640ee802509a20b5c029811b0e5212e4009402fa10e1b2400dc47d0562261a009c5430839002e05e8ec08013006c005801300120074153401b8012004c01781308017004c004802500120eec0424009802602f401c809b00161b0400486890479002600980390136002c0d48085002602f401c809b00123774001886719a9002e01c8013001202f404d801b018618dc3f78687048d00260258009003600dc005806a8097004c01c809b017a359a004c0130072026c05e8d67007218dc00987ef017a026c0048ddc8073004c360802d0c5611f43ac81dd147e11dc33f84d0803702f400d402f80261e7401b86ff057a21b427c83ab01a9006e0098ec1013600e400d802f06b1006e00d8ec080733b0401c801301361b0420f80590c6e262404c83a10892012c00f804e80733b0401c801b8036107c009809b0d8218ac00f862900b21d644c4809903ba013c268867f0e51016623e8ec0809f004c3ce81f2807300e423e404b86a6028a01cc0130d82064c31b89890eb2007400f808f02ce1b64031402f8122004a00dcf430cbe078400981df0d8228fa009c01b005e004c0138ec0802709a4017801b00260252017c01b001b0034789401b805e0034017801b002600e4061809d004e013c07380070095013e0138eb88073077c013865f0c7e29ec35c8ed6805f02f4757847d05b605f40098f0a8037190c0d4847d000b00147574013805e) (ReplayFast.packedGroup 4 0x280190002000c0e840018002000c6f94005800a0004484800f007a00167608003800a000c003864300023772003c007000a008c0008896800f190c018847d00160a1400481dd003e18c4000905d003a001a005c001000a000c0a6400988fa077400f81cb05da0bec34882c711de11da003c7b30d460b3c1ea825b05410016003864319aa001c3218001000a00446ee4005800e00243218001000a3ae4133897301b611ac2784009805a001e31f847d0032001c1428d2c800f0064321803119c211f400c80070c7e038c0058d2d08fa11dc0ee80010ee61adc0e28008801700646974007803233b2000c007002a004c006800b1afa000467d4013800e0034081802b0026002c7244013800e11f423b820b0d220a7c0df80310016004c2108ee3000e00560068102802700340038103000e11f434882b900163c2a006c019000f001c0138014800f001c005809e800f002c75c800d1d5e00140738013016a001c0688e3b0676066c50040079ace001c760800b0056005c014401580fe004e0058068801b00b403f800d001624a44aa400d80fe002c26d80688017004c006800b006600640d281de802705ac006c00b006600c4006847d0d220ae400984110c7e005423e801b0002365c6b982cb01c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36322 : (runProg 6 (evenMask 217) (s36322,get4 s36322 0) p36322).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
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
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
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
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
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
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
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
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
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
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 57] [15] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [63] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 58] [15] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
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
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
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
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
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
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h2 h5 h9 h50 h51 h55 h57 h67 h99 h116 h119
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u3 := (R u2 (R u1 Z3 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have good : Claims4 f s36322 := ⟨⟨⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z3512,(R u2 (R u1 Z36 1) 2),(R u2 (R u1 Z36 1) 2)⟩,⟨Z1077,Z5430,Z1077,Z1077⟩,⟨(R (R Z1761 u66 66) u97 97),Z6524,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u48 Z2468 48),(R Z7298 u99 99),(R u48 Z2468 48),(R u48 Z2468 48)⟩⟩,⟨⟨(R u67 Z343 67),Z3759,(R u67 Z343 67),(R u67 Z343 67)⟩,⟨(R u96 Z1247 96),Z5706,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z1992,Z6743,Z1992,Z1992⟩,⟨Z2768,(R Z7534 u99 99),Z2768,Z2768⟩⟩,⟨⟨Z567,Z4843,Z567,Z567⟩,⟨Z1407,Z5956,Z1407,Z1407⟩,⟨Z2179,Z6847,Z2179,Z2179⟩,⟨Z3009,(R (R Z7683 u55 55) u119 119),Z3009,Z3009⟩⟩,⟨⟨Z748,Z5145,Z748,Z748⟩,⟨(R u32 Z1535 32),Z6184,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2334,Z7000,Z2334,Z2334⟩,Z3189⟩⟩,⟨⟨⟨(R (R u67 Z139 67) u99 99),Z3557,(R (R u67 Z139 67) u99 99),(R (R u67 Z139 67) u99 99)⟩,⟨Z1126,Z5504,Z1126,Z1126⟩,⟨Z1873,(R Z6592 u99 99),Z1873,Z1873⟩,⟨(R u112 Z2487 112),(R (R Z7358 u55 55) u119 119),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z380,Z3832,Z380,Z380⟩,⟨Z1311,Z5746,Z1311,Z1311⟩,⟨(R u48 Z2044 48),Z6769,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2785,Z7575,Z2785,Z2785⟩⟩,⟨⟨Z621,Z4931,Z621,Z621⟩,⟨(R u96 Z1451 96),Z6018,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2227,Z6866,Z2227,Z2227⟩,⟨(R Z3051 u115 115),Z7716,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5191,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1578 32),Z6252,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2351 48),Z7082,(R u48 Z2351 48),(R u48 Z2351 48)⟩,(R Z3262 u119 119)⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3620,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1146,Z5597,Z1146,Z1146⟩,⟨Z1931,(R (R Z6692 u55 55) u119 119),Z1931,Z1931⟩,⟨(R u51 (R u49 Z2590 49) 51),(R Z7425 u99 99),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩⟩,⟨⟨Z475,Z3869,Z475,Z475⟩,⟨Z1348,Z5825,Z1348,Z1348⟩,⟨Z2084,(R (R Z6802 u55 55) u119 119),Z2084,Z2084⟩,⟨(R u113 Z2939 113),(R (R (R Z7601 u55 55) u99 99) u119 119),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5063,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨Z1486,Z6062,Z1486,Z1486⟩,⟨(R u112 Z2269 112),Z6907,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3109,(R Z7771 u99 99),Z3109,Z3109⟩⟩,⟨⟨(R u51 Z954 51),Z5258,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨(R u32 Z1628 32),(R (R Z6336 u55 55) u119 119),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2389 112),(R Z7144 u99 99),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3335⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3677,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u32 Z1209 32),Z5661,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1962,Z6724,Z1962,Z1962⟩,⟨(R u113 Z2714 113),Z7489,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z531,Z3886,Z531,Z531⟩,⟨Z1383,Z5862,Z1383,Z1383⟩,⟨Z2156,(R (R Z6825 u55 55) u119 119),Z2156,Z2156⟩,⟨Z2988,(R Z7643 u99 99),Z2988,Z2988⟩⟩,⟨⟨Z719,Z5107,Z719,Z719⟩,⟨Z1511,Z6118,Z1511,Z1511⟩,⟨Z2310,Z6963,Z2310,Z2310⟩,⟨Z3153,(R Z7794 u99 99),Z3153,Z3153⟩⟩,⟨⟨(R u116 Z1024 116),Z5298,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R u96 Z1650 96),Z6432,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2431 112),(R Z7229 u99 99),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z3519,(R u2 (R u1 Z40 1) 2),(R u2 (R u1 Z40 1) 2)⟩,⟨(R (R Z1094 u69 69) u81 81),Z5460,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨(R (R Z1787 u3 3) u33 33),Z6538,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2474 112),(R (R Z7316 u55 55) u119 119),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z353,Z3763,Z353,Z353⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5721,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2007,Z6751,Z2007,Z2007⟩,⟨Z2773,(R (R Z7548 u55 55) u119 119),Z2773,Z2773⟩⟩,⟨⟨Z591,Z4863,Z591,Z591⟩,⟨(R u32 Z1419 32),Z5974,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2183,(R (R (R Z6852 u55 55) u99 99) u119 119),Z2183,Z2183⟩,⟨Z3028,(R Z7688 u99 99),Z3028,Z3028⟩⟩,⟨⟨Z763,Z5160,Z763,Z763⟩,⟨(R u96 Z1549 96),(R Z6200 u99 99),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2338,(R (R (R Z7005 u55 55) u99 99) u119 119),Z2338,Z2338⟩,Z3208⟩⟩,⟨⟨⟨Z159,Z3564,Z159,Z159⟩,⟨Z1131,Z5508,Z1131,Z1131⟩,⟨Z1899,Z6612,Z1899,Z1899⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R (R Z7366 u55 55) u99 99) u119 119),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩⟩,⟨⟨Z392,Z3848,Z392,Z392⟩,⟨Z1317,Z5750,Z1317,Z1317⟩,⟨(R u48 Z2050 48),Z6776,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z2865 u52 52) u55 55),(R Z7579 u99 99),(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5028,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1458 96),Z6026,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2236 u99 99),Z6876,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3075,Z7732,Z3075,Z3075⟩⟩,⟨⟨Z883,Z5211,Z883,Z883⟩,⟨(R u32 Z1582 32),Z6276,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2361 48),(R (R Z7103 u55 55) u119 119),(R u48 Z2361 48),(R u48 Z2361 48)⟩,(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨⟨Z261,Z3654,Z261,Z261⟩,⟨Z1160,Z5617,Z1160,Z1160⟩,⟨Z1946,Z6704,Z1946,Z1946⟩,⟨(R u116 Z2671 116),(R (R Z7449 u55 55) u119 119),(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨Z498,Z3873,Z498,Z498⟩,⟨Z1353,Z5831,Z1353,Z1353⟩,⟨Z2110,Z6806,Z2110,Z2110⟩,⟨Z2959,(R (R Z7608 u55 55) u119 119),Z2959,Z2959⟩⟩,⟨⟨Z678,Z5067,Z678,Z678⟩,⟨Z1498,Z6076,Z1498,Z1498⟩,⟨(R u112 Z2279 112),(R Z6923 u99 99),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7775 u99 99),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R u67 Z970 67),Z5262,(R u67 Z970 67),(R u67 Z970 67)⟩,⟨(R u32 Z1636 32),Z6362,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2403 48),Z7175,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3384⟩⟩,⟨⟨⟨Z308,Z3697,Z308,Z308⟩,⟨(R u32 Z1218 32),Z5681,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1968,Z6729,Z1968,Z1968⟩,⟨(R Z2731 u119 119),Z7498,(R Z2731 u119 119),(R Z2731 u119 119)⟩⟩,⟨⟨(R u67 Z543 67),Z4757,(R u67 Z543 67),(R u67 Z543 67)⟩,⟨Z1390,Z5870,Z1390,Z1390⟩,⟨Z2164,Z6831,Z2164,Z2164⟩,⟨Z2992,(R Z7653 u99 99),Z2992,Z2992⟩⟩,⟨⟨Z724,Z5127,Z724,Z724⟩,⟨Z1515,(R (R Z6154 u55 55) u119 119),Z1515,Z1515⟩,⟨Z2314,Z6968,Z2314,Z2314⟩,⟨Z3157,Z7801,Z3157,Z3157⟩⟩,⟨⟨Z1029,Z5306,Z1029,Z1029⟩,⟨(R u96 Z1654 96),Z6442,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2435 112),(R (R Z7244 u55 55) u119 119),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z44 1) 2),Z3525,(R u2 (R u1 Z44 1) 2),(R u2 (R u1 Z44 1) 2)⟩,⟨Z1102,Z5473,Z1102,Z1102⟩,⟨(R Z1844 u52 52),Z6560,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u112 Z2478 112),Z7325,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z359,Z3817,Z359,Z359⟩,⟨Z1287,Z5730,Z1287,Z1287⟩,⟨(R (R Z2026 u99 99) u119 119),Z6757,(R (R Z2026 u99 99) u119 119),(R (R Z2026 u99 99) u119 119)⟩,⟨Z2777,(R (R Z7563 u55 55) u119 119),Z2777,Z2777⟩⟩,⟨⟨Z605,Z4900,Z605,Z605⟩,⟨(R u32 Z1430 32),Z5990,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2189,Z6856,Z2189,Z2189⟩,⟨Z3035,(R Z7700 u99 99),Z3035,Z3035⟩⟩,⟨⟨Z773,Z5177,Z773,Z773⟩,⟨(R u96 Z1559 96),Z6224,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2342,(R (R Z7018 u55 55) u119 119),Z2342,Z2342⟩,Z3234⟩⟩,⟨⟨⟨(R u67 Z174 67),Z3589,(R u67 Z174 67),(R u67 Z174 67)⟩,⟨Z1138,Z5557,Z1138,Z1138⟩,⟨(R (R Z1919 u69 69) u97 97),Z6636,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u116 (R u113 Z2552 113) 116),(R (R Z7393 u55 55) u119 119),(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩⟩,⟨⟨Z404,Z3859,Z404,Z404⟩,⟨Z1335,Z5795,Z1335,Z1335⟩,⟨(R u112 Z2065 112),Z6786,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u113 Z2924 113),Z7587,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z647,Z5054,Z647,Z647⟩,⟨Z1476,Z6036,Z1476,Z1476⟩,⟨(R u48 Z2243 48),Z6881,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3081,(R Z7738 u99 99),Z3081,Z3081⟩⟩,⟨⟨Z922,Z5234,Z922,Z922⟩,⟨(R u96 Z1602 96),Z6284,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2375 112),(R (R Z7124 u55 55) u119 119),(R u112 Z2375 112),(R u112 Z2375 112)⟩,(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨⟨(R u2 Z266 2),Z3661,(R u2 Z266 2),(R u2 Z266 2)⟩,⟨Z1186,Z5631,Z1186,Z1186⟩,⟨Z1953,Z6715,Z1953,Z1953⟩,⟨(R u116 (R Z2675 u115 115) 116),(R Z7458 u99 99),(R u116 (R Z2675 u115 115) 116),(R u116 (R Z2675 u115 115) 116)⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z3877,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨Z1359,Z5842,Z1359,Z1359⟩,⟨(R (R Z2131 u73 73) u97 97),Z6811,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R (R Z2970 u50 50) u57 57),Z7617,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z695,Z5071,Z695,Z695⟩,⟨Z1503,Z6092,Z1503,Z1503⟩,⟨(R u112 Z2286 112),(R (R Z6942 u55 55) u119 119),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3139,(R Z7780 u99 99),Z3139,Z3139⟩⟩,⟨⟨Z992,Z5266,Z992,Z992⟩,⟨(R u32 Z1642 32),Z6384,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2407 48),(R (R Z7211 u55 55) u119 119),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3395⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z3704,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u96 Z1232 96),Z5693,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1972,Z6733,Z1972,Z1972⟩,⟨Z2750,(R Z7503 u99 99),Z2750,Z2750⟩⟩,⟨⟨(R u67 Z547 67),Z4779,(R u67 Z547 67),(R u67 Z547 67)⟩,⟨Z1399,Z5879,Z1399,Z1399⟩,⟨Z2168,Z6837,Z2168,Z2168⟩,⟨Z2996,(R Z7658 u99 99),Z2996,Z2996⟩⟩,⟨⟨Z738,Z5137,Z738,Z738⟩,⟨(R u32 Z1520 32),Z6168,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2319,(R Z6973 u99 99),Z2319,Z2319⟩,⟨Z3175,Z7825,Z3175,Z3175⟩⟩,⟨⟨Z1036,Z5312,Z1036,Z1036⟩,⟨(R u96 Z1658 96),Z6462,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2456 48),(R Z7260 u99 99),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z3533,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,⟨Z1119,Z5492,Z1119,Z1119⟩,⟨Z1859,(R (R (R Z6588 u55 55) u99 99) u119 119),Z1859,Z1859⟩,⟨(R u112 Z2482 112),Z7331,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z374,Z3828,Z374,Z374⟩,⟨(R (R Z1304 u73 73) u81 81),Z5737,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R u48 Z2032 48),Z6764,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2781,Z7570,Z2781,Z2781⟩⟩,⟨⟨Z614,Z4910,Z614,Z614⟩,⟨(R u96 Z1444 96),Z6004,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2208,Z6861,Z2208,Z2208⟩,⟨(R Z3046 u115 115),(R Z7704 u99 99),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5184,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1574 32),Z6240,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2346,(R (R Z7033 u55 55) u119 119),Z2346,Z2346⟩,Z3250⟩⟩,⟨⟨⟨Z184,Z3616,Z184,Z184⟩,⟨Z1142,Z5583,Z1142,Z1142⟩,⟨Z1924,(R (R Z6676 u55 55) u119 119),Z1924,Z1924⟩,⟨(R u113 Z2556 113),Z7415,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z471,Z3863,Z471,Z471⟩,⟨Z1341,Z5813,Z1341,Z1341⟩,⟨(R u112 Z2073 112),Z6796,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u113 Z2933 113),(R (R Z7593 u55 55) u119 119),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5058,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨Z1482,Z6050,Z1482,Z1482⟩,⟨(R u48 Z2255 48),(R Z6892 u99 99),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u116 Z3093 116),(R (R Z7750 u55 55) u119 119),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5247,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R u96 Z1606 96),Z6308,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2385 112),(R Z7140 u99 99),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3326⟩⟩,⟨⟨⟨Z289,Z3668,Z289,Z289⟩,⟨(R Z1197 u119 119),Z5649,(R Z1197 u119 119),(R Z1197 u119 119)⟩,⟨Z1957,Z6719,Z1957,Z1957⟩,⟨(R u116 (R Z2679 u115 115) 116),(R (R Z7470 u55 55) u119 119),(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩⟩,⟨⟨Z512,Z3881,Z512,Z512⟩,⟨Z1374,Z5857,Z1374,Z1374⟩,⟨Z2136,Z6816,Z2136,Z2136⟩,⟨Z2982,(R (R Z7629 u55 55) u119 119),Z2982,Z2982⟩⟩,⟨⟨Z706,Z5091,Z706,Z706⟩,⟨Z1507,Z6102,Z1507,Z1507⟩,⟨Z2305,(R (R Z6955 u55 55) u119 119),Z2305,Z2305⟩,⟨Z3147,(R Z7790 u99 99),Z3147,Z3147⟩⟩,⟨⟨Z1017,Z5284,Z1017,Z1017⟩,⟨(R u96 Z1646 96),Z6404,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2411 48),Z7219,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3433⟩⟩,⟨⟨⟨(R u67 Z332 67),Z3715,(R u67 Z332 67),(R u67 Z332 67)⟩,⟨(R u96 Z1241 96),Z5700,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1976,Z6738,Z1976,Z1976⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z7522 u99 99),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z557,Z4812,Z557,Z557⟩,⟨Z1403,Z5942,Z1403,Z1403⟩,⟨Z2172,Z6843,Z2172,Z2172⟩,⟨(R u51 Z3004 51),(R (R Z7669 u55 55) u119 119),(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨Z742,Z5141,Z742,Z742⟩,⟨(R u32 Z1531 32),Z6176,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2330,(R Z6992 u99 99),Z2330,Z2330⟩,⟨Z3180,(R (R Z7850 u55 55) u119 119),Z3180,Z3180⟩⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5389,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1749,Z6490,Z1749,Z1749⟩,⟨(R u48 Z2462 48),(R Z7264 u99 99),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),Z3514,(R u2 (R u1 Z37 1) 2),(R u2 (R u1 Z37 1) 2)⟩,⟨(R (R Z1089 u69 69) u81 81),Z5453,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨(R (R Z1762 u66 66) u97 97),Z6528,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u48 Z2471 48),Z7307,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨(R u67 Z344 67),Z3760,(R u67 Z344 67),(R u67 Z344 67)⟩,⟨Z1254,Z5707,Z1254,Z1254⟩,⟨(R Z1998 u55 55),(R (R Z6744 u55 55) u119 119),(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨Z2769,(R (R (R Z7535 u55 55) u99 99) u119 119),Z2769,Z2769⟩⟩,⟨⟨Z586,Z4848,Z586,Z586⟩,⟨Z1408,Z5958,Z1408,Z1408⟩,⟨Z2180,(R Z6848 u99 99),Z2180,Z2180⟩,⟨(R u51 Z3017 51),(R (R Z7684 u55 55) u119 119),(R u51 Z3017 51),(R u51 Z3017 51)⟩⟩,⟨⟨Z749,Z5146,Z749,Z749⟩,⟨(R u96 Z1546 96),Z6190,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2335,(R Z7001 u99 99),Z2335,Z2335⟩,Z3191⟩⟩,⟨⟨⟨Z141,Z3559,Z141,Z141⟩,⟨Z1127,Z5505,Z1127,Z1127⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z6593 u99 99),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2507 113),(R Z7362 u99 99),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z382,Z3842,Z382,Z382⟩,⟨Z1314,Z5747,Z1314,Z1314⟩,⟨(R u48 Z2045 48),(R Z6770 u99 99),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2786,Z7576,Z2786,Z2786⟩⟩,⟨⟨Z622,Z4932,Z622,Z622⟩,⟨(R u96 Z1452 96),Z6020,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2228,Z6867,Z2228,Z2228⟩,⟨Z3052,Z7725,Z3052,Z3052⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5197,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1579 32),(R Z6260 u99 99),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2352 48),Z7085,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3264⟩⟩,⟨⟨⟨Z247,Z3644,Z247,Z247⟩,⟨Z1147,Z5601,Z1147,Z1147⟩,⟨Z1934,(R (R Z6696 u55 55) u119 119),Z1934,Z1934⟩,⟨(R u51 (R u49 Z2591 49) 51),(R (R Z7430 u55 55) u119 119),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩⟩,⟨⟨(R u2 Z476 2),Z3870,(R u2 Z476 2),(R u2 Z476 2)⟩,⟨Z1349,Z5826,Z1349,Z1349⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6803,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2942,(R Z7602 u99 99),Z2942,Z2942⟩⟩,⟨⟨Z671,Z5064,Z671,Z671⟩,⟨Z1487,(R Z6066 u99 99),Z1487,Z1487⟩,⟨(R u112 Z2273 112),(R Z6908 u99 99),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3115,(R (R (R Z7772 u55 55) u99 99) u119 119),Z3115,Z3115⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5259,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R u32 Z1629 32),Z6340,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2390 112),Z7147,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3337⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3679,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u32 Z1210 32),Z5662,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1963,Z6726,Z1963,Z1963⟩,⟨(R u113 Z2724 113),Z7491,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4745,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨Z1386,Z5864,Z1386,Z1386⟩,⟨Z2158,Z6827,Z2158,Z2158⟩,⟨Z2989,(R (R Z7648 u55 55) u119 119),Z2989,Z2989⟩⟩,⟨⟨Z720,Z5110,Z720,Z720⟩,⟨Z1512,Z6130,Z1512,Z1512⟩,⟨Z2311,Z6964,Z2311,Z2311⟩,⟨Z3154,(R Z7795 u99 99),Z3154,Z3154⟩⟩,⟨⟨(R u116 Z1025 116),Z5303,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u96 Z1651 96),(R (R Z6434 u55 55) u119 119),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2432 112),Z7231,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z3521,(R u2 (R u1 Z41 1) 2),(R u2 (R u1 Z41 1) 2)⟩,⟨Z1095,Z5461,Z1095,Z1095⟩,⟨Z1818,Z6552,Z1818,Z1818⟩,⟨(R u112 Z2475 112),Z7320,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z354,Z3764,Z354,Z354⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5723,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2018,Z6754,Z2018,Z2018⟩,⟨Z2774,(R (R Z7557 u55 55) u119 119),Z2774,Z2774⟩⟩,⟨⟨Z593,Z4875,Z593,Z593⟩,⟨(R u32 Z1420 32),Z5978,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2184,(R Z6853 u99 99),Z2184,Z2184⟩,⟨Z3029,(R (R Z7693 u55 55) u119 119),Z3029,Z3029⟩⟩,⟨⟨Z764,Z5164,Z764,Z764⟩,⟨(R u96 Z1556 96),Z6202,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2339,(R Z7006 u99 99),Z2339,Z2339⟩,Z3210⟩⟩,⟨⟨⟨Z161,Z3566,Z161,Z161⟩,⟨Z1133,Z5520,Z1133,Z1133⟩,⟨Z1900,(R (R Z6614 u55 55) u119 119),Z1900,Z1900⟩,⟨(R u116 (R u113 Z2549 113) 116),(R Z7367 u99 99),(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩⟩,⟨⟨Z395,Z3849,Z395,Z395⟩,⟨Z1329,Z5751,Z1329,Z1329⟩,⟨(R u112 Z2058 112),Z6783,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2866 u52 52),Z7581,(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5030,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨Z1466,Z6030,Z1466,Z1466⟩,⟨(R Z2237 u99 99),(R (R Z6878 u55 55) u119 119),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R Z3077 u52 52),(R Z7733 u99 99),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨(R u2 Z897 2),Z5217,(R u2 Z897 2),(R u2 Z897 2)⟩,⟨(R u96 Z1599 96),(R (R Z6278 u55 55) u119 119),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2362 48),Z7104,(R u48 Z2362 48),(R u48 Z2362 48)⟩,(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨⟨Z262,Z3656,Z262,Z262⟩,⟨Z1175,Z5623,Z1175,Z1175⟩,⟨Z1948,Z6708,Z1948,Z1948⟩,⟨(R u116 Z2672 116),(R Z7453 u99 99),(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨Z501,Z3874,Z501,Z501⟩,⟨Z1354,Z5834,Z1354,Z1354⟩,⟨Z2115,Z6808,Z2115,Z2115⟩,⟨Z2962,Z7611,Z2962,Z2962⟩⟩,⟨⟨Z679,Z5068,Z679,Z679⟩,⟨Z1500,Z6084,Z1500,Z1500⟩,⟨(R u112 Z2280 112),(R (R Z6928 u55 55) u119 119),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7777 u99 99),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R u67 Z979 67),Z5263,(R u67 Z979 67),(R u67 Z979 67)⟩,⟨(R u32 Z1638 32),(R Z6366 u99 99),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2404 48),(R Z7193 u99 99),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3392⟩⟩,⟨⟨⟨Z309,Z3699,Z309,Z309⟩,⟨(R u32 Z1219 32),Z5684,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1969,Z6730,Z1969,Z1969⟩,⟨Z2734,Z7499,Z2734,Z2734⟩⟩,⟨⟨Z544,Z4763,Z544,Z544⟩,⟨Z1394,Z5871,Z1394,Z1394⟩,⟨Z2165,Z6832,Z2165,Z2165⟩,⟨Z2993,(R Z7655 u99 99),Z2993,Z2993⟩⟩,⟨⟨Z735,Z5129,Z735,Z735⟩,⟨Z1516,(R (R Z6156 u55 55) u119 119),Z1516,Z1516⟩,⟨Z2315,Z6969,Z2315,Z2315⟩,⟨Z3158,(R (R Z7813 u55 55) u119 119),Z3158,Z3158⟩⟩,⟨⟨(R u116 Z1030 116),Z5309,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u96 Z1655 96),Z6444,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2436 112),(R Z7248 u99 99),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z3527,(R u2 (R u1 Z45 1) 2),(R u2 (R u1 Z45 1) 2)⟩,⟨Z1105,Z5479,Z1105,Z1105⟩,⟨(R u116 Z1856 116),(R Z6570 u99 99),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u112 Z2479 112),Z7327,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z360,Z3823,Z360,Z360⟩,⟨Z1293,Z5731,Z1293,Z1293⟩,⟨(R Z2027 u119 119),Z6759,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z2778,Z7567,Z2778,Z2778⟩⟩,⟨⟨Z606,Z4902,Z606,Z606⟩,⟨(R u32 Z1431 32),(R Z5994 u99 99),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2203,Z6858,Z2203,Z2203⟩,⟨Z3037,(R (R (R Z7701 u55 55) u99 99) u119 119),Z3037,Z3037⟩⟩,⟨⟨Z774,Z5178,Z774,Z774⟩,⟨(R u96 Z1560 96),Z6226,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2343,Z7019,Z2343,Z2343⟩,(R Z3235 u55 55)⟩⟩,⟨⟨⟨(R u67 Z175 67),Z3613,(R u67 Z175 67),(R u67 Z175 67)⟩,⟨Z1139,Z5558,Z1139,Z1139⟩,⟨(R (R Z1920 u69 69) u97 97),(R (R Z6640 u55 55) u119 119),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u113 Z2553 113),(R (R Z7407 u55 55) u119 119),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z405,Z3860,Z405,Z405⟩,⟨Z1336,Z5801,Z1336,Z1336⟩,⟨(R u112 Z2067 112),(R (R Z6789 u55 55) u119 119),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u113 Z2927 113),(R Z7588 u99 99),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z648,Z5055,Z648,Z648⟩,⟨Z1477,Z6040,Z1477,Z1477⟩,⟨(R u48 Z2248 48),Z6882,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u116 Z3086 116),(R Z7739 u99 99),(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨Z927,Z5236,Z927,Z927⟩,⟨(R u96 Z1603 96),Z6288,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2376 112),(R Z7128 u99 99),(R u112 Z2376 112),(R u112 Z2376 112)⟩,(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨⟨Z267,Z3663,Z267,Z267⟩,⟨Z1188,Z5637,Z1188,Z1188⟩,⟨Z1954,Z6716,Z1954,Z1954⟩,⟨(R u116 (R Z2676 u115 115) 116),(R Z7459 u99 99),(R u116 (R Z2676 u115 115) 116),(R u116 (R Z2676 u115 115) 116)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z3878,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨Z1360,Z5846,Z1360,Z1360⟩,⟨(R (R Z2133 u73 73) u97 97),Z6813,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7623 u55 55) u119 119),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z697,Z5072,Z697,Z697⟩,⟨Z1504,Z6094,Z1504,Z1504⟩,⟨(R u112 Z2287 112),Z6946,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3140,(R Z7781 u99 99),Z3140,Z3140⟩⟩,⟨⟨(R Z1014 u52 52),Z5267,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u96 Z1643 96),(R (R Z6388 u55 55) u119 119),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2408 48),Z7215,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3397⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z3706,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1235 96),Z5694,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1973,Z6734,Z1973,Z1973⟩,⟨Z2754,(R (R Z7508 u55 55) u119 119),Z2754,Z2754⟩⟩,⟨⟨Z548,Z4783,Z548,Z548⟩,⟨Z1400,Z5887,Z1400,Z1400⟩,⟨Z2169,(R Z6839 u99 99),Z2169,Z2169⟩,⟨Z2997,(R Z7659 u99 99),Z2997,Z2997⟩⟩,⟨⟨Z739,Z5138,Z739,Z739⟩,⟨(R u32 Z1521 32),Z6170,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2326,(R (R Z6978 u55 55) u119 119),Z2326,Z2326⟩,⟨Z3176,(R (R Z7828 u55 55) u119 119),Z3176,Z3176⟩⟩,⟨⟨Z1042,Z5339,Z1042,Z1042⟩,⟨Z1712,Z6476,Z1712,Z1712⟩,⟨(R u48 Z2457 48),(R (R (R Z7261 u55 55) u99 99) u119 119),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z3534,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,⟨Z1121,Z5497,Z1121,Z1121⟩,⟨(R u116 Z1860 116),(R Z6589 u99 99),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u112 Z2483 112),(R Z7334 u99 99),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z377,Z3829,Z377,Z377⟩,⟨(R (R Z1305 u73 73) u81 81),Z5743,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R u48 Z2035 48),Z6765,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2782,Z7571,Z2782,Z2782⟩⟩,⟨⟨Z616,Z4915,Z616,Z616⟩,⟨(R u96 Z1445 96),Z6012,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2209,Z6862,Z2209,Z2209⟩,⟨(R Z3047 u115 115),(R (R Z7708 u55 55) u119 119),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5185,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1575 32),Z6244,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2347,Z7039,Z2347,Z2347⟩,Z3256⟩⟩,⟨⟨⟨Z185,Z3617,Z185,Z185⟩,⟨Z1143,Z5584,Z1143,Z1143⟩,⟨Z1925,Z6680,Z1925,Z1925⟩,⟨(R u113 Z2557 113),Z7416,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z472,Z3864,Z472,Z472⟩,⟨Z1342,Z5815,Z1342,Z1342⟩,⟨(R u112 Z2074 112),(R Z6797 u99 99),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u113 Z2934 113),Z7596,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5060,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨Z1483,Z6052,Z1483,Z1483⟩,⟨(R u48 Z2259 48),(R (R Z6897 u55 55) u119 119),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3101,(R (R Z7764 u55 55) u119 119),Z3101,Z3101⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5252,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R u96 Z1607 96),Z6320,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2386 112),(R (R (R Z7141 u55 55) u99 99) u119 119),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3328⟩⟩,⟨⟨⟨Z293,Z3670,Z293,Z293⟩,⟨(R Z1198 u119 119),Z5650,(R Z1198 u119 119),(R Z1198 u119 119)⟩,⟨Z1958,Z6721,Z1958,Z1958⟩,⟨(R u116 Z2680 116),Z7472,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨Z518,Z3882,Z518,Z518⟩,⟨Z1375,Z5859,Z1375,Z1375⟩,⟨Z2141,Z6819,Z2141,Z2141⟩,⟨Z2983,Z7631,Z2983,Z2983⟩⟩,⟨⟨Z714,Z5097,Z714,Z714⟩,⟨Z1508,Z6104,Z1508,Z1508⟩,⟨Z2307,Z6959,Z2307,Z2307⟩,⟨Z3150,(R (R (R Z7791 u55 55) u99 99) u119 119),Z3150,Z3150⟩⟩,⟨⟨Z1018,Z5287,Z1018,Z1018⟩,⟨(R u96 Z1647 96),Z6410,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2428 112),Z7220,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3434⟩⟩,⟨⟨⟨(R u67 Z333 67),Z3733,(R u67 Z333 67),(R u67 Z333 67)⟩,⟨(R u96 Z1242 96),Z5701,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1977,(R Z6739 u99 99),Z1977,Z1977⟩,⟨(R (R Z2759 u50 50) u53 53),(R (R Z7527 u55 55) u119 119),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨(R u67 Z558 67),Z4818,(R u67 Z558 67),(R u67 Z558 67)⟩,⟨Z1404,Z5943,Z1404,Z1404⟩,⟨Z2176,(R (R Z6844 u55 55) u119 119),Z2176,Z2176⟩,⟨Z3005,Z7671,Z3005,Z3005⟩⟩,⟨⟨Z743,Z5142,Z743,Z743⟩,⟨(R u32 Z1532 32),Z6178,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2331,Z6993,Z2331,Z2331⟩,Z3181⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5414,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1755,Z6494,Z1755,Z1755⟩,⟨(R u48 Z2465 48),(R (R Z7288 u55 55) u119 119),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z3515,(R u2 (R u1 Z38 1) 2),(R u2 (R u1 Z38 1) 2)⟩,⟨(R (R Z1091 u69 69) u81 81),Z5455,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨(R (R Z1763 u66 66) u97 97),Z6530,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u112 Z2472 112),Z7310,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨(R u67 Z345 67),Z3761,(R u67 Z345 67),(R u67 Z345 67)⟩,⟨Z1255,Z5712,Z1255,Z1255⟩,⟨(R Z2001 u55 55),Z6745,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨Z2770,(R Z7536 u99 99),Z2770,Z2770⟩⟩,⟨⟨Z588,Z4854,Z588,Z588⟩,⟨Z1409,Z5962,Z1409,Z1409⟩,⟨Z2181,(R Z6849 u99 99),Z2181,Z2181⟩,⟨Z3018,Z7685,Z3018,Z3018⟩⟩,⟨⟨Z761,Z5147,Z761,Z761⟩,⟨(R u96 Z1547 96),Z6192,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2336,(R Z7002 u99 99),Z2336,Z2336⟩,Z3206⟩⟩,⟨⟨⟨(R u2 Z152 2),Z3560,(R u2 Z152 2),(R u2 Z152 2)⟩,⟨Z1128,Z5506,Z1128,Z1128⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z6595 u99 99),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2508 113),(R Z7363 u99 99),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z383,Z3843,Z383,Z383⟩,⟨Z1315,Z5748,Z1315,Z1315⟩,⟨(R u48 Z2047 48),Z6774,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2840,Z7577,Z2840,Z2840⟩⟩,⟨⟨Z628,Z5001,Z628,Z628⟩,⟨(R u96 Z1456 96),Z6022,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2231,Z6868,Z2231,Z2231⟩,⟨Z3068,(R (R Z7728 u55 55) u119 119),Z3068,Z3068⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5203,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1580 32),Z6264,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2359 48),(R (R Z7091 u55 55) u119 119),(R u48 Z2359 48),(R u48 Z2359 48)⟩,(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨⟨(R u2 Z258 2),Z3652,(R u2 Z258 2),(R u2 Z258 2)⟩,⟨Z1148,Z5603,Z1148,Z1148⟩,⟨Z1943,(R (R Z6698 u55 55) u119 119),Z1943,Z1943⟩,⟨(R u116 Z2666 116),(R Z7435 u99 99),(R u116 Z2666 116),(R u116 Z2666 116)⟩⟩,⟨⟨(R u2 Z479 2),Z3871,(R u2 Z479 2),(R u2 Z479 2)⟩,⟨Z1350,Z5827,Z1350,Z1350⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6804,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2946,(R Z7603 u99 99),Z2946,Z2946⟩⟩,⟨⟨Z676,Z5065,Z676,Z676⟩,⟨Z1488,Z6070,Z1488,Z1488⟩,⟨(R u112 Z2274 112),(R (R Z6913 u55 55) u119 119),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3121,(R Z7773 u99 99),Z3121,Z3121⟩⟩,⟨⟨Z967,Z5260,Z967,Z967⟩,⟨(R u32 Z1632 32),Z6348,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2401,(R (R Z7154 u55 55) u119 119),Z2401,Z2401⟩,Z3339⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3680,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u32 Z1215 32),Z5671,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1966,(R (R Z6727 u55 55) u119 119),Z1966,Z1966⟩,⟨(R u113 Z2725 113),(R Z7492 u99 99),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4751,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1388,Z5865,Z1388,Z1388⟩,⟨Z2159,Z6828,Z2159,Z2159⟩,⟨Z2990,Z7650,Z2990,Z2990⟩⟩,⟨⟨Z721,Z5116,Z721,Z721⟩,⟨Z1513,Z6140,Z1513,Z1513⟩,⟨Z2312,Z6966,Z2312,Z2312⟩,⟨Z3155,(R Z7796 u99 99),Z3155,Z3155⟩⟩,⟨⟨Z1027,Z5304,Z1027,Z1027⟩,⟨(R u96 Z1652 96),(R (R Z6436 u55 55) u119 119),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2433 112),(R (R Z7234 u55 55) u119 119),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z3522,(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,⟨Z1099,Z5462,Z1099,Z1099⟩,⟨Z1822,(R (R Z6554 u55 55) u119 119),Z1822,Z1822⟩,⟨(R u112 Z2476 112),Z7321,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z356,Z3810,Z356,Z356⟩,⟨Z1281,Z5724,Z1281,Z1281⟩,⟨(R (R Z2024 u99 99) u119 119),(R Z6755 u99 99),(R (R Z2024 u99 99) u119 119),(R (R Z2024 u99 99) u119 119)⟩,⟨Z2775,(R (R Z7561 u55 55) u119 119),Z2775,Z2775⟩⟩,⟨⟨Z594,Z4882,Z594,Z594⟩,⟨(R u32 Z1425 32),Z5980,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2185,(R Z6854 u99 99),Z2185,Z2185⟩,⟨Z3031,(R Z7697 u99 99),Z3031,Z3031⟩⟩,⟨⟨Z765,Z5167,Z765,Z765⟩,⟨(R u96 Z1557 96),Z6216,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2340,(R Z7007 u99 99),Z2340,Z2340⟩,Z3223⟩⟩,⟨⟨⟨(R u67 Z172 67),Z3572,(R u67 Z172 67),(R u67 Z172 67)⟩,⟨Z1134,Z5531,Z1134,Z1134⟩,⟨Z1905,(R (R Z6616 u55 55) u119 119),Z1905,Z1905⟩,⟨(R u116 (R u113 Z2550 113) 116),(R Z7368 u99 99),(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩⟩,⟨⟨Z401,Z3854,Z401,Z401⟩,⟨Z1330,Z5760,Z1330,Z1330⟩,⟨(R u112 Z2061 112),(R Z6784 u99 99),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2890 u119 119),Z7583,(R Z2890 u119 119),(R Z2890 u119 119)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5041,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨Z1472,Z6032,Z1472,Z1472⟩,⟨Z2238,(R (R Z6879 u55 55) u119 119),Z2238,Z2238⟩,⟨(R Z3078 u52 52),(R Z7734 u99 99),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5224,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1600 96),(R (R Z6280 u55 55) u119 119),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2363 48),(R Z7109 u99 99),(R u48 Z2363 48),(R u48 Z2363 48)⟩,(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨⟨Z263,Z3658,Z263,Z263⟩,⟨Z1177,Z5624,Z1177,Z1177⟩,⟨Z1950,Z6713,Z1950,Z1950⟩,⟨(R u116 Z2673 116),(R Z7454 u99 99),(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨Z504,Z3875,Z504,Z504⟩,⟨Z1355,Z5836,Z1355,Z1355⟩,⟨Z2121,(R Z6809 u99 99),Z2121,Z2121⟩,⟨Z2965,Z7613,Z2965,Z2965⟩⟩,⟨⟨Z680,Z5069,Z680,Z680⟩,⟨Z1501,(R (R Z6086 u55 55) u119 119),Z1501,Z1501⟩,⟨(R u112 Z2281 112),Z6936,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3132,(R (R (R Z7778 u55 55) u99 99) u119 119),Z3132,Z3132⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5264,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u32 Z1639 32),Z6370,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2405 48),Z7202,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3393⟩⟩,⟨⟨⟨Z310,Z3701,Z310,Z310⟩,⟨(R u32 Z1221 32),Z5686,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1970,Z6731,Z1970,Z1970⟩,⟨Z2748,Z7500,Z2748,Z2748⟩⟩,⟨⟨Z545,Z4773,Z545,Z545⟩,⟨Z1395,Z5872,Z1395,Z1395⟩,⟨Z2166,(R (R Z6835 u55 55) u119 119),Z2166,Z2166⟩,⟨Z2994,(R (R (R Z7656 u55 55) u99 99) u119 119),Z2994,Z2994⟩⟩,⟨⟨Z736,Z5132,Z736,Z736⟩,⟨Z1517,Z6160,Z1517,Z1517⟩,⟨Z2317,Z6970,Z2317,Z2317⟩,⟨Z3163,Z7815,Z3163,Z3163⟩⟩,⟨⟨(R u116 Z1031 116),Z5310,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u96 Z1656 96),Z6454,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2437 112),(R (R Z7253 u55 55) u119 119),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z3528,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,⟨Z1114,Z5480,Z1114,Z1114⟩,⟨Z1857,(R Z6584 u99 99),Z1857,Z1857⟩,⟨(R u112 Z2480 112),(R (R Z7328 u55 55) u119 119),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z366,Z3826,Z366,Z366⟩,⟨(R (R Z1301 u73 73) u81 81),Z5733,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R (R Z2028 u99 99) u119 119),(R (R Z6760 u55 55) u119 119),(R (R Z2028 u99 99) u119 119),(R (R Z2028 u99 99) u119 119)⟩,⟨Z2779,Z7568,Z2779,Z2779⟩⟩,⟨⟨Z607,Z4903,Z607,Z607⟩,⟨(R u32 Z1432 32),(R Z5996 u99 99),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2204,(R (R Z6859 u55 55) u119 119),Z2204,Z2204⟩,⟨Z3041,(R Z7702 u99 99),Z3041,Z3041⟩⟩,⟨⟨Z775,Z5182,Z775,Z775⟩,⟨(R u96 Z1561 96),Z6230,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2344,(R (R Z7027 u55 55) u119 119),Z2344,Z2344⟩,(R Z3236 u55 55)⟩⟩,⟨⟨⟨(R u67 Z176 67),Z3614,(R u67 Z176 67),(R u67 Z176 67)⟩,⟨Z1140,Z5579,Z1140,Z1140⟩,⟨(R (R Z1922 u69 69) u97 97),Z6644,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R u113 Z2554 113),Z7411,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z459,Z3861,Z459,Z459⟩,⟨Z1338,Z5806,Z1338,Z1338⟩,⟨(R u112 Z2070 112),Z6790,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u113 Z2928 113),Z7590,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z654,Z5056,Z654,Z654⟩,⟨Z1479,Z6044,Z1479,Z1479⟩,⟨(R u48 Z2249 48),Z6887,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u116 Z3087 116),(R Z7740 u99 99),(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5242,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u96 Z1604 96),Z6290,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2377 112),(R (R Z7133 u55 55) u119 119),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3318⟩⟩,⟨⟨⟨Z287,Z3665,Z287,Z287⟩,⟨Z1195,Z5642,Z1195,Z1195⟩,⟨Z1955,Z6717,Z1955,Z1955⟩,⟨(R u116 (R Z2677 u115 115) 116),(R Z7460 u99 99),(R u116 (R Z2677 u115 115) 116),(R u116 (R Z2677 u115 115) 116)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z3879,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨Z1363,Z5849,Z1363,Z1363⟩,⟨(R (R Z2134 u73 73) u97 97),(R (R Z6814 u55 55) u119 119),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z2978,(R (R Z7627 u55 55) u119 119),Z2978,Z2978⟩⟩,⟨⟨Z702,Z5077,Z702,Z702⟩,⟨Z1505,Z6098,Z1505,Z1505⟩,⟨Z2295,Z6949,Z2295,Z2295⟩,⟨Z3141,(R (R (R Z7787 u55 55) u99 99) u119 119),Z3141,Z3141⟩⟩,⟨⟨(R Z1015 u52 52),Z5272,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u96 Z1644 96),Z6392,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2409 48),Z7217,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3399⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z3708,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1236 96),Z5696,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1974,Z6736,Z1974,Z1974⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z7513 u99 99),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨(R u67 Z555 67),Z4798,(R u67 Z555 67),(R u67 Z555 67)⟩,⟨Z1401,Z5934,Z1401,Z1401⟩,⟨Z2170,Z6840,Z2170,Z2170⟩,⟨Z2998,(R (R Z7663 u55 55) u119 119),Z2998,Z2998⟩⟩,⟨⟨Z740,Z5139,Z740,Z740⟩,⟨(R u32 Z1522 32),Z6172,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2327,(R Z6983 u99 99),Z2327,Z2327⟩,⟨Z3177,(R (R Z7829 u55 55) u119 119),Z3177,Z3177⟩⟩,⟨⟨Z1044,Z5362,Z1044,Z1044⟩,⟨Z1723,(R (R Z6480 u55 55) u119 119),Z1723,Z1723⟩,⟨(R u48 Z2458 48),(R Z7262 u99 99),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z3553,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨Z1122,Z5501,Z1122,Z1122⟩,⟨(R Z1866 u99 99),(R Z6590 u99 99),(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u112 Z2484 112),(R (R Z7339 u55 55) u119 119),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z378,Z3830,Z378,Z378⟩,⟨(R (R Z1306 u73 73) u81 81),Z5744,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R u48 Z2038 48),Z6766,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2783,Z7573,Z2783,Z2783⟩⟩,⟨⟨Z617,Z4916,Z617,Z617⟩,⟨(R u96 Z1446 96),(R (R Z6014 u55 55) u119 119),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2218,Z6864,Z2218,Z2218⟩,⟨(R Z3049 u115 115),Z7710,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5186,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1576 32),Z6246,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2349 48),(R (R Z7049 u55 55) u119 119),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3260⟩⟩,⟨⟨⟨Z186,Z3618,Z186,Z186⟩,⟨Z1144,Z5585,Z1144,Z1144⟩,⟨Z1929,Z6684,Z1929,Z1929⟩,⟨(R u113 Z2558 113),(R (R Z7419 u55 55) u119 119),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u2 Z473 2),Z3866,(R u2 Z473 2),(R u2 Z473 2)⟩,⟨Z1343,Z5816,Z1343,Z1343⟩,⟨(R u112 Z2076 112),Z6798,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u113 Z2936 113),(R Z7597 u99 99),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R Z668 u69 69),Z5061,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1484,Z6054,Z1484,Z1484⟩,⟨(R u48 Z2260 48),Z6903,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3105,(R (R Z7765 u55 55) u119 119),Z3105,Z3105⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5253,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R u96 Z1608 96),Z6332,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2387 112),(R Z7142 u99 99),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3331⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3672,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R Z1199 u119 119),Z5651,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z1959,(R Z6722 u99 99),Z1959,Z1959⟩,⟨(R u113 Z2712 113),(R (R Z7485 u55 55) u119 119),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z519,Z3884,Z519,Z519⟩,⟨Z1376,Z5860,Z1376,Z1376⟩,⟨Z2144,(R Z6820 u99 99),Z2144,Z2144⟩,⟨Z2984,(R Z7634 u99 99),Z2984,Z2984⟩⟩,⟨⟨Z715,Z5100,Z715,Z715⟩,⟨Z1509,Z6108,Z1509,Z1509⟩,⟨Z2308,Z6961,Z2308,Z2308⟩,⟨Z3151,(R (R (R Z7792 u55 55) u99 99) u119 119),Z3151,Z3151⟩⟩,⟨⟨(R u116 Z1019 116),Z5293,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u96 Z1648 96),(R Z6416 u99 99),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2429 112),(R (R Z7223 u55 55) u119 119),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3436⟩⟩,⟨⟨⟨Z334,Z3756,Z334,Z334⟩,⟨(R u96 Z1244 96),Z5704,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1981,Z6740,Z1981,Z1981⟩,⟨Z2763,Z7530,Z2763,Z2763⟩⟩,⟨⟨(R Z561 u73 73),Z4837,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨Z1405,Z5951,Z1405,Z1405⟩,⟨Z2177,Z6845,Z2177,Z2177⟩,⟨Z3006,Z7680,Z3006,Z3006⟩⟩,⟨⟨Z746,Z5143,Z746,Z746⟩,⟨(R u32 Z1533 32),Z6180,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2332,(R (R Z6997 u55 55) u119 119),Z2332,Z2332⟩,Z3182⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5427,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R Z1759 u97 97),Z6516,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u48 Z2466 48),Z7292,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),Z3517,(R u2 (R u1 Z39 1) 2),(R u2 (R u1 Z39 1) 2)⟩,⟨(R (R Z1093 u69 69) u81 81),Z5459,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨(R u51 Z1782 51),(R Z6534 u99 99),(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u112 Z2473 112),(R Z7311 u99 99),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨(R Z350 u69 69),Z3762,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5720,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R Z2002 u55 55),Z6750,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z2771,(R (R Z7542 u55 55) u119 119),Z2771,Z2771⟩⟩,⟨⟨Z590,Z4857,Z590,Z590⟩,⟨Z1411,Z5964,Z1411,Z1411⟩,⟨Z2182,(R Z6851 u99 99),Z2182,Z2182⟩,⟨Z3026,Z7687,Z3026,Z3026⟩⟩,⟨⟨Z762,Z5152,Z762,Z762⟩,⟨(R u96 Z1548 96),(R Z6198 u99 99),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2337,(R Z7004 u99 99),Z2337,Z2337⟩,Z3207⟩⟩,⟨⟨⟨Z158,Z3561,Z158,Z158⟩,⟨Z1129,Z5507,Z1129,Z1129⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6604,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2515 113),(R Z7365 u99 99),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z391,Z3845,Z391,Z391⟩,⟨Z1316,Z5749,Z1316,Z1316⟩,⟨(R u48 Z2048 48),(R (R Z6775 u55 55) u119 119),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z2864 u55 55),Z7578,(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z634,Z5007,Z634,Z634⟩,⟨(R u96 Z1457 96),Z6024,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2234,(R (R Z6874 u55 55) u119 119),Z2234,Z2234⟩,⟨(R Z3074 u52 52),(R (R Z7729 u55 55) u119 119),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5207,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1581 32),Z6274,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2360 48),Z7100,(R u48 Z2360 48),(R u48 Z2360 48)⟩,(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨⟨(R u2 Z260 2),Z3653,(R u2 Z260 2),(R u2 Z260 2)⟩,⟨Z1149,Z5606,Z1149,Z1149⟩,⟨Z1945,(R (R Z6700 u55 55) u119 119),Z1945,Z1945⟩,⟨(R u116 Z2670 116),Z7442,(R u116 Z2670 116),(R u116 Z2670 116)⟩⟩,⟨⟨Z497,Z3872,Z497,Z497⟩,⟨Z1351,Z5830,Z1351,Z1351⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6805,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2958,Z7605,Z2958,Z2958⟩⟩,⟨⟨Z677,Z5066,Z677,Z677⟩,⟨Z1497,Z6074,Z1497,Z1497⟩,⟨(R u112 Z2275 112),Z6919,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R (R Z3127 u53 53) u57 57),(R Z7774 u99 99),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨(R u67 Z968 67),Z5261,(R u67 Z968 67),(R u67 Z968 67)⟩,⟨(R u32 Z1633 32),Z6350,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2402 48),(R (R Z7169 u55 55) u119 119),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3341⟩⟩,⟨⟨⟨Z300,Z3684,Z300,Z300⟩,⟨(R u32 Z1216 32),Z5679,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1967,Z6728,Z1967,Z1967⟩,⟨(R u113 Z2726 113),(R (R Z7497 u55 55) u119 119),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4756,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1389,Z5867,Z1389,Z1389⟩,⟨Z2162,(R Z6830 u99 99),Z2162,Z2162⟩,⟨Z2991,(R Z7652 u99 99),Z2991,Z2991⟩⟩,⟨⟨Z723,Z5122,Z723,Z723⟩,⟨Z1514,Z6152,Z1514,Z1514⟩,⟨Z2313,(R (R Z6967 u55 55) u119 119),Z2313,Z2313⟩,⟨Z3156,(R (R Z7799 u55 55) u119 119),Z3156,Z3156⟩⟩,⟨⟨(R u116 Z1028 116),Z5305,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u96 Z1653 96),Z6440,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2434 112),Z7236,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3447⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z43 1) 2),Z3524,(R u2 (R u1 Z43 1) 2),(R u2 (R u1 Z43 1) 2)⟩,⟨Z1101,Z5463,Z1101,Z1101⟩,⟨(R Z1839 u52 52),(R (R Z6556 u55 55) u119 119),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u112 Z2477 112),Z7324,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z357,Z3813,Z357,Z357⟩,⟨Z1284,Z5727,Z1284,Z1284⟩,⟨(R Z2025 u99 99),Z6756,(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨Z2776,(R (R Z7562 u55 55) u119 119),Z2776,Z2776⟩⟩,⟨⟨Z595,Z4888,Z595,Z595⟩,⟨(R u32 Z1426 32),Z5986,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2188,(R Z6855 u99 99),Z2188,Z2188⟩,⟨Z3032,(R Z7698 u99 99),Z3032,Z3032⟩⟩,⟨⟨Z770,Z5173,Z770,Z770⟩,⟨(R u96 Z1558 96),(R (R Z6220 u55 55) u119 119),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2341,(R Z7008 u99 99),Z2341,Z2341⟩,Z3224⟩⟩,⟨⟨⟨(R u67 Z173 67),Z3575,(R u67 Z173 67),(R u67 Z173 67)⟩,⟨Z1137,Z5540,Z1137,Z1137⟩,⟨Z1911,Z6620,Z1911,Z1911⟩,⟨(R u116 (R u113 Z2551 113) 116),(R Z7369 u99 99),(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩⟩,⟨⟨Z403,Z3858,Z403,Z403⟩,⟨Z1333,Z5785,Z1333,Z1333⟩,⟨(R u112 Z2064 112),Z6785,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u113 Z2921 113),(R (R Z7584 u55 55) u119 119),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5053,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨Z1475,Z6034,Z1475,Z1475⟩,⟨(R Z2240 u99 99),(R (R Z6880 u55 55) u119 119),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R u116 Z3080 116),(R (R (R Z7737 u55 55) u99 99) u119 119),(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z920,Z5230,Z920,Z920⟩,⟨(R u96 Z1601 96),Z6282,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2364 48),(R Z7119 u99 99),(R u48 Z2364 48),(R u48 Z2364 48)⟩,(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨⟨(R u2 Z265 2),Z3660,(R u2 Z265 2),(R u2 Z265 2)⟩,⟨Z1185,Z5627,Z1185,Z1185⟩,⟨Z1951,Z6714,Z1951,Z1951⟩,⟨(R u116 Z2674 116),(R (R (R Z7457 u55 55) u99 99) u119 119),(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z3876,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨Z1356,Z5837,Z1356,Z1356⟩,⟨(R Z2130 u97 97),Z6810,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z7614 u55 55) u119 119),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z694,Z5070,Z694,Z694⟩,⟨Z1502,(R (R Z6088 u55 55) u119 119),Z1502,Z1502⟩,⟨(R u112 Z2285 112),(R Z6937 u99 99),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3133,(R Z7779 u99 99),Z3133,Z3133⟩⟩,⟨⟨Z989,Z5265,Z989,Z989⟩,⟨(R u32 Z1640 32),Z6374,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2406 48),(R Z7206 u99 99),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3394⟩⟩,⟨⟨⟨Z320,Z3703,Z320,Z320⟩,⟨(R u96 Z1229 96),Z5692,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1971,Z6732,Z1971,Z1971⟩,⟨Z2749,Z7502,Z2749,Z2749⟩⟩,⟨⟨(R u67 Z546 67),Z4778,(R u67 Z546 67),(R u67 Z546 67)⟩,⟨Z1397,Z5875,Z1397,Z1397⟩,⟨Z2167,Z6836,Z2167,Z2167⟩,⟨Z2995,(R Z7657 u99 99),Z2995,Z2995⟩⟩,⟨⟨Z737,Z5133,Z737,Z737⟩,⟨Z1518,Z6166,Z1518,Z1518⟩,⟨Z2318,Z6972,Z2318,Z2318⟩,⟨Z3165,Z7817,Z3165,Z3165⟩⟩,⟨⟨(R u116 Z1035 116),Z5311,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u96 Z1657 96),(R Z6458 u99 99),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2453,(R Z7257 u99 99),Z2453,Z2453⟩,Z3455⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z3531,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,⟨Z1116,Z5486,Z1116,Z1116⟩,⟨(R u116 Z1858 116),(R (R (R Z6586 u55 55) u99 99) u119 119),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u112 Z2481 112),Z7329,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z372,Z3827,Z372,Z372⟩,⟨(R Z1302 u81 81),Z5736,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R (R Z2029 u99 99) u119 119),Z6761,(R (R Z2029 u99 99) u119 119),(R (R Z2029 u99 99) u119 119)⟩,⟨Z2780,(R Z7569 u99 99),Z2780,Z2780⟩⟩,⟨⟨Z612,Z4904,Z612,Z612⟩,⟨(R u96 Z1440 96),Z6002,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2205,Z6860,Z2205,Z2205⟩,⟨Z3044,(R Z7703 u99 99),Z3044,Z3044⟩⟩,⟨⟨Z777,Z5183,Z777,Z777⟩,⟨(R u32 Z1573 32),Z6236,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2345,(R (R Z7032 u55 55) u119 119),Z2345,Z2345⟩,Z3249⟩⟩,⟨⟨⟨(R u67 Z177 67),Z3615,(R u67 Z177 67),(R u67 Z177 67)⟩,⟨Z1141,Z5582,Z1141,Z1141⟩,⟨(R (R Z1923 u69 69) u97 97),Z6650,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R u113 Z2555 113),Z7412,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u2 Z470 2),Z3862,(R u2 Z470 2),(R u2 Z470 2)⟩,⟨Z1339,Z5810,Z1339,Z1339⟩,⟨(R u112 Z2071 112),Z6793,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u113 Z2930 113),Z7592,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z660,Z5057,Z660,Z660⟩,⟨Z1480,Z6046,Z1480,Z1480⟩,⟨(R u48 Z2254 48),Z6888,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u116 Z3092 116),(R (R Z7744 u55 55) u119 119),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨(R Z931 u81 81),Z5246,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u96 Z1605 96),Z6294,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2378 112),(R Z7137 u99 99),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3324⟩⟩,⟨⟨⟨Z288,Z3666,Z288,Z288⟩,⟨(R Z1196 u119 119),Z5646,(R Z1196 u119 119),(R Z1196 u119 119)⟩,⟨Z1956,Z6718,Z1956,Z1956⟩,⟨(R u116 (R Z2678 u115 115) 116),(R (R Z7464 u55 55) u119 119),(R u116 (R Z2678 u115 115) 116),(R u116 (R Z2678 u115 115) 116)⟩⟩,⟨⟨(R Z511 u66 66),Z3880,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨Z1371,Z5851,Z1371,Z1371⟩,⟨(R (R Z2135 u73 73) u97 97),Z6815,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z2979,(R (R Z7628 u55 55) u119 119),Z2979,Z2979⟩⟩,⟨⟨Z703,Z5083,Z703,Z703⟩,⟨Z1506,Z6100,Z1506,Z1506⟩,⟨Z2302,(R Z6950 u99 99),Z2302,Z2302⟩,⟨Z3146,(R Z7789 u99 99),Z3146,Z3146⟩⟩,⟨⟨Z1016,Z5280,Z1016,Z1016⟩,⟨(R u96 Z1645 96),Z6402,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2410 48),(R Z7218 u99 99),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3424⟩⟩,⟨⟨⟨(R u67 Z331 67),Z3710,(R u67 Z331 67),(R u67 Z331 67)⟩,⟨(R u96 Z1238 96),Z5697,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1975,Z6737,Z1975,Z1975⟩,⟨(R (R Z2756 u50 50) u53 53),(R (R Z7518 u55 55) u119 119),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨(R u67 Z556 67),Z4811,(R u67 Z556 67),(R u67 Z556 67)⟩,⟨Z1402,(R (R Z5938 u55 55) u119 119),Z1402,Z1402⟩,⟨Z2171,Z6841,Z2171,Z2171⟩,⟨Z2999,Z7665,Z2999,Z2999⟩⟩,⟨⟨Z741,Z5140,Z741,Z741⟩,⟨(R u32 Z1523 32),Z6174,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2328,(R (R Z6988 u55 55) u119 119),Z2328,Z2328⟩,⟨Z3179,Z7848,Z3179,Z3179⟩⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z5368,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R u2 Z1730 2),Z6484,(R u2 Z1730 2),(R u2 Z1730 2)⟩,⟨(R u48 Z2461 48),(R Z7263 u99 99),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z3555,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,⟨Z1124,Z5502,Z1124,Z1124⟩,⟨Z1871,(R Z6591 u99 99),Z1871,Z1871⟩,⟨(R u112 Z2485 112),(R Z7353 u99 99),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z379,Z3831,Z379,Z379⟩,⟨Z1307,Z5745,Z1307,Z1307⟩,⟨(R u48 Z2039 48),Z6768,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2784,(R (R Z7574 u55 55) u119 119),Z2784,Z2784⟩⟩,⟨⟨Z618,Z4926,Z618,Z618⟩,⟨(R u96 Z1450 96),(R (R Z6016 u55 55) u119 119),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2219,(R (R Z6865 u55 55) u119 119),Z2219,Z2219⟩,⟨(R Z3050 u115 115),(R (R Z7714 u55 55) u119 119),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5189,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1577 32),Z6248,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2350 48),(R Z7073 u99 99),(R u48 Z2350 48),(R u48 Z2350 48)⟩,(R Z3261 u119 119)⟩⟩,⟨⟨⟨Z187,Z3619,Z187,Z187⟩,⟨Z1145,Z5586,Z1145,Z1145⟩,⟨Z1930,Z6686,Z1930,Z1930⟩,⟨(R u51 (R u49 Z2589 49) 51),Z7422,(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩⟩,⟨⟨(R u2 Z474 2),Z3868,(R u2 Z474 2),(R u2 Z474 2)⟩,⟨Z1347,Z5823,Z1347,Z1347⟩,⟨Z2083,Z6801,Z2083,Z2083⟩,⟨(R u113 Z2937 113),(R Z7600 u99 99),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5062,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨Z1485,Z6058,Z1485,Z1485⟩,⟨(R u48 Z2261 48),Z6904,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3108,(R Z7769 u99 99),Z3108,Z3108⟩⟩,⟨⟨Z936,Z5257,Z936,Z936⟩,⟨(R u32 Z1627 32),(R (R Z6334 u55 55) u119 119),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2388 112),(R Z7143 u99 99),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3333⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3675,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R Z1200 u119 119),Z5658,(R Z1200 u119 119),(R Z1200 u119 119)⟩,⟨Z1960,Z6723,Z1960,Z1960⟩,⟨(R u113 Z2713 113),Z7488,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z522,Z3885,Z522,Z522⟩,⟨Z1380,Z5861,Z1380,Z1380⟩,⟨Z2146,Z6821,Z2146,Z2146⟩,⟨Z2985,(R (R Z7639 u55 55) u119 119),Z2985,Z2985⟩⟩,⟨⟨Z718,Z5104,Z718,Z718⟩,⟨Z1510,Z6114,Z1510,Z1510⟩,⟨Z2309,(R Z6962 u99 99),Z2309,Z2309⟩,⟨Z3152,(R (R (R Z7793 u55 55) u99 99) u119 119),Z3152,Z3152⟩⟩,⟨⟨(R u116 Z1022 116),Z5297,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u96 Z1649 96),Z6418,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2430 112),Z7228,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3437⟩⟩,⟨⟨⟨Z335,Z3758,Z335,Z335⟩,⟨(R u96 Z1245 96),Z5705,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z1990,Z6741,Z1990,Z1990⟩,⟨Z2764,(R Z7531 u99 99),Z2764,Z2764⟩⟩,⟨⟨Z565,Z4840,Z565,Z565⟩,⟨Z1406,Z5954,Z1406,Z1406⟩,⟨Z2178,Z6846,Z2178,Z2178⟩,⟨(R u51 Z3008 51),(R (R Z7682 u55 55) u119 119),(R u51 Z3008 51),(R u51 Z3008 51)⟩⟩,⟨⟨Z747,Z5144,Z747,Z747⟩,⟨(R u32 Z1534 32),Z6182,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2333,Z6999,Z2333,Z2333⟩,Z3184⟩,⟨⟨Z1070,Z5429,Z1070,Z1070⟩,⟨(R (R Z1760 u66 66) u97 97),(R (R Z6520 u55 55) u119 119),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u48 Z2467 48),Z7294,(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3510⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36322 ok36322)
