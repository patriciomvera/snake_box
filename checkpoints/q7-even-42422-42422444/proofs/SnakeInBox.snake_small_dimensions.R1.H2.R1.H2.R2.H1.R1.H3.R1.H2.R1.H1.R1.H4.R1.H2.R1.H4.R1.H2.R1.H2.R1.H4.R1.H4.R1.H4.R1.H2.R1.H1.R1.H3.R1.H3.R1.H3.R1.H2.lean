import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s35992 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 3359035) (lf 1107994368172539974) (lf 1106053)) (node (lf 125906229469349) (lf 9150566932148176764958) (lf 125906229469349) (lf 125906229469349)) (node (lf 1548449) (lf 891787501197901832) (lf 1548449) (lf 1548449)) (node (lf 14967070879) (lf 7453367393773962166294) (lf 14967070879) (lf 14967070879))) (node (node (lf 3020038157) (lf 3506553) (lf 3020038157) (lf 3020038157)) (node (lf 128655344107691) (lf 738678858970333196) (lf 128655344107691) (lf 128655344107691)) (node (lf 119310502109321) (lf 6272631652368769122316) (lf 119310502109321) (lf 119310502109321)) (node (lf 9150666052579047833768) (lf 945840591928442906) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 117110136316053) (lf 6346382606463792283672) (lf 117110136316053) (lf 117110136316053)) (node (lf 3288670225) (lf 88521021751322) (lf 3288670225) (lf 3288670225)) (node (lf 1071978770998018190) (lf 7748299121773691174926) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 132506990739632) (lf 9076861023945032040484) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 119857371906203) (lf 7379508363183486566428) (lf 119857371906203) (lf 119857371906203)) (node (lf 1531963) (lf 7231754255613330292744) (lf 1531963) (lf 1531963)) (node (lf 5973401685) (lf 1071934784425279502) (lf 5973401685) (lf 5973401685)) (node (lf 1056889) (lf 8781541985277836836906) (lf 1056889) (lf 1056889)))) (node (node (node (lf 10134560903) (lf 3211591) (lf 1107996567195795530) (lf 10134560903)) (node (lf 100616656707719) (lf 9298239969427482083368) (lf 100616656707719) (lf 100616656707719)) (node (lf 125907840344261) (lf 1071931485890396168) (lf 125907840344261) (lf 125907840344261)) (node (lf 1810649) (lf 9076743922658138800150) (lf 1810649) (lf 1810649))) (node (node (lf 918828891648401540) (lf 954870335063883822) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 130303739125925) (lf 765700456868823054) (lf 130303739125925) (lf 130303739125925)) (node (lf 1053962173398212802) (lf 747674511742386188) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1639371844329504812) (lf 7231871364596804927524) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 1252047979033067543) (lf 8043537104443686584344) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 1523892) (lf 909818394999078950) (lf 1523892) (lf 1523892)) (node (lf 64327135158341) (lf 9076491716680959082510) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727329169461) (lf 9076563787469136674854) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 121508719730843) (lf 7822320292945868685340) (lf 121508719730843) (lf 121508719730843)) (node (lf 4094124061) (lf 666607519828967432) (lf 4094124061) (lf 4094124061)) (node (lf 9150562459341049888920) (lf 747678909788897300) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3178773) (lf 1044928579823796266) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1188989885655154697) (lf 3490135) (lf 1062977063596425320) (lf 1188989885655154697)) (node (lf 26940786647049) (lf 8043735281518988918842) (lf 26940786647049) (lf 26940786647049)) (node (lf 179225630408775) (lf 5682263784414951669772) (lf 179225630408775) (lf 179225630408775)) (node (lf 15369543845) (lf 8560027925209495666714) (lf 15369543845) (lf 15369543845))) (node (node (lf 113811198713999) (lf 7379400270195359711248) (lf 113811198713999) (lf 113811198713999)) (node (lf 8707709976289488437388) (lf 765700457271476244) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 121509793800333) (lf 882782500563746828) (lf 121509793800333) (lf 121509793800333)) (node (lf 9298240007368016167084) (lf 7305793448880598712356) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1253401) (lf 7896161310237346398232) (lf 1253401) (lf 1253401)) (node (lf 65424633159703) (lf 1071964474259128388) (lf 65424633159703) (lf 65424633159703)) (node (lf 8117540287063797563540) (lf 7231889366900686536718) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 136905775456473) (lf 8560199068592405823526) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 86440483642843358226989070) (lf 7822176178857304195102) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 16980091053) (lf 7453223270889304653832) (lf 16980091053) (lf 16980091053)) (node (lf 999920078253867210) (lf 9076707892761608142868) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3391773) (lf 909834884653596740) (lf 3391773) (lf 3391773)))) (node (node (node (lf 7379454313395251101828) (lf 3244399) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128104447385737) (lf 747686057956655112) (lf 128104447385737) (lf 128104447385737)) (node (lf 8486466157489704943750) (lf 8707538819708075819020) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1621357445551554600) (lf 765696606833295386) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 82209907429036952849055752) (lf 7379472327789397770256) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 105015105904783) (lf 945844442500841494) (lf 105015105904783) (lf 105015105904783)) (node (lf 61029271330887) (lf 8781596011980690964492) (lf 61029271330887) (lf 61029271330887)) (node (lf 16040943823) (lf 8707773020082839044132) (lf 16040943823) (lf 16040943823))) (node (node (lf 7969822190145161560200) (lf 6641584557038233780252) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 9076653869361651826838) (lf 1108000967859552338) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804250415303) (lf 8560199055398266290190) (lf 135804250415303) (lf 135804250415303)) (node (lf 68727329366077) (lf 1071947978564812838) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 270361) (lf 7379535385880762466334) (lf 270361) (lf 270361)) (node (lf 1564847) (lf 7305676339897124077576) (lf 1564847) (lf 1564847)) (node (lf 16980353243) (lf 693636813771980822) (lf 16980353243) (lf 16980353243)) (node (lf 3309863) (lf 1107993268392460356) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 9463472261) (lf 3440961) (lf 945866980610162762) (lf 9463472261)) (node (lf 1026919682631073957) (lf 7379508369780556333096) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 855787295642878112) (lf 909801899707416584) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 1827023) (lf 882787998524538902) (lf 1827023) (lf 1827023))) (node (node (lf 42333143965709) (lf 3391869) (lf 42333143965709) (lf 42333143965709)) (node (lf 59926403964965) (lf 891801246301208588) (lf 59926403964965) (lf 59926403964965)) (node (lf 972888033719779464) (lf 7748371178268217606156) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 15906726059) (lf 1044919783730774042) (lf 15906726059) (lf 15906726059))) (node (node (lf 810733705035423876) (lf 7526974227183351070744) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 11879702673) (lf 765702107411333156) (lf 11879702673) (lf 11879702673)) (node (lf 5436448785) (lf 5682272792713718054926) (lf 5436448785) (lf 5436448785)) (node (lf 1007735) (lf 1071946879455838244) (lf 1007735) (lf 1007735))) (node (node (lf 15944730714125) (lf 7379517370382741323804) (lf 15944730714125) (lf 15944730714125)) (node (lf 67623924883483) (lf 630578722407284744) (lf 67623924883483) (lf 67623924883483)) (node (lf 5973286937) (lf 1107963581846962190) (lf 5973286937) (lf 5973286937)) (node (lf 3449251) (lf 7748542331546732412970) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11208351879) (lf 3342663) (lf 8781713144053909782610) (lf 11208351879)) (node (lf 819750800968704134) (lf 7379508373079091216430) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 125907571875973) (lf 1107960283312078856) (lf 125907571875973) (lf 125907571875973)) (node (lf 1892581) (lf 1044917585110171670) (lf 1892581) (lf 1892581))) (node (node (lf 2080514063) (lf 1117009268907638868) (lf 2080514063) (lf 2080514063)) (node (lf 97318390243469) (lf 945844441963970574) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928551710733) (lf 7305676342096147333132) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104127639757) (lf 9076545771971115532324) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 100615582834823) (lf 7822203197156533583896) (lf 100615582834823) (lf 100615582834823)) (node (lf 11363716799950966136852) (lf 91270270582822) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 64327672045637) (lf 7305649321597894688782) (lf 64327672045637) (lf 64327672045637)) (node (lf 7986667575) (lf 8560172046994641551398) (lf 7986667575) (lf 7986667575))) (node (node (lf 8117288054694580748428) (lf 7822338307344378200092) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8389107765) (lf 9076473698983914684424) (lf 8389107765) (lf 8389107765)) (node (lf 67626341195803) (lf 8560054943508725055508) (lf 67626341195803) (lf 67626341195803)) (node (lf 3326229) (lf 9076861027243566923818) (lf 3326229) (lf 3326229)))) (node (node (node (lf 92918464454791) (lf 3408225) (lf 1108015258625015916) (lf 92918464454791)) (node (lf 101716168335525) (lf 9298140900131284402234) (lf 101716168335525) (lf 101716168335525)) (node (lf 127007486189767) (lf 7305577262904345001996) (lf 127007486189767) (lf 127007486189767)) (node (lf 15638257863) (lf 738675009471676442) (lf 15638257863) (lf 15638257863))) (node (node (lf 113811198828687) (lf 6641539514444890226704) (lf 113811198828687) (lf 113811198828687)) (node (lf 61026049810471) (lf 945844442366623764) (lf 61026049810471) (lf 61026049810471)) (node (lf 990904631520952460) (lf 8707754992490189996044) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 9298240007367613317292) (lf 8781532974780047196196) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 84628054252200188107210772) (lf 6346391615862070296604) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12416639127) (lf 945864784204152902) (lf 12416639127) (lf 12416639127)) (node (lf 990910679573102740) (lf 8560054940210190172174) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 136905708339384) (lf 909818392381833254) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 105014032031887) (lf 8043555122140730982430) (lf 105014032031887) (lf 105014032031887)) (node (lf 4228341791) (lf 738665113464373256) (lf 4228341791) (lf 4228341791)) (node (lf 990912328639266970) (lf 945837293393559572) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3359007) (lf 945863681672626244) (lf 3359007) (lf 3359007)))) (node (node (node (lf 122893) (lf 3457393) (lf 122893) (lf 122893)) (node (lf 8560081976655523119240) (lf 909815644542287880) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 57729259987013) (lf 6051225687487578062860) (lf 57729259987013) (lf 57729259987013)) (node (lf 132506789388489) (lf 882790197145141274) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 792721505079378060) (lf 7379508356586416799760) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 131404458746023) (lf 88520753315862) (lf 131404458746023) (lf 131404458746023)) (node (lf 131405532717255) (lf 1044912087149379596) (lf 131405532717255) (lf 131405532717255)) (node (lf 8855513644349823500462) (lf 909817292870205476) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 50029859676187) (lf 8043537106642709839900) (lf 50029859676187) (lf 50029859676187)) (node (lf 8120639529) (lf 127554154348648) (lf 8120639529) (lf 8120639529)) (node (lf 135804116164807) (lf 9076707889463073259534) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980476124) (lf 1107976775986495526) (lf 16980476124) (lf 16980476124))) (node (node (lf 1319065) (lf 7896044219945569435678) (lf 1319065) (lf 1319065)) (node (lf 516145) (lf 8707628889501600137224) (lf 516145) (lf 516145)) (node (lf 14832803997) (lf 9076536757075279380502) (lf 14832803997) (lf 14832803997)) (node (lf 3506473) (lf 909835984165224518) (lf 3506473) (lf 3506473))))) (node (node (node (node (lf 10000375941) (lf 3547567) (lf 1062960570519355466) (lf 10000375941)) (node (lf 1368103) (lf 7379535391378320605224) (lf 1368103) (lf 1368103)) (node (lf 1728707) (lf 9076743914961557405704) (lf 1728707) (lf 1728707)) (node (lf 778329) (lf 891795197779296278) (lf 778329) (lf 778329))) (node (node (lf 95117487743109) (lf 3506557) (lf 95117487743109) (lf 95117487743109)) (node (lf 59926403915789) (lf 88520082227212) (lf 59926403915789) (lf 59926403915789)) (node (lf 1663051) (lf 9076536751577721241612) (lf 1663051) (lf 1663051)) (node (lf 1071986469458493610) (lf 1062934182642941978) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 954862087519248516) (lf 6862900447727854010392) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 16174686381) (lf 945846092506480676) (lf 16174686381) (lf 16174686381)) (node (lf 5839167571) (lf 675618017215954958) (lf 5839167571) (lf 5839167571)) (node (lf 8121131093) (lf 7231889380094826070054) (lf 8121131093) (lf 8121131093))) (node (node (lf 85837127537679366701088780) (lf 7527109337371195686940) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 103916399583387) (lf 6272532570977943535624) (lf 103916399583387) (lf 103916399583387)) (node (lf 16711885015) (lf 9076491719979493965844) (lf 16711885015) (lf 16711885015)) (node (lf 3178761) (lf 9076707904856236048426) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13356032135) (lf 3359055) (lf 1071972167820623954) (lf 13356032135)) (node (lf 1035927981531652230) (lf 7822338320538517733428) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8412670172896167502018) (lf 6272532573176966791180) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892547) (lf 1071939182874443798) (lf 1892547) (lf 1892547))) (node (node (lf 43432789811215) (lf 7379382255796850196496) (lf 43432789811215) (lf 43432789811215)) (node (lf 130304812884133) (lf 1107974028549603342) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344827939109294114897932) (lf 8707628891700623392780) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507057823917) (lf 7453250307880231714852) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 118208171532423) (lf 7379517368183718068248) (lf 118208171532423) (lf 118208171532423)) (node (lf 12685058197) (lf 891806195512819754) (lf 12685058197) (lf 12685058197)) (node (lf 119311307530437) (lf 8707601871202370748430) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577650871) (lf 882796794617561126) (lf 16577650871) (lf 16577650871))) (node (node (lf 1302559) (lf 8043744272225569259548) (lf 1302559) (lf 1302559)) (node (lf 12685107381) (lf 7748326140072920563720) (lf 12685107381) (lf 12685107381)) (node (lf 67626072629275) (lf 7453367392674450538516) (lf 67626072629275) (lf 67626072629275)) (node (lf 3293463) (lf 1071950177990721578) (lf 3293463) (lf 3293463)))) (node (node (node (lf 92918464454789) (lf 3514795) (lf 130850071937134) (lf 92918464454789)) (node (lf 128104984289447) (lf 88520216551438) (lf 128104984289447) (lf 128104984289447)) (node (lf 127008023109831) (lf 666609718449569804) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040911015) (lf 8707610884998695272474) (lf 16040911015) (lf 16040911015))) (node (node (lf 927837191354318991) (lf 7895918111459421437968) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 97318524510375) (lf 88520619147284) (lf 97318524510375) (lf 97318524510375)) (node (lf 1695823) (lf 891789700221157388) (lf 1695823) (lf 1695823)) (node (lf 1648379043718479918) (lf 7748524313849688014884) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 101715094462601) (lf 6862900449926877265948) (lf 101715094462601) (lf 101715094462601)) (node (lf 12819292327) (lf 1107994370789785670) (lf 12819292327) (lf 12819292327)) (node (lf 47834326425623) (lf 7748515294555805351950) (lf 47834326425623) (lf 47834326425623)) (node (lf 8389615675) (lf 945847188998209574) (lf 8389615675) (lf 8389615675))) (node (node (lf 7010483411371519295630) (lf 8043564129339985739806) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12819325111) (lf 7231871349203642138632) (lf 12819325111) (lf 12819325111)) (node (lf 6241869853) (lf 1062930883705405460) (lf 6241869853) (lf 6241869853)) (node (lf 3227941) (lf 9076843027138708570180) (lf 3227941) (lf 3227941)))) (node (node (node (lf 221199) (lf 3178869) (lf 221199) (lf 221199)) (node (lf 1400875) (lf 1071945231127920648) (lf 1400875) (lf 1400875)) (node (lf 99135754527527676485861384) (lf 7453178237092054122508) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 136905372803273) (lf 7748524308352129875994) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 29139004497941) (lf 8043618164838932889616) (lf 29139004497941) (lf 29139004497941)) (node (lf 8781505959783715651750) (lf 765700457674129434) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 131405532717199) (lf 9076861010750892507148) (lf 131405532717199) (lf 131405532717199)) (node (lf 111225898279995991730552880) (lf 945846089486581796) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 6107160603) (lf 7822194192156302082076) (lf 6107160603) (lf 6107160603)) (node (lf 12416639129) (lf 135250735743094) (lf 12416639129) (lf 12416639129)) (node (lf 135804653068439) (lf 8781596013080202592270) (lf 135804653068439) (lf 135804653068439)) (node (lf 16577847487) (lf 8781532978078582079530) (lf 16577847487) (lf 16577847487))) (node (node (lf 1315079681447624741) (lf 9297996769550045495326) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 466993) (lf 765686711631298568) (lf 466993) (lf 466993)) (node (lf 6376087631) (lf 747680009703178262) (lf 6376087631) (lf 6376087631)) (node (lf 3457325) (lf 945864781184254022) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 13221666949) (lf 3260741) (lf 9076870052035007725642) (lf 13221666949)) (node (lf 161631296618535) (lf 8043681228427855724584) (lf 161631296618535) (lf 161631296618535)) (node (lf 178125984563269) (lf 1044909888528777224) (lf 178125984563269) (lf 178125984563269)) (node (lf 106390194915959185433296928) (lf 909809596288811030) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 112711552835717) (lf 878288799225069596) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318390292621) (lf 725162012908371982) (lf 97318390292621) (lf 97318390292621)) (node (lf 129207314800843) (lf 7305658327697637818380) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129722466349) (lf 1107970178648277018) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 47832447000599) (lf 6715371531134182948888) (lf 47832447000599) (lf 47832447000599)) (node (lf 12550856885) (lf 90170759004196) (lf 12550856885) (lf 12550856885)) (node (lf 117661972979906) (lf 7231817309306648477710) (lf 117661972979906) (lf 117661972979906)) (node (lf 7852433461) (lf 8560054953404329705510) (lf 7852433461) (lf 7852433461))) (node (node (lf 103914386186389) (lf 8855274910680699322396) (lf 103914386186389) (lf 103914386186389)) (node (lf 855787295844155546) (lf 639585922064695304) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14564368537) (lf 738671710936793108) (lf 14564368537) (lf 14564368537)) (node (lf 3440913) (lf 9076743933653255077930) (lf 3440913) (lf 3440913)))) (node (node (node (lf 40133852274697) (lf 3490133) (lf 115456909148242) (lf 40133852274697)) (node (lf 22542605918217) (lf 8043744286519220420662) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412670172895966150788) (lf 8707502790911056789516) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241477) (lf 6272631660065350516762) (lf 15638241477) (lf 15638241477))) (node (node (lf 5301985295) (lf 8043465042451602014224) (lf 5301985295) (lf 5301985295)) (node (lf 8707709976289488486564) (lf 725162013311025172) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306960629963) (lf 765688910654554124) (lf 130306960629963) (lf 130306960629963)) (node (lf 139104127590573) (lf 8781415881189735350308) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 963857191877664902) (lf 8043681219631762702360) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 846777897163456660) (lf 93469293838378) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 117112149942421) (lf 6272640660667535507470) (lf 117112149942421) (lf 117112149942421)) (node (lf 66528440393833) (lf 891803993469665318) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 34636696870927) (lf 6420223629252828135454) (lf 34636696870927) (lf 34636696870927)) (node (lf 12685058221) (lf 693629117593239560) (lf 12685058221) (lf 12685058221)) (node (lf 122610245066955) (lf 882786899012911124) (lf 122610245066955) (lf 122610245066955)) (node (lf 3473689) (lf 7453376426261984362564) (lf 3473689) (lf 3473689)))) (node (node (node (lf 110511187435657) (lf 3309929) (lf 110511187435657) (lf 110511187435657)) (node (lf 97318121808009) (lf 725160912994074632) (lf 97318121808009) (lf 97318121808009)) (node (lf 8486466157489772093634) (lf 6124994649384040972300) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 9076870068535266164902) (lf 7305676349792728727578) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 44533509398537) (lf 6420223621556246741008) (lf 44533509398537) (lf 44533509398537)) (node (lf 131403519221927) (lf 765700457405693974) (lf 131403519221927) (lf 131403519221927)) (node (lf 61028197556295) (lf 9076707888363561631756) (lf 61028197556295) (lf 61028197556295)) (node (lf 132507192058031) (lf 891802893958037540) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 6789122479188201341064) (lf 7895918118056491204636) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 16577388711) (lf 111061479882826) (lf 16577388711) (lf 16577388711)) (node (lf 103367511432038939215151126) (lf 7748524301755060109326) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68727732084797) (lf 1044926380800540710) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 8191210140627843072142) (lf 8043591150937750011934) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12819292335) (lf 747672312719130632) (lf 12819292335) (lf 12819292335)) (node (lf 6241755165) (lf 1107966880113393684) (lf 6241755165) (lf 6241755165)) (node (lf 3162407) (lf 1062957272387125316) (lf 3162407) (lf 3162407)))) (node (node (node (lf 614427) (lf 3408249) (lf 614427) (lf 614427)) (node (lf 129205167038635) (lf 725157614727577612) (lf 129205167038635) (lf 129205167038635)) (node (lf 128107668906183) (lf 693631316213841932) (lf 128107668906183) (lf 128107668906183)) (node (lf 9150666052579048063176) (lf 891797396802551834) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1243022086335823893) (lf 8043681215233716191248) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 8781505959233624260750) (lf 945844442769276954) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1071978770998051014) (lf 1071933685316304908) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 132507192074417) (lf 1044925281288912932) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 120407194837147) (lf 6862972507520915324956) (lf 120407194837147) (lf 120407194837147)) (node (lf 16711622837) (lf 5682227753418909384712) (lf 16711622837) (lf 16711622837)) (node (lf 9076798002144061571222) (lf 1044913186661007374) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16510599358) (lf 7453376411968333201450) (lf 16510599358) (lf 16510599358))) (node (node (lf 160532187676709) (lf 8043699237328807100446) (lf 160532187676709) (lf 160532187676709)) (node (lf 1564849) (lf 882780301540491272) (lf 1564849) (lf 1564849)) (node (lf 6375989279) (lf 8781415873493153955862) (lf 6375989279) (lf 6375989279)) (node (lf 3359031) (lf 1044943973389238342) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 1597573) (lf 3350935) (lf 8560235117180634153034) (lf 1597573)) (node (lf 99517413499013) (lf 9298140884738121613342) (lf 99517413499013) (lf 99517413499013)) (node (lf 1515697) (lf 8560199052099731406856) (lf 1515697) (lf 1515697)) (node (lf 14967038159) (lf 7748515298953851863062) (lf 14967038159) (lf 14967038159))) (node (node (lf 5167521805) (lf 3539321) (lf 5167521805) (lf 5167521805)) (node (lf 128655344124075) (lf 747686058225090572) (lf 128655344124075) (lf 128655344124075)) (node (lf 128106595131529) (lf 7231862344203410636812) (lf 128106595131529) (lf 128106595131529)) (node (lf 9150666052578913616040) (lf 9076743924857162055706) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 99516339626117) (lf 6641530511643681980440) (lf 99516339626117) (lf 99516339626117)) (node (lf 7583703057) (lf 1107974029354909722) (lf 7583703057) (lf 7583703057)) (node (lf 5436465229) (lf 8559955861018387841038) (lf 5436465229) (lf 5436465229)) (node (lf 974965) (lf 1062939680201080868) (lf 974965) (lf 974965))) (node (node (lf 981886983952629915) (lf 7822230220953321111580) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 67624059232283) (lf 7305541231908302716936) (lf 67624059232283) (lf 67624059232283)) (node (lf 5973401625) (lf 1071934784827932686) (lf 5973401625) (lf 5973401625)) (node (lf 1056881) (lf 891806192492920874) (lf 1056881) (lf 1056881)))) (node (node (node (lf 11208302727) (lf 3227975) (lf 8707908153360427843666) (lf 11208302727)) (node (lf 127005875314855) (lf 8043618180232095678508) (lf 127005875314855) (lf 127005875314855)) (node (lf 112713432342661) (lf 9076870015751124008968) (lf 112713432342661) (lf 112713432342661)) (node (lf 1810593) (lf 945838393307840534) (lf 1810593) (lf 1810593))) (node (node (lf 918828892453732493) (lf 954870335869190202) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 103915460059277) (lf 882794047180668942) (lf 103915460059277) (lf 103915460059277)) (node (lf 1679437) (lf 9076545758776975998988) (lf 1679437) (lf 1679437)) (node (lf 1639378441399271468) (lf 7453232293481722200100) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 1252047979033116695) (lf 7527046284777389129752) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 1523894) (lf 945847192018108454) (lf 1523894) (lf 1523894)) (node (lf 46734814781461) (lf 693632416128122894) (lf 46734814781461) (lf 46734814781461)) (node (lf 13724936103172250435636) (lf 765703204305715238) (lf 13724936103172250435636) (lf 13724936103172250435636))) (node (node (lf 103914386137229) (lf 7896107269240841109532) (lf 103914386137229) (lf 103914386137229)) (node (lf 8389107771) (lf 6051207670890045292552) (lf 8389107771) (lf 8389107771)) (node (lf 1794139) (lf 747678910191550484) (lf 1794139) (lf 1794139)) (node (lf 3195157) (lf 9076843012845057409066) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1188989886728896521) (lf 3539287) (lf 127551537053800) (lf 1188989886728896521)) (node (lf 57727112224777) (lf 8043744288718243676218) (lf 57727112224777) (lf 57727112224777)) (node (lf 179226167279687) (lf 6051198665889813790732) (lf 179226167279687) (lf 179226167279687)) (node (lf 1062977070777794724) (lf 8781388854094412939290) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 96217938911367) (lf 7822122127965194256400) (lf 96217938911367) (lf 96217938911367)) (node (lf 1433647) (lf 882794047583322132) (lf 1433647) (lf 1433647)) (node (lf 130305886822541) (lf 9076680866765797359628) (lf 130305886822541) (lf 130305886822541)) (node (lf 8855504637150434525356) (lf 7748515306650433257508) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 13745439023113) (lf 8043735262827291246616) (lf 13745439023113) (lf 13745439023113)) (node (lf 11437260579666835849238) (lf 107762944999492) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 990910679573217428) (lf 7305676343195658960910) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 136905775456441) (lf 8781559997477323096102) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 86441664369572614550798350) (lf 7895963155152276619294) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1564735) (lf 7748371176069194350600) (lf 1564735) (lf 1564735)) (node (lf 8191345281055680184474) (lf 909808496777183252) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3440925) (lf 9076707919149887209540) (lf 3440925) (lf 3440925)))) (node (node (node (lf 7379454317793297612932) (lf 3285391) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 128104984289417) (lf 765700456466169864) (lf 128104984289417) (lf 128104984289417)) (node (lf 1646665) (lf 675616917704327180) (lf 1646665) (lf 1646665)) (node (lf 1621361843598065704) (lf 9076563780872066908186) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 79724190736521) (lf 7379481334988652527632) (lf 79724190736521) (lf 79724190736521)) (node (lf 131404458746027) (lf 945838393777602582) (lf 131404458746027) (lf 131404458746027)) (node (lf 61028197523471) (lf 945832895347048460) (lf 61028197523471) (lf 61028197523471)) (node (lf 16040943791) (lf 8781559996377811468324) (lf 16040943791) (lf 16040943791))) (node (node (lf 1269787) (lf 6862945485923151052828) (lf 1269787) (lf 1269787)) (node (lf 3825655833) (lf 115459526443090) (lf 3825655833) (lf 3825655833)) (node (lf 122609976631495) (lf 8707773007988211138574) (lf 122609976631495) (lf 122609976631495)) (node (lf 114852675792889672658288700) (lf 1071947978967466022) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 270353) (lf 7527109338470707314718) (lf 270353) (lf 270353)) (node (lf 1564831) (lf 7453250292487068925960) (lf 1564831) (lf 1564831)) (node (lf 14832853149) (lf 9076491721079005593622) (lf 14832853149) (lf 14832853149)) (node (lf 3326247) (lf 107760327753796) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 10000343173) (lf 3473729) (lf 1044946172009840714) (lf 10000343173)) (node (lf 1026915284316102788) (lf 7822230227550390878248) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1614019) (lf 8560235080896750436360) (lf 1614019) (lf 1614019)) (node (lf 14966972575) (lf 7453376400973216923670) (lf 14966972575) (lf 14966972575))) (node (node (lf 42334217707533) (lf 3416479) (lf 42334217707533) (lf 42334217707533)) (node (lf 59926403964941) (lf 909815644810723340) (lf 59926403964941) (lf 59926403964941)) (node (lf 1044945627757707400) (lf 8560027917512914272268) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040943819) (lf 9076843004048964386842) (lf 16040943819) (lf 16040943819))) (node (node (lf 954848893111279748) (lf 7895909108658213191704) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 16174686383) (lf 882795697723179044) (lf 16174686383) (lf 16174686383)) (node (lf 5436416017) (lf 6272568603073497448462) (lf 5436416017) (lf 5436416017)) (node (lf 974931) (lf 1107975676206415908) (lf 974931) (lf 974931))) (node (node (lf 33537051025429) (lf 7896026204447548293148) (lf 33537051025429) (lf 33537051025429)) (node (lf 11585104751533025091626) (lf 630578722809937928) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 8120901657) (lf 6051225691885624573972) (lf 8120901657) (lf 8120901657)) (node (lf 3482023) (lf 8560199070791429079082) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13355835527) (lf 3424585) (lf 1062964968565866578) (lf 13355835527)) (node (lf 1035927981531660455) (lf 8043618181331607306286) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 125908377247941) (lf 5682236762817187397644) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925349) (lf 1062931983217033238) (lf 1925349) (lf 1925349))) (node (node (lf 3154255887) (lf 5756068777307456864272) (lf 3154255887) (lf 3154255887)) (node (lf 130304007577765) (lf 945833995731091470) (lf 130304007577765) (lf 130304007577765)) (node (lf 59929625468997) (lf 7453250294686092181516) (lf 59929625468997) (lf 59929625468997)) (node (lf 139104127639725) (lf 747687706284572708) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 118207768879239) (lf 9297942723055982067736) (lf 118207768879239) (lf 118207768879239)) (node (lf 12416622757) (lf 1107976778603741222) (lf 12416622757) (lf 12416622757)) (node (lf 51132995510293) (lf 7453223274187839537166) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130775) (lf 8707745999584586399782) (lf 16712130775) (lf 16712130775))) (node (node (lf 8117414157133615939732) (lf 8043699236229295472668) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 4094009373) (lf 675614719083724808) (lf 4094009373) (lf 4094009373)) (node (lf 67626072694859) (lf 765693308298412052) (lf 67626072694859) (lf 67626072694859)) (node (lf 3162391) (lf 1062942978735964202) (lf 3162391) (lf 3162391)))) (node (node (node (lf 110510650499207) (lf 3440993) (lf 129750560309356) (lf 110510650499207)) (node (lf 92919941079177) (lf 9150512912042392404040) (lf 92919941079177) (lf 92919941079177)) (node (lf 113812943986823) (lf 7453151215494289850380) (lf 113812943986823) (lf 113812943986823)) (node (lf 15638257831) (lf 7305658335394219212826) (lf 15638257831) (lf 15638257831))) (node (node (lf 783713206245908614) (lf 6862900443329807499280) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 61026049810447) (lf 1044923634168954900) (lf 61026049810447) (lf 61026049810447)) (node (lf 1062962225558880396) (lf 8781541968785162420236) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1957999) (lf 882795694703280164) (lf 1957999) (lf 1957999))) (node (node (lf 84628054252200188107210760) (lf 6420178592157042720796) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16577405111) (lf 1044943976006484038) (lf 16577405111) (lf 16577405111)) (node (lf 1761367) (lf 765690009763528718) (lf 1761367) (lf 1761367)) (node (lf 136905708208312) (lf 8560235097389424853030) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 122606218076303) (lf 6862972508620426952734) (lf 122606218076303) (lf 122606218076303)) (node (lf 4228309039) (lf 9076536749378697986056) (lf 4228309039) (lf 4228309039)) (node (lf 999919527894007962) (lf 945837293796212756) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3490079) (lf 9076743947946906239044) (lf 3490079) (lf 3490079)))) (node (node (node (lf 221197) (lf 3482023) (lf 221197) (lf 221197)) (node (lf 8560118005452542083208) (lf 945844441561317384) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 40136939708425) (lf 6125012663782550487052) (lf 40136939708425) (lf 40136939708425)) (node (lf 136904835899593) (lf 9076680874462378754074) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 792721505079378056) (lf 7822230214356251344912) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 131403384938639) (lf 88520753365014) (lf 131403384938639) (lf 131403384938639)) (node (lf 113813078204559) (lf 9076842996352382992396) (lf 113813078204559) (lf 113813078204559)) (node (lf 1974385) (lf 8560235096289913225252) (lf 1974385) (lf 1974385))) (node (node (lf 6107144219) (lf 9297915703657241051164) (lf 6107144219) (lf 6107144219)) (node (lf 8120639513) (lf 129753177555052) (lf 8120639513) (lf 8120639513)) (node (lf 118211661586583) (lf 909805198242299918) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980476092) (lf 7305793452179133595690) (lf 16980476092) (lf 16980476092))) (node (node (lf 1319057) (lf 8043618172535514284062) (lf 1319057) (lf 1319057)) (node (lf 1056831) (lf 8781415865796572561416) (lf 1056831) (lf 1056831)) (node (lf 16980353229) (lf 738672810448420886) (lf 16980353229) (lf 16980353229)) (node (lf 3244331) (lf 9076707920249398837318) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 11074117765) (lf 3178821) (lf 9076861044835752968266) (lf 11074117765)) (node (lf 30239724216359) (lf 8043618178033072422952) (lf 30239724216359) (lf 30239724216359)) (node (lf 1613893) (lf 945830696726446088) (lf 1613893) (lf 1613893)) (node (lf 778321) (lf 8560199059796312801302) (lf 778321) (lf 778321))) (node (node (lf 112709673787525) (lf 3539325) (lf 112709673787525) (lf 112709673787525)) (node (lf 90673421238059478307651596) (lf 1107974028415385612) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 120410416455883) (lf 738667312890281996) (lf 120410416455883) (lf 120410416455883)) (node (lf 1941613) (lf 1071941381495046170) (lf 1941613) (lf 1941613))) (node (node (lf 1237015) (lf 7379409281792660979736) (lf 1237015) (lf 1237015)) (node (lf 11879653521) (lf 1044925284308811812) (lf 11879653521) (lf 11879653521)) (node (lf 1522266157846528083) (lf 675618017618608142) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 8121131061) (lf 7305676356389798494246) (lf 8121131061) (lf 8121131061))) (node (node (lf 85837127663781805736280076) (lf 7600896313666168111132) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12819325099) (lf 7453124191697502322696) (lf 12819325099) (lf 12819325099)) (node (lf 14564384921) (lf 693635714663006228) (lf 14564384921) (lf 14564384921)) (node (lf 3211529) (lf 909820591405088810) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7305658333200028598407) (lf 3195219) (lf 9076870056433054236754) (lf 7305658333200028598407)) (node (lf 1384489) (lf 9298113875234985246772) (lf 1384489) (lf 1384489)) (node (lf 7822338331541218279556) (lf 7453124193896525578252) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925315) (lf 1107967979625021462) (lf 1925315) (lf 1925315))) (node (node (lf 43433863553039) (lf 7526956208386795044880) (lf 43433863553039) (lf 43433863553039)) (node (lf 130303739076749) (lf 78073513123854) (lf 130303739076749) (lf 130303739076749)) (node (lf 121509793849541) (lf 8781415867995595816972) (lf 121509793849541) (lf 121509793849541)) (node (lf 139104396091597) (lf 7748398213060121411620) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 118209782210711) (lf 8043618169236979400728) (lf 118209782210711) (lf 118209782210711)) (node (lf 12148056213) (lf 909820594022334506) (lf 12148056213) (lf 12148056213)) (node (lf 119311307530389) (lf 738668411999256590) (lf 119311307530389) (lf 119311307530389)) (node (lf 135805189939383) (lf 7453376409769309945894) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 17044242358287) (lf 8855419025868775440412) (lf 17044242358287) (lf 17044242358287)) (node (lf 12685107373) (lf 8559982879317617229832) (lf 12685107373) (lf 12685107373)) (node (lf 121510733439179) (lf 7748515297854340235284) (lf 121510733439179) (lf 121510733439179)) (node (lf 3326231) (lf 1107978974741299242) (lf 3326231) (lf 3326231)))) (node (node (node (lf 110510650499205) (lf 3539297) (lf 1108016358405095534) (lf 110510650499205)) (node (lf 101716168335497) (lf 10805583988) (lf 101716168335497) (lf 101716168335497)) (node (lf 118211393151111) (lf 666609718852222988) (lf 118211393151111) (lf 118211393151111)) (node (lf 16577781959) (lf 747682208323780634) (lf 16577781959) (lf 16577781959))) (node (node (lf 927837191354310790) (lf 8043492064049366286352) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 97318524510351) (lf 725164212468531222) (lf 97318524510351) (lf 97318524510351)) (node (lf 44535523139655) (lf 7748542315054057996300) (lf 44535523139655) (lf 44535523139655)) (node (lf 201218077605934) (lf 8560181053094384680996) (lf 201218077605934) (lf 201218077605934))) (node (node (lf 119307280507017) (lf 7379409283991684235292) (lf 119307280507017) (lf 119307280507017)) (node (lf 12819292311) (lf 108862456676422) (lf 12819292311) (lf 12819292311)) (node (lf 65426781003799) (lf 882783600075374606) (lf 65426781003799) (lf 65426781003799)) (node (lf 68727731871803) (lf 9076743931454231822374) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 8191075032088930599054) (lf 6862999530218191224862) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12819325103) (lf 7453232278088559411208) (lf 12819325103) (lf 12819325103)) (node (lf 6241820749) (lf 1062930884108058644) (lf 6241820749) (lf 6241820749)) (node (lf 3260709) (lf 1044942873877610564) (lf 3260709) (lf 3260709)))) (node (node (node (lf 352271) (lf 3277173) (lf 352271) (lf 352271)) (node (lf 3154485291) (lf 88519813791752) (lf 3154485291) (lf 3154485291)) (node (lf 119310502125765) (lf 7748326142271943819276) (lf 119310502125765) (lf 119310502125765)) (node (lf 136905372803241) (lf 8560181047596826542106) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 46731190542357) (lf 7527172381168909221904) (lf 46731190542357) (lf 46731190542357)) (node (lf 8781442908838841073806) (lf 882794047985975322) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 122609439662223) (lf 1062926486061547532) (lf 122609439662223) (lf 122609439662223)) (node (lf 111225898279994892218925104) (lf 9076743930354720194596) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 50031738740763) (lf 8043555121041219354652) (lf 50031738740763) (lf 50031738740763)) (node (lf 16711622839) (lf 5239505895649074839560) (lf 16711622839) (lf 16711622839)) (node (lf 135804116066455) (lf 945833994858676238) (lf 135804116066455) (lf 135804116066455)) (node (lf 16040845503) (lf 882798993238163498) (lf 16040845503) (lf 16040845503))) (node (node (lf 1315079681447624741) (lf 7600959365160463040542) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 96718788214909369626001440) (lf 7453367386077380771848) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376087583) (lf 7305676347593705472022) (lf 6376087583) (lf 6376087583)) (node (lf 3506477) (lf 9076743949046417866822) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 13221798021) (lf 3293509) (lf 1071967770176766026) (lf 13221798021)) (node (lf 161631833489447) (lf 8855337967672552390696) (lf 161631833489447) (lf 161631833489447)) (node (lf 178126521434181) (lf 1062924286635638792) (lf 178126521434181) (lf 178126521434181)) (node (lf 1827037) (lf 8707809041183276679190) (lf 1827037) (lf 1827037))) (node (node (lf 112711552966797) (lf 878304192522305566) (lf 112711552966797) (lf 112711552966797)) (node (lf 130304007577771) (lf 725164211931660302) (lf 130304007577771) (lf 130304007577771)) (node (lf 981897982156300482) (lf 7453232280287582666764) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 68726792233005) (lf 84670583570458) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 47832447049751) (lf 7379454317788934766616) (lf 47832447049751) (lf 47832447049751)) (node (lf 12483739828) (lf 765703206922960934) (lf 12483739828) (lf 12483739828)) (node (lf 119860996235458) (lf 7748326143371455447054) (lf 119860996235458) (lf 119860996235458)) (node (lf 68727597867093) (lf 8707628905994274553894) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 121506572230805) (lf 9150422815860589019164) (lf 121506572230805) (lf 121506572230805)) (node (lf 1548349) (lf 6272559592575707807752) (lf 1548349) (lf 1548349)) (node (lf 16711885001) (lf 7231871355800711905300) (lf 16711885001) (lf 16711885001)) (node (lf 3457297) (lf 945849388424118314) (lf 3457297) (lf 3457297)))) (node (node (node (lf 40134926016521) (lf 3539285) (lf 1108000965242306642) (lf 40134926016521)) (node (lf 57727112241189) (lf 8043681238323460374586) (lf 57727112241189) (lf 57727112241189)) (node (lf 1630279) (lf 639588120685297676) (lf 1630279) (lf 1630279)) (node (lf 15638241445) (lf 7231862351899992031258) (lf 15638241445) (lf 15638241445))) (node (node (lf 87420906365063) (lf 5829873768000938803216) (lf 87420906365063) (lf 87420906365063)) (node (lf 8707655931444491223180) (lf 725164212334313492) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 121509793849485) (lf 7305793435686459179020) (lf 121509793849485) (lf 121509793849485)) (node (lf 130307497500845) (lf 765702104391434276) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 963870386419859607) (lf 9298059816646293913624) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 1499191) (lf 93469293887530) (lf 1499191) (lf 1499191)) (node (lf 119311307415701) (lf 7748380186566983991310) (lf 119311307415701) (lf 119311307415701)) (node (lf 113643749955258445950812216) (lf 9076689888258703278118) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 52228882915343) (lf 6715371534432717832222) (lf 52228882915343) (lf 52228882915343)) (node (lf 12685058205) (lf 6272631650169745866760) (lf 12685058205) (lf 12685058205)) (node (lf 122610245066907) (lf 891794097865015316) (lf 122610245066907) (lf 122610245066907)) (node (lf 3490073) (lf 7748524331441874059332) (lf 3490073) (lf 3490073)))) (node (node (node (lf 110512261177481) (lf 3342697) (lf 110512261177481) (lf 110512261177481)) (node (lf 128104984289445) (lf 725162012505718792) (lf 128104984289445) (lf 128104984289445)) (node (lf 7896134315035445444742) (lf 7231799293808627335180) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1908841) (lf 7748398207562563272730) (lf 1908841) (lf 1908841))) (node (node (lf 82208726765350394861289480) (lf 7379454313390888255504) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 105015105904807) (lf 882794047717539862) (lf 105015105904807) (lf 105015105904807)) (node (lf 43435743043599) (lf 909804098730672140) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175194319) (lf 9076689887159191650340) (lf 16175194319) (lf 16175194319))) (node (node (lf 7969714099905612644488) (lf 8043492070646436053020) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 16577388695) (lf 111061479931978) (lf 16577388695) (lf 16577388695)) (node (lf 119311441748167) (lf 891790799330131982) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727732019293) (lf 1044926381203193894) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1318945) (lf 6863008537417445982238) (lf 1318945) (lf 1318945)) (node (lf 12819292319) (lf 9076545756577952743432) (lf 12819292319) (lf 12819292319)) (node (lf 8389369885) (lf 81372048687124) (lf 8389369885) (lf 8389369885)) (node (lf 3211559) (lf 1071964471239229508) (lf 3211559) (lf 3211559)))) (node (node (node (lf 614443) (lf 3424633) (lf 614443) (lf 614443)) (node (lf 129205167055019) (lf 725160913262510092) (lf 129205167055019) (lf 129205167055019)) (node (lf 119310502125705) (lf 9076491715581447454732) (lf 119310502125705) (lf 119310502125705)) (node (lf 9150666052579048063144) (lf 909811794909413402) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1243039680132481045) (lf 9298059812248247402512) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 3288719405) (lf 1044923634571608090) (lf 3288719405) (lf 3288719405)) (node (lf 999912930287337614) (lf 1107962482066882572) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 132507124990184) (lf 9076843009546522525732) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 120409073885339) (lf 7379481341585722294300) (lf 120409073885339) (lf 120409073885339)) (node (lf 12416524441) (lf 6051162634893771505672) (lf 12416524441) (lf 12416524441)) (node (lf 9076770979996205891734) (lf 1044913187063660558) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 15973728446) (lf 7748524317148222898218) (lf 15973728446) (lf 15973728446))) (node (node (lf 99517413531813) (lf 8043708244528061857822) (lf 99517413531813) (lf 99517413531813)) (node (lf 1564833) (lf 9076680864566774104072) (lf 1564833) (lf 1564833)) (node (lf 14967070935) (lf 765694407810039830) (lf 14967070935) (lf 14967070935)) (node (lf 3473719) (lf 1062958371496099910) (lf 3473719) (lf 3473719)))))) (node (node (node (node (node (lf 1597575) (lf 3375425) (lf 945866980207509578) (lf 1597575)) (node (lf 125906229502117) (lf 7379472340983537303592) (lf 125906229502117) (lf 125906229502117)) (node (lf 1515681) (lf 909801899304763400) (lf 1515681) (lf 1515681)) (node (lf 1827031) (lf 882787998121885718) (lf 1827031) (lf 1827031))) (node (node (lf 5167620109) (lf 3187075) (lf 5167620109) (lf 5167620109)) (node (lf 1417261) (lf 765700456734605324) (lf 1417261) (lf 1417261)) (node (lf 128107668906121) (lf 7305649320498383061004) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040960235) (lf 945840592331096090) (lf 16040960235) (lf 16040960235))) (node (node (lf 117108525670533) (lf 6862891440528599253016) (lf 117108525670533) (lf 117108525670533)) (node (lf 11879702701) (lf 88521021800474) (lf 11879702701) (lf 11879702701)) (node (lf 5436465225) (lf 666610817961197582) (lf 5436465225) (lf 5436465225)) (node (lf 1007733) (lf 1071946879053185060) (lf 1007733) (lf 1007733))) (node (node (lf 119859250954395) (lf 9297969746852769595420) (lf 119859250954395) (lf 119859250954395)) (node (lf 34638576050203) (lf 7748263089678137262088) (lf 34638576050203) (lf 34638576050203)) (node (lf 8120901717) (lf 1107963581578510350) (lf 8120901717) (lf 8120901717)) (node (lf 3187075) (lf 9076689890457726533674) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13355786375) (lf 3260743) (lf 1044950570056351826) (lf 13355786375)) (node (lf 100617059360903) (lf 7527172396562072010796) (lf 100617059360903) (lf 100617059360903)) (node (lf 125908377215173) (lf 1107960283043627016) (lf 125908377215173) (lf 125908377215173)) (node (lf 1777825) (lf 1044917584707518486) (lf 1777825) (lf 1777825))) (node (node (lf 918828892453707908) (lf 981891933633462330) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 130304812884139) (lf 891801246435426318) (lf 130304812884139) (lf 130304812884139)) (node (lf 59928551710789) (lf 747674512145039372) (lf 59928551710789) (lf 59928551710789)) (node (lf 132507057873101) (lf 7748380198661611896868) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 87421443301511) (lf 7379481339386699038744) (lf 87421443301511) (lf 87421443301511)) (node (lf 1482805) (lf 1044926383820439590) (lf 1482805) (lf 1482805)) (node (lf 64327135158293) (lf 6272631653468280750094) (lf 64327135158293) (lf 64327135158293)) (node (lf 2023543) (lf 7453367402570055188518) (lf 2023543) (lf 2023543))) (node (node (lf 121506572181645) (lf 8043681221830785957916) (lf 121506572181645) (lf 121506572181645)) (node (lf 4094074925) (lf 7453160220494521352200) (lf 4094074925) (lf 4094074925)) (node (lf 67626206978075) (lf 7305676346494193844244) (lf 67626206978075) (lf 67626206978075)) (node (lf 3277077) (lf 1044928580226449450) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1188989886728962057) (lf 3318163) (lf 1108013059870212200) (lf 1188989886728962057)) (node (lf 89464347826477860678565896) (lf 8855419042361449857082) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 179226167328839) (lf 6124985642184786214924) (lf 179226167328839) (lf 179226167328839)) (node (lf 16040927463) (lf 738675009069023258) (lf 16040927463) (lf 16040927463))) (node (node (lf 113810124955783) (lf 8043483056850111528976) (lf 113810124955783) (lf 113810124955783)) (node (lf 34637770743847) (lf 891801246838079508) (lf 34637770743847) (lf 34637770743847)) (node (lf 130306960629901) (lf 882782500966400012) (lf 130306960629901) (lf 130306960629901)) (node (lf 9298240007368015970476) (lf 8560172045895129923620) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 48929945346069) (lf 8043744270026546003992) (lf 48929945346069) (lf 48929945346069)) (node (lf 11437512784544570728470) (lf 107762945048644) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 972894631594852500) (lf 7453250295785603809294) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 136905775325369) (lf 909818391979180070) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 87421577519247) (lf 8043537107742221467678) (lf 87421577519247) (lf 87421577519247)) (node (lf 4228341815) (lf 8560027915313891016712) (lf 4228341815) (lf 4228341815)) (node (lf 999920078253867162) (lf 8707809040083765051412) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3473693) (lf 909834885056249924) (lf 3473693) (lf 3473693)))) (node (node (node (lf 7379454317793767399558) (lf 3309935) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 6789194545579406164104) (lf 882794046778015752) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 44535120453701) (lf 9076473701182937939980) (lf 44535120453701) (lf 44535120453701)) (node (lf 132506789404873) (lf 765696607235948570) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 97316511015053) (lf 7600842263873569800208) (lf 97316511015053) (lf 97316511015053)) (node (lf 131403384971407) (lf 1062938032812687382) (lf 131403384971407) (lf 131403384971407)) (node (lf 100949364644900102929432590) (lf 9076743917160580661260) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040911055) (lf 909817292467552292) (lf 16040911055) (lf 16040911055))) (node (node (lf 2080612379) (lf 7379454319987958022172) (lf 2080612379) (lf 2080612379)) (node (lf 3825639449) (lf 1062977066213671016) (lf 3825639449) (lf 3825639449)) (node (lf 135804653068499) (lf 8781559984283183562766) (lf 135804653068499) (lf 135804653068499)) (node (lf 114852675792889672121417788) (lf 1107976775718043686) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1319071) (lf 7600896314765679738910) (lf 1319071) (lf 1319071)) (node (lf 516157) (lf 7748398197666958622728) (lf 516157) (lf 516157)) (node (lf 14832804045) (lf 693636814174634006) (lf 14832804045) (lf 14832804045)) (node (lf 3424553) (lf 1107993268660912196) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 11074084997) (lf 3506497) (lf 9076843030437243453514) (lf 11074084997)) (node (lf 1026919682362613892) (lf 7379517376979811090472) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1630403) (lf 8781596009781667708936) (lf 1630403) (lf 1630403)) (node (lf 1826975) (lf 7748524306153106620438) (lf 1826975) (lf 1826975))) (node (node (lf 42334217805837) (lf 3441021) (lf 42334217805837) (lf 42334217805837)) (node (lf 59926672416805) (lf 945844441829752844) (lf 59926672416805) (lf 59926672416805)) (node (lf 1044953874296258696) (lf 8781388846397831544844) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16040943787) (lf 1044919784133427226) (lf 16040943787) (lf 16040943787))) (node (node (lf 954862087519273109) (lf 8043483061248158040088) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 11879686313) (lf 891802896977936420) (lf 11879686313) (lf 11879686313)) (node (lf 7583965201) (lf 7453160223793056235534) (lf 7583965201) (lf 7583965201)) (node (lf 1007699) (lf 90168141709348) (lf 1007699) (lf 1007699))) (node (node (lf 33537051025421) (lf 8043600157037493141532) (lf 33537051025421) (lf 33537051025421)) (node (lf 12685107371) (lf 5682236760618164142088) (lf 12685107371) (lf 12685107371)) (node (lf 14564384981) (lf 8559982885914686996500) (lf 14564384981) (lf 14564384981)) (node (lf 3514795) (lf 8781559999676346351658) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11208417415) (lf 3457357) (lf 9076861049233799479378) (lf 11208417415)) (node (lf 1035923583082487942) (lf 8043618184630142189620) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 125907840311429) (lf 6051171644292049518604) (lf 125907840311429) (lf 125907840311429)) (node (lf 1876163) (lf 1071939182471790614) (lf 1876163) (lf 1876163))) (node (node (lf 5301739535) (lf 5829855753602429288464) (lf 5301739535) (lf 5301739535)) (node (lf 130304007577741) (lf 1044923633766301710) (lf 130304007577741) (lf 130304007577741)) (node (lf 59928551661581) (lf 7748398199865981878284) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307900154029) (lf 7231889378995314442276) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 118209782161559) (lf 7379508360984463310872) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416622741) (lf 91270270631974) (lf 12416622741) (lf 12416622741)) (node (lf 64327135043605) (lf 7748371179367729233934) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130743) (lf 882796794214907942) (lf 16712130743) (lf 16712130743))) (node (node (lf 8117414157133615939724) (lf 8043708243428550230044) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8389107757) (lf 6051225685288554807304) (lf 8389107757) (lf 8389107757)) (node (lf 50033349713947) (lf 9076563777573532024852) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211543) (lf 1071950177588068394) (lf 3211543) (lf 3211543)))) (node (node (node (lf 92919001325703) (lf 3473761) (lf 1108015258893467756) (lf 92919001325703)) (node (lf 128104447402149) (lf 88519813898248) (lf 128104447402149) (lf 128104447402149)) (node (lf 127008023060679) (lf 7748299120674179547148) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577847527) (lf 7453232287984164061210) (lf 16577847527) (lf 16577847527))) (node (node (lf 927828394321764486) (lf 7379409277394614468624) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 61027123585063) (lf 1062938032678469652) (lf 61027123585063) (lf 61027123585063)) (node (lf 1062970472097464460) (lf 891789699818504204) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 62129856700463) (lf 9076680879959936892964) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 84628054252200188107194376) (lf 6641539521041959993372) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 101717107859607) (lf 1071965573770756166) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106488855) (lf 9076563774274997141518) (lf 48934106488855) (lf 48934106488855)) (node (lf 1121531562716496056) (lf 8707809049979369701414) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 105014031999119) (lf 7379481342685233922078) (lf 105014031999119) (lf 105014031999119)) (node (lf 4228309023) (lf 738665113867026440) (lf 4228309023) (lf 4228309023)) (node (lf 6241869901) (lf 1044916485195890708) (lf 6241869901) (lf 6241869901)) (node (lf 3178789) (lf 945863682075279428) (lf 3178789) (lf 3178789)))) (node (node (node (lf 352269) (lf 3506545) (lf 352269) (lf 352269)) (node (lf 8560118009301034123400) (lf 1044923633363648520) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 57729259986953) (lf 6272586616372495335436) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835899561) (lf 882790197547794458) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 792721505079361672) (lf 7379517363785671557136) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 131404458745999) (lf 738678859909857306) (lf 131404458745999) (lf 131404458745999)) (node (lf 131406606491851) (lf 1044912087552032780) (lf 131406606491851) (lf 131406606491851)) (node (lf 62129856946281) (lf 8707809048879858073636) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 50031738724379) (lf 6862963500321660567580) (lf 50031738724379) (lf 50031738724379)) (node (lf 12416639157) (lf 129753177604204) (lf 12416639157) (lf 12416639157)) (node (lf 135804116164759) (lf 8560235084195285319694) (lf 135804116164759) (lf 135804116164759)) (node (lf 16980345020) (lf 7453367404769078444074) (lf 16980345020) (lf 16980345020))) (node (node (lf 1351717) (lf 8855274911780210950174) (lf 1351717) (lf 1351717)) (node (lf 499769) (lf 765686711228645384) (lf 499769) (lf 499769)) (node (lf 14832738461) (lf 7453232285785140805654) (lf 14832738461) (lf 14832738461)) (node (lf 3309867) (lf 909835984567877702) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 13221601413) (lf 3195205) (lf 1062960570922008650) (lf 13221601413)) (node (lf 1324087980348211239) (lf 7822320299542938452008) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 46734412161093) (lf 8707908112678497615880) (lf 46734412161093) (lf 46734412161093)) (node (lf 761937) (lf 909809595886157846) (lf 761937) (lf 761937))) (node (node (lf 112711552868493) (lf 3383707) (lf 112711552868493) (lf 112711552868493)) (node (lf 90673421238059478307602444) (lf 88520082276364) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 129206509478091) (lf 6272640659568023879692) (lf 129206509478091) (lf 129206509478091)) (node (lf 68727060930637) (lf 9076870025646728658970) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 30238650343447) (lf 8043492068447412797464) (lf 30238650343447) (lf 30238650343447)) (node (lf 16174686377) (lf 1071946882073083940) (lf 16174686377) (lf 16174686377)) (node (lf 120410953392339) (lf 6051225688587089690638) (lf 120410953392339) (lf 120410953392339)) (node (lf 8389566549) (lf 7453250308979743342630) (lf 8389566549) (lf 8389566549))) (node (node (lf 85837127663781805736230924) (lf 7896044218846057807900) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12819325083) (lf 7748272096877392019464) (lf 12819325083) (lf 12819325083)) (node (lf 14564368585) (lf 8781388850795878055956) (lf 14564368585) (lf 14564368585)) (node (lf 3293449) (lf 8560235099588448108586) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1122313) (lf 3277139) (lf 1071972168223277138) (lf 1122313)) (node (lf 26940786663461) (lf 8043744285419708792884) (lf 26940786663461) (lf 26940786663461)) (node (lf 8412634141899923931268) (lf 7748272099076415275020) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 128658297356482) (lf 82471560314902) (lf 128658297356482) (lf 128658297356482))) (node (node (lf 3154370575) (lf 7822104113566684741648) (lf 3154370575) (lf 3154370575)) (node (lf 130304812884109) (lf 88520216494094) (lf 130304812884109) (lf 130304812884109)) (node (lf 130305886871749) (lf 765688910251900940) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104396091565) (lf 8560054952304818077732) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 118209782145159) (lf 7822320290746845429784) (lf 118209782145159) (lf 118209782145159)) (node (lf 101716973625493) (lf 945849391041364010) (lf 101716973625493) (lf 101716973625493)) (node (lf 121510330785989) (lf 9076536752677232869390) (lf 121510330785989) (lf 121510330785989)) (node (lf 1117028512710705334) (lf 7748524314949199642662) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 34636696870935) (lf 9150566931048665137180) (lf 34636696870935) (lf 34636696870935)) (node (lf 12685107357) (lf 693629117190586376) (lf 12685107357) (lf 12685107357)) (node (lf 121510733439131) (lf 882786898610257940) (lf 121510733439131) (lf 121510733439131)) (node (lf 3408153) (lf 93466676592682) (lf 3408153) (lf 3408153)))) (node (node (node (lf 110511187370117) (lf 3178857) (lf 135248118464628) (lf 110511187370117)) (node (lf 128105521160359) (lf 725156514947497992) (lf 128105521160359) (lf 128105521160359)) (node (lf 127007486173319) (lf 5682272791614206427148) (lf 127007486173319) (lf 127007486173319)) (node (lf 16577781927) (lf 9076545766473557393434) (lf 16577781927) (lf 16577781927))) (node (node (lf 1187857) (lf 8855148803294062952464) (lf 1187857) (lf 1187857)) (node (lf 131403519221931) (lf 738678859641421846) (lf 131403519221931) (lf 131403519221931)) (node (lf 61028331806791) (lf 8560199054298754662412) (lf 61028331806791) (lf 61028331806791)) (node (lf 16175194347) (lf 8707755005684329529380) (lf 16175194347) (lf 16175194347))) (node (node (lf 101715094446217) (lf 7526983236581629083676) (lf 101715094446217) (lf 101715094446217)) (node (lf 16577454263) (lf 945866983227408458) (lf 16577454263) (lf 16577454263)) (node (lf 52232641372183) (lf 882783600478027790) (lf 52232641372183) (lf 52232641372183)) (node (lf 68727732084845) (lf 945847189400862758) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 8191210140627843104918) (lf 7379508364282998194206) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12819325087) (lf 7748380183268449107976) (lf 12819325087) (lf 12819325087)) (node (lf 6241820701) (lf 1071938082960162836) (lf 6241820701) (lf 6241820701)) (node (lf 3309861) (lf 1062957271984472132) (lf 3309861) (lf 3309861)))) (node (node (node (lf 614415) (lf 3252619) (lf 614415) (lf 614415)) (node (lf 1342104577880981547) (lf 1107974028146950152) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 128106595147973) (lf 8559982881516640485388) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789159081) (lf 891797396399898650) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 46732801155093) (lf 7822320286348798918672) (lf 46732801155093) (lf 46732801155093)) (node (lf 8781505959783715651726) (lf 891801247240732698) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 131405532684431) (lf 1071933684913651724) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507192107241) (lf 945846089889234980) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 6107389979) (lf 9297933718055750565916) (lf 6107389979) (lf 6107389979)) (node (lf 12416622761) (lf 5460866824533992112136) (lf 12416622761) (lf 12416622761)) (node (lf 9076798002144061571270) (lf 9076743918260092289038) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16510730462) (lf 9076680883258471776298) (lf 16510730462) (lf 16510730462))) (node (node (lf 160531650773029) (lf 7896107270340352737310) (lf 160531650773029) (lf 160531650773029)) (node (lf 1564861) (lf 7748515291257270468616) (lf 1564861) (lf 1564861)) (node (lf 6376054863) (lf 7453250300183650320406) (lf 6376054863) (lf 6376054863)) (node (lf 3522861) (lf 945864781586907206) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 7231862348606289805445) (lf 3342661) (lf 1107996566927343690) (lf 7231862348606289805445)) (node (lf 161631833538599) (lf 9298059825442386935848) (lf 161631833538599) (lf 161631833538599)) (node (lf 178126521466949) (lf 9076861008551869251592) (lf 178126521466949) (lf 178126521466949)) (node (lf 1827033) (lf 8781596017478249103382) (lf 1827033) (lf 1827033))) (node (node (lf 774704907479523460) (lf 954870334929666092) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 103915460059301) (lf 738678859104550926) (lf 103915460059301) (lf 103915460059301)) (node (lf 1053955576194228418) (lf 7748380185467472363532) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 1639378441600868428) (lf 1107970178916728858) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 1252030385236410391) (lf 7822176175558769311768) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 12483739828) (lf 882796797234806822) (lf 12483739828) (lf 12483739828)) (node (lf 119861130453186) (lf 8707556835206096961550) (lf 119861130453186) (lf 119861130453186)) (node (lf 68727597867061) (lf 8781415882289246978086) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 103914386186381) (lf 9297996768450533867548) (lf 103914386186381) (lf 103914386186381)) (node (lf 4094124085) (lf 7453151213295266594824) (lf 4094124085) (lf 4094124085)) (node (lf 14564270233) (lf 7453232284685629177876) (lf 14564270233) (lf 14564270233)) (node (lf 3490065) (lf 8707908131370195288106) (lf 3490065) (lf 3490065)))) (node (node (node (lf 40134926082057) (lf 3359063) (lf 1062977063193772136) (lf 40134926082057)) (node (lf 26940786663433) (lf 8043699252721969889338) (lf 26940786663433) (lf 26940786663433)) (node (lf 47834058006599) (lf 9076437672385918910476) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906676933) (lf 7305649328194964455450) (lf 15906676933) (lf 15906676933))) (node (node (lf 113809185431687) (lf 6198808649475800924176) (lf 113809185431687) (lf 113809185431687)) (node (lf 8707709976289488486540) (lf 738678859507204116) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130305886871693) (lf 7453367388276404027404) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127393965) (lf 9076563786369625047076) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 963870386017198214) (lf 7822338305145354944536) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 31339772698647) (lf 891820489163980868) (lf 31339772698647) (lf 31339772698647)) (node (lf 121510330671253) (lf 747675611254013966) (lf 121510330671253) (lf 121510330671253)) (node (lf 113643749955258445145505848) (lf 891803993872318502) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 52231030431771) (lf 6862945487022662680606) (lf 52231030431771) (lf 52231030431771)) (node (lf 16980091061) (lf 7231862342004387381256) (lf 16980091061) (lf 16980091061)) (node (lf 122610245001371) (lf 891794098267668500) (lf 122610245001371) (lf 122610245001371)) (node (lf 3522841) (lf 891820486144081988) (lf 3522841) (lf 3522841)))) (node (node (node (lf 6198790635083801870468) (lf 3244397) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 101716168319113) (lf 725164211529007112) (lf 101716168319113) (lf 101716168319113)) (node (lf 8486430125394151096454) (lf 7305586270103599759372) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66528037642313) (lf 8560054946807259938842) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 82209907429036952849072140) (lf 7822176171160722800656) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 96218744414351) (lf 891801246972297238) (lf 96218744414351) (lf 96218744414351)) (node (lf 52232104534031) (lf 8560235083095773691916) (lf 52232104534031) (lf 52232104534031)) (node (lf 16175194287) (lf 891802894360690724) (lf 16175194287) (lf 16175194287))) (node (node (lf 7969822190145161576596) (lf 8855148809891132719132) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 105015642742935) (lf 115459526393938) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804250415315) (lf 891790799732785166) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727732019261) (lf 1062940779310055462) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 270367) (lf 7379517371482252951582) (lf 270367) (lf 270367)) (node (lf 1564855) (lf 747672313121783816) (lf 1564855) (lf 1564855)) (node (lf 14832853205) (lf 1107966880381845524) (lf 14832853205) (lf 14832853205)) (node (lf 3227943) (lf 9076870048736472842308) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1155085) (lf 3449251) (lf 1155085) (lf 1155085)) (node (lf 102266259734699) (lf 725162012774154252) (lf 102266259734699) (lf 102266259734699)) (node (lf 128106595147913) (lf 693631316616495116) (lf 128106595147913) (lf 128106595147913)) (node (lf 8855486620552901755048) (lf 909811795312066586) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 99516339658901) (lf 5829873772398985314328) (lf 99516339658901) (lf 99516339658901)) (node (lf 3288719377) (lf 1062938033081122842) (lf 3288719377) (lf 3288719377)) (node (lf 1071970524325265550) (lf 76974002176012) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 132507124990128) (lf 1044925281691566116) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 120409073901723) (lf 8043564128240474112028) (lf 120409073901723) (lf 120409073901723)) (node (lf 16711622825) (lf 6124949611188743929864) (lf 16711622825) (lf 16711622825)) (node (lf 9076798002144061472918) (lf 1062927585170522126) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 135255903944894) (lf 8560181056392919564330) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 125905692598437) (lf 8043744273325080887326) (lf 125905692598437) (lf 125905692598437)) (node (lf 1548473) (lf 882780301943144456) (lf 1548473) (lf 1548473)) (node (lf 14967070927) (lf 9076563778673043652630) (lf 14967070927) (lf 14967070927)) (node (lf 3506487) (lf 1107994367904088134) (lf 3506487) (lf 3506487)))))) (node (node (node (node (node (lf 13020217476) (lf 3408193) (lf 9076743951245441122378) (lf 13020217476)) (node (lf 810742502202318980) (lf 7822203205952626606120) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1450145) (lf 9076707886164538376200) (lf 1450145) (lf 1450145)) (node (lf 14967038111) (lf 9076680872263355498518) (lf 14967038111) (lf 14967038111))) (node (node (lf 24740957921293) (lf 3219847) (lf 24740957921293) (lf 24740957921293)) (node (lf 24741897609229) (lf 882794047046451212) (lf 24741897609229) (lf 24741897609229)) (node (lf 1044953874296258756) (lf 7453223273088327909388) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 15906726091) (lf 8707908122574102265882) (lf 15906726091) (lf 15906726091))) (node (node (lf 117110136348821) (lf 7379400274593406222360) (lf 117110136348821) (lf 117110136348821)) (node (lf 11879702697) (lf 747687708901818404) (lf 11879702697) (lf 11879702697)) (node (lf 5436465169) (lf 666610818363850766) (lf 5436465169) (lf 5436465169)) (node (lf 958547) (lf 9076870031144286797860) (lf 958547) (lf 958547))) (node (node (lf 119859250970779) (lf 6863008536317934354460) (lf 119859250970779) (lf 119859250970779)) (node (lf 67624193450011) (lf 8707493781512778776584) (lf 67624193450011) (lf 67624193450011)) (node (lf 5973385241) (lf 78073513803790) (lf 5973385241) (lf 5973385241)) (node (lf 3350935) (lf 891806192895574058) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10134610055) (lf 3293511) (lf 1044950570459005010) (lf 10134610055)) (node (lf 127005875364007) (lf 7896161321232462676012) (lf 127005875364007) (lf 127005875364007)) (node (lf 117111478853765) (lf 74774978920456) (lf 117111478853765) (lf 117111478853765)) (node (lf 122060556402848) (lf 9076843001849941131286) (lf 122060556402848) (lf 122060556402848))) (node (node (lf 1171471) (lf 981901280086278228) (lf 1171471) (lf 1171471)) (node (lf 130303739125901) (lf 909815644944941070) (lf 130303739125901) (lf 130303739125901)) (node (lf 42336231399437) (lf 7231889365801174908940) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507057873069) (lf 747687705881919524) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 100615985504407) (lf 7600842268271616311320) (lf 100615985504407) (lf 100615985504407)) (node (lf 64324987297813) (lf 1062940782329954342) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327403610181) (lf 7231862345302922264590) (lf 64327403610181) (lf 64327403610181)) (node (lf 66528440148023) (lf 7748515307749944885286) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 121508719730837) (lf 9150485866255372320796) (lf 121508719730837) (lf 121508719730837)) (node (lf 4094074909) (lf 675614718681071624) (lf 4094074909) (lf 4094074909)) (node (lf 52232909840411) (lf 7748398204264028389396) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293461) (lf 1062942978333311018) (lf 3293461) (lf 3293461)))) (node (node (node (lf 84122371432583) (lf 3375457) (lf 1071986461874438252) (lf 84122371432583)) (node (lf 97318121824421) (lf 9150566947541339553850) (lf 97318121824421) (lf 97318121824421)) (node (lf 118211393167559) (lf 7231790286609372577804) (lf 118211393167559) (lf 118211393167559)) (node (lf 16577798375) (lf 9076536759274302636058) (lf 16577798375) (lf 16577798375))) (node (node (lf 113811198697607) (lf 6198817656675055681552) (lf 113811198697607) (lf 113811198697607)) (node (lf 25841409253391) (lf 909815645347594260) (lf 25841409253391) (lf 25841409253391)) (node (lf 1062970472097464516) (lf 7748524300655548481548) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 9298226494919463764140) (lf 8707745998485074772004) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 31337759301641) (lf 6198817663272125448220) (lf 31337759301641) (lf 31337759301641)) (node (lf 12416639143) (lf 909835987185123398) (lf 12416639143) (lf 12416639143)) (node (lf 990909030104334484) (lf 7748398200965493506062) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 136904835801273) (lf 9076707902657212792870) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 122606218076311) (lf 6862963501421172195358) (lf 122606218076311) (lf 122606218076311)) (node (lf 4228341807) (lf 8781388844198808289288) (lf 4228341807) (lf 4228341807)) (node (lf 999920078253801626) (lf 8781596016378737475604) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3490077) (lf 8781596042767016542276) (lf 3490077) (lf 3490077)))) (node (node (node (lf 7379454317793767399556) (lf 3408241) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 8560118009301034123428) (lf 891801246032773128) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 48933166964805) (lf 675616918106980364) (lf 48933166964805) (lf 48933166964805)) (node (lf 128108608430249) (lf 7305793443383040573466) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 97316510998665) (lf 7822203192758487072784) (lf 97316510998665) (lf 97316510998665)) (node (lf 105015105872015) (lf 1071945232067444758) (lf 105015105872015) (lf 105015105872015)) (node (lf 122609439695047) (lf 945832895749701644) (lf 122609439695047) (lf 122609439695047)) (node (lf 16040714415) (lf 9076707901557701165092) (lf 16040714415) (lf 16040714415))) (node (node (lf 32437673631771) (lf 7822176177757792567324) (lf 32437673631771) (lf 32437673631771)) (node (lf 3825541145) (lf 127554154299496) (lf 3825541145) (lf 3825541145)) (node (lf 122609976631447) (lf 909805197839646734) (lf 122609976631447) (lf 122609976631447)) (node (lf 114852675792886373586534460) (lf 91267653337126) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1319069) (lf 7822257243650597011486) (lf 1319069) (lf 1319069)) (node (lf 516153) (lf 8560054936911655288840) (lf 516153) (lf 516153)) (node (lf 16980353237) (lf 8781388851895389683734) (lf 16980353237) (lf 16980353237)) (node (lf 3457321) (lf 7748542346939895201862) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 13221568645) (lf 3522881) (lf 1044946172412493898) (lf 13221568645)) (node (lf 1026919682631049348) (lf 7896026211044618059816) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1663171) (lf 945830696323792904) (lf 1663171) (lf 1663171)) (node (lf 778333) (lf 891795197376643094) (lf 778333) (lf 778333))) (node (node (lf 86321394720901) (lf 3473789) (lf 86321394720901) (lf 86321394720901)) (node (lf 59927477723173) (lf 1044923633632083980) (lf 59927477723173) (lf 59927477723173)) (node (lf 1044953874296242312) (lf 738667312487628812) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 15772246187) (lf 1062934182240288794) (lf 15772246187) (lf 15772246187))) (node (node (lf 954862087250813060) (lf 6198817661073102192664) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 11879686289) (lf 909817295487451172) (lf 11879686289) (lf 11879686289)) (node (lf 1728595) (lf 7748308128972945932302) (lf 1728595) (lf 1728595)) (node (lf 8389599349) (lf 1107975676474867748) (lf 8389599349) (lf 8389599349))) (node (node (lf 85835946946058649289785356) (lf 7379535384781250838556) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12685107355) (lf 6051171642093026263048) (lf 12685107355) (lf 12685107355)) (node (lf 14564384969) (lf 693635714260353044) (lf 14564384969) (lf 14564384969)) (node (lf 3547567) (lf 909820591002435626) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355901063) (lf 3490125) (lf 1062964968968519762) (lf 13355901063)) (node (lf 1035927981128999046) (lf 7822320306140008218676) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 125908377182341) (lf 6124958620587021942796) (lf 125908377182341) (lf 125908377182341)) (node (lf 1925351) (lf 9076870023447705403414) (lf 1925351) (lf 1925351))) (node (node (lf 25840603766799) (lf 6862873421732043227152) (lf 25840603766799) (lf 25840603766799)) (node (lf 103915460010125) (lf 88520216444942) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344827939109294114947084) (lf 8560054939110678544396) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507057823949) (lf 7305676355290286866468) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 100615985488007) (lf 9297969744653746339864) (lf 100615985488007) (lf 100615985488007)) (node (lf 12685058213) (lf 882798996258062378) (lf 12685058213) (lf 12685058213)) (node (lf 102762974726248130400632852) (lf 8560027918612425900046) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905775308983) (lf 9076680881059448520742) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 8117414157133615890572) (lf 8043735265026314502172) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 8389107741) (lf 7305604282303086018568) (lf 8389107741) (lf 8389107741)) (node (lf 67626072694811) (lf 765693308701065236) (lf 67626072694811) (lf 67626072694811)) (node (lf 3277079) (lf 9076870034442821681194) (lf 3277079) (lf 3277079)))) (node (node (node (lf 110511187370119) (lf 3490145) (lf 1108016358136643694) (lf 110511187370119)) (node (lf 97318121824393) (lf 88520082333708) (lf 97318121824393) (lf 97318121824393)) (node (lf 118210990497927) (lf 8707529812508821061644) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040911047) (lf 7748380193164053757978) (lf 16040911047) (lf 16040911047))) (node (node (lf 927837190414786694) (lf 7600770206279531741200) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 61026049777679) (lf 1071945231933227028) (lf 61026049777679) (lf 61026049777679)) (node (lf 1062970472097415308) (lf 9076689873965052117004) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 201218144985134) (lf 882795695105933348) (lf 201218144985134) (lf 201218144985134))) (node (node (lf 84122774184073) (lf 6715326497336932417564) (lf 84122774184073) (lf 84122774184073)) (node (lf 135802102669479) (lf 108862456627270) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426781003847) (lf 765690010166181902) (lf 65426781003847) (lf 65426781003847)) (node (lf 136904768684216) (lf 8781596026274342125606) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 122606218043535) (lf 7822203200455068467230) (lf 122606218043535) (lf 122606218043535)) (node (lf 4228243487) (lf 6272640657369000624136) (lf 4228243487) (lf 4228243487)) (node (lf 8389369947) (lf 1044916485598543892) (lf 8389369947) (lf 8389369947)) (node (lf 3195173) (lf 1044942873474957380) (lf 3195173) (lf 3195173)))) (node (node (node (lf 614413) (lf 3539313) (lf 614413) (lf 614413)) (node (lf 8560118009301034107016) (lf 1062938031873163272) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 57729259970569) (lf 7231817308207136849932) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108474212521) (lf 7453376403172240179226) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1220629) (lf 7379535378184181071888) (lf 1220629) (lf 1220629)) (node (lf 7010555477762724118670) (lf 747686059164614682) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 122609439694991) (lf 1062926485658894348) (lf 122609439694991) (lf 122609439694991)) (node (lf 111225898279995991998988336) (lf 8781596025174830497828) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 3959676955) (lf 7379472334386467536924) (lf 3959676955) (lf 3959676955)) (node (lf 12416639145) (lf 10805526644) (lf 12416639145) (lf 12416639145)) (node (lf 135804653068487) (lf 8707809036785230168078) (lf 135804653068487) (lf 135804653068487)) (node (lf 139104060407996) (lf 8560172049193664806954) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 29140078370853) (lf 9150422816960100646942) (lf 29140078370853) (lf 29140078370853)) (node (lf 499761) (lf 9076563770976462258184) (lf 499761) (lf 499761)) (node (lf 6376087639) (lf 747680009300525078) (lf 6376087639) (lf 6376087639)) (node (lf 3391789) (lf 8781596043866528170054) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 11074183301) (lf 3227973) (lf 1071967769774112842) (lf 11074183301)) (node (lf 1324087980348211239) (lf 7896107275837910876200) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1459212463857270853) (lf 1044909888126124040) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 729169) (lf 9076707893861119770646) (lf 729169) (lf 729169))) (node (node (lf 112710479093893) (lf 954870333587488792) (lf 112710479093893) (lf 112710479093893)) (node (lf 97318390292645) (lf 725160913396727822) (lf 97318390292645) (lf 97318390292645)) (node (lf 129207314784459) (lf 7231871351402665394188) (lf 129207314784459) (lf 129207314784459)) (node (lf 68727060930605) (lf 1071941381897699354) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 47830836387863) (lf 6641584554839210524696) (lf 47830836387863) (lf 47830836387863)) (node (lf 16174686353) (lf 90170758955044) (lf 16174686353) (lf 16174686353)) (node (lf 981902380739748034) (lf 6272586617472006963214) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 8389566517) (lf 7748398214159633039398) (lf 8389566517) (lf 8389566517))) (node (node (lf 86322065875085) (lf 8043618171436002656284) (lf 86322065875085) (lf 86322065875085)) (node (lf 12550758555) (lf 639585921662042120) (lf 12550758555) (lf 12550758555)) (node (lf 16711885013) (lf 9076536755975767752724) (lf 16711885013) (lf 16711885013)) (node (lf 3326217) (lf 945849388021465130) (lf 3326217) (lf 3326217)))) (node (node (node (lf 22541666230281) (lf 3424597) (lf 1108000964973854802) (lf 22541666230281)) (node (lf 31338833174565) (lf 8043618185729653817398) (lf 31338833174565) (lf 31338833174565)) (node (lf 8412670170696942895236) (lf 8559928838321111941132) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906709733) (lf 1107967979893473302) (lf 15906709733) (lf 15906709733))) (node (node (lf 5301854223) (lf 7895891089861657165840) (lf 5301854223) (lf 5301854223)) (node (lf 6936768500368374268044) (lf 78073983614990) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 112713566560397) (lf 9076563773175485513740) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057627309) (lf 8707628904894762926116) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 819742003801809030) (lf 7896107267041817853976) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 103915996881045) (lf 1062942981353209898) (lf 103915996881045) (lf 103915996881045)) (node (lf 121510330785941) (lf 738668412401909774) (lf 121510330785941) (lf 121510330785941)) (node (lf 2039929) (lf 8781541983078813581350) (lf 2039929) (lf 2039929))) (node (node (lf 52228882915351) (lf 9298140883638609985564) (lf 52228882915351) (lf 52228882915351)) (node (lf 16980091067) (lf 9076491713382424199176) (lf 16980091067) (lf 16980091067)) (node (lf 121510733373595) (lf 9076680871163843870740) (lf 121510733373595) (lf 121510733373595)) (node (lf 3424537) (lf 1107978975009751082) (lf 3424537) (lf 3424537)))) (node (node (node (lf 92919001391241) (lf 3211625) (lf 92919001391241) (lf 92919001391241)) (node (lf 128104447402121) (lf 725157614459142152) (lf 128104447402121) (lf 128104447402121)) (node (lf 127008023044231) (lf 6051207673089068548108) (lf 127008023044231) (lf 127008023044231)) (node (lf 15503777959) (lf 747682208726433818) (lf 15503777959) (lf 15503777959))) (node (node (lf 9346855575561) (lf 9297870661063897497616) (lf 9346855575561) (lf 9346855575561)) (node (lf 97318524477583) (lf 747686058896179222) (lf 97318524477583) (lf 97318524477583)) (node (lf 52232104534087) (lf 909804098328018956) (lf 52232104534087) (lf 52232104534087)) (node (lf 132507192090799) (lf 8781541981979301953572) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 119309428007049) (lf 7600770212876601507868) (lf 119309428007049) (lf 119309428007049)) (node (lf 12282290327) (lf 1044946175029739594) (lf 12282290327) (lf 12282290327)) (node (lf 65426780905495) (lf 7453376396575170412558) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727732084829) (lf 8707908129171172032550) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 8191210140627843104910) (lf 7822230222052832739358) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1564859) (lf 8781397851398063046664) (lf 1564859) (lf 1564859)) (node (lf 8389369933) (lf 1071938083362816020) (lf 8389369933) (lf 8389369933)) (node (lf 3326245) (lf 9076861041537218084932) (lf 3326245) (lf 3326245)))) (node (node (node (lf 352283) (lf 3375481) (lf 352283) (lf 352283)) (node (lf 102816082665643) (lf 88519813840904) (lf 102816082665643) (lf 102816082665643)) (node (lf 110514274869385) (lf 8707556834106585333772) (lf 110514274869385) (lf 110514274869385)) (node (lf 136904835670185) (lf 9076689881661633511450) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 46732801187861) (lf 7896107262643771342864) (lf 46732801187861) (lf 46732801187861)) (node (lf 8781505959783715618958) (lf 909815645750247450) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 131406606491791) (lf 9076870017950147264524) (lf 131406606491791) (lf 131406606491791)) (node (lf 132507192107185) (lf 8781695104366632828964) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 102815008792731) (lf 6715398554930970476572) (lf 102815008792731) (lf 102815008792731)) (node (lf 12416622745) (lf 5534653800828964536328) (lf 12416622745) (lf 12416622745)) (node (lf 8191327264458147414166) (lf 945833995261329422) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16510730430) (lf 882798993640816682) (lf 16510730430) (lf 16510730430))) (node (node (lf 160532187643941) (lf 8043681222930297585694) (lf 160532187643941) (lf 160532187643941)) (node (lf 1564857) (lf 8560172030501967134728) (lf 1564857) (lf 1564857)) (node (lf 6376054815) (lf 7748398205363540017174) (lf 6376054815) (lf 6376054815)) (node (lf 3506485) (lf 1044943972986585158) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 9597689991) (lf 3162439) (lf 111058862637130) (lf 9597689991)) (node (lf 100617059377319) (lf 9298113868637915480104) (lf 100617059377319) (lf 100617059377319)) (node (lf 117111747322053) (lf 1062924287038291976) (lf 117111747322053) (lf 117111747322053)) (node (lf 1826977) (lf 945838392905187350) (lf 1826977) (lf 1826977))) (node (node (lf 918820095555379332) (lf 927848737299611694) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 95119232770189) (lf 747686058359308302) (lf 95119232770189) (lf 95119232770189)) (node (lf 1053962173263995074) (lf 8560036924712169029644) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 1639378441600868396) (lf 6272640672762163413028) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 1252047977422454807) (lf 7895963151853741735960) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 1491124) (lf 891803996489564198) (lf 1491124) (lf 1491124)) (node (lf 1744981) (lf 693632415725469710) (lf 1744981) (lf 1744981)) (node (lf 66528305913909) (lf 765703203903062054) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 121506572230797) (lf 7527172387765978988572) (lf 121506572230797) (lf 121506572230797)) (node (lf 4094124077) (lf 666607519426314248) (lf 4094124077) (lf 4094124077)) (node (lf 16711884953) (lf 7748380189865518874644) (lf 16711884953) (lf 16711884953)) (node (lf 3522833) (lf 8781695107665167712298) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1188972293469110281) (lf 3424599) (lf 9076861061328427384936) (lf 1188972293469110281)) (node (lf 57727112241161) (lf 8043708259921224646714) (lf 57727112241161) (lf 57727112241161)) (node (lf 1468220762757857351) (lf 639588121087950860) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 15906676901) (lf 7748371185964799000602) (lf 15906676901) (lf 15906676901))) (node (node (lf 113810124972175) (lf 6862891436130552741904) (lf 113810124972175) (lf 113810124972175)) (node (lf 8707709974640019669132) (lf 747686058761961492) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306960629957) (lf 7748515293456293724172) (lf 130306960629957) (lf 130306960629957)) (node (lf 9298240007368016167116) (lf 765702104794087460) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 963870386419851398) (lf 8855355973274968883224) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 34638307581975) (lf 945863684692525124) (lf 34638307581975) (lf 34638307581975)) (node (lf 990910679573217476) (lf 747675611656667150) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 113643749955257345633878072) (lf 7748542329347709157414) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 34636696838159) (lf 7379454321087469649950) (lf 34636696838159) (lf 34636696838159)) (node (lf 12684992669) (lf 7305649318299359805448) (lf 12684992669) (lf 12684992669)) (node (lf 120410684874907) (lf 909808496374530068) (lf 120410684874907) (lf 120410684874907)) (node (lf 3375389) (lf 891820486546735172) (lf 3375389) (lf 3375389)))) (node (node (node (lf 7379382255801213173892) (lf 3211631) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128105521160357) (lf 738678858701897736) (lf 128105521160357) (lf 128105521160357)) (node (lf 8486466154191170060422) (lf 7748308127873434304524) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66528037642281) (lf 8707628899397204787226) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 82209907429036952849072136) (lf 8043537100045640073232) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 131403384971431) (lf 909815645481811990) (lf 131403384971431) (lf 131403384971431)) (node (lf 61028197556239) (lf 8707809035685718540300) (lf 61028197556239) (lf 61028197556239)) (node (lf 132507191861423) (lf 7748542328248197529636) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 7969822190145161576584) (lf 9297870667660967264284) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 135801968320663) (lf 115457378910290) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441748119) (lf 7748542316153569624078) (lf 119311441748119) (lf 119311441748119)) (node (lf 68727329366109) (lf 1062940779712708646) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 270365) (lf 8043600158137004769310) (lf 270365) (lf 270365)) (node (lf 12819226783) (lf 7231889363602151653384) (lf 12819226783) (lf 12819226783)) (node (lf 14832853197) (lf 6272586621870053474326) (lf 14832853197) (lf 14832853197)) (node (lf 3260711) (lf 1071964471641882692) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1946296333) (lf 3473785) (lf 1946296333) (lf 1946296333)) (node (lf 128654538801323) (lf 725164211797442572) (lf 128654538801323) (lf 128654538801323)) (node (lf 128107668906181) (lf 6125057699778824273932) (lf 128107668906181) (lf 128107668906181)) (node (lf 9150634525732254580904) (lf 8560235090792355086362) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 117108257235077) (lf 6198808653873847435288) (lf 117108257235077) (lf 117108257235077)) (node (lf 3288702993) (lf 1071945232335880218) (lf 3288702993) (lf 3288702993)) (node (lf 1071978770998050958) (lf 1107962482335334412) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 132507124957360) (lf 1062939679798427684) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 102265185861787) (lf 6862999529118679597084) (lf 102265185861787) (lf 102265185861787)) (node (lf 16711622809) (lf 6272523563778688778248) (lf 16711622809) (lf 16711622809)) (node (lf 9076798001593970114710) (lf 1062927585573175310) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1056893) (lf 8707755008982864412714) (lf 1056893) (lf 1056893))) (node (node (lf 99517145063557) (lf 8855419026968287068190) (lf 99517145063557) (lf 99517145063557)) (node (lf 1548465) (lf 891787500795248648) (lf 1548465) (lf 1548465)) (node (lf 1827035) (lf 765694408212693014) (lf 1827035) (lf 1827035)) (node (lf 3522871) (lf 108859839381574) (lf 3522871) (lf 3522871)))))))
set_option maxRecDepth 524288 in
private def p35992 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6cc4fd51f58822001a8f9d05d0f9d47c61cb8282a3df103c250817d01a546260169188a3db1a241538280a3d744e422151e98132001a8f3c2dd005208c20f9c23b03e5479689d8440a3c744e420c51e182060ce28efc33b063d45d62079174a3bb11b43f151db801641ca8ecc557088941e60119078a3af08fc10d51d58b7e128207fc00701fe04e289ac00d2269474e0118006a3a3111436891cf90c2208a8e6d07b043947268e4844490c321d443051cb8fb620528e2c02723894726411887510c21b4a8e3c143123547160e2813ea387003c83951c1804e0714069485f910e217a8dfd081043946f6009820aa37718c43148015086946e62348418a36f092c1054067816202cc4e8406580ce000403251b583be03cc1b3814ca3670c3c07451b18bfe1df28d7c6050ae946b61a9832307aa04da8d5c31701d546a62ef86268de31e0c37851a78bce1db20d7c1e7035d469613b9106a34704fc09d802106ee05828c8c3af0ec9452e0078639229504b609683712321468631e8434a33f18f421c519d8c3613328cdc58f2333180c3135197804e032a8cac00b0c46186c1ea906103b1464e0f180890bb206528adc36b0b1618648ad8148a323164c0ae47e38fc6086a21bc433086e18f4266518f85ba0a0a8c6c357063d462e00c8006a2cb11d48b247c18f82106a8c4c357027d461e008810ea30b0da412251838026001a8c0c4b7013d1e76428879ca2ff0c0c28680dca2fb14540c0517b8ad604e28bcc40d001e11dc21a47c790a21f1a8bbc649091d45d63478634a2e7107c2675059881a416284dd09b0de544be1d785db0ec644bc39d51718a2a15028b7c63b22db191c31a516b8c8210da8b4c1e10bb603c48b047e790d61f9a404c3f3029620243dbc87d0f6d459e40483f2a2cb18e433c48958c7618d241cc009000d1ffe0f0814d01c21edc43e87988f1b1e3441c478f8f1e1ffa3fcc8950ff11eee42887ba825304a40035163825a42ca8b0c3af03290ea638e83a8a2bf186406e878b1099457630c915b8f6e21f4425479b8022001a3c5c78b0f351f2644a87c8a2b3013c09290b2a2a7102c8a95157804645560058006a2a718f48a8c0190871453e40d841aa29b451c20c514b890610d28a4c41d228f206c0fb479f8f1e1e7a445c029000d21a620c87c1903607d23dac7c111161ed2364c78b10d11b16364862b0d891a0e00482c08d031a0c3148680a28b01240035143801a418289bc413226d4506130820aa27f00bc003513d888644ee20d91399026207a89bc0ef0a9144d60128006a2670c0c28686f287530ea43b35131875e176c39f8767225f21e4444c88b111144b620e912b903a41d40fc5129a10a086a40dc7d50faf211440d47878fae1e1c20e47bd8f1e1ef2893c339063d44961cb8322a2470e5c18d51218c9e118288fc1c503014476021907f8fb21e4644287908fc71f8c83f8442a2370c9c0fc51198c12189a88bc6730e9d25d618681fb04c90eb61d683a3073e25d21d6c96d075a2672230c40d08c1439e8738194a22b0ddc18f5113832e0ce2888c1e70bc6440a887c1e7076a0f44204510d86ee0dc418f510b8c820832884c63b0419441e18282bca20b107c24451038bfa189a880c5950a8543a620585fd21fa43a431384930b2a10e287fca87081119be30f84088ccf199c3378634a1fb17742ef8438a1f72af420450f9892613ea403c80707e543de1ec8322a1eb1bb436850f3855e083a874d0e90c4d43c6132826f0c9608c2877c40b086d43b61ed83d5064543ae0fd826ea1d311cc27d487b8f1e214a3c4c78910f5439e30c87c1111621223f7c88b0fdd43961ba90e386de0c7a870c68b0c69213e3c6884f0c31175e1d685d70d360a5425887f3105f214441747ad910e1eb286fc639086d437616d8282a1b7195c31a50d986a20c8a86bc32f041d435633b874ea1a72a0420450d187660c8258ccb190811433e3258634a19b18dc31a50cb87720c3420450c98c7e1904263415983d20562863cabf081143160f281e9121d2c6e58d8408a1870dc408450c19dce42fe3818ee4a17b108431a50bb8b3242ca85cc333021142de5608408a16b194431a415f83d216740af50b383d2057a858c3d3073107460f283d503a142be3278634a123424418f509f875e427a856c68d2157193431a50a98c8218d2853c333063d4296207868f0941428e20685690a3942861cc83209003225440050978822425a22cc40d08b1427e3bf85db07e60654403909d91161f0284dc3f310d221ac40550998566083a84bc5390a354256205847508b1424e14f809ca123323c1998c50907b225441e4831912a20c2847c64d0e691f7e3ef87af90c61eba846c009099d41ee83d8440904f2114413508b803e0332844c219210f07dc842d06b0fb11e1e3c3881ca1071e1c3f150818fc6111483fc787105141f6006820aa0f7209c42287e0a0f3003c0035077802e001a419c00f20c120864108887106541d63c387d68f9b103c00a84b708711e163c287cd03f11e8644287a0a0e70084003483590c620d2838c4750cf141be167821ca0db0054003506b910a1f32834c0e3003e033a833c02b000d204e4428812a0cb009c0035063801218cc830c01f000d417e252841ca0bb221c41047eb90ea1faa82dc63320b315ac28e47db910e1f6a82bc4d90889) (ReplayFast.packedGroup 6 0x1cbc91b53098b221d32983c58d0a2a15e2982c3b921a143562b6851887130df486a41938bb6222484e87ef0eca064c1c48292a60718141ee87310ef14c06347828304fe0ecc18782c0a4eb12d493a496f8b3e0dfc0b0408d92de022404688e092df25bc04588c08cd308fc33192a90435199633492ff0c6a199436c86fea5ff1a9c36b86fc8cd31ac433487008347068c97ec01102111ed63da81489417167c3a74961922e282c0798960a5f718c4316867aa45f130c91752f984fe0f4c14052f78c8a1bd437452f58bd2146a979c5df0bca146a978c0a5013e0c3c07552ef8c42069429b92ed8222042c1bb90b2a5d71bfc37d830b25d30a6c13f514784fe08b4118829b06de1022519c4a309a212724c2d2d7140524be519892f01e626124cec169133927268a3841a938f12dc43d495989d61282485c959022a242a4d5c9ab13f2059c51e4949929227240b689c6a5cf038c02f52e58bb60652971c78b0f894b8600d820aa563102c95852df8aae0d043f152dd9376283c08b8918a5b708cc10c52d98fae106a96bca4902ce26da893c361224d4b561b0831ea5a71e2442452d18a42106a967c031045d4b360cb80a4944f0a2451352cb8022065c08852c9805a08b2963c01f23e94b1611c87e2a58716fc24f52c193d2276c08c8910a57f004c0088338a57b12dc24e52bb8a96110a95cc03108bd46f614f91bca56f007c0ee51b7801a46da95ac23b04314ace1ab8136a563006c00352af864e07da956c2a709914aae26891bea553420c42d52a786760c9418f52a58d0a18d2951c6890c694a863449278a53f014c066512ba256106294ec4eb24fd4a6e11d821aa5330b3c10c5297804a117a8aac02522a94a5634482a704fd4a4e2069291804a20e2947c05301d94a360bf808f01954a2e24985c0a513032c27f528788824a163cb8828a50700a40ee5281849649f293fc687097a127293ec0230459478e23491e2a4f744e422051e3a3c6110293cc63f0c6949de19c8320a4eb1a1c24e52738dce1df20d4c1a9035a0eec08752718bd20ed40d6526f8bba171a936c01b086949ae18586fca4d300c4118526785e60bd40188307045d49961ef81d6a4c716542c6845895472a8c313526181a6033492fc30901d949762c98160a4b70ccc19052598a96495e28f8518a4ab18ec929c6450c6949462688444a49f0754069524d87720c14204524b8c9e1172546ca8d0811492657c8408a48f1ce433152458a423682921c3110df948fe325923e9a3304dc2c98574971b34642358b8ca48311ac5d9523f849a08b291ec37504d948ee2a5845ea47300c40158d3aa437120c90d40638012018a91bc3730e9548d631c8475086948ce29b851aa4630df43a5522f802a10d2916d06b243948ae072809c869b192c12a834d045d48a63768660a44f094411652258302079c0cf8626a4471d2c34052218062486290fc64908ea117290ec23903e9486e00790dea433192423a845ea42f16443a55215881618e431a521388da110a5d7c46f175d48460e29196a1971904865487990f222243b1520f8ca20b64906c2470459482e2608438a4130f6c0ec5207894a1062902c2892365480e2358442a36b1294291841ca367090c0fa519185d608b28b0c2c30dd61ba28adc357064544fe40b88570d4544c60a7810aa25f190421c50e78c82006c21c50cb8036083a84fc197030941b6206913e910f11dc012805e910b136c222487d8dde21d6364884a83bf077c8734437881610da439c77f225d21c60f0915a90d71dfc898486383be427a428c587236921163bf919087531e041d4484183be4582408c37521951cfe3c0873e8e7b1e0439e419383be064a0c7c1df031d06460ef8190832b077c0ca40db83c6036a39dc7810e7503860f180e081bb078c06e46f38f061bca0a6c1e1029905260f08148829707840a547638efe1d8a3b3c77f0ecd1d963bf87648ddf1e0c37747f590221fd2401c85110811f2e42887ca8f67200c3d947a990061ea23cbc8030f2d1ec642287b08f4f21143d34795908a1e52416c86b10591fc643587f0907f21f441f483790fa20da415c87d1055217643188728f4b218c3d2485790ea217242ac88710ad1e4e443879290a72214438484d910a215230cc8530c31212e42686189093212c30c484790921862406c8470c310fce40683f29017202c1f941dd881641b20e1c1dd038507060ee81c081bf078c06f50f98bfa43e28d5c1eb2365460600a9180a2d7006c8b551a1881646828d2c3b32349467e205919ea2ff078c8bf51338f0644ca8a8c40b22a143f620590fca20b1654882497586ea25d2849c0132125437e20590de81db07ac07640eb83d603aa0d5c1e7035510d6205843481d307ac07441a983ce06a20d6c1e703591276207849c83b307940ec41d583ca0752219c40b086510e620584388a33104428c45178822145a218c40b0861117e206845e88b7103422d445d881a117228dc4110a351476208851c8943103c250416183d205820adc1e902b505760f4815c8937103c24d449f881e127a0e9c1e503a5075e0f281d6a29707ac8d5487b8816452a096c1e902591f9643e87e4901f0fcc30c887b101d201640283f2a4030fcc408880ea3ff071406651fd8c9e13d48fdc02b08c147e60e2818685f30b3c1658f1285e70bcc1fc82f8a3ef)) (q (ReplayFast.packedGroup 6 0x79c0c0893902d229faa00c21703d607a40328a551506000c0779401000218940f2862301e6050c53e81390a96501401b8a150fc615042b58a88a80b18940f5862311eb152447a4a0d83d607a45068931006e23b2a00c0ef00062a1c000862503ca188c0f4833b026e29f40a18a2f8a922a442968934842f2a0c2028401280229ec10b833b063e07fc19c4217846600040f581e503d228bc4588913042e500e16180af019629e210bc003150e1014200840707f6500c52a800d21a6085c3f087d90fae41ac20d80f703ed500e022907f042928be1198003150e0004312840503ca1004311840707f607a407980f11392434c00681ff14aa28bc0a1853f14fa04e42a5856b0fc62a22a00c405080e005c0058264a7ff00d40018a87080a07ac0f3840703d22304483803712ca43fc16193fd0676087c1328a83002e07fc10a8a7b13021f8407a92d8a7fb07a40f3890703ca254c00081371312045453e50ff83ce07944a981eb1182000406590fe8007000420281eb03ca079c20381e90036003c00a801914f6295400188c112a6241c0a1803714fa259409b8265043e465c87fd3ff12f5000e007801514aa0fec20384050802006c86990ff046608e40018a82a1ff003c00a8a55003229ec9fe814321fd4ffe0578a78a1ff000400a8a7d001e104c95990fea7fb003c00a801b0002189430f840503d607940f3840703d222c448d891304ca4acc53e80a902ca29e453f80cd01964c940c0821f150a24c403d811b151624dc36bc4990b7e124c9ec8576800700541fd8407080a100400d90d30032084400180010c3e4ff41218a8f0c9618e433e822d045e0d6431a86d70ef94fee00093faa7fb29ec0f4891b27f7050c99850ff800210140f281e70802101c1fd81e921fe006c00a801921a6099453d8a55150608e44b289bf123605940a180f114fe29f4504817f063204da87fc0010c4a10140f281e70802188c20383fb03d243fc58e8a65002600445858265158608e44b289bf123605940a180f315e62b6c50a818122e204e2042c1eb03ce020c04288c0a7f311bc2348a66a7ef0dc411753f586ea0db411753db8a5a11bc39c841b27b6198a84cc01321314fce23592dea7e30e3c20453ef82fe4fb62f181ae91a311f4012845c916f234408a88b6a7d70c7c15fc3b106450aee15d83ff057d4fa631b9252a7cf100c1fe836d041a081c31f82bca5f70c1c18592fa8aff0c0c28686f08af715fc30e857aa7cb0dbc183821f04d94f8e30681d8a67f008409f41d1a67e0c8c0e883d503ae159c9f1533f87b64cfc0eb93e38c0214728ddc4b723754f862ca858d08bd0ac62f185c485570ac41558408a7bf0aa41578408a7bb0ef48d353db8fae21629ecc4eb09394f5e9818460a7ab195c018931908c24f4e2c7848ea32300a43289190a7a3192c33e53cf8caa18d29e6c68b09e212721aec02d06ba08c29e5c7a910394f2624f93c78bfa14029e2c013097a0acc05053c184960034011863b0c9648fc10691b7045e0f641b6924ca6df008c00693c106ee0dc49b7820ca7870a7c14053c181d201729dfc3e30c1a075a9dec3dd0ef54dd600081ff04590dce325824d0c760de41b9937504194e5e14f827f05024be49cb53bb8612030407453b9853e0a8426753b78c36133a9dac5ff0ef14ece34793b187c20f5c14153af8d1e0f641e88282a71f006c320868f271e083c105828107624e6a9d6c3dd0ef144be24e801b0c8244bc24f926d0b2a17f49d5c5dd0c4d4ea6347849d214a1174230934f8bf64d3a9d3c6ed0d414e962538418a7470a8431f86c6a743181c932539780260a7c8de9389272e083a9cfc2c304fd4e66000828104fe082c107938f07624e629cbc3b1272d4e76346827ea7371a3c99e827f27330f4c9cbc30708114e562f681aea727205420d53918bd206ba9c7c20f06ea082a9c6c00d04ba08329c5c46f08314e2614f8013237a0dd410753878a3a146c2c6857ca70b181c0eb531980624c629c1c0d700854dee006824b26f54e06014865105d608c29bfd36700854df62f2862683470cdc0d1537b84160ee410653798ae604f29bbc24d0c96082c9bac001045d4dce0188460a6e30ec4107536f8c5208ba9b6c5910e9d4dae304877aa6d30ed404e53678f2e20729b2c46b083149ce3049272a6c7008c1298228a4d3195c9345361828601129afd31b0cc54d762fe86030a394d6e14183b304fd4d66168831104fd4d5e3d98120a6ab095c93e5353862e03a494a86fca6a31cc48d8534f8b1e46a29a6c3730e9d4d2e15391ed014602841da817b002206aa9a4c4b308e6189a9a3c68f268b195c0188283045a4d0e13f83d106de4cea9a0c283267609fa99fc3db0266181c0ec533d8d1e0a0299dc30d0766102299cc52d08354cde126864b0cfd4cd60149324a667111c27d532983d607a40119328a6632a0c9598a7ca65f2bbc0c48abea653003499452b383ca07a4959532d83ca079c995c39702fd4ca6125805ca64f07ac0f29324a173005c0f381e921714c9616e80caa64708e410c922d0fb14c8600c810aa63f079c0f4810a8bd71b0436183bd0bd61db298ec6df06161bfa98dc82710b14c6632b845ca62f048c22287b38f6620a298ac58d23314c4e1ea860102fa0752393c7db20ba110c393821aa6230efc0d5530f81da4c36184827ea617) (q (ReplayFast.packedGroup 6 0x2a5a0c8cac30802101420383fb21f607ac0f281e70c4602a40b28a971576064406680cb02fe1f143f8882d0c2e21a414283ab05fe028c24984c7158e1a4c03d82928c2f10140f581e70802101c1fd84a30a12028c13b90b7057201ec34984ae828b07940f381e9120e244c0b281448c2302bc54b41c383d6188c25e934a828b07a40f38907080207bc00884050026101c1fd80f721f6002452c80030002079455d8181028a16fc56386110baa070a308c1e903ca244c56184050802101c1fd841b102a1e4c02280a900f608e454b8ac1264e431a0e1c1ef0022004c20284010c4607a40e183390eda24b4390893a838703dc0f481e7120e06443e2878b0f8620dc3df87c9028a143c0f289130a5e184430b87cb03860fa406e47cb83ca07a405489128f1309dc1a1c4930145089e1d78762828b03dc0f7801115921c3456840f7828a000c0f78013002207a40f389070c4a188c11380f70a9224d2113c405080207a419c892c842b189430f86550cae15f20e0c6250c3e07ac0f28623058602bc0e0414583de00240088013000600040f281e9028a29940a1803715b604e409b833b2566152c532814315b6189420281e70c46101c58e82650fc6259459e80f30ad6150450a41c181962a8a0a2c00103de004c004821503d607940f381e9038200dc0a280f301e2106c40a881d0fb641d40fc82850146089c52d81370676085c1a1821d14c1089e0f781eb03ce00040098009042a051407880f30836207483a81f9050a028c0e08037044e29841a1c1eb03ca079c1a18a57019a4c94531807700f62974534849303010d0e0f281e70685089e0a2800103de004c004821501e203cc20d881d20ea07e41d588150fb60704180803706ce07940f38217044e0d0e038807314ba4cac5314227949a076c06d879d07e60cfc10e421783d6079416180ab0196295a0a2c00103de004c008800903820c0401b8367042a000c20281e503ce0fec4a982170686296c1138117028a29841b089a304761c9439780a9134e036c39e87890f310d0e10b862503ca079c31181e90272152c1a18319130203d44d0841b0a8220542b5905d0886299a1a1c1e503ce254c0bf898f02de2972113c1e703ca254c312861f03d6296c08b89a30152295c066932514c601dc03d8a5d14d21b5c0c0421783ce07944a981e9026e262408a8a5a8383085420281e503ce101c0f4940712a62594132826f0422192c10b821f026e262408a8363079a0d0c3fe87cb01522a648f38ad900ee070210bc1e703ca254c0f580cb12f602bc52b814325662a6210ac40503d607940f3840703d2297c0a1803715aa04dc10a895312ca099410f80cb042e25ea10ac1e903ca297c0a18ad5026e00dc20281eb080e03c410a8a0913aa099410f80cb1452085e0578a9c842b07a40f28137080a079c20392b3063209940bf8a11137e059c57641ef83d607940f788cd03ce254c10b88b713ba089c49289bf043e273400080cb015629e20f7c1e503ce07bc1c0817f02de29fa0f7c1ef044e07ac0f38215118223bc45b80f111c223b210ac1ef044e000c54384050802101c1fd9401124a23a4541821727fa4ffc19d8a55042a00343ec893921a523a6113892503de000c543840503d6100420383fb03d223a452a932900ca434ca0390ff043e4ff2474c21103de4fec11341ef9262089c0008a7b001629549ff8217123608440f79331022e500a0f7ca7b001629549ff88b703d623b447781ef11c30c6447441ef801629549ff821700062a1c00b800103ce07a4192810d0a3e07bc9bf841a83df0fec20384050802434c0f5823304862a3c325822d03de238413b82b69263089c0018a8703d6079c0f4881f102624c4119892500ca230452a8217116e246c1088a0d11de4fec53d841b0a3e0c640864931a0ba207c1138003150e00042028401080e0fec4988a7b1272434c0068a5527fe050c53e92b3042d24e6409906b083603d40fb4931880a100420383fb002e28bc869492583d607a4119803700ca2952113c1e903ce089c483491b83ca079c1c0816702fe29fa113c217116e07a449881eb116207944899401124a089c10880010c4a187c1fd92b326620d64549891b0afa49cc98c491b83d224dc22f8557151122de10b80010c4a187c0f581e503d20cec09b8a7d123608cc032822f14aa195432b8a930afa2a242ab88b7006e24da48dc00103d2079419d813714fa246c10b8003150e24e4125801703fe295453d8143008a24b43c980f7272524e600081e903ca0cec09b8a7d042e000c543840503d6100420383fb21a6501452a800b14f6501c45889131272046c49b9171126a03dc0fb87cf20ba500e054940314f1501e07980f1139150160018a8707f6101c202840121a600040f481e5067604dc53e821703ce00d400e8a2f20ba1e4c0228119280629e40398071150a4cac53f5403800207ac0f280cd264a1344542843f00f62a242758a8a945f079c0f487cf102a500a48dc1e503d226fc08a891a842f000c5438001080a07ac0f28401080e0fec0f48a83042e019452a8a2f14f6005c869823911b626fc48d9401280a085419d8115026e29f2a02c1e703d21f843ec87d720d6500e20d81f70a3e0c940865401800207ac0f29402945f07a40018a870c4a188c0779401145d45c6312862322e124e60f481e51226) (ReplayFast.packedGroup 6 0x26844968405005209b424688f5139a2974569846d0aa223da4e6c8e9265a24ea4d1c8e9127602ac0f581e5019a00a40f788ef13421274251892d163e268c47a932d15e9268e4778a6703d6079c8c090930ffa2cf4586828527f21d4249dc625031e143c05588ef0c3e07ac0f280cd004e101c0f789a1125a1014014826d091a079c311893b230227342e2493b8c4a143c30f8577127624dc2a888f708da29540368a62926f2cc40368a8891ef07ac0f381e911ee24dc4d18a1700fe24924e6c625031e143c05588ef0c3e07ac0f280cd004e15dc20381ef134224b4202802904da12344e68b3d163a299456d855108da08fc50b49cd815607bc4d088ef093a128c0c793f90832205c3f58707139a2776548806d167127360f581e503ce05fc1c080d105861ff41428275167123a64d0892d11d2063a055c9a1125a063c05588e98e1a2da2055c18f13aa02ac0f581e7230227d40c740ab939a063c4ea8069031e27cc0f581e724fe424c0c780ab11ab1c345a240ab9342127431184cf094624b40c781e703d202ac20c841d08c611bc28f852311d22964008810a815702ac03889a1125a101c38088150fb6217c9968aed15fa4ad446a8aef13ba2bfa4fac06913e71c3454a48d583d6079437690f5016e02b446a49dd8ca20b7c37448e983d607a400488e900bd27360c789cd13ab1c3455a49cd831e01cc4d3c70d167526860f581e70802101c343868f092e1a2c4c488cf0146027c00982b8931307ac0f2840707f60344066802905e1233e4678a8500e629e2042c085000524ee53e806d15b124b6496893a9303187c31185c492f7152c09c4953826e04ec01785749277063c385870d16e124d63858ab09263009c066492d893a103c0c7850f0c4a10140f384010c4607a432392150c6a090429f863b0c6e24b449881470ffa09dc04c810b24ed24c60c78707155e4cb40388b00925b063c200840705721ff43838b3900e62aba48dc6250c3e188c5518073165d238656d886915a9233e0368069154102ae0f581e5016a02e405588ce8483188c90a86350c6e133a0f7c1eb03ca422a0c7c241031e01ac54887051529063e0f788e1031e07ba042c1eb03ce0214479807f133d23e631281eb03d20174032800f090d23d60358a8315122a3c312840503ca079c2038a5504da123411f846d12ca05944df48ef83d60794476c02b09d60332474c0250c4a07ac0f4848701ee0192471c46300bd090647181ef04822aa4038818e91c709044718071156a1c1455748e383de23862df88db960a1c14580424183de09040a382e51181233653b870514e5230630f83fb0ef522de5328b0b26462c72458d08503e91fc63aa8327125d1f2e2358751847221a2120c1ef03d607940f387f10f96090403b806d116e46040a387fd11620b0c14282b30026027c2518493019a007c0158751031f063c57c475180ee16fc5828af315fa20dc20c88170fd6215c13a87510d4522de2028401080e0fec54685bf14fd22c631281eb03ce100420391810ffa0ae425e8687013e4f640048489000622c457985bf167d22c641b85bf169211ac535483795ea11ac52e47fd83d607940f3809d0146000424980cc8fe307bc038807315e216fc59a47cb83de2aa455085bf00ee2a6a3dfc7bf0f9301ec03a8aa08f7f2ccc3dac073154d184623580028bab18442ea478994b608e456a46d783ca07a48bd41ef8c3e188c0f785c68c2f185c599807715ed185e03c807b15e1184603d806d15151756542806f166507be0f7932d04832cec3828b3883df01ec5ad870516b106fe598846b14c5063e2df8b630e0a2d720a3c1eb03ca079c06580d10002124c04f41458c4a187c3118aa30a462aa207bc405080e09bc0118266800718940f581e70c4607a400181ef002203dc46088b1028a03cc47a414583ca03dc0f481ef002200041fd8145031e051c55c81bf026d070e3db9166837f1cc49da419187ca0f9c3da8194831f07ac0f288cd03ce23040c088f902d22aea0a3c1eb01ee07bc0088001028a101420083fb080e004c87d800914b2063c11c90c70466090c565864b045a079446681e9116204544768147152e0bac9a8414783ce07940f7801103d603dc46688c10012296420084050026101c1fd90fb0002063c12081e91162051c311807300ea06fc5608ac710c6070c3b788fa831f07ac0f288cd03d222c408a88ed080a101c46d8265043e032c47180b5152d05160f581e5119a07a4458813911ee045c55c40f783de00240088013000600042028401080e0fec07b8a59158643ec0a280370c22064430a85d10baa27243e083a705fe185c054816501ba4b8c0c7461794b200dc202840703ca26fc30b89f6832300040f780130022002407b81450c2207940f386d7032206044fb816b15751b5e00081ef0026004400480f7028a18440f281e7032206040b28aba8c23296401b840503ca079c20381e912a625941328611043e04dc4c48115157118460f381e512a607ac065861112f506460f78011001203dc52c8145006e10140098407000600040f28191137e185e13286250c3e10140f581e50802101c1fd81e90c2e087c09b89dd157204644fa8789152e033499290b700ee01ec55d86d7158d1e260f581e503ce01c40398075015a2aec5608ac713e61e240bf461783d6079406589cd0156)))) (q (q (ReplayFast.packedGroup 6 0x16940f281db03ce101c2c58a8d109e196c440886d0e021cec3aa86ef13da05a44cc43838c3e0fec3bd86cb0ef21c9431184010ede07ac0f281db080e07a42fb870110ee0e0c4f588f1149224cc5238a450efe0ebc1b5858b060614343ab879f0f7a48040dc81b50ff345fc0c48148870707ac0f281db07060e1c48a81671402280c46987f913fd21de0f581db03ce07a44cb89b7136a231448689b307060e1c3fcc77f06d6162c181850d24021d5e441886f0e761d5437745f78c3e0fec3bc87250ef6188c200876f03ca079c32d8a8707060e1c3ab85f70eb726d40b38a008bef245439281eb03b6079c3c0836b0b161cf443b887f11061fe436492010eb62a3455e81670bf217dc0db88c5135a26c41a282fd0dce1cc44bb4abd8d9607ac0f288d30afe0bf44ff86dd13a11d6e36581eb03ca1d6c0b388d30afe141c4ff86db13f51d6e36581eb03ce23142bf850713661b6c4d647578c4610043b781e503ce2a8c4db87570eb62daa551c1670bb6280a48ac1e503ce07a448a816712192a363c0836b0b164b4c39e4a878d9607ac0f281db03ce07a44f588f11492265c4998a470efe176c1b5858b0e7a21fc44086c90afe291436d8a3f0bf2141c4274673880e19cc3804a7981be1e2c405499d933a27c2532c1eb03ce100420382c1002a027a526c359064528be1b6836094530c141604a178bc606aa50ac5e3262128461c78320941b0e341904a09850e07d2503c377020216640b049f585ba08b24f9c68d0dd116162c2871b0e7504ce099860703a9018e074806301d5273e347849c939b026c9ca49b986f21d3a4d3c30f01d9268e2cc853e934312d424f49818d1a0b941414967a2424d3c925443fa27610fa4a0c32f064124ee0078432926f11bc12191b30cc224b642a87ce925311dc94b491d872e496a48dc397267923de306877891eb16fc28e48e985c20b4c20448e7802a482a46ec32106da0c8a46cc4b70935235630e846122ee116a467c6890c7e4e6245bd2f30a3a4c5428d48358a62437a410c68b09411e96205916a8b470d5419145138f4a1f4a10bc00920c1070693a85fd093d063e3239214810b188c30f818f0a1e02142e041458c9211d431c867c815707ac0f384010c46101c26380a303820ae2042c5a3031e02ac2498145010a188c0f381eb0c4a143c28988d9042d144e8c0809f0022150210bc51f09a2085c53e85510a25085e268851303ca07a42a5854f02760d6c5494085831e07ac0f38085230227cc0558493010a439c0f581e7230205140c7806b00da20840008019001e085c41a89a70c4a143c21d861f0aee10140f581e5080e07a499a8265265a2bb45778abb14ba2b4c11c85510286247a41ac43b0a1e189430f81e503d204e409b835b0ae920860558493010a439c0f581e72302051421d8625233e10cc21c84630c72123410b806d0876134420281eb03ca101c00f88f9088208cc133881f266a41ac5848b370aa70a440fa4085810a168c0c780ab092605144678820810b051421d80ab0926189430f81eb03ce188c10b809f00121224042855312362a8c03888b68aa710ec2358a5700e201cc2a9482189a207ac0f281e703d220842a58551106a027c53e8027027120d621d862503ca07a4000813914fa2b6c004848914b611ac0424821906a235421d862513e600440048489010a11ac52c85230a2711144108512906b07ac0f3809f150e11144128835263e144c2918a7a91b3063c467c50f130201b40c7870d265a2cea45bd32d15e5154e41b932d037d07060f581e70026027a0a2c1c1028a085c0f581e511de4cd449b4145838202ac2498499081e07ac0f38401080e01f4051809f0002004c0a288ef264e22dc15c8b4b0c6e433a0a2c1eb03ce46040c7850f0c4a188c0558493013e00442a080090002070430f81e911b22a9454b814514ae13a446792b324d22a641ac8143156215e42a9894091b302ac0e0807100e623642748af5265a2cc246cc0ab0926079c0f5809f0012004c00080a30932103c0c7850f0c3e101420084070a02195c467822d04de260499690cd0571233e055849303ce07ac04f80110026028c2028401080e0fec17a827724ed0706055849309321014200840707f623a49ec81c1153e01c40398aef265a2c6a0e0c0ab092612649ec84e9031e070410bc789265a233a0e0c40707f60bdc2878625080a07ac0f386232302028c04f82850002004c008800904ca150447a81c1152e2af452c8239243a421494c41c183d607a40e08a9d1616297c1678523140e24a401b88e6838307ac0e0821711ba239c11c82cf14ad085e28781eb028a148c1678a65047223620e0c50f03ca07040a28523059e02a45328239137107060f281e703d2085c11c8967123a270450388f7280e070210bc1e514ae085c05489ce91ef07a448e8a070072085a47ac50f0c4a188c2a081eb03d22d0458a8acf14e208e429188dd123a00e43e048e9831e23863868b52916f196c31281eb03ce2a248c0809f090e2cf400493f900051e263c487fd80d201c453f478994f201ac54d40ab815607ac0f280cd004e00a406882c303de23bc4d0849d0946063c0f388e91276268c47a918121261ff414288b727f2106440a905d0886154456b878911c123d64d188e90c4a063c28780ab11de187c0f581e5019a009c2bb840703de) (q (ReplayFast.packedGroup 6 0x21fc4368867075e1e743e388890f76211438d871d0d2a1a5c4f389d313c61c844a44245880e1b6c37e42278bf207941c58383048a1d8c11385ef0ce517e60f2838b0802188c3bf85f88ec707941c583830bee160c339c72b13d10d960f281eb1196079c4a8862300fa02248b989e2848b07940f588cb080e143428589ed13c219c43804227870607940f3838b12a217440f588cb0bee076c203884f108e186444887e9213a1e7c3de822713da1c043398671137a278418083670e61089e1c181e503ce0e2c4a885d103d6232c2fb80d90c4a101420086230dd60c0c113876f0e9e1d2c43f865b0c8e211434a869713c6252412289e70e42274c1b291690e6201f48b989e08e4307940f38951075e07ac465840508021c8403e92e501c203bc01b833903f626f2390c4010c46101c16084cf0c7607ec20f867c848b07940f588cb03ce2544200840701e61c8442089d300fa0b040f681fb137a00dc1b38244844f07940f389510802188c11385f98ede27c21c5c171070707941c189eb0f7229141c583cf0b0a28aa1c5c1e70706265c0f289eb0f7229143ac92d7075e176c0f489330716291c2c5836b0ec6101c37e81eb11e207944f581db0b0a1b6c5158a3f05fa17e4283880e8f7721e439f47b983d20e0c499838b148e1d8c0f3899703d623c40f289eb03b6100431187b903730c0c2c5836b075e06e40de81bb036e0fcc3ce87bb0ff106e61d785db0a1a0c0c2c5836b101e18640dc81b50f3e45fc0c4887087171d8c1c181e912660e2c1b188008ec70e0c0f289eb03ce1004311877f0f710e2e1c183cd0fce0e2c0f4893303ce265c0f588f103ca27ac06c8625080a076c2008623080e0fcc40391670f3a1d7444487e514761d8c50980370ede1d3c96b865b0ce2176c4228245148a07b4286869701c2288c03e82c08ec70e0c1e687e707161d8a1e6c1e513d60f34400c72d146d1f9e0f38383132e07944f584010c460ebc3dcc76f25ad1d8e0f4893303ce265c0f588f10c4a076c1f9875d071228ea3aec7bb0f3a1624398438b83d623c41808303142619cc522438383ca24541c181670716160c2c589fd14021cae31284050e561d2a33bc1e5078a1cb44ef438b83ca0e0c0b381eb11a60e8448a840503b610041c589c5006e0c041b3875d13fe1e0c28681c3078a277c3968a010cbe19dc3ff80e101de03c43cc89d90fca46140f683388cef0d9c180803703ca079c200840700fa021c0c48949029a0b043dc81ed0fce46120e1c367060200dc1f981c30f3a19da3aec1eb03ca234c0ed84070dfa1b6c2c289fb01a227442838067078e294453c438b83ca0e0c0b3891507160d8c1b589df14021cb6312872d246d0e2e1c1816703ca03641c583c513be1d64501875d0c3e0fec3bc475d83ca1c943968a010e1e21ca3acc4010c461dba2c2c4070b090e2e1c1816703d60794469840707160bf418189d113fe161636e86fc87170e0c0b3858503d6079446983a1122a18940ed916707e61edc3ce873113ee0e2c1c48a0087170e0c0b381e5122a07ac46981db0b0a0e848b387b707e61e7439889f70eb227fc40288012402224c20086230ede0e0c1d0816701b207940f38401080e2a8c50188450ec61c7434b89d9129207ec15c827107151d6620386750e011cc601c850b0d07053433bc18901c116160f287830f0227fc3398a008707079c200862307061dbc4db41c3806e0c040e1814c879300d4246438383ca079c4ad83c9122a0e8c1c189b506d6162c2c245a589d220822c2c61f07f61de43bf81e703d623140ed87250b0a196c39e888324020bfc17e830312e625f44d986dd2485161639280d916da1dfc0f381eb118a18940f281db0c46101c3808b6913660c0c32e8695240226944d588830b0a26bc20f853f06461cc428e4383922a1894202874f01b22db40f381eb118a07944ad838313661a5434b89ab12e6169453b8039006e269433b89688b4b07ac31181e90b4a1a0c33b8483211a0172341c1eb0802101c0f4806500be098434145a5803e008455a81b315d50e0e0f381eb118a07a4339867112d2019401b8a7681b3187c0f281e70802188c1fd81e90ede1de41c1872d0e5604ec06c875d122a16940b392d713621d644c645a583ca07a409d862308021dbc50189df13fa04642d2475d83ca07a409d862308021dbc4f58a49148628dc3acc11b0b4b2b943aa8ae881b3187c1fd87790e4a1dec31184010ede07940ed81e90b4a16bc2d483eb0bee21fc3bf80d902d21d5c96089e90b061d4e424883f0ab103663bf81e503d204ec0f581db03ce254445f8987132a04541b183cd0b0615645728843107a1d743de8805101a03640a543eb83ca079c3a943838c4610043b781e503ce0e0c1f5875382e605b43a9895e87d7187c1fd87790e4a1dec0f581e7120a0fac3ac875702d222fc286850713321b6c4c947598bee162c1b5862308021dbc43f877f0b5216940f581db03ce101c546884f0cb62204380873b0eb2203c43b8169117e0c0c4cc487783d60794465830313d90fae31184010ede21fc2fb861f07f61dec36587790e4a21dc1f5490583ca079c4f78169133521fe0f281e7133921de0f581e70eae05a41e788bf12f2143436e89988eaf07ac0f288cb0a1a141c4f686db13c917de0f281e703d224140b4891087d70fa41f383eb0b52) (ReplayFast.packedGroup 6 0x1374053849113f61b9c27f418b83d60794469850d0c3e0fec0c541958a1a021c14987f30fde1e7443380e10de600d401b865b27ca27120c9c61f07f602c20c8c1eb03ca060c057816711a603640f387830efe1eec50186b30d6a27e40518089149d03ce0f581e5030602bc0b388d30c3e0fec17e830313a202c43dd406783ca060c0578167122a019c2c1858b13fa1cac3ad406783ca060c0578167122a019c1b1836b13be1cb43ad406783d607940c180af02ce234c1d0891503b6202c40383f30d921d7407981c30322060c057816703ca27144fb81eb11a60364349840703261bbc3dd86750dfe1b6c36e806713f5064e30f83fb029106460ed80af0742201c079880b0d921e2c0f581e50306059c46980d90d26187c0f383fb01ba021c044894913561adc3dd818b8d060526365877a81e707ac0f28183015e059c46983a101b21a4c0f385090a1a26ac3dd86b30d6e1d8c4a48087032502be0f4893303221d6c3c081eb11e207944f5818303b6100431180af148a06e407940af83ca27ac30f83fb015e0f3c51580b18dba1dea057c1e9126606443ad858b0f020524058818b03d623c406c869303b6079c20381950cb61bfc0db9201015e224c51180871522028c35987630bb61d9a0dbc1eb11e20bf436e8a2a832b1e04349886b0e7e292444186b524020bfc5114191829202c40c581eb11e207a449980d90d26189420281db079a294c3a7865b0fca291488b86711426019401b8a72829307a4499836b0eb60d9c50983f10c4a10142008623222e29143b683ab0ec502c62008623016203ce3b68a48816307ac47880b11446021c17f81e9126607944f581830bb605243ad858b06d603cc0778863036a0642079c1490eb61c6c520871d145a07a4499836b01e607ac47880b11446021c17f818b030603643498625080a100431183390a9207b420f829514761d743f9414983d623c40588a2305fe0eac522877f031607a449981830c4a10140ed874f079a445c3388a1314760d9c3ae83f281e707ac47880b114460bfc1d58a45010e07a44998625080a079c51e80a301e61d6c3a791170ce2249450940f383d623c428480b11446021c17f818b03d224cc0f289eb0306189420284010c461c7438d858b06d628b452080f301de0ce42a481ed0826175a079c5db0efe218c0de81de8163062c0f588f103d224cc0f289eb030603643128405080206343b1877f0bb602bc1f883010606284c52291170d6e1d6c51e871d0b1614240448a2d03f60ce4077819503be1f0c0db87b7029102be0c687630bb607ac47881e513d60364349861f0756291435b8a3d0a120224079878b105a037425780a7015e02c42488a2b147e1b7c27f40f383d623c406c818d0ec60eac52286b7147a022435386b10efe062c0f48933114a189420281db0802188c20387c5232645a407780f3145a0ce452082a103f6080c15985490a862a145098435042a0d9c3328a8310160b1451543ab8efe062c0f588f103d224cc0f289eb030603643498625080a076c0dc875b0e9e0f3432d913310de48041d3c3630e5a1d620c6c4010c461db20c5c18301b20fb41f783ab031a0e9c0c583af144628b452486b5148a199c0f588f10a1a07a449980d90d26189407087ff0f3a162c436875b0de6196c4dc4667944603643558a2d03d623c40f48933114a10142038035006e00e45098a3b03f6199c13747e58606143484d47c78a1a21d489947bb83ca079c4d9816713fd1ee634290aa8eb7060c3ad8a468ec7060c0f281e713091d6e0f281e70eb51d660c181e503ce28dc4ed8169130d1cee32292148e432c0c3848b048de31a149f446e589e220820c1c1e503ce060c46d4695880e0fec177865105e91a0e18186ee8bf30c0c286887c842b104419186350a3a0d5c10a45858d0e12f424f457f8c46103c20584c68717079c0f591810c4a07a4477801f25ce01741308486870701cc54d43658912000a122c70d249103660f381e50306036446d42278e162c0a06cc0d902ea0e0a06cc1eb03ca0e2c46580d90a1a141c4f6824513c903661c185f7044e24142c5836b0bf207940f3838b12a2174430f81db0802188c1fd80d9109e22041b2877d0e4a1cec3b7870f10fd0d962fc83830bee089c482858b03ca079c1c589510ba2076c06c86190f7a1e7c427888106d607ac46584070d0627942bf87010b0a196c3ac89cb0e7e21fc17e80b30e361cc406e89e706ca27822bfc1e507161a0c4f286cb0bf20e0c2fb8227120a162c0f389510ba2076c06c86190f7a1e7c4068831109e21b41b581eb1196226c3128405080e27b443b857f0de21cc4339865f13c200d44de826f091e1234320843b0c9e139405989cb0dc618d2341c6cb0bf20e0c2fb8227120a162c0f281e7071625442e881db01b218643de879f109e21b41b581eb1196226c3128405080e091437086e513da21dc2bf86f10e62197c4f089bd0ce600d413790a9091d19ce3de879f0d0503661c18227120a07940f3838b113603642008623080e17c44f2824513da19cc46086e10dce1b943b78b6d16d221fc34b82830cbe252431a89bd03fa0ae232ec1e5088e13a44f0865d16ad19ce1c581e5070617c44f282450c3e0fec3bd857f8cb60e2c43b81e513da0e0c2fb8227120a162c1b581e712a217440f588cb01b21b2c32287590afe))) (q (ReplayFast.packedGroup 6 0x4cda1c2c397030d0dae20891d486cf1a3c24f40e1805a0382057c63f015d019e1eb806682670f6c099434d877e2732181c59713710c0601786d6858b195c9b942958c922342149c63f213109061f188f6842b0f8c9f141df8cae4ae20edd3292781070e2cd8388837b0dfc50541bb8b224c2a0dcc63d245d06de1eb93b483671a3c14141958c8249b20c9c02d0699064634482a10412083c006827f27ca0c7a0c6c46f0835062e20690da83074fd418f4175864605ce1d8833882e3138c16791be82df0e34474416d8b96186c2e4414d87660fe41c982b68297155c2214149859e41bc36980f390c21f72070c65506be08c206cc35b063d02c62f0876c815f004c159820a80cf17fc3bd40378c3e07940f383fb01b21a4c0c18067006e05b40b980b1015e183c30985f112ae06344af83a30eca223c364877b03ce07ac0f288bb0d961b6c341895c81631004311876d07d502be0f281e70306052c033803702da07a40b988fd0b1607ac45d878101b21a4c30f81db07f603841f283c712960524057895f0eca2244427850d01622572057c0d902961e040c18067006e05b40b981e503d2079c47e858b01c20f941e2894f078e252c0a4814d0fea0e141f481eb11761a4c30f81db07f602bc42586c901e625540b789490d6a062c4ae416f81160a4a079c0af0d2607940f386b30d521af4079895c829307940f384010c46173c3b6895e81e7079c0f581e51176101c1fd81710dde251c365821f05020bc2070c1e503ce060c0a58067006e05b40f4817311fa162c0f588bb0f020364349861f07f6038443780f312920e7c17f814d0c2a173c2e6895f12aa1acc4ae81490ddd0536449869303ca076c0f386190eca02bc4af40f383ce07ac0f288bb03b603cc30c85090a1a255435b895c81e707940f3814c81c3052c0c18067006e05b40f281e903ce05cc47e836b03d622ec3c080d903b603cc4a480e1029b173c2e6895f0d7a2552070c18303ce0794033803702e6076c0a5878102da07ac45d81e911fa0dac07989490b16226406c86930c3e101420383fb01c2257c057884b0d921aac35a86b912ba0c0c2fc87c702e2203c365865b128e0e743be894d03f618d432a826681e70e7c17f920081c3052c0c18067006e05b40f281e903ce05cc47e836b0b1607ac45d878101b21a4c0ed83a30eca4804448830305fe213c4ae89490a121adc4aa40af83ce07ac0f288bb0a1214344aa86b312b900de0c18067006e173c0c6887e806f07ac0f38067030605bc0b488bf006e26642f9814b0bee162c3c0819101b100de0f581e700ce060c0b78169117e17cc0a585f706d6162c3c080d90d26187c0ed83fb01e600dc4b180af0c32212c427879f0f7a20b4448814d12da0bfc07089910d660eb440783cf0ef61b744bc414d81e607ac0f388bf0bee0dac2c58693080a100420386b510fe0ea44bf81fb067203bc0a68035007209bc33a898e81c307ac0f388bf0c4a0bfc04580e1096200d401c8413131e19d424740af80ce060c0b7816903ce00dc4b181eb117e141c2858993131e19d40ba403781b2060c033816901e607ac0f388bf0be6052c2fb836b0b161e0430f81db07f600dc28380af132503ce0f385cf0b9a21fc3598990806f00dc18080f30c321e7c06f41718cbe44ca0b7c1e503d6232c06c840702de21dc17e89cb02e21b7437f416f80ce07940f389510ba207ac465814b030617dc1b5858b0f02036434981db02de064c32d81710f8e27b20b8c61f07f605c20c9c1e503ce25440f588cb0c4a076c203819113da1bfc0ba86cb0eae1b744f2880d0c32272c418879f0f7a19cc05984e50e6200d421d848d13c10646349861f03b60fec0c5c1490bf105be0f2818300ce17dc0a580d90d26187c1fd86130b4e17c42f789e513d205bc0ba89ed0ef607940f3895103d6232c1b5858b0c4a1b2c32e868310da21bc3ae8673079227820bac4070db61bfa0b7c1e50c261a4c30f83fb0cb605bc37989ed02e31bd43bd416f83ca16a40f389510ba21a4c200862310ce2224422876d10fd052e033818301b21a4c312840503d607940f4814b02d205b4465891113de05bc1c4874f222e278432d89ed10ee44cc43683a70eb905be0338183029605a40f2816d137a060c033814b02da07a40f28169122207ac4658037060227bc44d80d90d26189420281e70e961d3c323816f02e2038403e8087011225244f186ad048105c60f281eb11961014312874f02de196c0f48911006e0c041b386230f321e743db882b10da214437989e713da19c44f0858908e244dc0a6416f8a1a142c4f6867113c1052e0c18067029607940f3817112a1052e0338175030503ce0d981bb22ba052a06dc58b06d62022033c1e700ce265c0c181e502de256a057c6db0ef5019e0c180d90d2607ac0f280af122a059c46980f30322019c1f383870cee1d6c2c5818b0ec62a8c422888d111e1edc3c58193029a062403880da8327060c057816703ca07ac469891501e6064403383e701b21a4c1c3818b15461d8c42288910eba27dc44786c9078e27441e289df006a00dc4e293e50cb619d489987ba8317060c057891502ce03cc0c880670cee1d6c2c581e503ce0f1c4e883c513be0e140f588d307420364349861f03b6064c3dd850d032a252435e89f9011217640c5886d0f3a20bc42780dd095e) (q (ReplayFast.packedGroup 6 0x482509c06d1865282e03c80711abd280e73d80751a3d28062738627097216dc24f49ff8b5a3d224fdd12903e926b64d689f98e1a1c2c7db49f79d3a1c2c4d949f5936e1c2c71b46a18d4207d24f8c7071f1d27be1488ce690fb08ec43e49ed8c0a1dea258c45d096211824f5c1ad021927a62f492f093a34ca44e849e780f601d469c43e585be1a341f244b191de13ac25893d893cb067c97849e388de08fc0c6936726c1278638687071bb5277e14f820e9007200c3fb49db8e1a3c224ecd0090e12401a4ebc4dd0c4e16dc24d49d387220a8c13e49d1a6f64a0412591b7045e083418283d927ea10224e6c4f50529272e9fa924c939301ec4e2c0751a8d0f9e27a83e7270126f62eb85168be71a2c2f948099012372a4dbce210e12388a403c807206926d6384903693673a0c4d7c7091d0926b67cc87091f3526ae7cd87051f2d201640289a58e061c2481c49a19c461c1470f499da5b6082a4cdd0090e0a40124ccc4d1132f128c4e747819db218ec7fb40db8f02036a4cac6290ae61cd24c9c8550cc124fe0a1893e8c2b18a430a86428387117c0e1873493230a2c648498f91d602a605489d6931b1c0c608498788de4d824c2cfa70c6e3e824bfc07900ee3e3a4becd7d0c6e35e24bcc92d245125de279862692e715bc279846092db137c7f7496988c61f024b3c06b1865258e0368c7092bf038c04f46158c2a162a02dc4f505d64644067805b08b91d76250875d093d257627588ef2751255625089550939069e0d3810c92b74c4c06949578e6a0f749b5495589264c649a782c492a311b40a1823f0089253e11f8218929b212c76f494b87aa0752079c6ed01e521fe43f86390c7a40f24a4c61d03b12446488863f0c6e3be24a3ce450c763a22499ce2b0c6e3892492cf5d0c6e3d6248ac4690fcd244677f863b207924366e886371b9924168058637202123f66c5806b188523de0388c7291e33bc431d902491b718dc67448d18c160752467ce890c6e3a3a465d0250c6e40aa462c0691a2922c611d88b125692306148911a877f0efc14048bf93020b9427891ee91770c4438048b78a46148462848a598b618f4630489b895a46e244cc26d040d224e3828dca90e711ac439489188d220a440e888f888228cc8dc488d8e6e198a444c5e3014921fe7ea86371f9d21f60fa85c9256921e6071809c866b097419a820690ef0c940fb48758c5618a416e91e707564d0c8c74873a4f64d92438c22d04620dbc137486f88824c6c91446dd80be0174231823310d11a8636e86a0905f20bc3e7486d82860c9c292824301f6144e28992ae90d73fdc31b8ffa90cf11ac99c486388d6148c3f448518e0e3912425c7071dc921262358440908f11b494387f4908b1c1c75d48418c3613e241fc3270a5a03ec9e5841c907b1ef402e48358e123fca418cff50e0a3fc2417c7930fe91bd612187f50dea4aba416c2c908d64732415c46b23c920363848fca81e71b4407992b490171c147e44805900a40ea404c7051b91201e3829030900b1c1481b480186b2479a3ffc243028611bc0c6936700891fe61ac87348feb11b412193608fe70f7c0ea47ef88d21fa620d91390fcd1a66234906b102621340fa91b90d3219823f3c55108851f961a382308f8f34cc3838d2c8f8b0b7c11847c3864e25823dec15902ba167403047bb8c3618842bb47b7813a02842f681aa8cdf102433786250aed131626286268f3b17f4937479980f601e468b461580620a5412b927d045e06ec30a4783832e042a3bfc62d25211d9e31593b08ecb0e341dc82808ec7128424e85fb0bbe17123aec4e709b91d6e075809c8eb30ee415c4757832e171a39fc3770b2642ca398c46f04862722396c1e703d60272395c2d904551c761a3822a8e3716342a446f58f2a1f52379c49d0bfa1712377c35904551b9e11981f68dbf0ee41d8933c8d4707e435186dd90ae1f4236dd1f308811b5e00884c5034b069405246c982f61aca35ec4e70ac6235235ac3d10d691ae631486aa8d6b0f4c93446b3876a06aa355c55b27c214621dbc3b70ed91aa68cc84a08d4f186c30e85488d07008c117467786e20572332c5190cca1472339c3df03b119c60088537034a0442333c1e903ce042230ac4470c2a199a335c30901d5199e22386810dbe1bf2332c5dd0a9119761f0877a8c2b0c2c34046138bc21da2307c2df26b50ad615a82ad081117e693586808bef18a439a85930c0a15da2f9c4e90942259c24e45f186fa1d3a2f7c66b0e69176e1ac831e8bb34ef439a45d78bba179424f45d188f2173e2ff86268b9b11a422145cb8f2e216a2e4c285273d16a645b84a08b4f107489c84448b17009423e845e8b130e5c19045478ae61516017845e8a1b151c31085448a171d0434044e588d608e44e444dd8976189a258d34f094112be931853e82bf42cc0af859308b111c603b8d1e87e7042485d811087e30a6416a827e87df1a248a340db83c2036a1f6c3d127e10fae000928c832318fc0c8438b801a0e2a1f4c24b26dd0f9e32793d687cb4d1493443cf80224bba1e6c36f27cd070625a81c08793002483943c5934e4c3a1d7d34724d10eb600492e6875700a44fa426b8d0e2682134c26b080609a21d4c47f10690e9e15088ce8747004496643a18d0a4bda1cfc5fb260d0e7618292fe871318ec9bb43878c76) (ReplayFast.packedGroup 6 0x195c018822d03fa062a0f7c1bf2652104c15980ab0f6a07bc314863b03fa104c11580ab0f6a128c4c483590f9126269fc8a6d08d62d2a3e4c4130156106440a80850942134482e84410f7f2d443818b4e8f6b189430f81e508020fec24b80370dbb48941cc41ef837e0acc2bf861f07f642d431a86550ef906fe04c81bf0946100420382b9097a1ab435d86b70f6906fe20986230922131c26482a70d5a1aec0df818b03d6079436e800503de1f2417580ca83df124430f81ee8dbb062c248861f0c6a19440f7c4f913121efa0dfc6230826124426484c7054e1f2431184130922132426382a705660a1425181eb03ca06fc0f780cd00562c8458741bf8946188c2098491098e132415982a701322c6c14284f500f62c2436e81be964301ec0df4b1b8922187c0f581e5080e0fec17887c90196034401584f8961f01ec58441bf880a100420383fb14c62c6c0df87508dbb0a1436e801f0f911ed61428b0f16662c8436e801f0f691b760f581e90db92c865878b21031629a4209862509122d1c23588690466090c9e88b56964329a45878405080e0994590875108c611bc2358b5725662d1a96dc53b0a7a189a96bc02f26f12c2e31d8b0aa5a70f5c1cc52cd88ee11d4136525d8bca150a88cd25d22314b16195831e8447088c18f52c188d244f295cd22f02b94ace324867ca52f006c885933b041d0afe1ac82bf0bb54a362ff851c8ddf195437752878a3a146c2c686030af94a0632a835924d949ee2be86648443000411082068e9b1d342ed830326da14623a6c74d261249ce2cb85188da7138c369526d845e0c1c1185245849e0b5c93e51b18efa46c4302851ca45f164c2cc851885c7166417145918b2226e2906c31301d9450631d91408bcf16342f38626a4170f6c09e81d2877b0ef43b6508f804e04f2737c77b211e1de2522c021026d16ae2d58e6f148a3f9a2d5c5ab1fea16c473845ab8b5a16ac73c51fd860e01728fdc3d106c147be320820aa3ab45dc19051cf86620c828ccc39723e20c849268280a3270a7c13e5185852e0964105517f8bd2150a3d6c65713a104763d6811ca2f70c6428d8107030945de1dd81aea2e70eec9c847398e7211bc334513b86e244ea0d2c72d0c4e13740d25171847e11b496f516b859208624cec00113391bde34286f70bd5283616b920c8ecb18ac3b28a0ca2d30d2c196831ea2cf0c7c190836f221d41fe3ca87d7008a106c0a0810f8a3e043a4c3d1d7047e41fc4c351638212043c2f481aca2bb40248aac707203d451e324863493c714b44f1513b8b26458a2e7c5dd0b9d422611c9088a26f0b64128822a85c704040ae42d585c60b52899c35106ae0752890c34726c54376347839321b944660168136a22f1c6c28d510b8036442a726c51d0ace15941b049ff93fe3d5472785b11e7d27fe4ff85af0b5639324ffc9ff1cad3f3e2eb8fcea1ff1a249d150fb8bbe124c2e350f58d1e09fa873c32b06960c7a360c63f0d81436e86a856d06b6036499f8a07940e04ea854d0a902d9367e1a3802d219a0c7a59ec2d11679366e01785f2945f0c8c5178320877f0efc0bf45259b3e3c9c79685251b35367e86d92451b3d436e29685231ea1434e2689274a19f43f42e250cd86920ddc09b50bb8af615e42c7845ca15317142ef89cea13b05fc1ed8322967b091c59e48d181962344067509b85821a2414150998bd206aa802c22b0c5e09fa59ec297200a18bc3158b3ca11b00b41ab8228a1170e5c13e503d862e03a281bc3930ef1401614b82d104fd24e63c88239127201127fdc3d9061610221cec24d0c7608341048001073a48fa7fbc09f017a4bc27f8c14301f53f5636186bf0782469a2d4c62f0b52127a7e7c58d0d513f2e2ee858d0bf6189a7accf5921dd3e5e88c84a09eb310e49a7851a9dc343bc21a858d26f93ade25b84349c570b1c1658f4e9c4b1c346c34e1f8e1a33f22e4c239243a172410c4dd188d64b1251fc657147d274601189d0917f1a2c45f43e988060fa2400c655100125ce01589728f8b19443e24335802e0cd2307c68d0c1d1e6603a879883831a1c0e043ad803e0eb2443c00f110d162e324858a8a8f194c2a34d8b805a4aca6b8c00901c6007c0304abf83d2079c0858abe9a73103c8334c6187be0bda3aecc610b7a1d7268bc479235131c60cb817e98c31d742db862698b7103c0034b71881a419a16ac2d50811016e018865700b52db6028887096c7472c0c64b5d899e126a5acc23b13f52d06315862905ca13c413f88bb13e52cfe2749120967b08249ba820a90eb00a499388748d07192c12b8682967310348aa4a3f806228fa59bd0b30c4206b2597c00b20c12c56344918e96170984568c00d041912c6275802b096128fe14a847d04ae002c51f4ac3881e222a560c4eb23f52576015895c957b3adc3aa8eba954743d48e78440911f11a443e88270fae223a3c2c2850f091b9e19286e6951b11a411d87e2950f163439a4a799e2a1a347a14a7394e63adc3478ee094e71a243438eb094a719fc18a86fc94a313c41d04a4f8d0e1a2c37e487d8faa1f8443e4a498c8e45d2523d08310f929162d78fec94871c1c3858e98948341ac43b4a3f845a4eec0304a3d862603aa51dc6050ee928063438a0080b713d48fe805b27a6117251bc2c71ae128b623d845a945701b461f4a238286))))) (q (q (q (ReplayFast.packedGroup 6 0x23ec849872d03e22a7220bc4171b1629a43c344178e6607940f488e30a9604e40138417126929c658890b9159124d655480850a39238e47187e3047224d4589932d03d6079c20b8b21153923e6346873a91c7105c21d8a690e66238c6c581e503d223e452b8a6112f7009c4bd893491f310445348d8b03ca07a401081390a9623e4004878711f72c4c99689350f1123e60f481e5004204e42a58d8b20c22a8454f48e38c4a187c0f281e90aea29c4535441780e2035e3998d8b08762c4c99681e503d22bbc57c841101ae29740108a4502720cec2a588e30fc6110c49a8aa115e608cc40f8a9b001223e4409817114fe106457f84ad0de22bf206bc73316264cb457c8411087607ac0f281e7080207a401a8b250a9604ec09c85190676009c28f8a9b16561f8441387d70882134426d8af7139e128c8828b05082e2bcc8c0927514fe2bf43b58b0101ae1d5447d4b2b9b162c4c9968aef23ae086c837823915f62bfc576868d24a92c965928442926b07940f48934964b362c589932d15de07940f48b25153624d60138935067604da592c8292106207c8358d8b16264cb457781eb03ce029c03a878915ee424c34785c915d91cce534843b1b162c4c99686250c3e07ac0f281e703d2143c2ba895302720cec01380210e662bbc52e8b030a9e1f8c11c8aed1643424c3c4473383d20794312843b0c3e29a428785750272009c3994a6983ca07a4392835b027629145908a6916471c3453b4b2183ca436c5898989004e4cb42028401080e0fec590875124912c860f290db16262c84591881f20d62624013800101b20c9499687330f122c4c99681eb03ce424c3968aed03e30a140f84b239b1607f2590c1e506b607a495d813a963700048774b1983d6079c004809e962f0b9427c4a2595ea2b140c48a88871728941c58b24957f2c7c55f8a6096270214587c03703ca0fec0f3840103020e62512c239047e2c4a0f8c23903e124d601381eb03ca465c49a80cc933f18f436346118c4a10ec30840ab83d6079c39680ab013d18462448610919b07ac0f488cc91e7000c046c1eb03ce02344cf88f3010e2892584c1e503ce0602573c1e703d214e49904ad9896a4682567c64b24292afe2368b2492c310140f3840703d2084411c826512c12ab611c8218954b11d486f4aa183d607a402e805f0466118c3f148e383d607a4007805d00be120c4714a71804204e2534ca750ada29aa2e1c61f03ca079c31185c3006d1b5636a8678931307940f4898894c729d43858a6a943315442ab8b6093bb29a40a18ac693ab19443e4498f849a192c115498986b604da471c40503d6101c0f4823304da238c3f1493585864aaa498c1e503ce02140c08616919b008402f486980f62b623e4c68524f11e1e59587031651170e0bf85c287070b1c45841fd96461c1c59441bf8c3e188c2e38456813307f40df840f0826188c9dc8285094607940f38099010a00dc0c0827703d607943c3800100120e0a3c3c4050802101c1fd90610f0e1ed658b870516311e1e2098625080a07ac0f284010c461ed42a483390f0e01c455d8b01064e14b44c74787952e2abc88d852d0f0d1ed60f381e90cce042c192851f22591ab62718444857b07ac0f28930813306fc0428098837f07f42098623255a131a04cc1e503ce07f40c084130c464ee414284a3037e026415e86ad14ae01c452e46ad894607940f38181081e001c15e90a50d5a114c28e87b5160a1c3457c47b58e661d460388aa88e6701c44ea46bb953e01c457746ad89a221cc249caf508ab01c455242bda14a13440f581e511de4cd446682bd10e62c7a15ec2bd10e62c3215ec75108d62d3c3828b52837f07f485284d103ca079c01b818104ee104c31193b9050a128c312840503d6100420382c10d761adc15e88ef266a12241328455037e1ab222ac407080a09942098625091211540dfc1bf0cf91156203840504ca104c312848903ca079c4c48455071621a44df8965143205a4576445596261d44592438b848608fc58342bd8716429426884a30926115415e869500d22ab48f18aa48d5b29b48f18a668d2b2a3c8f18a888927103c951438b83ca079c0c081eb0707032c3c442bd8c3e19243228500840b24d455441bf8c4a10140df41fd8156188c20984c90802101c15e86ad056e18940f281e70d2a124c0c090b90a92146c4ee870703f907be3298634837f192432384892445051e2079060815706fc1598147082602ac1c58382828f06fc0f78413056602ac3da857f01320a1425186250c46051c3e482050dbb152428d4457806e189430f81e508020fec36e420588260acc05586250c3e10041fd85bf07320c841918205000e18d433281350e66115c2be47c9a17206fa0a3c14707071f2404286250c3e0794912807707051f26312861f03ca2a840428071244a2bc20a3c4130156051c2788695810a12820a3c413015623bc312861f03d60794311840707f60bc48cb8147006e48941c090b90a8207f43e48a630d2a0b2458f8abf14c2218c56b4a63969a29c4567886315cd1f262028401080e0fec5988a6315b2218c85b469584ea1fb43eb807714ba4d9457a41fd966a01dc57c41ef882606fc15980ab01322b0c0f781bf056615fc04c841301561a54003822503fa081418f41fd8f6a18d20f7c1bf08260acc05587b503de) (ReplayFast.packedGroup 6 0x171c01b8457014609ec13b8001019617522d8caa70b622ad22eac07100f22a9a22bc0791515114622b85d508a2175422b8af1010a0d9a2eac1fd0cce07940f380850302021401b81eb03ca079c30b8a7f15ee028c13d807504ee00040658a9a83fb1ccc2ea806f03f91756399807d265a1752228d32d08a22cec3868b348e67021439944178c3e100431183fb094e171420b473386ce2c3a333cb450e0a2d0a22bc06d03ca079c22b808500ee060453f445784e2021422b45c3953a297c4778611161915fe34290ae840b101c1fd88ef0409129e01b861f03ca079c311817f0b89115634386c6882f0d9c1cc430185be4e7213dc1eb03ce1d42055c0090e662c62044c00315d2000c20281eb03ce1004044845514fa0c040559093013e1cb419c809904f62b6a055c0890006115453e80ab0603101420092be8157000c0f581e701560c0456d4365810a2c2213dcae70f0d02a631b92a28113000c04484a714f9022620b800301122a642e18adb0c4a0794311827b157215242d6836515aa0c9c05444a7811201a454c40898b86000c20b86250c4615fc03e86671572152404488370992129c22887fc906f079c0f48a31135203c449e47fd80061e1e3838ae0894f000c2bf806b15a50226001841715b6170c2bf866715721894311854906ca079c20083fb094e12b4044808b15be2b944c18971064e2b54150870715c21144850466780062b6c0f581e50cce000400580cd14b613443c384a715be23bc4158adc8f0f000c20e881520ba212456e88ef00de2b7a2e1c003082e2b6c0f381e90a3e14b40868ab88aff000c20b8adb03d6079c53e827b157216b456a83270afe23bc56e85c30ea3027c399c0990e59170e0018a7d15b600243088a5a8b5b07ac0f38013212602aa2bfc00315be105c13d8ab90c4a188c2a481e7080207a4575876d125e1d54572886900060a4c56a81eb03ca4cd41538ad70e5a00244b08a5a882f000c0f581e7057a2ae422a8a7d002a105c04f872d15aa128c2618285064e2b9457585758eaa1a8a22ac0030e0e2b84037806b15be2b4c228c5bf1611105e0f381eb2302424c498436583d6079c0f488eb118603c445a4301a30224c215ec0190ccd09ee0088666844f07ac0f38401080e18f48c082c0840b13a417b41fd80d62bda0b4c5390a31059e04280368073187c0f581e5019a2c5c0654003807207940f4800306b6436c522803b964629aa001c0390006118c589932d00762c0c53a88cd0012035e0358a92807b0c64333403b8072000c2318b13265a1c2453b88cd00122a54384806b160900e60018d8b16264cb430f81eb03ca079c31181e901ae2bbc01c803b007a059c45588ad060208140b48b1f265e22e42358a83163a46042e340399b16035c01c81fd040b000c6c5830115ce089a01cc003080e362c2028035040a09942288b13265a035c577932f150609ec01c82bc84f7000c2288d8b16264cb4577861f03d607940f3862303d2243c0b489210b8a171c1809181044f2c7c2358b1c840b362c589932d01ae2bbc0f581e7212601ac54140d781ae089c01a80031b162c4c996861f03d6101c1fd81e906022bd441b846d040a2bcc57d8a9b11f22bfc28082f709c60b3c493803911c9089e06b803500062c4c99686250c3e07940f4827b15ea20dc236820515e62bec54d8639044e254c524807515ed089e589932d15f20d6c113427b96264cb457c800308c6151c11340d7806a000c0f281e901ae0c040b3827b08a2105c01c836488a307ac0f381e9117a00e447f427b83ca00bc180840d0006118c6c58b13265a187c20281eb0c46101c132826d0c9218ec22e85c5006e45d431a827b0d1a4a2220bc0d70602059c0f281e9005e04dc01a8d8b16264cb430f840503d6188c203841702ca231c132826d03da42e4324863b0b8a00dc4698319119245d40788ac70b5a29c220bc1eb03ca07a40b288ac82cf000c589932d0c3e07ac0f281e70c4607a401d803d115622b40b485c51171035e0018b13265a187c0f581e503ce188c0f480d7007600f445588ad02d2059c45c88af0b8a436c81b40d7880e362c2028035082e099458981eb03ce424c06b8405006a362c203841704ca2c4c0f581e721264cb41028788882f0af400181e503ce07a401c88ff06cb059448742bd810a07ac0f388bd02d6237a102c1e503d225ea0f8d11d0435035e0358a888007035c180802f131207c410280d7005e10340018451000d07c60018b13265a1ff206bc5c3000707c401a80d716264cb40018af5057a11542088365082e001a1b2c07d0c4a00541b2445596264cb457a86250c3e07940f485750272105e0138454857b079486d88e11691000e589807d265a07940f4840d005e262409c80070006111c15e8417160601c4558441796260c0499684170e162be220bc1e903ca00bc09c807d081a001c0018447057a0c04385875083e3035c2bf81f1000200244c4841714cd15fe2bf85c381ae2a24589932d00d62bd22bfcb13265a41b43c4845183ca07a401781390602103458981eb0c460af48cb844708a2000c47785c304ee09ec0468635085a132220bc30114c507c658981eb03ce027c39682a70afe001c839802f14cd035e06b807103ca07a420b833b026e009c0008a4514ae362c54f813b0a96110c40f906b063e0c9458981eb03ce)) (q (ReplayFast.packedGroup 6 0x2247e584a0837f000c25a863d233e10c4000847508e607042f9826b0c4e178435f86c7034b0c4437f418986b60c8a0b5c095134d059e00d91ef221618ec0ca90ef0d6e19f434086470b2e0de43a540f783964982078c0e923564c3206bc35b267d031e1b88160810f000c00784770ad6116c22f8629010e43bc82c92f30a62440a001c365000502ae88084388113192484a40878c52112421a403b8c824b8201cc4270a3100de31e92a4800700e404387bf00721c8430f86230076171c01c86250006021c2be80370a3a022450c81e503d201c4063894513fa02ac08a8a3906320692063c03b010e187c31185c700721894001857d07f6147403880891432185c20281eb03ca079c0f485b1266a0d840b5890b131502ae1fd861f0c4600ec2e380370c2e00e43128003010e15f4044840503d607940f381e9128a27f44d8811514720d8418c9335146a03c454b403b807200ec0f581e7230202ac06b8b0281571c243818b6e811b003c0a3408782ce00ec20580870c8202ac31a801b03d207ac44380390c4a10143118407011a082c3a580c7259a09b40ca8679149e1a9437e84cd0d1a06fa055c64f0155031e0438031256200ea055c039018d023620083fb04f20e62043c1e9007607ac44380390006189430f8405080e021c2bc808d04ca062405580f701110236046861f0006189401c80870af207a401d81eb110e102c0f28407266a195c01881df058a488443882df09fe1a3c85e84168313187c00186250af207a401d81eb110e101420383fb06c209940c480ab83fa18e423a80aa83fb0e2c5368a5f04762982046c0870119062604481e503d24b7207bc0f70236046486240f7811207940f4891f022a270a063c3fb0c3e1df2046c40107f60e64253408780762b9c2028401067207ac01c8003080a079420083fb06420c7c1cc8361266a00c41228788810b192490a4039807200ec205861f08020fec0428037073242b43bd405f8c9a438201ec4b50d0e1afa01cc03b080a07ac0f3840107f607a431586410c7200e400080f7007a4604113808d15ce0ce4190831f0bb60e6419d827f0586021c443805f003e108421289cf0a3213442a586bb237e124a043c087031207f40358aee811b00ec320803d044e00e400086390c56000c30f840503ce100431183fb03d2129c2e2841707324294210842b04fe017c08580c706720c7c1ac8205006500f630f86230b8e00f401d86410c7200e407b80010c7a10140f581e708022b9c28d851d067210ac2128569063e176c04f8a6500be0cec0438189011a07f455f403d8c3e188c2e380370c2e00ec3208639007203dc0008625080a1d3c31e86290816000c0f581e50802101c1fd8267266a00ac830866f0e6a1dec19d803d06320b942a1939d050a1ed420086230ede10140f3840707f607a413d8b59164e2ca459687f1218d09ee0f381e916ce29b4565838b0f85099e2ea8af700ea2a6a01cc03b081609148c58038848b00ec20580150e5a47a42284039807618e42028641080e100419c831f06b2099c19d83fb011207ac0f381e90072221c043818903fa2c1c59490c714c24cbc1938143120507f6200803b0c82101420383fb03fa1ed20c4c03b0c721014320840704ce1004311863d0ede079c5b38b6516d22bec5368acb0eaa0e2c0c4896a83fb00ec320840508020ce431e808903d22d6411d829103fa2b345b58143064e245a043c03b0c721014320840704ce100419c808903d209ea01cc40107f6021c01b8399048a00e213dca7b151e2a0c5408a9114aa0c9c11d8143122d00e601d8039082e10b462d403980721e22122c03b0816146c2178006810f00ec31c86410c56022430f840503d6079c200862307f6171c2e29181044e2b9c19c8321063e176c1cc833b18b609fc007842d085e10a447982c3093a146426882050a962afc8df8a89144a299c5628143010d07f652a829114dd069615e803a80bf07ac0f4806501ee017a01dc365007502ae32480030c4a187c20284070e9615e433f858b03be099204cc00d2281022e31b8687081e45b201dc08b03fa187c31183fb010a00ec26787890d0e1284278877a807700ec04581fd0cce026425180890c4a187c0d280ab0b5a2aec52e8aed028620fc580403b811607f43338099094602240358071048a09ec055872d0b5a170c01d8a57028620fc557403b8cce01ac038808b04f602ac0fe80990e5a16b42e1824511de03bc04286250c46152428d803b0cce07f425180890286184441f8b4e84f701dc035808501161e2454288ef214a2a54268862303fa133c0458667094609ea122c07100ee01ac042808b03fa199c04c84a30c4a187c3118245034a133c3c48a8511de429454a84d104f71a5431b8a490e122a4a0d2c0110349091604581fd0cce026453d8a9701561cb44778a590c222b12045c245010a022a122c62304f6189430f85c70dba187c31185c708ae09ec33380890c4a07a42a0824516b62b1c57b8b5513ba16bc2918942848b1014200840707f601e41228b0484f7188c0fe84c90cce004413d44578c4607f426480ab0ccd022e0fe86250c3e079431192250991021e0f581e703d2021c480808b115511460f581e7013d021e0f381e9121207ac0f48923010e22ca13bd07510ed07f630f81eb03ca079c311866703fa11440b187331262) (q (ReplayFast.packedGroup 6 0x1272533c00f23e9299688f91f9076a06ba531c5bb0fe12986464849c94b3009c0ee488d911a1cd251ac33301b10aa651a8a0f06662964190831f07e60f444bd83b5221e18a431f85af167a081c11682a9220d297e128900494bb2f3452dc705179117de0de85f694b30ccc8c64455897a115252bc3d107b605fa52ac4170441293e3828b8a947330043828bfe946b0ccc2ed4a1989c62a8a4b1c68512c526d6873841692c718fc93f84bd05664f14278914b0d851dde0f5841704b6082a2d7c361048e07aa155ca33136a40e20dbca0f07c2286415582df0dc60b640f587b5071e0ecc3bb8359036e087c98187790a3a081c30d861d002616bc4b189ac94671c343859054946328c47f1870d1f9128c638287071f991fe67df87051f791dde5078a1905560b643da831e85570f8415586550eed0aae15583e1141e1dec4f687770c3a0d643fc83890e9d28661f08a3114320c8a518c3e1141e0b64512c94103d5258e03d807712c50aae1f08a0f0556105c8d2827b063a28661ac8776941f0d1c9624a01865609ea4fec60113fa17140b680c90bbe12724fec60124c927de1a4832d063527ae8b480230bb619541ac928106461ed411849dd8002275e3298569139714744e1c519137711842fe85dd27c207f24d9c65308c218241eb86e10ef526c62b4866493531a24974498b8b361d2a4c4c6390b16486c8bc82950b1a179430181fc8d7711d4324856908be11640008aa50d7614724c1c40d228d25ee1e8820f041a0dbc1fd49798c8227424bbc597150d25c6236936092df118c9b0496b881641e24b0c2d70451255695c85990cee44524a9c4c310f525161fa83ff05dd248e19089230645250e28d85190b6624f62ae81fc926b16fc25b84b30a7214c40fe892f1263181c47a492f830e06041da9394925b12b49b2466b818219aa493c58524fe17f425e801515b218f48cf859521fa07f2491c36d03664cf49d7827a816702cc10c49218cae4b3a36dc46d0db646ca48fd2850089246648c8469248124665d78e72922f480c89c9364921f44a40fb490b895a0a443514909830220fc0c249038022065c84f8b71107e0602480ccf10c6e33aa47fc46f048607dc47dc92d0cc523ce2a59257083523be2358239229923ae2568291225523a611d81f691cb209c3eb844114661062471d1d70cd21f8438f92d89193000446445b18b7e16c428e41df8ada077c86a48c78ad6231a470c5b52465237e97984c683cb079428e48d591aa385c2b58fea91ab15a42b68e0a835306a408548d38e7e042a2d8c62b0b7e16c244dc46923d6226a466c593021502ce05980429193065c7fb48c78a3a00bc0f248c5a30e27aa461c5fd000243e421984fb117b14642d98266917314742d8c5b10a3522d60be81d121b522ce19088dd04f518361f1860c8097012c075412f825e4822457c96f0b3e0dfa34ac3e10dc61a5417848ad8002029217ac3f507fe0bd2074c30901d122ae2fe84fe910f0f843bc46758a6a146a1bec639154a41c40a2800106fa485c90c4315862a19d437f4869891213cc46a459f804e1e6a1bfc37f0b3e42ca41fc3d503b1183630681d4836f0d640db48378bca07f208bc837022e247c08d8918822f045408b8a0e906f270c487811913751ff641b87fd1efe0a4465448379daa32141458eae90233df47bf86ed1f011ff6144828719911fc62b2851c8fbf34ec7158f168f870b3c1648d4e8f7f08c493693f506461ed61d883d303d51e8e14884a90f3b1bb43504789803600c432b822d259e442c8f783d90bcd043e00081f708360c940874787a4ea18f4135822715b11df631992908edf090c4bc92048897112c246435f8d1612dc1af475d8682155c090475180d62312399c3ff07ea0a0413e868d05ed1cb68a781f883af482c0eb465f8e0e3aca1b4c3690cbe1cf20acc37702b11c8600c85390be51b762fe88d4858b0b1435fc5fd03f91aee2fe85dd027f14c40fe40c7827204fc2cc80c68d6f009c0e28138823b3fc40a1811d0f4505f686d856d031205f428e46b58b6a07f2354c07b00da326a352c6010c0e1472091c21d0fbe048a34ac60d07c60efe346877a87230e441df466f829e04e2129c24f04a607aa333c6030ba9189e28c879d0a3918964fb870d1365188e3858d4c8c3f11ac3f445f38be6146230bd08104311846191831f0d6a0ec40f54003800646622f9c0031eb1179e00189ca85ab000c16a45d580063b822e8c00325b5173e00185e68b87000c7fd45b180063f3a2d7c0031f2d16b600186a88b53000c2d445798006173a2a0c0031f95137600192968993000c6cd44c58006345a253c0030eb9128600184c487cb000c1f244938006280222bc00313ad114600193968893000c4aa442d800625da214c00309b9109e00185d08843000c2f942b580060ad20b7c00302dd105e00193de87db000c1f642ab80060aaa1d3c003074d102600188e8880f000c9a7440580064d02200c00327350fee001933a87df000c9c743af80064d221c5c00327510d9600183ae86bf000c89742bd80060fba13dc003249909b600191a884cf000c8cd42458006468a113c00321d10816001881083fb000c31341eb800610220f4cebb0e0a3afa0f3c0751d610796001862908c217f428c86b92755077e314802d06be08bc39a866d06fa165c3a740898006) (ReplayFast.packedGroup 6 0x1e487d486b84e601ec48245c98faa1f842e4427391962614139881d105221fc316862b0c522494467807100d625f446d84b1042e21ac4869104924b232c863490d88d610644cc8848919709cc40e887f0c5a18ac314806d00ee01cc46d88cf12fa16c42588217119621ac882846b0832106c2518523093a232448649118012316a139c9110c5641d48418933124a43a4882921d0472172410c8273130943a6881897d0c5a085c46d806d00d643ec4c24933a20625f43168875130a24cc882821700da236a499c62b0c52440c4be84b110d600a4875893310ea2614561887f21d2236c008890d10c601dc46585b1119d442e841907515e1441e953821aa20b305c31b8c1aa20701cc4c2807121f7431446748db91b633ba87cc02d21d70d5c85e50e9a10641d4488862b00da01a44c2897d10ea172449250df8e1a412a863c985218b18ac3b38b18953700a454d50bd8c522aba2c9c593165142e601380d2a16f0dd43da50b585461cca857c095235542861bb827a84cb0dbc132509d840a0c7a471c32523be238a84ac62b0c5e064c12a87430e6a2d6c33f85778b1e15da76ac3f91da941ce37293cd09e226041729313273a05ac068507184a649f2464c8c90f352c0e237938282472c0c18f40b9872645a40f540b7819e03440138001129605dc04f40b5816a048c05c9316816b02d441480b7088902d684180b5043918463148bfe830700c493681830c2141be27191d8a06f0d1c0f55005897207f2754c70b1d513fee2eb85951f9f13bc0fe426384c607aa7e5c6870c693ef611f916a9f2f1c2c7fe4f59896e4f325dbc703176d3b863e7879326c13b5618988d09d6f40ac382902e9ce735cc3828d769c570dec9fb4d9b898210ca523c70d0e163f922fcd075148d087e10f85f887ab0f540654d8b833e131a529d3b30ef519e6529867891a7234c0884d3b8b6607f268bc7370d0130562b084589803194c5ffc03117ef176c1ac87be97a308e44874baf8bbe46742e34b6f8c064cca132c307043e0992434c30506121eda20fc837083e44140158868858b17749f082c495032a041904b6b848607da503ca07063d2bee2358afa95f31a3457c45af86de16ba4dec4e913792cae1ca909c8e9b283c3a644dd8c8213721f3c02907cd2c0e1ba8b2a95ab103c58146bf95aa1afa536c02114d92b860088ae094671c1c5194961805225824bcc00f12f11eb600687ac8cdf008433741bf8d0e06fa01ec63d0079021e012808680bf103c02f4a0d805228325b4c0151d6d2d9e2fe90fa96cb192c89b4b61801a46124a0c38d1281274600689d095ef13d457b46bf8bbe1afa41bc595106d0ede2f083b696bb192c9aa49738ca625ca1f8c68d07e12d6e3028734862b130c15982930076006c320919f032a4f7436286c70d0a0c525abc1eb082e096c01d491f88da08fc48f9212940f0084013851903a2281a5aac40b23152d4e34792bc96a339b43828e68969f0a4490e4b4d85e60c245a5d2f905ed1516327854496930a2460a4317862e1bf2587cb0f050e0a2461c48cd8b1a23325a3c60303fa158427c4b45862607aa5a1c58f03f92cee678870319dd2cd618b86fe80c702fc0314b338e0e3392598c3ff05e12cb61e9827a96570c34875409b877208140fd83f907ae0f8c15b809b02fd2ca62ef85fb03f92c9e5668bf704762f42592c6530ad21162591c5bb03f92c860338188963f176c1ac86550f7d2c762fd857d0c42171a58cc39723e222cc14049b3805e10340c48653136618d258bc357005a07146cf819906460e540f5896105ae0c4c065419983320e3c0bf48d391a61462589c00b258d2c460048b70961f30b41458d30961b18f425a81c1160d26f6329868f0ad2255c58585b313792c2e27381fd0b2e250a584c02b08412c1e2e89150960b21ec90d848301322c2c130809500ca0b8e1bb82e29607004c057914527892c060f5841715ff09641034afd872e248a57dd37f26c92be6172827f02d6033a57bc02b24952bd600f80e311a12bce40e9075102a1f6c578c21b15df4a9c0fb4aed88d248a2575c86710364aba574c30707b2087c178414b8aae050c236935702952b9e018865704592b962de88d882cf0984241816695c3065c04e4adf8b7e126c273851b0a3a24242c685e903f90df632484750c7219e43a0859706f92b762ab834102e12b6e2719299059e1f7443086d0821f1e448358813008a050408747f3819a1fcc0674ad788221ee256ac61d0c424a2a569c70d1d9d2b365de8ec5047e3a82565c3db03d52b2611c823b17cd2b1e20385fb002a1752562c02d06ae2aba55fd1b92272173255dc81520ba415a541ca8324b52ae611d890e956b0c8c39a864d00cd2ac600085fd0c02034a557c7bf063d2aa62d88720954f16e430d836b09361a1c2674aa18b72186c45c851d0d0e180c5ae4a9f8c6e06ec939934c953b1cd41eb89ec953749b411893f50f692a6631c8720952f18ec00b897a952b065c97e4a93895a0a4489f841c952315ac0178a8f818e146253fca7f17e12a2e28e851b1513158c543c53503f92a1600c864115070ccc540c97b063d285604f8a15014129fe3828bec94fb2fbc53dc70317d929de23488f391e6173253ac60b019219ca538c31f0e6a25dc4dc4a6f91e6110a536c55f02a604f2535c58f0a3129a63e684b70c56)))) (q (q (ReplayFast.packedGroup 6 0x77c5ae80630d26447431691d3001e190a0efc023217a0d1c0ef832106b218a430a924507da0d4439888e3114a01dc3848c7a91c732e4467c07718f922963848cb68c2b077c01190bd0c2a01cc01190bd06b230f43818c3a8e630b44334c38d03d518561908359068e0d4430a81eb07da0e34636807118611856168857a83bf018c349911d0c5a474c007861503bd15ee65b82f58e1232e210fcc910e12324a0efc62d23a6003c3158023217a0d441a3827b06320a048ab911d06b243e410f82eb03be15ec17a8cb48af71c0c54642f580f601cc61980770b6230aa0efc62b05021434162857b00c6233c0ef8c911986333c6728cb70a421544513421f8c5a474c00780630d2644743219157004642f41a383390c560d4413d831905020d6417a821f090b0b143818b32858b241467d421f804642f41ac8347058a087c90b9273246d0b1631691d3001e455c01190bd06b243e424280530cca15f4352860301990aa600b82a880c7018c88240e980620b12031c62d0c5218ac93c806301d21c1464945798a964b02087c7e1104e1f5c53b40e980c618b4315862919de49e4647406381d2043c4ca8063133218446508aef1c3e338c0f28569004a14645c4851f031903ee03b8cb480c7018c89b8063220a18f4074810f0cb626540de8611192e18a485181e513ba15a40128519170203ec4528bd081f70c94193831f0642311c1a583f302f649c2031c0e9021e196c8828995037a184421d870700c619a462f81e50ad2009428c8b770a3e2402031c0e9021e44144ca87070c7a1cc411d88e30af200940f28063255e2ce46264063804a07943988aef047607b431487cf0faa1f6c3d3929b06760c8c18f83b1064a2ce4626850d067214b499c80fb080644341ba8463022a117403280631381238e57788e30e2206322bcc63d0e0e1cc411d865b0c522e142b485190af21f3c3ed929b114b0cec5384579a55e15e45ba47318226184464e90a303ca27742b48025005614645be8c2f0a3e1cc4452832522d201c419083f302f631aa577c815103a1f6c83a823b15de4a6a334c72518b20d6c64c42778cd2198c19d885b04ee0c7a471c46f11c623fa55fc70319ad2a3665b80731879265648a8c3919f5245638189058e1233f2480c46f11c61cc2467c70318c922966228c970ffe2df243ac32110d70c8c517836d0b9b0fd419c42738b7216cc09f8518837b0d6c0de410f821e440a0d3c3310a6e069a087c273021e1c1c435410f8c6e09cc07485cd186e00ac0f2810e8b9b18dc467410f8e062402074c0e9120a03a42e68875132a043c54690f9114a154448a835919e218f46614915a17a0c7c0118325170222de5b587efa3e6484a087c99510ea03a42e68469157e338c67d90f906b2318c85e87ef122a008c45b881f1712090c0874abf90ea03a42e6870719ca0d6485e831f00460c945c287310e2223fa4cac87501d217346648ccf198e18f41ac8ccd197642f418f852100460c943988b8290eb03a40efc7030e16338a074c5cd0c5618a40ef899519e609cc6778ccd19f611a487c8c630aae29bc55f913d0faa2164251851f0a32146c2fd857d245e163c89f823304862e2493e8065277603a424e887519ae01ec65a513f83ee07d43308325050a1bac19083b70d8933ce0ef8cb18e0630e63828cfe94df209c3eb8a6e932b077c4cc89950c7a45024dcc24308da4d7c909497d80462c7a465c7130cc5077e2e68359057e0c8c0ef88cb0fe217341ac832325a61d9c3e2877a91970afc96987c500cd077e2e685db057e232c5c383590c5225dc58f802903be43144be8637137208548be8734970f041c9c8497d996230e2465c5190aca157428d85cd06b20afc19183d713da25f435a92d28b9b33cc2e68cf68e3f0e344d481ea8af3146428e85330af1173646585cd25361f8441387d70e3e29dc38f88cb0b9a4a6c3ec906b0fc2209c11d81ed13324abc89f8b86a2831c0c661513f8c7a313e3828cc4970f196c3218c4f212e14e428c854b2426110c3818b8708c633c449d855d16511c7e46585cd0e3e266489bc707151b32fc31e8cde8e3f4a6c3ec884d20d61f843eb823b08d22a340fb841b0cc61c7c2888ce28b9b1734465c8cb220544be90182392217442c4145103a20609ca465c2730c6e232a482c90510d517362e68cf399421c1465245cd99e60cec18f823b064a07dc3e785cd19ef3334393c70519a117363ed82190586215482e862b0c5211a42e684410cc619842a584d10e6e1c9c37586cd0e6a1ba467b4cf393321c14679863d19891ac627886b097032e1c31e8b80911b152c446512980e230ea46dc00b11b5326631b8ca318b206f464c511d8c5a00348e9511b867627ea882ccef22071c1467950fb8e0e33ba4cac70319e106f696b81bd132932c60398cb0a1d708ec8858af321d320a453b50c784760d04487499999de18f46604961a0be129489f46d58c561b523e2c35912fa42b400287c4849f093c4b04985880a0e4c8c7497d85be18ac1ac86ef063e0c8c1ba83930809233e0398071119e32ba499c3311421249628d8323064206148bd9172921b16c402f49058e0e09ca46dc62d20c1233e8628c7483cb15a40f248cb8e0a33b2358c62b0c520b9413f86b10dd121fe382827290d7337431b8cde8a4f149c233841a84e721ac4c28273120a) (q (ReplayFast.packedGroup 6 0x1a9493747698ed2184c33a513fa1ee280264ecc9d2469267e343899ea0b72f54605823b17851b1e363905b0d8944de65684eb0a2a126a4a1c9430b72146a88ac01514292cc61e98b310731440e1eb877aa0b718dc98e46c380321b0a7eac01501491b0e0b4853904ce10ca1e0c63d0d0e00f413583c10d852a2e31e84728b5b337429885350a3a16b446c82670c5610d245ec433117a10e2239c6871fa90f061e080b0889b006429c8169086611dc00c84730a72158c2b58433088e113454581fd0bc6057a2e5d2290b964d82063c567004e073c0634adf8b7e4b0c24d905b15bd2ca69ec84eb195a18bc5944a6b8b2a29aa3c3c0150f0d150e30d861d0a8542e62d98674a1371a2c5c0849e8d7300bc063860120b111ce2988473086210cc00086b8995b32b49ec4f298e06359a736c641237915162a288ab20b1393e01380c6827f179409f4de3804e47fa6cdc5df0bca145a69dc51d0a3216ec09f4cf38626024c02880ec99e3033c068802703ab43b40ea4cef8c1a0342672c02b08b52b363768acc99bb14c45c04cc792b232b63178ac09617194c5858956993b000490c4c6585be08aa62fc55b0851316600085d4950f16345434c2f880a09fc9ad83f9058130562ad8a891702146a227c015000e114c22792bd0c562da2213c42719be0a1c77644278516109c64447bb8f7612dc00a92bd093e099c2a0843296fb099c5b44b77802a316a5bacb8103fa2d0e979849a967f004c62d43fb87f6248a2ebc1fd0bae250a56fc4eb15bd2ca60158b4308b90fee872838d07260fec2004437801e11dc21992f3086d2c9e0fe88e7161218e42464b09802a14d46cd48e78a6a239a566c94f112b4aa433048878c9211d431c86788d431fcc076925f07f2493a33bc23b0d4112ce25981fc892712e43438493093912e634384b9165216b20aec677222a0572410c1bf0a8209aa357d06523820334184928e8b4b4f642ef895881d3195c28c80e90a3913a63248b7708bd108632a90a30ad203a428c434d8b7e16a2044c34d0b4a13a485289cf0bbe1084287864f0112104c5be8c5b004a2dd43578886869b022427485a5069a42922d2c421112a0ebe383870d1f690226210850f09d21a2c0448821257a16943b183ae9043225441084210e1a3dda410c0890842143c27490a50bfe42a2044c895084213a4327868b104212742de85b701122b324fac9f5164d2b36287840f0e1a18d45388f7693eb2b3461782431e5115863868d12895f143c38689f488931c3473643af89d21a2c257849d0bfe12cc044c4e90c9e02241d781fd08b2158425a844882bf04440af810a912b2c24210880b80e615fe3838e2489931c1c74d44c58e0e361a257c4210a1e13a4327868b167e0094410849d0bbe17142678b750d5d108627484211041129e0388e5a8843202c632841309d2193c345849d0bbe12bc210442785220a24656442189d21a2c24e85df10163194209857f0842131425384cf084e1a2c32784e9093a2df422c85fb0ec6164c3bc878307ea0fdc1ca9276894f13a4345849d0bbe31942098c59094e133a262c4210d16193c2078894894f13a4327868b0b7a129c2628c14869b17fc274868b093a177c2648c6508262c242e291f10ce60d325c2c0711d052c6e0388e3e884313a4345849d0bbe319458484211ada01cc7ca85ff110f2bf42e2444989d2193c3458c5e88433194210802508921c066098705181d1126405868b0c9e13a4632844908421274251857f0bbe104c237938b102a1f6c42a8c99247201c472787010dd22c2426485bd0ce6202c632868b09d211242109239093a104c1a688868e031c0426783f1110f01cc78b457f8c9e13a4345849d1016104c210802516ea1abc802857f0ac21164231927f0d263194584888716362e540348b849637202c274868b093a128c2108c650c9e4e2c40a87db10aa2c6c03492391933253c8b086609637018c02f488799ba01a46b646af8c3a17ec24784588aff13a4345849d081e221c357857e910f13a4327868b0dd22c6c4434b818b7234ea406c80d1f99202e584880b18ca2e0425a8d5109d249fc0348cbe98cb319427488210b7216cc0fe855b0a313196274864f0d16498c41085d70b7207f2405c80b09d21a2c24e84e90c9e1a2c6328459104216e426288371286317a632c4e90ab62ca4410480b89d220845c084e90c9e1a2c2ef8c590b7a202c04483af03fa11642b08c5f910e1de437483f90e01202e4058fcc869b177c48d839702fe0d340cb84ce98b32e042ef85ff0b8931360388de2988f1c0c6b94c458e0e352a61cc07300ee346a619c07300ee3452617c2391599198611f866082bf0ddc0af4c2b847207da5c0c4e90d1612725bec00108412dde23c81fc96eb18dc207857e963713a42ff8820811313a423a863901122c6c90f40898d1613a40444b3987b20f441fc83f5213609f2123c247049207aa599c47515ed2bfe9b0814308c648ec0904aefa1de497421a4a8d872607aa53bd3cd0dca13c42ef91c12172073c2e24a71a18a171245ec62b26ba13e453888bd0a3529c62eb859503f90b4e16982e104f61ed4140494b8d4a252a513c0530789270603c80751855266631489f30c121de20f2c02503c92416006829715fd240609380ca91c7007c4684263a1ca098a452c70519c518563848cfa83bf) (ReplayFast.packedGroup 6 0x191c8e04a438dd6345a49cc46b109224e440f4a0380de31ba4ccc7091cf117c669087031a3d09de63c870318f509be037807b18d9094613b826f23821f1413b825104de47044cc8a43140608be1ac859b004642f4118822f01c20b6c2f8861d0ef5166e1ac8bf7063e0c8c73e800106f20c0c1c987310dde101431590ef0b361232521c27717fe4702501d1c104de09dc3e28277238226641ac85db175a466a4d9d095063e4fac1918339072609e43988a5f0171266613b91c1171a09ba47dd359133121fe3828e9c90a31d2c91b8379063d1dfe1d591e7241a04cc99a44498efe199a137c4c90892094413b8e8106b226cc13747ef8fde46ca224ce7b00f610fe62c8e6284a310fc2248a43087e09dc501843b10a244c41ac8bf70f8a0c7c19193eb004639f419283930e6e0de439881eb0dde08cc12881f7123223ec43f5131948609dc8988e7a90a3214421f4a0384ee10fc5218bff1405465e2519148a26348c45fb4e3d80520b5c9134a6f852244b2521ca43087f470421f8a6f04ee39ec40080751a3529be5378e7a8c2318440c5426f86b22c7c15f8323004609bc1cc443f96a2470421f827706b2176c58f82bf23360c8c011826f07321f145d6c5911cf909be1fb83f907a609bc377443fa38210fc13b8b8d86b20afc3e283231cfa0e4c3a1888583d61cc412886ee887f09dc8e08421087e2eb473d83590bb62c7c15f919b06461a0c19280290a960e641e986ef046607dc3e7905d110a2e34221443f887e38f25d6d1311cf510fe13b90db1cf60d642ed8b1f057e466c1918683000200a42a5856507322eb468a83f708d6136c19c843f0a3e465a918c0290f312db699a82dd07560c4c5b68006857b00b434482dd06ba4d6c15e52158a96484a8f5c06f18f5232e12187d510b2232c5b5518b81220e3413e427784ee3a4672b87051ca509de26482769443433419c4a1f8986454a501c70d1cf121fe3868e8c90df006429c909721aa14644698565231509de8b092491d0221fc2058e7b04ee00d4007906124821c14387c0751a4510963828d1e84ef39ec43f91c121b648c4134924f23d624a43b4886f1d2e485420590ad0476478c6f0846d04ee280c3878711143a109450f4a038d1a39ec0378a0310fa31e44c0879507e21d9405c89511b1d21be748823b0d961bb44378bb9176a1d5437d8a2090df08ec8f1846d10dd493e74687051d11493619d8bd0a4970cec542486f89b221ba924d1c1243e3a0291dc01516e148c626491c110fe45847408e7b081618e439090db13660cec1a592b9246247ac47c92391bc248ec9208705064e2ee4487800f090608cc83080650cfa49ac9a952418816488291dc23902862f4410d89fb064a0c9c3f087d9050a0c84747879520d60e342a9803f18f2035400a87b6a447348c9118bb8a443488473d4de19bca1c146f052399b261c146c75231925247aa73eca9d064526ce31c8721063e0c8c9f58e7c90ff21fc264c70d099121fe5a8887f1d0117be1f887650ece07aa2b9c35b0ae6151c2f789b290ff21fc8e09161243e104473d8e91094a478c91c92310e0a48865da806f244148c62088bb900ea48c291cc23915e64d92918c06f1a46488e10b8c7ca44331e410b8a02a43f15a48cd52159772482e3828bb4a3ff08e48f7c46b26c13a4674887051d1d442e235893890ff47bc8ff887f1d0126ee11d910a90ff470420892a313764584349887ea3ff46fc74051f383120d6c54e487fa3c643ac43f8e8c8cc708ec33149bb8ad226ea8f7ce7b23d701ec8e54e979d2e1c1474951e39cf21c1473a4e819d0a1c1474051cb9cca1c1473049bb8a3a146431389bb164a498c012848ea2cb00445b8513180f6396286dc56d21b5442e23484d92216110272dc4d923c529be03d8e5a889b11ac5378c2a86fb0df400c8539212e146458e855f0ace171c97985e3086644c4246437d889a14e484b92f30a32158c2e34145828a45941be92309253102c31e92a2806f102c01b4667801e009449484770cce11728e0d147235146fe20880a8a3533a748d2c7051d3140f681e8064a3470a140fc51478e061c2474d4e6b864a2ae2734ce691cd5117e015914708bd29be53787d49cd31c0c7344c598e063982542c32517a1197609b93a10279038632a873516b6197407082310aee31622eaca8524b515be007865308ee009422f856f0ba9468623a85469cfb063c3238e7d230b2d6c8c241bd8ae606f44d9471f82de0e4c38f4e7d8e860ce209fc13f2435059e28c8e7d0a3904fe43d8167160a467409f4a83802e2a0a3d9c7b314450c5e18b8064a33714748a0c5190bfe49ba86dc51d0a32450486d45138a263fc24c7c46b08350e264c78b2d0711466628f913ca32f146c469918b8bc6171a8c3c143123d46161eb83bf25a52d8e5b191d6831b06348e5894ea28f451c22e517d885a116a4e1c56b005e270c82c4e7d8d4e49ba73dce7b0e0a39f25a0c23904352b362378acc8d631ac45a04a19859e28628bcc4d11931120624081fca2e71c247234e458e0a39128b0ce450e0a39228a7c39703112bfe10d87e10f2a1ec457f514d83d609441b04ebb868202d232fc65f1d75452e0e580cca28f156c2165081a102086a0ebc1d7027141ee236907b129d19b633685908f7f0d6432a802d0f7e46328a2c3d305e1056e917815aa283))) (q (ReplayFast.packedGroup 6 0x270c89a85cca6e71c246f5536f8c861a4431a466f8ad600bc82c81390a3248bc93786650cde1b729b6c0710e1d4c8699093679e161c14787535f80e63eca9aecfe51fc31c147f053599ee61c147bb504992063ed43818fb692071c243828fb288a7412c381904c873f1c24824415f8ac600448fa8903032e0094229839f02bd4d5e0378c2c855b0ab402544e98c4218742ad84e89b37366c2634e318e1238c29aac7091eed4d4e3848c1ea6a30c341164ddd8e0a377259ecb3d128207aa9a7c397123a0e144a093ee986301bc03a807b18614d3603893489c6f4d0c719ce370e0a38ca9a4d345268f36243828d84a68b1c0c3848d8685b307ac16c90709fc71c0c3848fe2a6871c0c3848e34a6831c246ed520f868e0d4490783ed144941263829048a6771c0c5ec45d98a3245a4299874f0bb14cde3468b188d7315ac28c905924de0df404386b8a66b1c1479145cd872e162489292f5145e23741ec91930b994cae58c912506aa0efa97ac3970b121c6c5178925065e4fb4595514da27e3da43828f64a27f1c249955135872e44d451790ed18e144d648e871b872e449459c8a2e8dc34c4438d46098c121b8427f46bb802647d223cc6bb08f11916428867888f310348b7863b0c922a0c4d888ab0e8211e43225095881a44d2357c0270d5d15162b585449617022458541c38ca6070a82dc61b25e93fde0f6905a971b192c5c64ed586de45322d6c0150b591eee22787ba884f09c42134a8b896a2a2a35cc56b0d710f0625a83c081730e3405c434f869e4252740c3071da921a61ff88688b9f186c2e744c989923a02544d13f06411cc616d87308dab14c454441838cae060a322c6450da9107e2ca841e956b2ad428e46dd8bf61b724dbc0011fed12be25789b684df01e413751bf8c8e46fa2b9c6490ae5436e0be90da933f12d44cf444f881a113a4e0c06f13814cce34788b892c72b544b151598b3a45625c3c3bb170d42de18390b68d93178c36452f78ab64bda029c68d00a505163248145110e1bf4201874aa663352c997c7051a9d1cce19c83b90e652c668928b1907b247c22e6c9c30b9a28ba8f0c411072e1624003817f07764782996cfa50e123e8a995c7031ecd21ae1cb886b0b11041e1cb8589224a041c904817ea6530cec89253279d7e1c2475e4f2f9e621c2479746b58c92116628c851d08b216542dd86b4a64b01c4697530580e234da15bc2b725e6173c36242b7a60a0ad415b830520e1173e2f085cf0a354c86384931f8e063c3298ec0751a4d4c5632b80e90ac6156c5629314a637190c348818a8a2f07f42da85170bd2242298ac1fd25eb16d497a8908a623186c0cf85b512114aa62348aa2a3bb01bc64049a7847e4772029c40d20ce13d457b82e50056033c13f80530122269a914d16b255248a201fc143007d4c3e535848c94cb237419c4105820a2992479c7d711e54c363818dfaa5ff31bc7c24ceba5fe33aa985c40d165d4c263818e14a60f1f8464cc859193142ee35790baa60732bc10b8be6a5ff1c0c6744cbd80da32f297ecfeb180e2c4466c4105a0ca041488f52f78ac607f2532d11f0bd22992977cc7101762b82974c51f064a1392357c1c50d5d4b9e59592e5856a4b8e91581ea94df12b453752e180da334a6d8c0771b614b5e41387d725ae480a883c239220d1be637c82c0931b263460752df8e063fa26d8c06b1955312e01592189067102c4194b9d9b62312c95b8b9ca5bb130c97852dba7de061a96cc55101693e360398f8ca5af152c92b898ea59f18f439048ab8ad2428c4d885191156498a337c56b0cdd470e20591c2957f2afc66c52cd853207aa962c63d08614afe31c8430a577039c3db52b3988e35d282dc2110472416a958c70b255b1c1c6c2496780f201c44b352ab80e23492952c63908fe2da294bc01f15f131ce0368c72a523419404b911ea51f106420e84630a3e1682842c239243a42148b5528b804e2d5453250738aa21fba57cd073004e13c457c93cc88f711ec1364b03847e2c0a944c06b00e230b2942c46b11c94a0603b927d80d6320293cc0731d6534d669a87031a6549c66998069191d49b60368eb2a4d734a40398eae812b02549185115896e4af424f81dd017a4452932c0711a95498611c846b11ca441e3ea87e1220e30aa735c33b1cd5497611d8552a4ab0c94844524f88d623942e45139a40644e44c740b38472212423580b2a493338c148902aa483152c28f92c0a4632d3413f479d84761e72913c7031a950e0e1448382a443103c10b51bb8022316a113c015096e4af424f8639044e10d2898c06b19993e5e3838f969ff73fec31491bb002a12dc95e8227093d3fee31491bb0f9a3fec95e50ef80d630d23cec2910f393a460398f7a9d0b1594353851695270094488471795261c5c8964e83916a3e12725c021122127ee14389fa9a2f01cc7c24c6f8e063e0a62cc23b08da22dc95387e297ff0b949ce4bf789921c3c74049bb84a23a1432987091d050a0e1418e770cae3952387c2512382195474891612382436c128864d0ca62fdc31886291cf6478c4dd87211d2e378426c9239108e1c3c38292208e1f2ee400790610e1d26ee5a88bf722c24704128864d1cf62ffc4dd8e9697ff194c8f14bad975a3a325fbca5f249d2eb63848e8a850719543298e4a84f709ec1414a5f84a2) (q (ReplayFast.packedGroup 6 0x2b7c2df855b0ac624242f681fc858f01a40398c6c84db38ac85941e5a6fa4ea408381e50c82006c9be8a81065e1e249e8851727ae173413641e5820e079431d864926fa1164139c2730e121762139d3cb204107960f284212146487c2dd932a83cb4f4421d937d03ca235413984210ca6270c7008e131bea0b1c4eb8519004a147c0c68ba4884307949e882730422041c9be8e17272615120f2d3d126fa10840f29337243e18220f2c4210c9e044c9e88273020e4df423c856913ba439c22c90a3243e14640f2939b0a3e26c44bb833b00e62d8a3e4cfc50e0a3f0223cd37d0c1110869e8810726fa11e43044273820e4df420693d108421b2c32782731e8e15a43e4921f1b364df44eb8025214616ec4ee810700e601a478a8a7919364e8c14f93c30d9222b2139c27308434f44083937d084211e47a34421a6fa108430442738c9e041c9be8031155e483c136c0711cf5041e083818b020e4df428b93d10c11062e60a82730a39041e083818b164a09b49a44b25989a062c0838b250b7e2b7c28e90a30ab6158c6a6842900da30f2592c1070316313469083838ca615a44eb90a307062c92690cd4d00ee3482626d3450317041c0c58e55189a16fc99990a327153136083818b1caa3b941368c4c9dcb01cc74ac0711c713a2e03b8e489cab1c24083818b1caa16fc99980731d7d39560c58ded80e239226cec1d121da24c42df905903b131360388e4689274c14724418b820e062c1c184931617075c51dc071235123a69a18c4c89270e0c32480890b7e2b7c2d8851b0a3a156c2b18493106e19121c1c6490ad2428c28c85b31616498c5c041d780e2451a0c5c1070112062c51d83830d1e248c58c826d03ae0e4c6ce80710d1e2c6474a8e8b059e4ad445887d9050a41ac87a88e905ee0c9420192d49b3b01c472a4383820e28ec1c18d9d0b7e428c9dd4d9d80e63674329856913ae428c592c519004a16cc5858b2524c6123a6cec0711cc50e0e51d81071b3a37b42df8adf0a3a428c2ad84b9208a3edc1c1904c9bdb01cc5424d9d83162fce0398f229477062c0838a3b03ae1c2449183930d1e2c640448bf300e237925f9c68f16322fcc392807106823a3455c8b59064a0a1418f90f506c2100c17b4bf380e2395a51dc073020e062c51d87091bfe270c1a68a8580e2399251dc07315091dd651d928d0ee92a16044870915092f4e2df88b8950b1c947d28f23218e0c9418f832107a246c20ebc1070d1e2c6401781d718b522ae03993548317041c0188b1f115601c40c591a8944700c432b8aaf068e248c3988364915701c4384818b0e063a6a083d37d27524df4083936d266e01cc35ac6b51f25182681085d98e0a407227fd3091c2d041e08388b526fa4f7c08389c30c5e4df445a936d16324f8438493d6820f4df4083815f9dd21c147724107a6fa4ea40af93c126fa041c80c86530ad2428c28c84ff26f222aa27fd37d1f1a041e0af93dd27824df40838e171bda275c1678025174a422403983250b1237d2083d3c127ba057c304937d09fe17643298569214614642dd88ab020e01cc35a477d8e0a301235ac7051f1d17660398f91224a162458c871b06760c943be8bd1180d13fe9be93c127ba057c5118f470ca615a44eb90a3004a16ec5e985d909fe1ad22ecc5190a3e17647a087ff1b3918269be90211e92194c4ee89d721460b3c0128c0921120c9418f832111560d2c3044a239f863c944eb82cf004a2fcc03990891eda1ec6192858882bf4f749be93c11e524df49e9937d26124df40af86490e123d249f1900e82bf4df438487251e920b3c1a0821d0fc21ec49f1900f02be01cc2c58f9318122a142c4415f8a9601a466d929302be30245118dc2a7c7431c192858927c301cc7c953dda6fa00c458f93dd27bf3ca46b453dd81d2158c0188657155e48249e093d100622c7c9be8657155e0d1c8f093d780e63e429e9c70920354f469be93cb8e121c0c80f53c1a6fa4db49d4cd6b0e0a359a98cc7091f892d8e7b68be316c63e2a0ebc1d7138516a62d8834d22e9075e2d485b9000215ac0eb8495a45e2e020c5c5b115be16fc074818b0a36158c24a8837263126f697981fc84db194c2b490a3137a14642dc89cf24c609b24c5c98b0cf54e8e9d493a2a77b01dc0388d448f13195c0188aaf0f120d4412353bb80e6240a9daca83272600c488e82a88f5b44743d653b1a75e0f441b083fd07314ebe18f93eb27570ce41fb8398a3f70c7c8fd8320a6e74dcc6f44517a43e194c2b489c3214614642dd85310a2d4ea62b485190a6612846cd53a3832e275c20688c90746027c592829900954e863208720a73f48bc2a4537b80e210fa23cc47926f515162b5802f0a3219942ca854508b54e4e541833324b6005c31588c7063e0f441b083fd21ca44341039393002e0ccc58c938ea7370ccc92d860982f60fca22cd21f0ad2103431a860908b13f8e7f1935ca733240c7db53978e121c0c7da539387322a541e6538f853e458a9a0c70326814e2e0398ebca6fb12449a38075243e428c2dd932b26f94e0e3828d32a6ff35543828d52a6fb01ec998537b8ad2428c329921f0b76176428c88ab08b214c44ab874f07ee4daa7efcecb0e0a3b3a7edcfdb0e0a3f7a9bcc5bb020d492e2c4924b22494d1e03a934700ea4d129bbcd330e0a34da2e6cb190c5e) (ReplayFast.packedGroup 6 0xe0c7ee439d820e016c1b5821104a609bc01591f50126060c0098a790e1e4d7403c81e486d7094c02d80930c4e060c083802b081a0dac8c182e707390dae31381332299094e083802b00b647d4049862703062c44006825314f21c3c1b5806b19b10dae0838b110be109be02d8093030618240c1810700b6024c015840d0f3641dc3138b2f026629e42f841e5980e403470b901d13c6370202dc05b276a041c015840d230607943a58a0d1305079602d8183020e00ac206918303c9016e0c183ed04de016c108836b0efe117c03d8adf180e403470b901d0e723702247cddd1bb1117e77d8de91b2e2f2c4f18f0a86d709bc083802b22ca117c275836b0d7a28b42678b2888f71c14785445f820e45940c181e480b709bc0c1810700b6235456f916508f5016e13783ed03061aec15b877f084203a42b1855b020e00ac32b8aaf06a20d1c02d826f2636128449f82b5091e117c0cf85cf01462cd4362477f9f4636b45f78dfd1f663af439cc52d0ffd1aee0c1810722ca11ec35d870f027236c235dc0e90ab6041c32b826f11c2123c22f426f820e103413786bb165e1d2c4d846bb8306041c01a843b0d763e4403692fc8d77060c0838b1102711aae985810688f73c840368ca287db060c9ae41e5884207921cecf4700de328a15bcf2100f63d1a09cc07b027109be15b86aa8307060c04993cb04de041c0c1840d00561aec83b918304224bd403c806f0e1231f20c1ca3f07da1d2c9e593430d76041c015840d23060e7483b826f030607b41a0807b00de1ce423d8987195d0fb6083802b081a1aec8c193b5130628341f64739973636ac39c8da887db4f2c083802b081a460c037891484df1aec13780930c4e4534173c107081a450c01591830cae0fb43bf426f820e00ac20686bb04de1924274863b0c6a0b9c8a6426f8d76041c13783ed229909be083802b081a1aec8c1839d276a09bc5018983141a1eb2501c1070056103435d918311aa36c473d47ad993601b478a46458d42111c322474b941a23d20c1c1830d76041c015840d2306280c3d68a250a3a16fc3a54a258e9628362b1855b020e13ac5ba4a0381264c624c1c1070a3a14640b385b3226e0dac26747ada6aa01dc734474b997a3db20c1c1070056103435d9183276a060c108874b25ea01ec0378ca68e971aec083802b081a460c03c8a02873b1aec083802b001a47d20c1c1070056103435d91830306192427485450c76260c1738c9700de3c92173c63b141e093491f8a0d0e9619ec17381eb065e0e720c1c6bb020e060c3d68f2f11aa4c623d6c7ad001a34e479241838d7628947978183141e0d4459e4a25820e1aec1378f2f07db00ac32b8a0f155e28341f68351144909be35d8107005610348c1826e8d771aec049862725ee2994387807927952d0e03c870e94cb0e5c2c488e103422992592c649020e00ac8fa82dd03060eac89980cb06a23b548c5920c8c4f041c01591f50a3a14644e585dd0c5e2c6431385c708b61a9494f86dc95cf01bc649456980d6336a049c107005647d4275868f139e42941b58923163216e44a587f301a6024c2b4925e94f30e5c51788dd21da47821d3c62f163104ce083802b081a195c16e818307562db44388133061a422a129c1070056103432b818307562db41d3835104a6068409946bb8d7628fe2a28a3e8d771aec0838a790ee92b7e083802b0d7a34e400e89b111ea317c56f4a7995ee29ac2474a3fa72e01ec9e54a2d820e00ac8b288e10d41277e083802b22ca238429b92330bc604349f5832312962cc41cc80cb07f203b2086d13b02660434196836107f20f6407680ca834316d41c781a103092776324802b155e0d1c76a81eb05ae2b9a4d8d3b110e924fe083802b0cae2abc1a8834701d2158c2ad805b25ee128415a893f0dfe173c362493f80560b5c7408ae691ab041c27593d4918f3e3c3c4c06f19691aee0838b11272e1c24381858b80da33f21f3c7091f250a5603d8cda825b1c247d540c188fa0a542c58649020e2c440158aaf04ae2d7451f812d01810dae343836a856f041c015865701d22abc1f392450dfe0e9c2b1834706a20ada355c1070cae1aac1d384eb0b662d0a355c107081a195c02d936e8ad3041c2b4864f8d1e4f642d284ce8be301e48f544a98026277a1b5c107005613ac1b584a88bb3483406545699066041a0a2c107005613a43248475028a48622a2c107005613a432484eb1582158c5ba44cb80f601dc73d44a992b249fc2dc8b810d42156c516425984b241f223dcb7f0d762eea1d3c10700560e9a0a2c45f0daa4afc25f8144884301ec0368cd8874f4bdc4e5438389963f0c7eb8cc31b6e2fec37684a9127d0306060806483cb3e4409cc06f196d041e08381e50316367409c8545070607940c58421074e17c408381e501121764210868f26660e0c9c989230d9211ec2a2818b074e15a438491a48ad301a463e44218a8a0e0c21085f108420e0c2a2864f00e615a2327c0731cc917662a2838303ca041c0188a23262a2cfc16385f08ad31c2473141398ad600bc46390590272146454185b3273d15169a6838383ca062c1c1451780d630fa273c06b18cd11ee14f9231212511e69868dfc874f079434781070b7e2b7c1a685b106d6114427389090bda133c0fe83a70d55116622d85b908f510860f288f503ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13c47ac92750b7212cc15d8c931e0629ac1458a0485cf07a43828709179211b411f80731a661b949e68f590b7212d425982bb19ba29ac4a18a0513223c020cdc1152666066c2d985b9011a120417392710e0a34dc0348c9285cf12dc2d6893a83372be42498af903350ade3458bd3022900e601c818d8e0e1c34786415d8e1a2f3201cc03902bd024e44a91d6807300e407f815d0b7e104428d93330a3e024c7698ed71d5e0b2415b81331d8206345df821700da321215bc5bf266649aa136c4d10935024e2df88b92666024c15b826d26ee0b9c0398eb885cf01cc6928ead14e611a450c42b78b7e147428d89350936180c543426d9a5e01cc75a40938b7e14742a5851b0a3e04cc0498ec504da44e45e2426d8b7e4ccc75a8411042e01b46454093826616fc28e854b0a36147c04992c11d91024e09985bf11721a1c28e854b0a36147c999826d056e0b24049818d14b9024e5de846d01250ade9608eac84db04cc2df851d0a96146c28f93330822085c9608ead03cb01b464141338b7e146c28e858d0a6a24d4099415d9da23b7c777815d1a5a2bf493c415d9dd60794761846904da2f0c11f8afd1d663ef491487e102ba3bb2136c40f003e20e46448afd24d907960468bc303ca2bf475941e5847e11b4164922920f6434c776403982be00e40d541cf896e00542d688bd14d106ae76e87051db100e601c81159dea1c1477841118d1e3fec8ba403981fe06ac136811502222ddc533826902220454207800716aa00e20d5c115022207740d58e4100d6322a0d5c40f022a001c088808d04d22d540ee8039807205961c18e48807300e417340a98e12324201cd161007211b40358b7a807301dc089806b11fa2dec0548c81230e06ac2a5803882230454088816504d9068632c863482cb0594488818ba5121d44634416584d2122c8b081e508d2103c0e8807100ee2e3c0d0823f12464ccc94489bf071a1e6c0b28a1712c9044608a840f0222390c784818b122201ac646418b9dee3b24234826909162f1c11f81cf1bce041c0c541cf978e044c0358c8d0f3636540ad91c68223046c08881cf056e37aa0e7c1111c9204540e78911070701ac649436b8d0e3f3c802849c822304541b5811112220b9e1738e4486d704540e789111542294c9408e4485cf0b9c08382f58e1209ba173c06b18ad0446134848b02220ade0838774822304445d1426f80d632420e7c2690916044c0888a5c822b073c08a801f04d2046c00f8a5d22c208fc2368027000201dc15b81ab04de3afa15bc01f261d09be56c8769143a2af40d5c92326660e344a585b3137e05944b281ad035612dc3618b52822b04540e7426da64a3902129cf090e0a3c120f2ce3b00e2349a0e7c19b092506869558e3883373914038938283171c247834115803e09a408a811b9dfa1c1477c4115803e122c013818b178e3b246f38e4308da08fc03b8eb90d1e248c472894b0fc226fc8eb81150236247a0c5c01f09162974013811083071c14765415d8d0e2392088c77522c201dc0888ead028b248c0339332822311b4088814514e623943f08859129e1b34330414589a208fc56686ed0586286c59a8cee82673f3c24d4111a3ca147c4a1410d920e059448941078ada2c8428e40ff9d561c1475340e9802a13044f240c180de01ec5bf408780aa26ea02dc00b0336044202ac1070056016c2b5851900aa13ac656810d083e116a02ac05b0ad61464083802b081a0154060805500b6270c324856b0a321474083802b13ae03fa02ac05b0ad6147428c85dd020e021c02a80e8821b016c2b58107005613ac6638459195903fe35c86dd24dd015602d856b020e00ac20690650d6e054c02a917c81d349bc0e7866e8183071407f8a90812727d47628ec71d9248a4756405b820e00ac4eb805b031609cc02d818b020e00ac06091f50036043404980e90b9a2d0a074c13301d104e65c58705171104360838b3302890306083802b00b607740c580c102ba0304083802b00b6077409c40c180b6062c9e581070056016c0ee806f00f60bd2054cc8b047e2dea049c1070056016c0ee818b086e11dc29a8531085a1b5422d405b820e00ac206805b0c9213a44e585630126014c054810d0182060c8c182e70c764bd4322418380b615140c1860900b6041c015864913964bdc0498a650a8a2d0a060c1070126016c2a28183087600d484a8b1101821c6c38781a100d64bf20d0c05b0a8a425404981071622030438d8b42821b103402d8649012602a408380530056272c97b856309d21e6c29b923311c22cbc42885e30d422c940868447063e0c8c33c832d072618ac16983c511a1024e02d8107005615140c1840d0126460c0f2815d88423e42049c15d0126016c2a28183034207947e18c071dce385c6e08239203a0c9c296851283cb060c03d93988343060c02d8545056e041c015818300b619242a289cb25ee2abc1a889dd03421c3c03c84cb1f21069e3828c2882bb024c083802b00b619244e592f709d2425423e80c1139a21444d8887503420e5413191270cfe1a0420186370df9024e02d8107005619244e592f70ac613a43558a2d09ea277c557835104da069c4ee405b8306041c015805b00a6024c31391f50ab6158c137815d04a60dac108839d003a4bd40fe85cf25e643fc37d83830be207921c1ce071fa2) (ReplayFast.packedGroup 6 0x12cc047843b0152124c5fb40a982664582048c08f096620cc20888010122222c9418019057a19bc19d90c109b24dcc1b5806f015119be01482dd224a08a48728e8121e1197e50a83668c8b34c42898b8e8c4f3c0c2898bcc8c3f298c0fe46078d663f522e7c41120c9173600a85f30a62166c28e85bb164d166e2b28a868afb16ec27c447d80ea4d5a1b5cf0f179a36648ec85570f65046e00c853916aa42e484b88c30b722d4c08d40ff8d1209ac0e084b501fe16cc1b5853108fe4b12048c68f21ba11f40148ac305ba43d48f8935b11a20c3c04880ed224207aa153c68f0b0a0a9c25e9295169a4d2a2b1c367214a4edc280435d8326192c347835d080a4b22289c4a510e513d685490a488fb437416e835721ea427484642bd857a11f2249c397218a102c8328a59038a144c00c817f0bc6475215ecb1505ba0af438f908d06ea088a23ec35705ba479c846862f04460dd46174317a3e228a448d419b8c8e19f20bad275038214020b9c68f07ea0ffc17b935a811f023c0f4415d8c962b1208ac11502b9023e03d815f011e13d2090c7090335023e0ba808f02e604841738411087616c41a685bf17a6146c28e86870a3e152c23e8217165e249422c8955071e0e544be803904c644f423183170cf911f62df851d0a96146c28f847d0e0a44f42358bc884db107422284a304d911f689c8bcc88f7494424d44598b7e146c28e858d0afa180c553430988d6079628e81e50a350486090859b011d040e190810302fd07962a591988243023c08381e5024230cc21d85bf0a3a159c2af842904df140424d4121811e041c09081e583ca0454745807722e5087e1ab8420826316fc208879b032e060409888f483cb05742494115882216fc08a911e82e705d47ef415d882216fc082851a822b4a440cf88f50936157c7e7408f822a023c422807b00da212c386815d0012324a0aec70d028e11ea090c07308f9023e04789db1ddd023e32f807b08b225340ba808f0ac6045421d8ad303ca00e40ae81e5043e1544383840f08d6187c3f3851f104a01b43d7826f02e600440cb810b028222bc753875d02423c2c19d86471cf9087e3868dea83cb2b0c0148b1f02ba01b410f801102e71c346f588631b31023e0ba808f02e60794184815d17850c262358849103e01cc4098d2d25a234ca0f2c4e30f8d05ce0398d26811f103c0ba843b0ab600e40f2859f011e05cc26884ef0612173419d85cf178620b475245cf8c0e111442485ce8c0f20a484184831d51173601381c51a324712184cea1059217320f2c40f20ca156c0ba801d01de079418484d100da31fc1648b7b191211ac424881f10264734968833b21210c2601381c501a6378c18482f10be30e5487b408f804e103c83281c501a6378c04780e5228a05fa2e6c5cd2391173e2a78bca8b9b3b0c2a78ecc83ab000455881d501a505d60ba81e88a8b15b428e417582ea1514265459ba1b643022a2c07b0a8915062a0857d0c0e06022a2c54502ea10ec2cd80390c7242fc773806d190e005447383a91a7615940fe459b82ea166c58f802900e634aa2cdc175218115ae03c8bf68ac701cc3e3455b962e156a2a2c07b0a89156e1ab81c5238a367c88c454582ea3b7c0ba884a8a27102c8328105038a0064497928b0862210435744e989de2c1a0bac175003213a456181e909eb01cc9bb44e982ea10ec2488039153212ce0c6811489070b2410e442d881612dc4e392a508be2324289845682eb120c259840b087610b431c84e906b2176c9e7834f02e9120e25984830cbe1166745870d08b1120e21d8491007218e4259840b09d2191c31a868702e6197c241854509ea01b464945458c7212dc9528b770f9a00cc289845722fe26da289c4ef15c9120e3238639001e120c33c874115dd13d6386806d191105ce32391f301b206243a1817289d310dc259c43b08ee073c0f4849380ee01b4634447d80da30b223bc5bf0266146c28e89350936180c280445b8e120592225c6550b3510b6216844b00322b0c2078b0d22ae11dc22d8ebf08f701cc69b44779df21c1c775445b8e1a116a22fc019096e065c978445b9dde3acc7768d2d1786138c165846d1545116603b8e3e889710b42258437886e1c243858ef4886f10dc787444b8caa0d642ed8e7d27d60de419c44478dfe0c441ff80b1133d10de3868ef2885b073c2168721155214e400c909721f2146485c81a90b7248bc88690b313d615f2216c1af086e10b498f8f0e886f10b4384847a885b0d64210d3af064506be1a685bf0266073c562851b0a3a249482d8935071e06bc24d86031211107e1cb91ec87db112c21943c58a36490428e439da45e14cc19688c4870749fc94a84bd054e1b1a17ad005213503fe97583c0807306ac01c80ff02bd09a6236826881ff063407f42bb876e1b1a137c70d1925066e1378e468237273c0d4922f096503fe08d819b01fd0ade5c0828b8a66250a0cdc2b70336458414582f500ee0aea17ac28b22c2103c17a8d37042e0e0a17ad1610e0a103c69982170d6242b417a42bb881e349410b927c8337066c15b828b05ce0aec57c937685cf01dc8b042bb8d16349475f8ead177613c438484691d7a23943269306851701c48b04269a2f211020cdc2b7022a066c0f48269011a30ca134c1e904d20b9c5e6846d047e01cc69b86e5279a)) (q (ReplayFast.packedGroup 6 0xa1458787ff096e1bbc51e80a08edf0c940fc87d10fd609d416186ef06ea0ce4077845f10d61fbc5b94611972235246858551116d03a603989f881c308c40b6861101d21d4462280e1031e1a44265876f0ee903861ac87bf0ac210ec2a888050c7a038439b807b105b35844dc8b92900b01ec6b08d631aca0e2c5c9435d80e22fda074c751188a0d7432d806d0e1a01dc0748d2286bb19541ae88050e1a360a402c70d1af62e641c58d7e8ea301cc1d746e380f635a2308c23107cb1c2c1f292ac8bcf01b467f45ab80e622f21f2c70726bd0d76205863d1f9508c60b6843b04620d64117818f069e0c8c9f58393110908c6118870b11aa4ab2118c16d08761c2c386882d00d23622117c6550f8a08ba0b6c16d046235643868d5c846305b460092b318024ac20e1c7070e1630920b6c16d038608c42b987c51d210aae30081d88463070c0b68a330f8a230c3e2835904620004011832300e601c40348e59195201d47bc868b096e127c0bd92f08463102c1ac8651217a08c437193ce838705b40e1861106b21b8c93441c382da070c51982ab1f36022403d900885b71c1c7da41c387ca05b60e1835d02da179c7f3807b1ef505b60e1835d09fa0b6c2f38ff51fce1d443848ff30f7e0d647068215224a297c0b685ab23ed179e1ae81c30e1a01d47f6435d85b6070c1ae8e9103860b6c402835d8d1e2bf456780711ccd064e1ab819306b90b6e2f381c305b63a44402c70d00e63e1a16dc655045e0b6a2f3c1c30bcd0b6e7df870d1f75070e32b880506b249a40e183e124cd070e1ac892124d200c416d89ed038523260378ce6901b291c4064805900a232438588d58e1a01d4810419383261cc419148c980e6300451189ac918b0d1c39848c380e63daa45ec069196d22560388e6090eb2074874486b986e117c68148638b62200241ac069195520b67f2818b19fd173631c85cc904b138c26d901681d335ec0748c3e856f0adc45c4801881e194487047ff896e028433592bc8fcf18bc7fd47e58c561c823e3cc0f08d63f223d9cc1908d63f4a3d7d0ef1a351eb628e86e10a351dfe0c08931121119d62df85b111ea19d45be88d881d3117c00a92a50c722bbc3e680e92201062e34784b716a62ddc0c5849f19ba230a0c5c68f081e12dc5a9907916ee1dfc24f89b70bfa05ec0c582df03651dfe347840f096e2d4c83c8b77093e0ac64db85fd05611dd603d8a128edf00540dc84c325ba11fc8cf819722fd1da60488d948ebb01a447b475192da35623a5d05708862fac2358f708e8311ac39cc5bf03c91cce03d91dc8e37024476b46fb838a05fa373c05507522c9a36ec11508b11b5607287b68d9b006444546bd81223b8a35dc07b25c11ae67c588b717c506968c686e7211900f64cf81a500791ade0488eee8d67194401b46af81223c22355c7071ffd0eae1da83f285bb1c1c613422d845a2b0a16bc0290f3600440cb863116562abc499834703d60b5c9a8922a8447072c2e0412385ba00a40548223075618bc325918f04fe4d6c1c988d1061e07ac1a39363024608a21d5c22301520b7401491e707561f941a88e8103d60e3419083b904f9088e16e8357211a479c111862f06ea2612350c70d204119fe2ef85c08cdf038c004883c8c8b038c004805c8c4f28cc40242ab8e0a0aaa2f3cf970ae720d47fa447d80da338a225c44b08f9124e8198709206911f60148b1f100911de3258e3c88b71c24609444b80522c7c5194423931619f21f5c70b0e1a414a116c65109e20bac11693cc849f093c0f5438b88da1dba1b5c74108fe19e2116c029019e33cc1164365a132146a15ec0551db61c0c76c40918966015436580910355094e11280310cae0d9434790dd12360e2c16885e714ea448c1c89036844b0e5c8ad41bd8ae606f2102c023122106be015868f09d625649ec87632152339436e84231a71062e2808b528307178c2e0414988221e6c1cb91250b1245ec63885bb025d04761298091896604742488b43011e12cc08e8183029213642488091072e2c64892905b11ba1a2498e818b06b20d5403a847d0c8a42d400481eb01ce0a6426380a083171dd42594149823a12440c180910966023c5a184d908222c64892868906760d5c0a4807508fa0f2432241499a4e05247504183823a124404884b3011e062c5a1808f0966104458c8689030601bc0d782170e0a323a0d7c4d914b621cc38284a51dfd060e0488182831713642488ecf1686104458c86890c4e085c57341219686040e2089065072e16240e288dd23f205fc08185b522ee0eec20483ea823b057c2598145011d02a616e8b19224a1624845862f06a208141d540918966023c04880a900ea01e423e8d1503ba43141cb91250b121c8446e8165067208944e940a98966023c21d80a900722a6408e8d2b00e205945fb411d896610ec0e78477031502a6259808f08760474090843b011e047405490c082cb0e5c2c488dd0e6504863908a99218a046c1be411d971a25f422540a9896610ec0e781af02420592048c4b3011e20cc04882bd09221364037807901522fdc8628397224a1624390833b06d6116c08e8c4288b710ec2e6411d864a315c4928b7b0b6a45dc0bf81b1023a496498b436ba18a1c8443542bd812210ec01c82bd02be18e40478a4926cd0af685f84b3087604cc0e7845a8153) (q (ReplayFast.packedGroup 6 0x1df4604402d80e600b20d2c519156a0de42b08302805b00c40d2802d0f8a03a403a86b4844b14641818ab4834b01d401681a50c2200c4431822883af1944562805503ae2c748a041d780aa14743029386834b0d74016821526f500b6039802c81c31cfc1bc82dd0a9214540bd8384805b00c401681d701c2069445a8359224a01d46fa41a5806200b40eb80e1034a089403a822987ce3e420d2c1d7006200b4070807509fd03865e9834d0d1e2b141298478805b01cc01681d701c20d720c9c3d30e620e62070c72507ca01c4114402d80e60d7401881d103ae06942a5918901c200b46fc40e183ae038401881d1034a152c8c485190a3e138c16f91e508d211ac23c892303261c2471382831751064e714828303250b7e0eb803103a206942a5918908f212bc38482de895f01546f28e09039e139a0d2c0e103ae06940168faf0e123ec2016c02d1c6238ba0d2c6ad103e41ac257847906ae069419193eb216112be01688e885bf00b471941d780e6075a16ec37906722a642c841d7822600c40eb85db057e2c7c32a835912fa000419182dd094e1cfc16f841300e21c3c2a48e7d02f614541bc838582160ce216fc03103ae129c2a582dd070a0b7a253c3590646019c28e43858062176c32a83591cfa0de4892897d057e038403a83251eda1ae454c833885bf0d7416ec03103ae0d6419182bf02260f9496982538bb601542df905b0fe215244849097039e45da0ebc1d704a601d4304425383ae044c070803100aa094c5e985bf0d1e147428d92871f5e152c28f849b09c6128c49a85a71ee9094e51d81d780ea094c9e580e10062104c2ab811300aa075c5e985bf08b21a3c94382050936128c48b8a7a85072d74462868284ab0e9c4944253a796044c01881d700aa2f4c2df868f0a364a1c24d893526a903a61ac8323057e218c96940e181d20384018807300aa095412987c50709094e02a865108223e1416f868d04a618d42f78069199d09567c387c5200103a6018870901d1094e872871c81d3015407442158ca20fec1298c6481d31c0c7ff40e180ea00c402a80e9042a4b7c0704215842a051403980551d0637ca10ac073095e0952074c03100aa08541418fed0e0a03a2141c2150226129c209803100aa0a0c16e85bf1a2e152628e851b0b1a416c2ed87f1121215240cb8b8685bb0a0c039805500e23962141c05504224ccc49185bf00e20a0c73b85db06b20b7473e44af80aa00b43848e10894f00c402a8215094e3ee47f585db057e19541ac8e7d06f20ce429c8a990b221462253c031028a01cc02a83919f0e0e163828f82842b00c402a92df042a01cc12ac05518dd08563478b1900e201544cc403184aa08540188d5f1aee1c246ba83591416346c89289c8869f01d44cd4255806208541a78075200e0d6403982551f110dfe0738ae0869f0854018870900ea402210ac34f042a00c403d92b106b20c8c03c8c45072e2fda1a7c21500620c063868d6a842b01d410a42d18ca22b1210ac073006208541ac870d1f260956892835c842b1c2c01886a081d340746008fe881c3382c3df8fea806303a4739807301c203a4018821513561f14345865121ba0b7c180860f20e20a14129822b046610140fa82550faa41d494288911815094e16f860f21ba1a2c1a381eb11f6200210ac0891ef618440388e708063094c07480311ab20d3c6ba87bf0caa0d6410a80e105a2351c2098b1f12fa0c7c9f58001172a0c942358c391cfa1cdc1bf837911fe35b40458d6f0cba23ac61a403184a603a4018834f163e35d21a7c0e904a6311a168c3e52565094e03982d104a603a41a787bf005a3e621a7ce2107ca37da168c2530e4a0b444d6802d8d1e2bf401642d18e4a12ba129c0e904a601cc168834f070a0f944d5438595fa3e621a7cb8507ca129a168c073069e1c94249811320de207c83587091f364374347838523e2246c2de82d10ce60a141c8862303f10d3e03889ae84a703a44d280730afe094c7f98f7b06b20d3a16ec37905b9094e0188b1f1f32094c5c246238ede07aa2bfc6570caa3fca074c57f00e603a2114cddf0f7e398a074c70701d21c340388fb50c223a6a074c80b0fd64ac41f28c44805b00b41ab8923231a03a4311837504511fae3f583e5075d1fae03889ad0d1e2c64312476f868e0c9489143858d1e47c41c28a7521491d4603b8d088dc701c46ef465d86721e0c0cb8977030216dc29f42dda1ba1a3c16e4623844a0d5c01690dd01d2101411441939756064c60c461185be1a348f8456196ca07aa070c0e114610f961ac8655069f43743478e7d063e0c8c1bc82dd8e6210143774231914a339a117c70d05b905b603d8d5e81c3038473980e102da01cc4d5418ba05a1c24817416d81c205b421d818b046208bc9594231887608bc03a89d8845f0d6411789b3046103a61ab802d01d1062e070816d08761a3c57e823103164aca118c18f045d062e21d818b0eb903a639883770cb903864b5816d087608c407083e501d21efc359834f0ac2311403d8d6317263584686828920e50d3e1ac818f069e2d9419193eb07ae07aa2b0c07300ea27c2074c16d046203841f280e90c461c2c37140e9846203a21f2c68b07ca1efc1ac818f0ee20c8c18f93eb07020c941cc87510c221fac036876f0aa215823f5c05f06b242f400086b30d16) (ReplayFast.packedGroup 6 0x7cc15ec07300f64ea20f9c6b5035208ec0f987e30f9e20444c942b1a68e09ca156c169009e06b621b85ac835301d46a4416982e214e428d801921722aa40b48495035105a685c87e50359046e0b4853900aa0064437811b0abe425c5d7848d086506b625b86c32579046e02a9097163a05a2027c1710a720064205851b0e42146486285fb009e419483088d30bc6171c4918549039e0e340d6404f82e214e428d85190bf61c84862863900aa006408d837d0b8e21bc2f185df021610cc0278b54834b402c382900e82e317540b882ad161a1a3c25980190816189c58c892322d2063c26481a5165e05bc2a482bd062e43d425182850562188c1f388070fa2215c03593a719bd0ac638687070b7a0afc67e879d20a1069615681710d1e189c0c78b0d0966102c27487e7056211240d283ec89d3189c49180b90d1e45a437386231ce60f9c11d87cf20ba1f6c42a821904364a64161833b100e4c0487a8c2f0112017c326831113e6134441886230c4e11042b084630e02476c2fb806488bf1d743d742b18d1e12dc5a9849f16ee117c15843ed8d1e12dc9e48b52862f006462d8367139e0c5c2778a710ba218841f642bd8032316c34784b716a6127c15e89b709de178c538431786ce273c27790ce857b12dc2748b5284ab1a3c18b417182e2088e32e899a82e30af42a984b3055a00642058171100e18241568701047215bc73986ad0e0a11cc15690c5072e095411192490c211ab615687010ade39cc11c8473055a43141cb8255044618444f7902e8adf0b3c03890890f6213220b8c62708161c343838e3520a21ae461390611b0e0b3c26f856f1ffe154403c86ad02e115be4c4856f057e18f407985bc8d731c1c386823900ea361c5b88fff09b2154403c90810d5b4ca4264465d8e1a455215ec2bd0816006483285530966189c4038e732386036416792550e010afe38682be857b102c00c90650aa612cc15e870d0c4e1c1c06c90511b0e309c19282cf2111154e2a9899b0e1a154c8aa4609a0c201d47394553855a1a3458c847380f213221f3c3e70c461c1411d902b0aa6338a1f3d027205e497467342bd8816476a156c6450c120f9c15e863d055a12d48a984730d7200f601e86ff07fe1db2156c65d0c120f9c00c86ad055a132a356ca1f0a7606e400c840b0d591ae6205863d0f72189a356cb71042e1232304c3e70d5a022c31343e78baa0f9c322442d999e017c66543e789661824356842d07ce3adc25986090d5a10b42de83e787ce0234307808d10150f9e14483e71fee20c431386230e0248141c586db16b218443e784d100da01dc19d905d10aa13242b0910315ca33821f3c28900321c343838fff2086309c3f780730aa2361c1f38e34885b1ab425986b91d6e10b4046860e8a7b1bac0cd442d85121c0429e932300da01dc16484c9085a338235cc5bd0d7202344e386e78e1a1c1c67e80691b0d1ae6144870d0e0e14f4613908520a11aae38686aa8d5b19b4322468380f2407a32ec58b0cb90d3e1a78e728cdf407c03a8d868cdb195c32ec07b1335195e386870700f6407a111c019213e31c487e82228c8b0ebc4d54623a04a1c148134611a2360c8a2c5c7070e1a162a304c60913560ebc304c60900322dc4307c0731ce5182600c85cd96e2202a2dec70721bd16b661888351a8915fe19d85618c9a08fc236888d242515268308af88a7b1a2c39d42ad88160ab228ac01f0cdd0dae323836a835f01540d744ff802a1b9a1cec3fd073913b602a85cc89cf18bc8c244bf80aa2c9a112c225063d123e9a0848e839f01540e744af80aa4e1a16cc65105b1129e5078b3c88f312dc2d6444b80aa4a1a21bc0730ee910ae08e871a87d3007c32243e7881e41921c1c68707050b1e03882c687cb01e49de43d380221e0a1c2c3e900610c0e16f8ea4805b07b401642df889600c20f1c1e322bd0afe383904283af075c9bb40e980aa104407442bd8c7a0af2156c79b0372130c0cb809f055a0e8a0d2c1a521590af625f853d22a106fe04481bf104212d45458c9d0dfe00f41ff91a683af075c259425388221a2c3268635128614c4215909a82372aa408d421589da42920ebc05503ae06aa0f3c7f11211075e990811d03ae124402a80310072196c208864d0d1618d42d881e70e0a37b20f3c071128d075e03a815e834b45a42f7418da7661de2074c6f1007103863458bd2806300b40748d3501c203a401840e181c203a401682bc81c300b408e80e901c201cc0c681d7042a3a520c6c11d0c224c9a070c02d023a03840398eb30c222c6a074c0e1005a063469680551a5204743e280e91a4a01ec695418d831a038401681a503ce015438d41e798023b420d2c18d01c200b43e280731d660154757418d805a04743e280e100e63acc07481e681c300b40c64031886e00b601882530bb60afc1ac8323005a03841ca81a50062094c07088b520b6159449e41939aba1c146ad40e184a600b43e2835906460afc969402d8062094c1ac8323163e00042ed897d0caa0afc45a84a7005a038454e402d805a064c16ec28300ee10920c9c2530caa0d640188323153a176c25382bf06f2064c377866d046625f401682dd0e6e152c192805503ee1f3c82e82df0e1e01e44be80551a8a355c5c6882c85bf45d46a18b9124063502141c0771a45094e01693488453)))) (q (q (ReplayFast.packedGroup 6 0x22b459584168b2304fc2c8804d04e2081c208821716164d22103c01321ce081c191832106aa0cbc20b873a840f439c009820707ae105c9b48398840f439c0098c5b00920f5c20b8399065e081a23cc0130c8211e22c8c211009a09c409f817900ee470223cc4790be505ae2dc863b00aa05a40098c5b041616440b58b6719e116469e689b724861274317867c82f3004c62d805521ce05e42c885ad0642062419786d5006516b61cc832f0b5916461fa83550d860d9418f8323044a15742c8842909ce26dc24e4179802618ec540832f0e3a0d549698322827f05e4265804d027e104410b85d10133004c20883c9042e4c44399805521ce4ae43a8841701321d5c190832f0c1207ac10080e70e6e01923abc38f0d9207ac073809c8ea30d540d1473ba57607aa39bca6b090d1c76009863b15020cac3bb4179802605e431d8a81065e0cac38e87768e3701cc0c946e397561c145d34365942e0d922e3c57d00aa2c740b3457d8a361a9c2574179882204fc009804d0dc6460c0bc86290afa171c33885b50cd2439c20b90c90dff22b4050819d01ca07aa37bc32327d61b2497146e780aa49ea2e3c6e3009a04fc0bc86290e3615f6009841120ca01540b3857d0ce22c742fd90e70b8e105c97988888ce3004c20890652306146c39986a725e617a425789b5115915f60b3805507ee15f458e83550ee21574373457d87ee146c353858d0dfe12ba0bcc6e3027e004c02a804d15020cbc19584cb0e3a105c0f5820b01ca48ac183819f0ce21bdc39981790afa0342399d1170a391cc60bc80d08e3b132c38dc39506460d5433446d58026105c36a81ea8dff0d543b886e78e9e39f2371c01300aa08448fa803321b619a2338cd8b014104fe2088671027e19040098a81065e0cac33886090822085c2f986110ba119c613880130c8217cc29888e7009a0844338860309961b6e02a91f5006612fc2b38d3a8c07004c3208a8106560cbc2f9853111ce1b6c0f5841701ca00ec3db8307097e34ec352860301a11b6e18a80130c8217cc2988055082212fc3b986910c6a1964361c3550aca089235cd0ed072a16ec0c346ad984e1c2461241a78e06069a338c01304e2190418a8a81065e0cac5ab82af0cd301ec139461186aa166c112460983d6105c12c448180aa11261e68fff086f1c247fe43cd8e061c1480043b59b7a1c146dd43359c221c14707413f813221ec09f802123d10abe0c787710d21073603d81ad9fda1c147f441a3872a0c8a0bdc00d028d04260108c5a8173388c8328d76809b496c199831f07a205ec026891d120a0cd4334404d82f602e492d8333063e0f445418017021210cc1cc81a3055e0132084c17b0172496c199831f07a2005c0d68399076a0ecc084804d840e01348fa41ad817205ec5418b130b6206b20bdc0b924b60ccc18f8411002e05ec48e8513071a458c1b8812907d905ee92d8333063e0f44541863b042205ec21b848082f702e402a804f039a05ec7b5806d197505ee0e680b91506496c199831f07a2084400b863b079a16b41cc833b009e11241f9817b0a3a152c9ac85e30e0a2ff44d38fd28bc701b46604449839a02e4199831f002e1044027835b20ca4d24455935c839b02e4541925b06660c7c1e88211002e18ec1e685ad07320cec02a804f0bc60fcc0bd86090892073451c444988921c147fc46098a36147c28e854b078a17de89e846b0f661c1460b45e38b62104483281ac8ba301cc9a445ad87fe0ecc44c45938d1615be20890aa8ac311ac94284f11931016603d805889df1a1c5e944958e0a3e4a05cc495042224741998561120a0cd45418321063e0e4c05c84ef06c1158600b84950666144c48e8321063e0e348b1837107da0d6c31345539fde3384606892d205109f614b820b060e09f2289c4a9053e1d94315863b040e4be413f831f06de2c049f243ed87da458a19ac01707fa05549c7833489df18b48ed44e992ce270473d4495802e013c199831f06420cec4bd8a970c4e28c432280730c5a18fc51a84e90e1a1c1c24a8b711b0d13a600b8333063e0c844bd833b0c8a01cc0278a31152e39cc31181cd11b61c0224ac0170e1a1c1c2de82bf1ffe361c71a81cd0aa2309c44d821719f912062198398889307b43c08a82886f005c1ff83fd066e0abc44c443386660c7c19083d10c5a005c0cb8933152a04a48868b0107e5101e00b833721e50fb659b83f287cf01b461d41cda3ae07343f0410f821e253a1bec4d90a2505a60b48b3f24fe02f49e24317821e475a156c2ad00e61d42156c6e31a15073611f846f20fd05c620b820a82d3258c93f93c70b09046e17681cd0195042e1648a36818301e48b0405980da335a027c171274205c429c80190816146c28c85fb02d20164027859f042e0f3c3ab88d2809f01640b887210c7a013c0b486390a72146c00c840b0216046c83288d302f60c8c190833b064a015410880c10e6600e2060cbd101822ae460141f380da33da085c171162601660b481710e4218e429c85190a360154156810b14d612340b885390a3614640b482ad00b2042e2fd8539003210cc584859307a6171a02cc2ad03ae05c4390863d009e05a429c85190a9618e4314851b0bf61f9402a801908c62dbc20384810b6a178c338810b064a0cc402c80a3050a0ae445d83f9060a0e6437483230676) (q (ReplayFast.packedGroup 6 0x45439992f304dd043e07d85bf02fa04fc04a804d0a364e440f38181124a0e5428f851d0b1a152c5e9868b0d0e16c41a680550e664bcc24d84d1018a111462d881f104600343d088610912178c1e285f7001a03ec0be90e7009a043c33c819b03761bac18f81ff064a30846ea8ff11c590bb604a82ed055a231a176c2ad012a0162156c0fb012a0ab45e985bf0d162494550910285ab025416a42ad812a0ab416ac179056701bc35a42ad812a0a56382806d052907fe16486d082d7214490b9272827f0cbc508410f83fe096c50881ea81f703ec0878641003605ac1568e7b012a04fc16a42ad855a17ca09fc2f7027d09f62ff87f081f7043c320801b0be609f407d82ad99ba4cca07dc2ad012a01ac07d42ad8e0a02540358077197109f604a82ad00f209f2156c0950e0a01e42b4427d80d6335a0b3c06b19f9043e0b38055021e478a0b3c10f012a10440b3800d20c209a61348d1f00d231e2134c13f0e0a01a46914203865607aa0b3c10f02d601540f6820304fa24640b3868f04d20acc156863f128e23945da8e931d1e08fc42c8aec855b0acc0b589230726250434783fb012a043c02a821122ea196487381eb052e43d410482d305590ace0b58095021e2be4156cbb518f23a241568d1e84d305ac0b393330b72294c0b581670d1e02541018055021e09f448c88e510b21f8457c82ed0c5218fc159813f062a24b438288151d1a417413443159a3a0ab474342ed82d6059c347804d04060154087827d1232239442c8941266602c48ba805f176e0bb46c6843f1b210bb699985b30d1e0254296882b09a2273c9dc84cf21ea1b64360416780aa080c087827d12320254026816705aa39ea0b3ce7b02ce152c221881f10264ce49d28c4084fb043c0b5863b04fa0bb473d8a4905250bb613e8095021e0b560378c7884fb05ac31d8095021e0f9473d8a4904f9080e5a8810f821e080c03582d4858b0c2c3da4203812a01ac18a410f8af20254208810f001a41840359128821f0b142bc816b05da180c0358095171233a40878875062e0b0c3cb8071067601e44a88c3b063e335c63185cf040643d2176c06b05d9180e0358095009a3142162c0950c7615e40b58603149201ac16246038af201e4035809519ad15e62bc8411001a418404a806b00e216b63828c3e8af3013404a861100d6180c296804d012a05ac2d68079082215e4999868f0b6625040588a4f105613444e793b9099e43d436092a10db24baa2bcc1670af23352308c06b0b69180e04a806b189d16b60b580790b5916d63828c528b5b0254035863b0e0a336c524870319fd16463828fc48acf1c1473244e780d605e223cc70519710f96037813e862b015439342f780de39ea176c09519810b5604a805519990ace3828bb8855f01ac61d42ad90ea1e5c5814293a28e3a6213ed14710fd081e2e788b482d702540b5817900d6472a0bcccb90e0a32d20b5c09502c301dc0368c79027f1c1463e40998d16494a04ac04d0422004c04a80b5013219042f988e7150214c4197832b027e182487683951646061a09fc0130c8217cc29888e70db6004c3208a8106560cbc33a80b50c062d5c35c84fe816b004c862839712824e24892919304fa0f640f54099809a025409f80b50132412205ac13f012a02d40be9048816b004c04a91f5027e01540268211006602d48248293065e02bc87282b300aa05a431f801308221d443dc86710dee07ac2dd8ae901ca48ac27c8730816b04fc8248013042202548fa8055006601348738751082e19c437f85bf0b6a131a04ac013009a02543208a81065e0cac1b280b5053e39b40ee909300920c4c0f5875b07260b848c940b5802602543208a8106560cbc2f98411016a085c30481d102c20d4c99f8567150d058604a80b50c82004c540832f065618242f9813f160a184482440b5812a11e409f80b514b2436c1f240b5816a025423c813f02c209ca05ac095009a0c54108801300aa16b4009864115020cac19784790c060abc36a4095802601341088095016a144c491829f21ea1b7c195839308120b5443482f6816b025402a813f082201340b582171c96081c1c8813f055a4e641a08557016a489a0b5c13f00260254026821102f205ac2e782ec887f08fc92342eda6f64d220b5c055027e0844026809502f215f42dc86e714d64d641c8813f042201340bc816b1c6e29f44818fa522e23eda0b5c2110026316c02a8033027e01340bc863b15020cbc1b2816b0f6e082c05280d50466128c1768a7d27e638da176cafb17dd05ae009863b15020cbc38e897502d62a241768b30812b004c208804d012a10fc28983c9053e0cbc1b281670b8e02942ae8565137910fe09f8411012a085c3cc86b487cb0f9421f416180f210fa04ac095002601340b385c70ace157c0b084e70a260a7c19791f506ca237c4564161815e0a4c15984a121ca0cbc0b08365115a028c8d68b4489cf004c04a804d0b8e1044832879904e5025686d90e700aa004c0268211012a0c8c1908355065e1b542d64095a1ce1b0c009804d02ce15743a782110b22144c1c9838d053e0c640f586d506ca1edc05284e707e202522c8c13f0b211b0e09f80130c762a04197871d06aa0c8c1c985908b5b00cc8fa45918d6a01e48e5413f8026013409f8c5b08f216442df85b10e662a0425d819f0656) (ReplayFast.packedGroup 6 0x69e7ac81ce813312440208211007210ac31c809882c300dc33440c5834e1ab201bc03702c2097c208821704b502de8b484110f3616fc3a88933032e147484f87f103d606042ae80e50186031421480b684bf097c01b8161058a3f6c3fc82c900ee2d4402082110b6216fc28e87f10a96157422b848909a2185c8e882330a7a27d2162c90d00ee2d4214ec68b056d097e01b816104b701b412d416184a604cc0e78160806f0a7412f8036852f16d46284037806e0a5c02c84c3233e06e42ca84cb106606e4276848c854333e43828cf4852f013c1388691031e4b1c063807b008210ac0d282a1052e0a2438290148543010421581a5052e22c438282c92035097e00a8058818f43542b68545018e393c0e2926e806f193412f803705390a7e8b48933032e4b9212fc25f053b01ec3e4425f80b22964208821704be013c03d84cb09da069414b87051b86386460486f51fd90a5e8088dbf1fd2301470a882f2409097e02c8411042e0104108807b099613b401c425b989e330212cc56509fd08fe20b825905e108563c8881f1091082e071801f09ee452a104d297117d080e2dc821483b3103c2a441098b7e042496387ac815f2b5405741919cc601ac65b417180d63a620b4c01302e104fe31d825b04160c4421140bd9c1a2dc4687409580e62e52026c3971282449446e813f06c10106020804d05421a2431f816921ea4cf44a080bd0412025420040bd8c7e0cac16285ea812b097c0c8404d8082025402680bd03b2431405a82970406010402680b5218a0254264823f08bd080e31d862d0c5618a4358914312ba080a14bc04103b243141f241d980820a5c18b8b61001a010404a81d8852f01040b4868f081e013405a80bd012a189c0f78b1922de017c101c4c9040608fe03581fe84071c0440388310c464a1411f806b10b22bb466f416982d2013402080b5012a189c2748397269e162489281892412186c3009177052905a61f28041012a0e5c4a086271632237409fc1690812422a05ec095027e02f404a8041062e2d8400681d995020cbc0f5839305ed02f604a80bd027f190451840bd817a006c17640bd817a0254518813f00824ecc02083ef052e250404a8a0103d60f14106413f80820fbc14b8941012a06cc1c981eb065625ec18e40b580260a7c4a080b50c5643143b3827f0a2621a410140b592820a7c0099389237a02d43db831303d60e4c87b9192817b02f4176410f872e449446e8aca817b010402682110c82006c087829f1cda12a49c48941017a02d45ab825b0f6e03ac1c984092325043e02680950c82006c09f829d219601040ec832f021e0a5413c429d80820a7404a86410036013409f81d9021e0a541f2c09504f10f161b7831d881e189c18e90ad26d6019e03390a483df07bc3134295872e061213cc473044505a614b82790b4607aa05ec32f003619048de829f247a0c4c05a87b6815f004c0b493c5015e2dc451e4041812a191402080bd07ca10b205ec041085a0a5420780bd042e202a05ec295008210b41e280bd002602542078a310e0e1c342918c271ffe11ac89e855100e638d48328d86817b025402686410fce02f4333844e885b162c020435f80e628aa16ac07700da3102133c49721fa02ae0558434847b1b949e681e38bbe133a05cc6e5279a177c3b985c480830a541af842d0172010404a801316e2116205cc35f012a0a5421680412072004c2078ff50172099c60940b9809a02546e5852d08d6219c40a881d0f261ea403980b912a23fc49b09027064a08cc88440418026103c04a804120ce183a020c095002611f404a87050872025441884130f8e1c040b4902b16be0134404801303da01f42078c5b0a86201c1648acd0c4623c416a8a8100e60c947399065134201043f08483133a0cec0d184168083050c41387950f4e1f5c424920326c201047f893650a0613842a6823d0a56078a2a1c6270d16017c326928511e21f8403985611ce511f60a3860e86bf0a5404a842d06be11f40128b77146111f604a804d1462113e00986410f9a113c3f384b716d2440456089e886bf10b414a8095146202f60098095009a19043e6835f16d2150c88090fd0bd223648c08501017a316a22cc0731aed099e0a38266885b0254216806d19cd10fe03b8c72887301dc264442d812a1c1423e43e5802617321e2c04d13c10d360378cfc862f0cac9c64315872a0bde2d1862685db025451842d58c760cac12f820c852b0a5404a866c856327c47c44295812a1912133c0950c1d07fe3838e1e83b343f42e0413f8a86467421c410fa7224e5421c40fb81f637243868dda81f71c1c4494095812a03ec09f810f16320e5c9a7868f11ba43b435281eb052e422c20481d902fa0ac2087c0fb027e025402a804d021e099c14a8bd30b7e16c4343851b154224943b59391030207fc41f84590e4a0b541c8851b12aa015439992f3093603240368ccd18923344664842d18ba2e0c3aa82c9028624aa16ac13f2722003496381e684cf099c07d410f81f6043c133c641003617cc29a82950b7e24d428e843504ce126a14ac29505a90ab63c4806f08f10a5604a8059852a0162137c705183d043e07d809500aa013415682ed17a616fc3438aa103fe1164087851b0a3e14742a58f73196a1ccc7d392f3095a126c26885a683ff16fc5e9868b00aa))) (q (ReplayFast.packedGroup 6 0x1034015879b0e1a1c1c32b808909d64a740c58239035645ac3ec906b243a0a2482541ab8e1a0fac6eb90470ca6148c144896908b9062e275840d042e00ac38681c30ca625cc560845d00ee163c22b8bb882db02fc085811f02da103410b929d09d60224015840d0f36015403b81ab04720734164916b21121f64192906b063e07d419d828903160c4c32981bd15fe386a0e6c23900aa124c6e390290ca606f4144845d1c3a48742318ee0835713ac0158055131a2ec43298973158211742c7845682db02fc02a866c821702fc2c5825a812b02fc04a81f3247602f602a82bc812b162c042c0bf010a4a4c02a8a3100aa073402a808d0d75021605f811f02da0154133825b035601540858271002a02f404a823904321f6483581f50512021425b8927246a408a042c05504de11d40dc8691010909be6b68075200502f602a804f002a10ec11d92b511621f84144879500e62e54680831d20da06e44b780bc84cf02fc08f816d00aa103401582671f8e2fd416482392112203403683250ca606f465f8e030f3636cc8ef8afe84cf02fc01581dd04b7015416241ab80e635420b6c1ab01120154039816c812b015404a41f380aa28c20d5c055035648ec51841cd80da01cc61a41b180aa08ba0d5c05501121aea08fc0bf00820154259411580821aba05fc059006e028e3558830806f016401b81ab03e61c6c20981cd0822085c51c844900ee478c05b85bf022a0ed428e851b0e663a1419a854b0aba12ec2f4814308ae48940d880bf023e028c3d58285245906ae02c80410355079e0cb81310b7e1dfa09cc5bf0a361514370851c814f065c00889331656029c19690c3063d029e00883f303d60c948d1922a80b3099c02c80370272079c053843883cf24cc053840f0c4e45a40f38197165607ac15e8011165e48ac072822f050a027c25187ca83cf029c03980ab0082103c597822f04720bb417388270fae4a14901898f0d0e144421390850aa5029e12d81e7014e0b720f3c0a7032e04c42df81e70ba1029e03e840f014e2cbc1378283220e029c13a4283a5ae09d603b835e84df103c59780b70b7e0c24062425b84b6103c597826f04ea01b44ca829d00ee0b9c11c8b7884eb103c05392d706fd09be2098bd30dba16fc136890d0d0e24943f6806d054209bc882421380e60a0a09cc03700b2099c09c8213057a03ec2078217045e08e48858aeb0fb2086c8b5833b063e0c9447784e50946148c9e6903084df0e04164828904e9084e209807300ee084c9a488b508020fba109c07707ce01cc3f0807d0082103c1388217042610841af833b1681084e207821707ce1fb43ea841317a616fc08a86870a3a146c0f287330afa1fc42a5855d08d617a40c28457244a1b8c137838109a206c4144931703ea084c13a44018b7e1eb21f3c40f04da0f9c16ec07305b90fbe2128d2287cf0104138842106761f5c3ca807d014e085c03b923906be08e4235898f008a03d45e8435fa416488a09cc03704ce04e402c426d8fae209c2df851d0a36152c28f826c850f33e43868ce0827304e412dc07300da0f1209cc25b02720a1c01a80a70082104c138835f0fc20b9c11983e708420cec241806d05410f9e20985bf022a1ce428d873308c6255497985e900ca126c05f818086bf103c413835f06ff01b403b92230e0a31e21afc5bf0a3a1ccc2a592f308f50a1e2c584f10dca1a2c0a3804104e20d7c3f082c517a6108419d821d0586075404c828686bf4f3425186e50bbe104c3eb841d0a3e0b14550851903fa1574143c06d132904e609c823905da0b9c41387d72406263c288823905da0b9c41392030a961f5c4c7851f0a320a1c21f42ed8472103c365868b279a4a1425187d50f962824144837f22090a1e11c828705ce209c901854b11ea0b12173c7d50fc228248b582a0850f1a2c9e68bd3094608c414387ca827301b409c426780b2010408e9321096624341734059806e099c03d805905d9097e0aa819700220e8c04f80e704bd016602c8011099601cc0cb822304e64ea4589916921b60d7c11443e599b61c1466b42ed80f6099c01b805900e64ea41f2822308220bb410b833b045208e488587d904350f966e187051b7d0bb61118411063e0c9402c8217089a08a20aac2ed065a055454a43c58b5a30ea1bfc693132a018c3dc82a086bf234c97483f2863b35bc3868d7e862f43ec66f42f7847211ac579841b0a3e14642a58dd124060cec40f8a41063d0af6039880b1ce508be117870084df09bc60d4267808201ec0af4037806e0af4133803700e60bda189cdd30e1a371217bc2f7015702ac3868e7285ef0bdc18981cf06bd0c4e3458bd305050bde38282f7039e0f9a17bc68b17a611c2176c933032e2cac0f582b506fd0af6039937e84cf00dc15e40ab898a35da01bc037015628c212fc2b90eb24342055c0370c4e013c01b804104be096c7ac84b703ba29643f3808d015618ac88a87bb257a127c4db8957033a1b24888874524ed02ae25b87e7002a102c3e686350156099c2f489b711b1096e2c582c4813303640c4809904b50b16036823084d7102c31e826b0782022c3dc844684bf00dc336425b87624eaa04cc0d90312009c04c4161808212ca04cc1c50762288201bc0371fc6058401b8411013201040468271009e04cc210833b034e03144ca823913f5) (q (ReplayFast.packedGroup 6 0x205c40c823310ae217434e8a430e4506d625184a5139e35aa0c6d05f083a265c6b540df80aa02fc6a78b9908220c9402081d7121630fc1e48d131aba119c2828ab715661a4c28f85290a5a105428d85191a0e1a8c30985fb02920cb4198828f051a074c91180df0c32138426b8d831ad6042c0c640df8f3e480406f83c3036a07ac07388d6867b08dc19e890e870334fc3828d3c86ff06dc377435f84962b421a6c22d00610c7617b915c83e707cc732403d88fe00f2189c1b313522a3217ac07313ce3c52176c37706f60832075c163006a2be407582a980e2145a075caf907e212dc00a80eb0cbd05462d58d4c827b283c1548017214e0ccc52a83ec826f0e348e7402187ee00841a48151027a4e1409b42e788221bc2025c70f00960942078c8b901e20b745c0425b91722e0412d874506962ad216ec3fb14d648bc03242db896a14c496242c98abe0d2409d42a59aee2f4c69142098aae3aea0eacbd300e239e20d7cafd035d033e2d284eb12b22bf43b185c519ca180451388ec803f007c104828305ca1b94278820303aa033c98082a505ea0d2453642a5858a1c7c152840903650b1687a816f26790a7614e8bd4857b10448b64123a35620f2041c08301b904560918030812b0b7c74f402f805e021408a809500ea01c4039900f20363e4c73d823b25321f6483588770b1102560178085022a01046b58d7b00f201ec5fb82dd1a9d00be2098055005e0254322402f80aa00bc34782bd011a12c41d381ae857b06fc1628c3e837f01a4055402f837e0454042805516ee00545b88a93005e0b1415e8d7a858b01cc03884c915fa191215ecd771b0e2e644368d12837f013c02a80fa836308ec11c8c18810b11d40d88085037e06e415e834d203d0af623a8055057a151c31341b1931206c2042c2c9234211d4162863904720af482582db169e33f40428b69203d0b6e164805508ea18e4324804f0f9e1f6c16d836b20a22bbc94c916b002a361c7da8cfd12ba01bc11142db95ee022433742bd8e0e01544c4841308ea0b1415e90391826388c193823902864abc3e787d50f261e9c01f8ff101f2147c03f8aa5002a339a164c0550c4d0b16020811515ee075a042c2c50ca6104c02a8085059202f416d42c980820b2408a805303ad0b26329804109220b24821807904a20b762c48e6b22490b2602a84130ca61c1c042c04109223bd481382bd207208ec1938085121e3e6c19d8079224a0942162c0bd00820b1416480751a9d0b26329804f09220104108816501d10b160c784911666312c34888870e5e01e48928a5e8583341c0278d54857b372c0278fcc856f2ff40278ba0854f1c1c7a242a18e1a3c8a14ec70b17b5016602c89ac85171c2c7a3428385ca260457c84f10dca29dc00f895a80971934313404981ce012c02481fd0dfa142a138c943051614dc13881fc84eb127c9e3849c84e32e043f8426f8de6127a134c403060e145207fd275038203fc2804267a52a0e0c25e858524fe17849a582a701c619aa0e6c70b1ed106ae03584c8821706ac02f868d266e193408585ef06960c7c1bc873516b6096c264876309e2073212dc55d0bad042e020864d00be248c1c6810b266e09a40358071078908f634682b682171a345ff82e509e2042c35841ab835a06ac11187c90d1a15bc208864d266e0104128806b07ca17bc1a5831f064a1134114821700e24ea20d5d337081623e485681ab0d62094c10cc4c9039b01c405541ab835a193499b804104a2102c85681ab0bde0d2c18f83790e6a152c32693370082094447c81a518b208a40388833275106ae03583e48173030405c80bd039a0e440d586b50c8a1a2c486829d26b2472c9308219081e2fb410b92648433103c3828daf064e11345f8821703e701c46a741ab83561ad20e6c0c1017a1ad42738645121a472a0d5c2530c8906a605e86b4818305b4060418b80de33da0b6c0410c9a124499b80e980f20942060c18b01d202e405e80c103521914208816c835306a41c89359039a1c145f881ab1f5507365f68fa70357441c23587d7240d06a631b8ad70c89062e05e83af018202f4074818b256e21ec90d84c113921e642cd8d3a83171934248804100f20944276864481d302f41d780bd0172030407481ab0c8a104410b818b00ea350a0c5c18b035106ae05e80b9018203a4205816d842e01d499840e981d219141c8816d03160bdc7b7418ba1d64d620b6cbe721d62f7a074c391002a013c20580e91f2a2f946d389c920ca37dc3fa87950f221f8442c881f0afe4a6a074c27d14fe03a42a58c59029b3e943828fa081d3146429884be818302f415640b9817a010410881d70172030401c81e90d1a2ffc1728981076603a40a6884a81d301040eb864d021613c442540c1817202f402080c101d1042e1d086f90dd103a6020884481834cdc06040b98082075c05e8211021600e405c80e91d663b7c0a6d22115f103a602081d7082207a410b80e88173042c05c80350082075c0f480e995f2057a05cc04103ae03a47598bc31dbe4cdc172801f14ee294498080b911a103a602081d7042203a40f4933717fe0b9447c8981029a0ecc160823d061e2f0486d88e2821701040858041092205b402081e882db4cdc5a1410b9d664cdc03c8e3e817b02fc08580bc823f0154055410b823e025405f810b02da) (ReplayFast.packedGroup 6 0x3cfa0bbc00502ed055e207863100b6094403c840f0c62016c1288321064610440c6815703120a2a0abc411031a0db400280710702038c0ab817787b20f6c0654157881e10440c6863315ea0b4c2658f1480c3103c050405b881e10440c686331632016c03080a185ea0e0204dc411081a103c27e87df113d02561508f1680c302f43198b190822191202ec0bd00ba01d42088c451a8d0176208840f0561016e02e8633163210440c6800508161034207800901c6484483480cb0c16072404d8403014205dc4af922b09460a1418682b509f2018428a84c708c620dc02d8241064a02e40ab807b1e2244ac04a41579d4644ac79240a18136100c1ff800500ba038c06581c90642444c05040d780f63c5a050c4030816103c004818512be48ac2ef82b5098d026e002805d01c6032c0e4800901360c8446e81eb033a0ee443c409b800a017407180cb039241a430592110c662c64208840d0c6200241c7817703d6257c43c82b90942055c12083ad06961d142bb873480bb18cc58c8411031a00242f8805d08060ff417782f10416028415c80d712be12840ab83e90136438a06bc5f1082206343198b1908060bbc178820b11ba067c06b40a18be210440c686331632100c17782f10416038c46e8009014202742f680d783fa055c1f490b722cd01762f88633163210440c6800900ba0bbc0f5838f033a22cc43c405d800a102c2068009060e039c182805d00c20284570809d0f7a167424385ed25f607f40e38605267e035c91b4237882208d605e89ac831b18b431889d105bd04fe325863b027e108c185937481bf0cbc06f8322822f44741af40bfa376065c9658a950b3214fc30d85b7244a049448440498246045c9a4818d070202f49978117269201248df87051afd012608b9349031a0e0405e932f0092045c9a4818d0702010411a80bf0b121c146914235831a2a6431c816514921c3a024c1172692012431c823514921c1403c8d6a846b045c9a4818d070202f49974049822e4d24024818d806209341bf404987021c1402081d72692015405e81171aba353c6aa8079021635ac3479261173201240c641d38d0e03c20dbc1db0061063628785170549045e9a4818d070201040eb81170476074c6bd4117836e0cec0c683810082075c08b841304361f648358123255e1c1416041b7822e08d489281b702461c141f782a900f2073c6b54235831a0e0405e933083a71c1409141b7831a0e0402a80b90082075c060c0c10215063608b80310e9a006c3208a81065e4d2432a837f06b239f43b88246822f06341c08031036e0c8c9f58116836f06341c08359269106369bf81230082075c02a8705032643ac6bd4123806e048c0378c3a824700dc0c681230baa02d403d8d4a824700dc0c680311a7a013c05e8d4b00f2059468f4037831a359c7128d73006e12d43c38687258630ec0358d1e806f06346b38123006234f47128d7300aa075c9a480371a962bf40858d1f039e0aba091ce251ae606dc0208d3d031a19046be8e251ae6361c68881d31af2048c3848d850e4219542c98d0512f236045cb82350466172a11ac04106fe34f2091c0411a7a0634320801b00aa356c231846d0f4a2da45cb85390496008c1c28123236d074e02081d31a7906360c6811f1ab506d60c68d5b00aa35cc958818d1802356a0c6c0ab1aa606349a480311a7a075c21d80371a9643ac0da8d79172e08d46b3810b15fa347c1578049a66616e42d9868f237e104441c804905ba175a11ac03100de01e461d83c51a3d06366c387091b0a010469e818d0bb5074e6c3824d0e120dfc6c241b7916a4d220dac04105ee075a0c6ca4d00620cbc08bd34901bf06dc1eb82470ddd02fe1928055070202fc02081d708221c146ae8d551566353c55b90eb01be207c414882720d6204c42990830e06441c0fc81f70a4e4d241428291051e0a3411b88b5187e344c166920111061cf41d0851f0a5a341c0a4922300f2250c6b540df870201040eb80551aba43ac05f8d4f064a037c2a5851d0a32147c9a488b51a260b8c2a68555031a11042318465022e0cf411a9149094a06d40858d6b0bfa294a08bcd13064a1c0c55b8ab300aa3574147876103f244b44b087d50fa21f4c25581b51ad6215c42e884f0bfa248c1fd826d0d3e1c8c44081d306320da408b433d8082075c1928055116a344c19e87031aba13945cc8ab7017e353c5598383101e213c1e1833f1102243c39e823300ca0f9489684a5095a06d46b58c3f093217f436f80e704b607aa1f2c285059a1f843ec87d710a60e8620e869b0e450e0e02081d7156e2acc3af84ab0d4610748a48285102a205c40c87db10ae2174166869d0e4648044418368831b01546ae804103ae4d2445a8d130aaa153419e8703156e02fc6a78ab309a210f40c6872d102a2064142828f051a1f6c42e82cd2402220c1c1873d101e1d7c3914383a69201040eb8055017e353c6ae84d309aa042c6c142cd867e087416182cd273a360a06fc3810082075c02a8d5d21d635ec05f8d4f064a480c221844509a206d406f8383050a0a4434b8c3f0e2a06349a4881510be0e8469183c5829205921d0c0bf1a9e01040eb8079021635ac6c190f505861b3a1c1c7152259037e02a80bf1a9e13440da8463173201040eb83250822242c61f83c91a260cf406f818d2292))))) (q (q (q (ReplayFast.packedGroup 6 0x1774093c9a31529001618f8a9506e24b2c2cc83210136049c8598005232a097c0aa84c6829f065c008909f18e218042e086210bba177c1e9809f024a011c976410f832e0e5c14a8c710c0217042ee85df25960e8c1988299021d029e02780bd02924d6400891f5014e0f4c965851902561cfc02e8184814f026c0a480bd014e061429988e1029e2c8c28e414f802210448328b2f0a66147c0cb8b2b0292015405e854b0a820a7c5f491391efd05260cb8b2b08221e6c0a781488263026c16b8030816f14cc0cb80550b7e079c098851d016e1502053c51f03d2104482f881d20ea029c0c2c0750091029e0088b2f20ca029a06dc5391e22036c1c081e7023505de382800880bf4354083820721b610bc02f415b953600c2084cae1008e015a06bc70700110306004815b0182035c99a925b124604220adc4110f36167c0088b1300aa065c59588d30a66053c06d807b00b602dc2df85410a39053e4998589072e0cb496692ee81b70044208859f1626065c469851f013601547898bcf1d3e263c40d80a681af2c4c208859f079e004400480c1266a036c1c980d7021315ac02d40d7826e4ccc5c0839d019707ac14c82c4818301dc3828e56816b16ec0e58186801302d478f8077016a3c7c06680cb1e5a394c06080d71ea201542df8f3906122f64004805d03ce0422065c0b51e3e033405a80cb029d030605a80c11e3d038e02d883302dd033603d805a818301b465040b59ece03340ad8e53072e431405a80c11e5a053c19087211632237419c83ff07720eec845869502fd03067b380e302b6394c1d390c50182016c20892a316324cdc7ae8f61094a13644398bd900de01d46509063070105be03a838082b703040a9c07900b502d605a815282af01bc02d41538182016c0378ca0823701d402d40b58026036c05a40c19ece0304066cf3900aa038a060c14f023636843478bd31172248c0608e530d92252c6f78071019a0e040d3805d1e5a2f640ad8b81028611ac535810c8237046c0a7c0d71ea1046e7b3870904e23d92060cf67019a039c08380c081cf248c1c683930d1e22e45e9840f07920fc457c8b8103d6074491782c881c71c347a840db8666144a06bc70d1ecd0336650868f17a601ac72940cb9e3e01b4650867500ee394a060c7091ec900f685c81c1078207f401e82da814b00141e4409d80e6018204dc013032e0ccc219820d152a083c1bd8417072a295c18d406187020176002821680b73d243828f4480af0024002800680430614155817e800b002420786330c5a10440c6802100821144002825d05da0fa4050400580ba015c002806101c6026c06581c900b5026e1f0805c80c310440c68021008218b4319845100c1017631680210012105c86b860880af18b4319802108a20104208818d0816002401a811300ba026c0b484170c12055c0528261041e0e6c19b894507761d242868525013a2284451889d1152015c1e382fb01b6225a04dc3e300ba1044206815280bb001402e80e30136046c052c0210c5a002420b8609033e083a04dc05d0136035c207840d00ba026c42080e3029e02940bb8b47267d0296316863300421144208818d047d026e071862d0c660084228800520d2033407383df080e182202ec62d0c660084228804108220634206840f0702017427e82f30182026c44f870d1e460b2c7b1405d80421044316840f00121dc420b860902ae083c1dd805d0bfe19fc0524157804218b4004841726e2182202ec021008210440c6862d081e00243b884170c12083c19b83bb00ba06144ff415387ba055c99f8153235d055e1f183dd1489053e206840f0192182c27d40d7881a103c27e80e3000a035a073c411031a001400480e320d203341ef82f110d2378c13440d78196182c27c40c181823ccc26f8f368183138c26d8f4280bb104420585250a1a229a02dc00501c61834065402188220634002840d00b6035c01080c100ba039c071817711a20d840a780b901c605dc208818d15d20bc459883e907fe0c141258320829f18cc169816f0641039e20784110c62094403880790602282a02ec0c10042035c02d80e700ba0c8c9f5831f000a082c74083f907d22bd4850824a81cf0c8c9f5831f000a18cc004839303d6039c14c87b7013a09fc07e91fc8183035c02d8157033a0de41b6832d08420c8c0eb840d0c62053c0608a9c82af0c7c1a5814f8822189a010c05b029e00841a4819d063d053e319814f06460c841a9815704f60a020abc14f031208dc06b414f81ae02f4207805b0822053c0ab8f89046e0d6c06c93eb07320fe40e389c482af016c0a780d7017a0eba0a7c0050c6600241c9838d03d6039c14c87b704fe053c8fe40d7881e18c402d825101ae10440c680710701035e207863100b60944208818d01ae01e415340d782ae082c20183ff07f2016c208818d0816103c7938f3f0606035c1f48d710482118c18f832504960a1415a912b094a3d32125c0e3001221e407e87b681af10440c6840f1e7e100c1fc8633060e101406b4241882206342078f3f08060ffc1fc83e90482102406b424181c600144808af48417071c18f820b06e20dbc1f4420b87a2002488781eb076621e20e3c0e3000a0ec40ce87b507aa07aa0cec37706ea0fa20abc40f0c62016c12881570339067e1dd8878833b10440c6840f00f2) (ReplayFast.packedGroup 6 0x191c1a587431cf900de07d8145025636fc095803700de2e7c03a804900ba3142095c0370e0a2e8409581451b8504ae037807518a601740244037806e045402a80410ed204ac3828dbd05ee36e2095c0551b7600dc6da811500821da417b8114806f123c097803702621a3c0c7812a82630a5c098870500de370a098c06f1b7d04be01b812b0c72005447383a903fa09f4247403781f604540208769047604bc487821b21061f644268b59050a01541da8875064a162418f8115091e0d2c01b8d931bb61c4c0388663009211b4162807900d62e7201bc7051b1e01e40388dbf058a00da097c12f1bae1c146ea412f81f604540208769254e04bc167823b03ee41d419d87cf20ba015402481310e0a36ec08a80410ed20cec11d92a703ee41d43e7905d025e0b3c02481310e0a21d432d848f1b6a0894419854b116e2e7a098c0550cb636f443a8db91066123c15b9215044904be11d9087256904ae6e787051b99045608a80e3094e0d441c98322822b04540714047808e18ec126864b2486108a023c63b2486011a04dc397074e026c8fc86fb09e6060a00fcaf903b2017400f412780ba328a092c68f01e2007c0ec411b969609fa089c2030852426a087c367139e1a3c13f82bb0501043638280c681c705dc06340478492192c023404d8262015479e810d00b600640268f30818f0064798813100aa3cf4086805b024e3294026c13f02dd006600c810d01c50066086805b025600646f88131021a016c02a8f3d17ba053c798800900ea0e048a68751018e368c0878f23025e2c640268f5b0dea3aaa087c10d0199031e098810d00b6015479e8bdd029e3cc43f28b1902a50066098810d00b6015479e8bdd029e3cc403a83810822419400c80c7229904360608125194903060a48131033a3cc40878bdd0e82395c060811b070103060878bdd033a3cc423580771e462be406093331246368c5c086c914d648bc0868df1020e4532086c11302864c4c086419d82360e0406b8f590339043e02e810f070106760e78f54827f01740a78bdc8153093409f40598a1e0162026c0a90099066e02a81ee8333027c4384197842607ca041c509010503fe02a80fe831b0afc31141898c720daa0c3c62107390606020916082cb088404f415780ba06da0aac03102c9053e0a7815380f63c8a0a7c46b029e3d8c26c806f00f221246528e57103e204c903841f1ebd053e99b812a8293052479e411b8236043e5f98071021d052602a8130825f04bc72b81530c721a3c0a48f55057a45320a4c63914920732098c0d71ea904be7b3812f0e0e3d52097c12f194a16a40ab412f8c72005447383a90c3e4532095c0791cad049e0ab812580da01ac791810f95fa395a084c4cb1f2201e4731410183ae1b9421540f78d1e493a072c1d700a61af2064c68f019227f485240db8d1e15cc927898c81a340f40cd40bf899e09ba05dc563278e078c4e740b7800a0592050cf3d0e0a3ce204fc0290061026e0158055081a03dc22e90bb08c10256020804f0671011e1b9867a802307dc564823b04722d22002c131014200140a480110352016a008c0050b7e02dc28d4005832e00141cb8295021e31c4300891b036646ec14c82a3018619cc1ef89f703d5001605081310136065c04a80bb000a0c9419683310022016c05e8b2b02aa3ac47b68f891f1e07ac5f18521030e08e48cb4011800a0cb404a84bd07460c5415a4005812a065c0088a95000a1a1c25e91bb013e011c530400582620284002805a8177013c586805a812b025449980da812b0284098809500b602f41584095812a02f43224095826202ec04a8197030216dc05f8c71072a065c0c0819900220cb40f581872456039435f8b2d01a102fe09392ca817746ec0cb801102024b2c54a8599017e14fc05d84bb013d04068dd832d066204241e9810115c20e8c05d84bb0a7e18740978125034607aa092d1bb02022b8405d810907a60e8c25d853f0c3a04bc2cb8197002223341fc8e6e820304241e9851f0262002419883250142026c0088285057204040c3830d062216dc30084a30a7e20dc2cb8681031200e45b881d6821304c4004809b06620cb48dd840f0142065c008812522b2042415c810107f2061c18683112626125c0109165028e22bc340864300720c8c31a83610c9a04aa084c125032e0044570810901761d6c85983f91291040684f8395032e060408081cb0dca1dea080c131012b0e04039809481b70284098809b032e013c02d84b70319028605092cb014e04c4080814900f6036a080c491020104ae3838f171e9a2f5479a8f4f07163d2a050c4910142040608780a7026201ec04a40a1829e040405384910262065c00891f50292146409588d300ba02820a7c331065a065c1e9814f0a662cac0f58187033a128435285bb03010676198832d032e053c59581eb030e0f4c29b85390922131a0c4d12d1e5615d4798414f87a612440a7810f06620cb404d81970bca0e8c0c38b2b056a0ae20a7c3d306620cb42488197002206240a792e70339053e198832d032e00440ee853b03fa072c0a78181072a17f40f580e524560c14068419d86620cb40cb8b2b03d6131c0c3418d9faa061c15c41898262029c1c08491021e0bd2053c0a7017a12440878644830f065c008809f061e0e8a002c197009e043c00281812596)) (q (ReplayFast.packedGroup 6 0x13c0079061009205541ae402180421644058807f082600fc01084110e0a08a4031800b19b6418403440b1822a009c8758413007e0084193852d0e0a08a413981a500c646fc66d8a6f202901fe01087051b8500fe0108115004e1c1401f831d1f8900fe01081150e0a09cc86d8e19004e08e405d87a70f2a013c6e186f5064e050c01f9361034a243c7f880f908c618e419d851f00fe10c4892919b0a362b1c66d4021822a009c010900b047643ac7e0804f1b7e02ec3ca80b1180a1fd413990db1c2902c608a804f0082104400780b120c205545fb4021822a010405f8b19072e162489288dd064a0cec5e88c050042055405ac339016a0fd41df402196321a248088589064a44941cb90c5022a01041088411009e04dc0028b2f23b63f0466b8b39226a0084475826301fa118c06840bf822a009c020841117ee02fc6df804f1f820bdc602800b20c204fa05fc11500822fdc01380b1180a08e4139806b21b6335c70a80bb0f2a47fc7e08259233502ee3ea87e115e102c6038806b0092017466b4027804e01540d64027822a01040588003003e01243478b1900aa009a05bc92307260e343478b1907e2044c0c381ea816301540588fff0e1209c47fe40b180aa09c41e6406380ba018c05b80b11a0d02de08a8041000a2fdc02e813e80c7017408a804103ae143c01980631aa902c603180751b85018e02e81150082075c287803300ea3f12019c0ef0066018c05890091526392c7fa8e23041202f481d80bb1f3502c6031803300aa02dc7f680b10d1e075205bc0b7006602fc0528e18817f00cc725805501de02f46ff80bb1c6d02de031803300ba07b405e80bf1f26084403880b717ed02fe031803300ba02f410480bf1f6e1a3c58c80711d3902fe05e8055082603bc05d80710272399205dc10b000500ce02e8075006502c605e8f8680c70174019c0491aed000e08a804104221a3c00182670066075c031842a8067045400180330422099c347806517a6019c3818705196201ac74e406780ce451c384816680cf05c467d40658066189a02fc003006603fc3134033800609ac001803300ca051402f4065822a0844133868f00c701540678d3880670454108800304ce00cc0e98065000605d402fc68f022a028c3138a310116223c0c64033822a000c03281750422099c020805f003b00740198c5a80bf018c08a821102e6017c0328067017602fc3134067822a0844001826700820fec99980ff020e45d400e865918b62e04535855f0a32281c2cb83490d02170c1894063822a019402f821102e6000c1338693008218f4031801d18b600cc033810700d602c418f8a07064a152c2af84b9139e043c268828503f21f3c82e844523c502c608a93330162316c3b3863d081e0cec54f8349025204d418981eb0b86199416183050d8a087425187e10fae4a3c7344067822a084400182670d2606fc031406580aa086402fc115042205cc00182670d1e246c1cb91f10536318496d400380be000c02a868f1632132202fc00300be019404681ae80cb01c408f800280bf000c038811f035e017432740038006028c001805f00ca019c06480cb0e0a10da065c06b19a10326032816300be04bc06c406792464ccc2dc868f00ce1c1403580c919a1019e99985b912461a3c12d80cb2261019603280030e0a2bf473a406580062bf473c405f80061a3c58c8193004f01c48f1400395fa10ec001811100ce04541088173004e017c3139333124607441c9812b00ca2e04917855f02762a3c1a4800103d60a643db406580ce04ac99985b9022a08440b9868f081e00cc373827523d229ac08d8065080647ea095d3330b72392c16e86e68223009c001805f0876189c06cc68f081e04541fd933312462e040658a6b08061bf406c87470d01036602082110c860682013c00300be009a064c25b0195009e0a2802680cf1a3c08a8211246242bc9e489ce804f086449181150082047402e80cb06960c7c06c832506ee009c033908f219a13442a580c9088a43d43c2881e81970e341c980ca81b31434491838d022a010408e843b0d1e0c7c19c815901f60de4095848b00ce13447e785a10a96111441485f903190196347840f022a0104108833906ea100c1bb811b00ca00cc8f440bf8c3a03641ad8571277e091205dc50109e9000e02f843b022202ec001812b0d1e02fa095c61b14a5000e3478115008247c412a82e10005044602f8aa114a5017e01b843b02560524088805f025e08c4098808d027f01c40244131822a010408e868f026233f45c58cb1047217240c781070f2a33b44b88c6682630454020811d0d1e1c143848b8919f608e42e4818f020e1e54674897118c5044686281110261017e0a4812b006e0454020811d0d1e054c046816f029e21f43ca84c9228e04fc0e78de100be31ea0b7c68f0c72063c088827682a70524095868f02a6053c0c7822704ed054e08a8041023a08ec26483ef1d2e073c56d86ed18ed053e63a81cf1cfd052603e813103560524046806980d201220a4c1150082047403e8131006e06ac035868f228e46a40c781071bc204fc3ca887d0b922eca09fc13f0e0a3a340d88971177104fe7448bb5047625c2098c68f022a010412a83f500070ff4001412b825610ec57e81ff025f1a3c25b911504e904ae347870d0e0e01ac58c8e9a81f7) (q (ReplayFast.packedGroup 6 0x4052068c0d1014e009c005839f014e002c22940d1804e002c068800700da3c6a068c0270016001c02080bd023a43ac7ce40cf8016001c72f80bd1ca1009e0368027019e16fc00382b2819f033c03580070acd009e067806b000e159c28d806f01a2033c256851f000e12542d88a83004e0a4438b40d98e0a3ec2068c0cf0e0601f4003841101a204142a2815081a312b428f841d103a41d406784130d4e12bc0538705000e01547918f931b5e01044608100819f12b4035807d0826002c003806d01a2147c20e881520ba3984067806f1f1e14742a5844509a2126c97984ce819f001c06740d180da01ac28d80071cc2033e2df806f1f1d030e00580071f5502be194852f0f1a1fda045c709202500f60938bda801700f405e808b001602bc384870319fa01b401e400b807a02f48a6800b0cd102be01e85e7007a1c140368cfa801713bc057800a807b00f405fc0072092022e05380e2807b02fc045801d0082001c82481e921d64d6431e8ad7007a0aca05fc08b0082007400380bf26b243ac0f440bf8186001c0bc904901160074020863d03722b5c231808f047602ec413844109b202fa061c00702f2022c32d80410422007402a80390d6a43ac49393588117001c061814d000e033c0bc800700de022a067c00705ce0cec067805d019203ec1aa82b514fe010400e800705ce023c064823917a202ec19288270642022c06880d926b24b3c26184ed0c0d036696b801c81a30b9c31b801d000e188447386d70cca152c3a540cf8092001c03a808a8193001c82440c38082001c06180c9259e1084065895309da4122065c00702990326061800701924d641738041003a001c047808b05ee01d4024805d14fd0326061807d003a010400384111d6a3dbc17b9303009201c403a8e5d09de3e2a061c007029a030c003808b8d6a022c82440c3800e0ab205fcfb10e0a3eb200ec01d00aa001c05e8390801700c404f84110f3602fc941800b014e001c2e384210afa1a1c25e927f068e0d442d982b50186115436286c70c6e2cd446840c3877a0edc19040bf800e087a005c0a708221a1432882e713aa0b4435986350062027c85e879b001615f42dd93ac803b00740538480816f1a9498984ae816b02c48c683570ab6071486693eb049d02c61ca90d8814f2c7c1ac85db01be027a052d1b320ea21d2050c055261d01fe19c91fa80d301b4790406380a2453202fc00700a302f48244033832201dc0368c7a8027004c20891d2804f075c372808e804300a48c1401f800e013c6d5401d80aa0282005c09f0ca24e048c882eb23ea0d4474088d100a20662003c05f0092001c08a801f004200742488041001620cc0138ba700f2492c5fb402780be012408a801d09220104090400b80be01240058007022a007c00e8491008204847024007822a010400e84910ad6045400380270066008417b8005003e0074382806300de319a031c01d0922104486d91db018900ce08a80410b1244941cb8b1902aa0db405a40078042007c08a8041082201a40198589224a0e5c0be8155064a0cec1a58bd106720ee41dd908b02fe030c003870500c6003c5d5403380663f8a034c115009e3f8c08a804f00c7007c382817d1c1100ce892858906da0e5c08a80410422013c04a815507ea040c51740278902007c00e849100aa436c19a401f8016007c010801d09220454020807500f201bc0248bf70b124494192833b17a2009c3828cc100ba2fe2013c01d0922009a005c115003a002c248804100ea01e40248bf716320e5c2c488dd0169002e08a801d0922010402a800b00662fdc053818a806701e400e400b803a0454010841121d60bdc019800b182e1c1460c4033822a008417b803322d204dc00e84910082104402f804908122cbc2b5864722d204dc0108115042243142c491250ea2422c19281eb050a25d4188867d0cf6118c0dd92570e59017e03a801c8067007420880c50017002c8308184804f33140318bfc803f008400e8491022a010400f870500ea01e4037804917ee20cc1cb8589224a2374192809506760ee41dd8bd1211605fc5c480c303b9007e0138021003e00cc02f8327022a008400e8491008201d403c806f00922fdc419912506762f4455c8c1909da2e2a02fc11500420074248804100aa41447ff84d900ea01e4037804917ee33f441984ed184e211c8214033803e0454010801d00aa00cc82a90511ffe0d042ab84d915ba4204024823910660312019c115004200742488041064e01d403c804917ee20cc892924d0189009e08a804f091e0454027803702da0072010c11500820154215801f803a04540208491266e15aa00ec1150082009c010801d03ae007c08e401d80421a3c01988b90b720454020805f003e08f4129856f116a007412d85ee80cf01c474d405f80660084138800280670084013811500be03dc3478411018a2c640198003165e2c2c024403380421a3c08a8b19004e017c07b80c50082143c00f80f1009202dc052848f1c6e00cc03882092349017e010868f022a009c0208fe31632013c02f801f0092019c71b8071041246a2033c11500423f8c027868f00be2c6407391c300ce0314382870301d63a7200ec1150082000c00f821100aa049400e403f847611a434c8aed103e23cc42c4021822a01040af803f0452045402084110042) (ReplayFast.packedGroup 6 0x30c00e8041023a00449f5831f0012001c07d809506723ddc17b802717e232e402e8005150a0122005c01d017a010408e801127d60c7c004800b000e1c147d3805f01f6025419c8f7305ee009c5f68cb500ba001444a80488023006c00c835500220d2c019877a803700a4008801f0036016c03d801d0016001c78d8f1d1e220df45e7401b803e00a400e801b023a02f401d80bd003a001c17b8a7e803f001c00f80bd0d6a007c05e800700ea01bc024805d02f1007e014801d0022016c00f801100b600a404e8020803f007c03a80608077001c9ac40298016006c0038011001218e4390802900320d2c15e81890d2242e40fe80338b72393200cc00700a20062014c3f507ee0d4c1aa807e8043007403d801f8016001c78d8f11004e325200dc0410033038c008c00902ba029c0198321016e0d441a38019006211dc0f58a11013e0074208816b0042006c008823304ae099406984d10bb21e6c0628fe3042a007a008c009006211dc0088009006211dc01d802900d62fda014c62b0012002c45c8029170100ce0538007004200cc8244021814e0d1c0048019006211dc04f835102ba192c005863912d60082019c0a7068e0d440048019006211dc0f5816b06620c9400e811d003600cc7f1403b82ae077a019c00902ba029c00e80330022055c03681de806708cc12b81f70f9e1e4c00fc48f1c6e47bc062401b814e0d1c0048019006211dc325800b0036095c00f40298dfa29ac3404021959e077400d826501da2344005800702661a42008c0090016015437e80110d01007e0b58009001619e402a801080371bf421140198012002c02a81db049a05ac023838700760042009c15b06560e22008ca6b091100260088013017a006c00487050031004e02a8013000e0e42008c0110037029c00984808023004405e80e28023004c0058055000e20447c08f7d0022012400d8f1305f201040eb92b50fba21843674011802601540038f7d1ed6002c4088411003e32a402e8be100223c4c01480a700421e6c7c28eaf1b4a090c9ed8f828023001c02a8f7d17c211bc00580410cc2024c757885b067624dc83a831f064a004200fc013000e01547b58f7d00163dfc408807d095a006c78980411d5e1ff433b401b800e015400980a725fd004e009804d003d004e01f8013014e006c046807304e5006e01f8013014e007c00d81330cd1006e01f80130116001c00d807708420cec01984cb003d022e20886cc80ef00a41ab80b5084100ce0098133007e029c941801f000e143c03b806d00660b540a78b790296315200dc4110036222a016c641003617cc29a800b014213340ca4013807e004c053802d1fc21c24016c02d003e004c047811d012e0174045409780163f4c7ec838b17f9023e01f801f00261044010808b80da3312039c07b003d00fe039803f021901ce004803f817a007a016c02d003e00fc05e80a7001100fe016801f0e0a02f40538f62805b00b4827870520a500b6381870920a1007e003801f011e010405f401f8026032c00f80a70191007e003802d00123dcc11d81ed0016001c027801f1f5a3e9c7da86ed15b6048c05d8795120602646fd87f510662fb2016c00701b200b40868705000e353c3e180c309c603ca016c00726b2001c0168479021a001c11d870501861e8c7c9806b02663992016c00714b2017438280c7009e36bc6ff86f517e1004e00380d10116004c0168f9f007e3c640398f8b012e352416780711cba09b443286d2812f00b4009800701a200fc78c8041023a104417b930280e7001c20884a509b201d443993031a9100fe0098007005a029c996402d805a02f401f80cd0182002201fc02d002601cc04f8031014e025c01f80771759025e03d900d0e12403a039c02d08220084026c073009100b600980d119d603440098007195e02f40538c9e802703440458013005a013403d80bd0d52029c55f404d81a2022c009802d017a11a40f285bf009a029c03b8c6a809b32c430a88ce805b001c659802d192a029c2bd403f98b6029c02a85bf016a146c28e844b0b1a150404b849a805b010401f811c8027022c009802d0082002400380a72092104c0168041001211a42088021036a0794053804d0b7e01dc149404d80ea20940739016805b0474016803100ba00b405380072092031414480a4805b43ac00440138116004c08e802d009a43ac060805a809b001c208809f0062029c3cd805d0e06031412180a515d60a246d6402d88d2129403a91b91cb61c0c3eb88cb21d600b402e8bd7014e308a016c02d0701004e067804d0026001c06a80df06121c142df819681bf015427e80de81cf0b2c95440df8826015401a848b08d201243a684e314961c4441540d58e061c1405390528027013400980a70189030638280c0819f1044010804d80821c14026408b81a2022c02080e30016104405380cf0092008459d40cf814e002c003807301bd022e00580d1000e022c0678f9d017a3d5c82080a70e1240fa067c11d01aa11a487587390016001c06780771e3503562348739013e00c407591bb040a039c12180a510ea0c24142879720ea16e40218b6b01aa0c94190918d0d920d0c3f940eb814e002c59d40e7814e002c9a98c1c81170474005800701163e748758f1b014e037e0968fa88117022c05e80cc8117002c053807b0116)))) (q (q (ReplayFast.packedGroup 5 0x477c10d81f10fb20bfc885852f10761e7c0568082804311ac08a8019003a007c20c85d30a0608e482e87930fb6110c05980450436152c2c085f50282078408c833b00421ca43a9402180022aac8478ae2803f08e42358815103a41743c987db20ea110c022821b185607d438c85810bea03d408c83630e520e942ac88030651007600c846b022a006c89c8239131e479440a85f50f261f6c0228aad0436160c08c836307961ca42ac83450f1e210a00dc00102c2045200cc001022a010400d801908d61fa489c8239131e153c8f287c1102a41743c987db016601140218aad04360d8c17e850701020f2c1a280dd0f161fea00dc11500361444897401b800204540208019823a1a340eb82e505061c348f8818100f23ba200bc70d010900460008644801b000405140098022002400b80010032017400640198002263200bc00113b10046385801080270e5c4c08037165e18cc58c40118012070c02e86a1000200360378484801300240068013017a005c0e18001017a103c5978010802f00042078f9900163042009c00100263d4c00b8c108027004c0bd81c28027000416f80d6801b004c385800108b600040a3800d05be44fa00bc1db05bd004e00080bd135a0004385840f000e2cbc22d4011800e26b2005cb2f000d00260058017001200445fd8bdb009e02f40038bee80234cec05e80010e162f945fa804f000d00260008017001600640088001002e006405e80090002002c00b8491002600e400c870b01b5006600081c31821005e000800b081e2cbc003801700323d4c05e8f988033002c2078b2f000e005c00c805900d200f200ccf3b017a3e1200bc001046a44fa003c001000d004e0bd800100820a72008c70b17a9002e00082df158600344c6800105be00340e140098e162f92003c2830005000600380010031001e004800700aa02e407180018002002405380e1000e09cc03d904880030024000834d17ee029c003897f0e060422000c001068e0d440048651158a029c005832109ba005c0088049045a171a008c0090ca22b140008351068e002c1908017014e137400985c703d60ecc0b28b3f0021005e08b813d002e0eaa009c00b064200041a8800707fe0e62005c0010012029c005868b117216e49d64011800e0b1a005c0090ca200041a88347065e07ac0538ac50b5e02a416c83330b8e19040b4802c800300243288ac5014e4e04191831f27d62abc018800100460cac199838900160fe405882e906ca08ac10081fb10021d6c01685c680174e040188651048e1cac0f5400980120044191831f0016192c0094019800e018a005c0e3017a001c82480bd0016) (q (ReplayFast.packedGroup 4 0x8c000802500ae01bc1184009801610ec00f80090042004a013c06b19a500868a78026802700640058021004e000400f805d00264cdc58c868904460004386806f050e319c18b8551157646d2013c115008215ac01140218002002c01082228047000411140218032002c00f802100ba1c14037800119c50086000805d1192402200fc001069e000408a80410e1a1c2c00f8bf7224a0cec055811525b201d4810914f1c31007e38687070d05007603c80711ad5002e00c80010d1e2c6400582188037042c313400b881e002a00cc001045d000e0448002800b004401080190d1a007400d8523006e1484317801f022a0104386806f00f209440028cfc803700643448115003a006c88387d720be16f200cc0010032007c00e8b190e1a1c2c31280792041006608a801f0032003432980411632094403c8021803e197400e401f8002007400c800d006a1a3c0d787070e1a2c6403380aa803b00640068035003a1a3c0d78b190002086200ec0010036045400c800d0082088c03c924b010d00660008115008212cc00e801908d6045411c801f12722124439881f1052174c3c8906b2106011461581f50436161c1b18719074a02ba00fc115003a006401087cf18560c9400f91df1ba1007e235801f0832174c3e78c2b0e320c9411c81f50b02) (ReplayFast.packedGroup 3 0x1040038bf700121a34206800da18a066a004c001074e4314333811500821adc2c49125064a0cec5e8822e800f00140038b71002a01e40008026800f00045054005800200145188011000e00240008075015500260008009022a010400d81d68013000408a804103ae013c0328222800f00040068011022a002400c804f000e088c08a8041003e013c317800701d20454020801f0d1a492c08e401f9632000408a804f000e09e200cc0010027001451840098002001400c88331461001600880050011002e072809100de3232004c00b003200240068013003e1972010c70d0e16408200fc06f004a015c0ff4013801a))) (q (ReplayFast.packedGroup 2 0x2408a8041009e000c0058b71002a003c08a8041009e00ac01b80030e1a06c400c856b00de0e9c8928b8b18ce0cec57f4019800204540278003044500360068114801f0454206800f20c20036386802e801300440028007081a1a3400681150082014c027800300961c3400e40078022001408a804f0006) (q (ReplayFast.packedGroup 1 0x440028007022a005c00080050022001c004800d16e200540078115009e000c00581bd0136008408a804f000601042b5400b800a00445b88015000e) (ReplayFast.packedGroup 0 0x6038c00080a70c4d000e05e80010026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35992 : (runProg 6 (evenMask 217) (s35992,get4 s35992 0) p35992).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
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
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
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
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6165 := (m.poolC false [6, 60] [15] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 60] [63] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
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
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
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
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h5 h9 h50 h57 h73 h89 h104 h122 h125 h127
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u3 := (R u5 (R u1 Z8 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u69 := (R u5 Z194 5)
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
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u112 (R u96 Z3300 96) 112) 127)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s35992 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z3589,(R Z7796 u125 125),(R u65 Z19 65)⟩,⟨Z924,Z5304,Z924,Z924⟩,⟨(R u96 Z1650 96),(R Z6855 u125 125),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2431 112),Z7354,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨(R u5 Z250 5),Z3863,(R u5 Z250 5),(R u5 Z250 5)⟩,⟨(R (R Z1093 u69 69) u81 81),Z6046,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨Z1859,Z6947,Z1859,Z1859⟩,⟨Z2679,(R Z7471 u122 122),Z2679,Z2679⟩⟩,⟨⟨Z501,Z4906,Z501,Z501⟩,⟨(R u32 Z1218 32),(R Z6338 u122 122),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2028 u104 104),Z7046,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R (R Z2892 u104 104) u128 128),Z7559,(R (R Z2892 u104 104) u128 128),(R (R Z2892 u104 104) u128 128)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5117,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨Z1466,Z6721,Z1466,Z1466⟩,⟨(R u48 Z2243 48),(R Z7167 u122 122),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7656,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3644,(R Z7817 u125 125),(R u65 Z116 65)⟩,⟨Z970,Z5413,Z970,Z970⟩,⟨Z1750,(R Z6878 u122 122),Z1750,Z1750⟩,⟨(R u112 Z2477 112),Z7381,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨(R Z296 u69 69),Z4396,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1128,Z6122,Z1128,Z1128⟩,⟨(R Z1923 u69 69),(R Z6968 u122 122),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R (R Z2757 u50 50) u53 53),Z7491,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4947,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z6418,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨Z2144,Z7080,Z2144,Z2144⟩,⟨Z2965,Z7576,Z2965,Z2965⟩⟩,⟨⟨Z707,Z5150,Z707,Z707⟩,⟨(R u32 Z1522 32),(R Z6763 u125 125),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2292,(R Z7224 u122 122),Z2292,Z2292⟩,⟨Z3412,(R Z7675 u122 122),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3722,(R Z7836 u125 125),(R (R Z163 u2 2) u3 3)⟩,⟨Z1001,Z5733,Z1001,Z1001⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6902,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2558 113),Z7405,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z336,Z4758,Z336,Z336⟩,⟨Z1147,Z6186,Z1147,Z1147⟩,⟨Z1968,(R Z6998 u122 122),Z1968,Z1968⟩,⟨Z2782,Z7522,Z2782,Z2782⟩⟩,⟨⟨Z565,Z5036,Z565,Z565⟩,⟨Z1380,Z6554,Z1380,Z1380⟩,⟨Z2184,Z7108,Z2184,Z2184⟩,⟨Z3086,Z7606,Z3086,Z3086⟩⟩,⟨⟨Z745,Z5201,Z745,Z745⟩,⟨(R u96 Z1560 96),Z6798,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R Z2342 u125 125),Z7270,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3452,(R Z7745 u122 122),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z190,Z3821,Z190,Z190⟩,⟨Z1031,Z5978,Z1031,Z1031⟩,⟨Z1817,Z6927,Z1817,Z1817⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7431 u122 122),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z379,Z4803,Z379,Z379⟩,⟨Z1188,Z6266,Z1188,Z1188⟩,⟨Z1994,Z7018,Z1994,Z1994⟩,⟨(R u127 Z2827 127),Z7541,(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨Z617,Z5075,Z617,Z617⟩,⟨Z1411,Z6646,Z1411,Z1411⟩,⟨Z2223,Z7146,Z2223,Z2223⟩,⟨Z3176,(R Z7627 u122 122),Z3176,Z3176⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5258,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u127 (R u96 Z1607 96) 127),Z6820,(R u127 (R u96 Z1607 96) 127),(R u127 (R u96 Z1607 96) 127)⟩,⟨(R u112 Z2377 112),(R Z7304 u122 122),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3505,(R Z7766 u122 122),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3616,(R Z7802 u125 125),(R u65 Z62 65)⟩,⟨(R Z931 u81 81),Z5342,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z6862 u125 125),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u127 (R u112 Z2435 112) 127),(R Z7361 u125 125),(R u127 (R u112 Z2435 112) 127),(R u127 (R u112 Z2435 112) 127)⟩⟩,⟨⟨Z262,Z3874,Z262,Z262⟩,⟨Z1102,Z6066,Z1102,Z1102⟩,⟨(R Z1866 u104 104),Z6952,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u113 Z2714 113),(R Z7476 u122 122),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z506 u73 73),Z4912,(R Z506 u73 73),(R Z506 u73 73)⟩,⟨(R u96 Z1235 96),Z6354,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2045 48),Z7053,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u57 (R u49 Z2904 49) 57),(R Z7563 u125 125),(R u57 (R u49 Z2904 49) 57),(R u57 (R u49 Z2904 49) 57)⟩⟩,⟨⟨Z676,Z5128,Z676,Z676⟩,⟨Z1486,(R Z6728 u122 122),Z1486,Z1486⟩,⟨(R u48 Z2260 48),(R Z7172 u125 125),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3333,Z7660,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3651,Z7823,(R u65 Z126 65)⟩,⟨(R Z983 u81 81),Z5511,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1754,(R Z6883 u125 125),Z1754,Z1754⟩,⟨(R u113 Z2506 113),(R Z7387 u125 125),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u5 Z302 5),Z4664,(R u5 Z302 5),(R u5 Z302 5)⟩,⟨Z1133,Z6142,Z1133,Z1133⟩,⟨Z1934,Z6973,Z1934,Z1934⟩,⟨Z2768,Z7499,Z2768,Z2768⟩⟩,⟨⟨Z546,Z4972,Z546,Z546⟩,⟨(R Z1330 u25 25),(R Z6438 u122 122),(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2153,Z7086,Z2153,Z2153⟩,⟨(R u57 Z3015 57),Z7591,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z719,Z5158,Z719,Z719⟩,⟨(R u32 Z1532 32),Z6777,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2311,Z7232,Z2311,Z2311⟩,⟨Z3420,Z7680,Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z173,Z3759,(R Z7846 u122 122),Z173⟩,⟨Z1017,Z5745,Z1017,Z1017⟩,⟨Z1797,Z6908,Z1797,Z1797⟩,⟨(R u113 Z2604 113),(R Z7410 u125 125),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z346,Z4771,Z346,Z346⟩,⟨Z1161,Z6206,Z1161,Z1161⟩,⟨(R Z1972 u104 104),Z7004,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2786,Z7527,Z2786,Z2786⟩⟩,⟨⟨Z588,Z5058,Z588,Z588⟩,⟨(R u89 Z1389 89),Z6574,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨(R Z2188 u122 122),Z7112,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R (R Z3100 u122 122) u128 128),(R Z7611 u125 125),(R (R Z3100 u122 122) u128 128),(R (R Z3100 u122 122) u128 128)⟩⟩,⟨⟨Z764,Z5217,Z764,Z764⟩,⟨(R u32 Z1575 32),(R Z6803 u122 122),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R Z2346 u125 125),(R Z7275 u122 122),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3460,(R Z7751 u122 122),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z195 1) 5),Z3829,(R u5 (R u1 Z195 1) 5),(R u5 (R u1 Z195 1) 5)⟩,⟨Z1038,Z5998,Z1038,Z1038⟩,⟨Z1821,Z6932,Z1821,Z1821⟩,⟨Z2666,(R Z7450 u122 122),Z2666,Z2666⟩⟩,⟨⟨(R Z403 u104 104),Z4828,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨Z1192,(R Z6282 u122 122),Z1192,Z1192⟩,⟨Z2015,(R Z7024 u122 122),Z2015,Z2015⟩,⟨Z2836,(R Z7545 u125 125),Z2836,Z2836⟩⟩,⟨⟨Z622,Z5083,Z622,Z622⟩,⟨(R u32 Z1431 32),(R Z6670 u125 125),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2229,Z7150,Z2229,Z2229⟩,⟨(R (R (R Z3205 u122 122) u125 125) u128 128),(R Z7632 u125 125),(R (R (R Z3205 u122 122) u125 125) u128 128),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5262,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1629 32),Z6824,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2387 112),Z7318,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3514,(R Z7773 u122 122),Z3514,Z3514⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3620,(R Z7809 u122 122),(R u65 Z66 65)⟩,⟨Z936,Z5363,Z936,Z936⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6867,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2457 48),(R Z7369 u125 125),(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z285,Z3878,Z285,Z285⟩,⟨Z1114,(R Z6090 u122 122),Z1114,Z1114⟩,⟨Z1871,Z6957,Z1871,Z1871⟩,⟨(R Z2731 u125 125),(R Z7482 u125 125),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R Z510 u73 73),Z4926,(R Z510 u73 73),(R Z510 u73 73)⟩,⟨(R u96 Z1242 96),Z6374,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u57 Z2086 57),(R Z7065 u122 122),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2949 57),Z7568,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z693,Z5139,Z693,Z693⟩,⟨Z1500,Z6736,Z1500,Z1500⟩,⟨(R u112 Z2274 112),Z7200,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3351,Z7665,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3680,(R Z7827 u122 122),(R u65 Z130 65)⟩,⟨(R Z988 u81 81),Z5618,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1759,Z6889,Z1759,Z1759⟩,⟨(R u113 Z2513 113),(R Z7394 u125 125),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z309,Z4741,Z309,Z309⟩,⟨Z1139,Z6162,Z1139,Z1139⟩,⟨Z1950,Z6977,Z1950,Z1950⟩,⟨Z2773,Z7504,Z2773,Z2773⟩⟩,⟨⟨Z556,Z4992,Z556,Z556⟩,⟨(R u89 Z1339 89),Z6458,(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨Z2164,Z7090,Z2164,Z2164⟩,⟨(R u127 Z3044 127),(R Z7596 u125 125),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨Z724,Z5178,Z724,Z724⟩,⟨(R u96 Z1546 96),Z6786,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2315,Z7249,Z2315,Z2315⟩,⟨Z3428,(R Z7684 u125 125),Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z179,Z3763,(R (R Z7850 u122 122) u125 125),Z179⟩,⟨Z1022,Z5883,Z1022,Z1022⟩,⟨Z1808,(R Z6914 u122 122),Z1808,Z1808⟩,⟨(R u113 Z2614 113),Z7418,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z350 u69 69),Z4778,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1175,(R Z6230 u125 125),Z1175,Z1175⟩,⟨Z1977,(R Z7008 u125 125),Z1977,Z1977⟩,⟨(R (R Z2810 u51 51) u53 53),Z7532,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z599,Z5062,Z599,Z599⟩,⟨(R u89 Z1397 89),Z6594,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2204,Z7130,Z2204,Z2204⟩,⟨(R u57 Z3112 57),(R Z7615 u122 122),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z771,Z5230,Z771,Z771⟩,⟨(R u96 Z1599 96),Z6808,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2352 48),(R Z7284 u122 122),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3491,Z7757,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z205 1) 5),Z3842,(R u5 (R u1 Z205 1) 5),(R u5 (R u1 Z205 1) 5)⟩,⟨Z1042,Z6014,Z1042,Z1042⟩,⟨Z1844,Z6938,Z1844,Z1844⟩,⟨Z2671,Z7454,Z2671,Z2671⟩⟩,⟨⟨Z471,Z4854,Z471,Z471⟩,⟨Z1196,Z6302,Z1196,Z1196⟩,⟨Z2019,Z7029,Z2019,Z2019⟩,⟨Z2865,(R Z7549 u122 122),Z2865,Z2865⟩⟩,⟨⟨(R u5 Z633 5),Z5095,(R u5 Z633 5),(R u5 Z633 5)⟩,⟨(R u96 Z1445 96),(R Z6710 u125 125),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2234,Z7154,Z2234,Z2234⟩,⟨(R u127 Z3255 127),Z7648,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5266,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R u32 Z1636 32),(R Z6828 u125 125),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2403 48),(R Z7331 u125 125),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3531,(R Z7779 u122 122),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z3637,Z7813,(R u65 Z70 65)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5377,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z6873 u125 125),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2471 48),(R Z7376 u125 125),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z292,Z4124,Z292,Z292⟩,⟨Z1124,Z6106,Z1124,Z1124⟩,⟨Z1911,Z6962,Z1911,Z1911⟩,⟨Z2750,(R Z7486 u122 122),Z2750,Z2750⟩⟩,⟨⟨Z522,Z4940,Z522,Z522⟩,⟨(R u89 Z1281 89),(R Z6398 u125 125),(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R (R Z2133 u73 73) u121 121),Z7072,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨(R u57 Z2956 57),Z7572,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z703,Z5144,Z703,Z703⟩,⟨(R Z1516 u125 125),(R Z6747 u125 125),(R Z1516 u125 125),(R Z1516 u125 125)⟩,⟨(R u112 Z2281 112),(R Z7214 u125 125),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3394,Z7671,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z159,Z3713,(R (R Z7831 u122 122) u125 125),Z159⟩,⟨Z992,Z5693,Z992,Z992⟩,⟨Z1763,Z6896,Z1763,Z1763⟩,⟨(R u113 Z2551 113),Z7399,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u5 Z316 5),Z4746,(R u5 Z316 5),(R u5 Z316 5)⟩,⟨Z1143,Z6170,Z1143,Z1143⟩,⟨Z1958,(R Z6981 u125 125),Z1958,Z1958⟩,⟨Z2778,Z7508,Z2778,Z2778⟩⟩,⟨⟨(R Z560 u73 73),Z5016,(R Z560 u73 73),(R Z560 u73 73)⟩,⟨(R Z1359 u122 122),(R Z6482 u122 122),(R Z1359 u122 122),(R Z1359 u122 122)⟩,⟨Z2171,Z7095,Z2171,Z2171⟩,⟨Z3054,(R Z7602 u122 122),Z3054,Z3054⟩⟩,⟨⟨Z738,Z5194,Z738,Z738⟩,⟨(R u96 Z1556 96),(R Z6792 u125 125),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2332,(R Z7256 u125 125),Z2332,Z2332⟩,⟨Z3436,Z7733,Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z185,Z3799,Z185,Z185⟩,⟨Z1027,Z5962,Z1027,Z1027⟩,⟨Z1812,Z6919,Z1812,Z1812⟩,⟨Z2626,Z7425,Z2626,Z2626⟩⟩,⟨⟨Z372,Z4785,Z372,Z372⟩,⟨Z1181,Z6246,Z1181,Z1181⟩,⟨Z1989,Z7014,Z1989,Z1989⟩,⟨Z2820,(R Z7536 u122 122),Z2820,Z2820⟩⟩,⟨⟨Z612,Z5067,Z612,Z612⟩,⟨(R u89 Z1401 89),(R Z6618 u122 122),(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2212,Z7138,Z2212,Z2212⟩,⟨Z3165,(R Z7620 u122 122),Z3165,Z3165⟩⟩,⟨⟨Z775,Z5242,Z775,Z775⟩,⟨(R u96 Z1603 96),(R Z6815 u122 122),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2363 48),(R Z7290 u122 122),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3498,(R Z7762 u125 125),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z212 1) 5),Z3859,(R u5 (R u1 Z212 1) 5),(R u5 (R u1 Z212 1) 5)⟩,⟨Z1077,Z6030,Z1077,Z1077⟩,⟨Z1852,(R Z6943 u122 122),Z1852,Z1852⟩,⟨Z2675,(R Z7460 u125 125),Z2675,Z2675⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4863,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨Z1200,Z6322,Z1200,Z1200⟩,⟨(R Z2024 u104 104),(R Z7033 u125 125),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2873,(R Z7554 u122 122),Z2873,Z2873⟩⟩,⟨⟨Z648,Z5104,Z648,Z648⟩,⟨(R u96 Z1452 96),Z6716,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2238,(R Z7160 u122 122),Z2238,Z2238⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z7652,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5280,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1645 96),(R Z6845 u122 122),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2410 48),Z7339,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3572,(R Z7786 u125 125),Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3613,Z7797,(R u65 Z23 65)⟩,⟨Z926,Z5305,Z926,Z926⟩,⟨(R u96 Z1652 96),Z6857,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2432 112),Z7355,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨(R u5 Z251 5),Z3864,(R u5 Z251 5),(R u5 Z251 5)⟩,⟨(R (R Z1094 u69 69) u81 81),Z6050,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨Z1860,Z6949,Z1860,Z1860⟩,⟨Z2680,Z7472,Z2680,Z2680⟩⟩,⟨⟨Z502,Z4908,Z502,Z502⟩,⟨(R u32 Z1221 32),Z6342,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2032 48),Z7047,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u57 (R u49 Z2895 49) 57),(R Z7560 u125 125),(R u57 (R u49 Z2895 49) 57),(R u57 (R u49 Z2895 49) 57)⟩⟩,⟨⟨(R Z667 u73 73),Z5120,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨Z1476,Z6722,Z1476,Z1476⟩,⟨(R u48 Z2249 48),(R Z7169 u125 125),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7657 u122 122),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3645,Z7818,(R u65 Z117 65)⟩,⟨Z971,Z5459,Z971,Z971⟩,⟨Z1751,Z6879,Z1751,Z1751⟩,⟨(R u112 Z2480 112),(R Z7382 u125 125),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨(R Z297 u69 69),Z4528,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1129,Z6130,Z1129,Z1129⟩,⟨Z1924,Z6969,Z1924,Z1924⟩,⟨(R (R Z2759 u50 50) u53 53),Z7493,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4957,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z6422,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨Z2145,(R Z7081 u125 125),Z2145,Z2145⟩,⟨(R Z2972 u50 50),(R Z7577 u125 125),(R Z2972 u50 50),(R Z2972 u50 50)⟩⟩,⟨⟨Z714,Z5151,Z714,Z714⟩,⟨(R u32 Z1523 32),Z6765,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2295,(R Z7226 u125 125),Z2295,Z2295⟩,⟨Z3413,Z7676,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3724,(R (R Z7841 u122 122) u125 125),(R (R Z164 u2 2) u3 3)⟩,⟨Z1005,Z5738,Z1005,Z1005⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6903,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R Z2574 u122 122),Z7407,(R Z2574 u122 122),(R Z2574 u122 122)⟩⟩,⟨⟨Z343,Z4761,Z343,Z343⟩,⟨Z1148,Z6194,Z1148,Z1148⟩,⟨Z1969,Z6999,Z1969,Z1969⟩,⟨Z2783,Z7524,Z2783,Z2783⟩⟩,⟨⟨Z567,Z5037,Z567,Z567⟩,⟨(R Z1381 u25 25),(R Z6558 u122 122),(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨(R Z2185 u122 122),Z7109,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3087,Z7608,Z3087,Z3087⟩⟩,⟨⟨Z748,Z5202,Z748,Z748⟩,⟨Z1572,Z6799,Z1572,Z1572⟩,⟨Z2343,(R Z7271 u125 125),Z2343,Z2343⟩,⟨Z3454,Z7746,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z191,Z3823,Z191,Z191⟩,⟨Z1034,Z5982,Z1034,Z1034⟩,⟨Z1818,(R Z6929 u122 122),Z1818,Z1818⟩,⟨(R (R Z2652 u50 50) u51 51),Z7432,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z380,Z4816,Z380,Z380⟩,⟨Z1189,Z6267,Z1189,Z1189⟩,⟨Z1996,(R Z7019 u122 122),Z1996,Z1996⟩,⟨(R u127 Z2828 127),Z7542,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z618,Z5077,Z618,Z618⟩,⟨(R u32 Z1419 32),(R Z6650 u125 125),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2226,Z7147,Z2226,Z2226⟩,⟨Z3181,(R Z7629 u125 125),Z3181,Z3181⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5259,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u127 (R u96 Z1608 96) 127),Z6821,(R u127 (R u96 Z1608 96) 127),(R u127 (R u96 Z1608 96) 127)⟩,⟨(R u112 Z2378 112),Z7305,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3506,(R (R Z7767 u122 122) u125 125),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3617,(R Z7805 u122 122),(R u65 Z63 65)⟩,⟨(R Z932 u81 81),Z5345,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6863,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2436 112),Z7362,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z263,Z3875,Z263,Z263⟩,⟨Z1105,Z6070,Z1105,Z1105⟩,⟨(R Z1867 u104 104),Z6953,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u113 Z2719 113),Z7477,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z507 u73 73),Z4915,(R Z507 u73 73),(R Z507 u73 73)⟩,⟨(R u96 Z1236 96),Z6362,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2048 48),Z7056,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u57 (R u49 Z2907 49) 57),(R Z7564 u122 122),(R u57 (R u49 Z2907 49) 57),(R u57 (R u49 Z2907 49) 57)⟩⟩,⟨⟨Z677,Z5132,Z677,Z677⟩,⟨(R Z1488 u25 25),(R Z6730 u125 125),(R Z1488 u25 25),(R Z1488 u25 25)⟩,⟨(R u48 Z2261 48),Z7188,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3335,Z7661,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3654,(R Z7824 u122 122),(R u65 Z127 65)⟩,⟨(R Z984 u81 81),Z5537,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1755,Z6886,Z1755,Z1755⟩,⟨(R u113 Z2507 113),(R Z7389 u122 122),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u5 Z303 5),Z4733,(R u5 Z303 5),(R u5 Z303 5)⟩,⟨Z1134,Z6143,Z1134,Z1134⟩,⟨Z1941,Z6974,Z1941,Z1941⟩,⟨Z2769,(R Z7500 u125 125),Z2769,Z2769⟩⟩,⟨⟨Z547,Z4977,Z547,Z547⟩,⟨(R u89 Z1335 89),Z6442,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2154,Z7087,Z2154,Z2154⟩,⟨(R u127 Z3031 127),Z7592,(R u127 Z3031 127),(R u127 Z3031 127)⟩⟩,⟨⟨Z720,Z5160,Z720,Z720⟩,⟨(R u32 Z1533 32),(R Z6778 u125 125),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2312,(R Z7235 u122 122),Z2312,Z2312⟩,⟨Z3422,(R Z7681 u125 125),Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z174,Z3760,(R (R Z7847 u122 122) u125 125),Z174⟩,⟨Z1018,Z5765,Z1018,Z1018⟩,⟨Z1798,Z6909,Z1798,Z1798⟩,⟨(R u113 Z2605 113),Z7414,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z347 u69 69),Z4773,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1164,Z6210,Z1164,Z1164⟩,⟨(R Z1973 u104 104),Z7005,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2787,(R Z7528 u122 122),Z2787,Z2787⟩⟩,⟨⟨Z590,Z5059,Z590,Z590⟩,⟨(R u89 Z1390 89),Z6578,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2189,(R Z7115 u122 122),Z2189,Z2189⟩,⟨(R (R Z3101 u122 122) u128 128),Z7612,(R (R Z3101 u122 122) u128 128),(R (R Z3101 u122 122) u128 128)⟩⟩,⟨⟨Z765,Z5224,Z765,Z765⟩,⟨(R u32 Z1577 32),Z6804,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R Z2347 u125 125),(R Z7277 u125 125),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3465,Z7752,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z199 1) 5),Z3830,(R u5 (R u1 Z199 1) 5),(R u5 (R u1 Z199 1) 5)⟩,⟨Z1039,Z6002,Z1039,Z1039⟩,⟨Z1822,Z6933,Z1822,Z1822⟩,⟨Z2668,Z7451,Z2668,Z2668⟩⟩,⟨⟨(R Z404 u104 104),Z4831,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨Z1193,(R Z6290 u125 125),Z1193,Z1193⟩,⟨Z2016,Z7025,Z2016,Z2016⟩,⟨Z2840,Z7546,Z2840,Z2840⟩⟩,⟨⟨(R u5 Z627 5),Z5086,(R u5 Z627 5),(R u5 Z627 5)⟩,⟨(R u32 Z1432 32),(R Z6678 u122 122),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2230,(R Z7151 u125 125),Z2230,Z2230⟩,⟨(R (R (R Z3206 u122 122) u125 125) u128 128),Z7643,(R (R (R Z3206 u122 122) u125 125) u128 128),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5263,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1631 32),Z6825,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2388 112),(R Z7319 u125 125),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3521,Z7774,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3632,Z7810,(R u65 Z67 65)⟩,⟨Z941,Z5368,Z941,Z941⟩,⟨Z1712,(R Z6868 u125 125),Z1712,Z1712⟩,⟨(R u48 Z2458 48),Z7371,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z286,Z3879,Z286,Z286⟩,⟨Z1119,Z6094,Z1119,Z1119⟩,⟨Z1899,(R Z6958 u125 125),Z1899,Z1899⟩,⟨Z2734,(R Z7483 u122 122),Z2734,Z2734⟩⟩,⟨⟨Z512,Z4927,Z512,Z512⟩,⟨(R u96 Z1244 96),Z6378,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z7067 u125 125),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u57 Z2950 57),Z7569,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z695,Z5140,Z695,Z695⟩,⟨(R u89 Z1503 89),Z6740,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u112 Z2275 112),(R Z7201 u125 125),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3352,(R Z7666 u125 125),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z139,Z3699,Z7828,Z139⟩,⟨Z989,Z5636,Z989,Z989⟩,⟨Z1760,Z6893,Z1760,Z1760⟩,⟨(R u113 Z2516 113),(R Z7395 u122 122),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z310,Z4742,Z310,Z310⟩,⟨Z1140,(R Z6165 u125 125),Z1140,Z1140⟩,⟨Z1955,Z6978,Z1955,Z1955⟩,⟨Z2774,Z7505,Z2774,Z2774⟩⟩,⟨⟨Z557,Z5007,Z557,Z557⟩,⟨(R u89 Z1341 89),Z6462,(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨Z2166,(R Z7092 u122 122),Z2166,Z2166⟩,⟨Z3045,Z7597,Z3045,Z3045⟩⟩,⟨⟨Z735,Z5183,Z735,Z735⟩,⟨(R u96 Z1547 96),Z6787,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2326,Z7250,Z2326,Z2326⟩,⟨Z3430,(R Z7685 u122 122),Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z180,Z3764,(R Z7851 u125 125),Z180⟩,⟨Z1023,(R Z5943 u122 122),Z1023,Z1023⟩,⟨Z1809,(R Z6916 u125 125),Z1809,Z1809⟩,⟨(R u113 Z2615 113),(R Z7420 u122 122),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z352 u69 69),Z4779,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1177,Z6234,Z1177,Z1177⟩,⟨Z1978,Z7009,Z1978,Z1978⟩,⟨(R (R (R Z2813 u51 51) u53 53) u63 63),Z7533,(R (R (R Z2813 u51 51) u53 53) u63 63),(R (R (R Z2813 u51 51) u53 53) u63 63)⟩⟩,⟨⟨Z600,Z5063,Z600,Z600⟩,⟨(R u89 Z1398 89),(R Z6598 u125 125),(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨Z2205,(R Z7134 u122 122),Z2205,Z2205⟩,⟨Z3115,Z7616,Z3115,Z3115⟩⟩,⟨⟨Z772,Z5236,Z772,Z772⟩,⟨(R u96 Z1600 96),Z6810,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2359 48),(R Z7286 u125 125),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3493,(R Z7758 u125 125),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z206 1) 5),Z3847,(R u5 (R u1 Z206 1) 5),(R u5 (R u1 Z206 1) 5)⟩,⟨(R u5 Z1045 5),(R Z6018 u122 122),(R u5 Z1045 5),(R u5 Z1045 5)⟩,⟨Z1846,Z6939,Z1846,Z1846⟩,⟨Z2672,Z7455,Z2672,Z2672⟩⟩,⟨⟨Z472,Z4859,Z472,Z472⟩,⟨Z1197,Z6310,Z1197,Z1197⟩,⟨Z2021,(R Z7030 u125 125),Z2021,Z2021⟩,⟨Z2866,Z7550,Z2866,Z2866⟩⟩,⟨⟨Z634,Z5097,Z634,Z634⟩,⟨(R u96 Z1446 96),Z6713,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2235,(R Z7155 u122 122),Z2235,Z2235⟩,⟨(R u127 Z3257 127),(R Z7649 u122 122),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5269,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u32 Z1642 32),Z6840,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2405 48),Z7334,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3533,Z7780,Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3639,(R Z7814 u125 125),(R u65 Z71 65)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5378,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z6875 u122 122),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2472 112),Z7378,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z293,Z4212,Z293,Z293⟩,⟨Z1125,Z6110,Z1125,Z1125⟩,⟨(R Z1919 u69 69),Z6963,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2754,(R (R Z7487 u122 122) u125 125),Z2754,Z2754⟩⟩,⟨⟨Z531,Z4942,Z531,Z531⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z6402,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R (R Z2134 u73 73) u121 121),Z7075,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨Z2958,Z7573,Z2958,Z2958⟩⟩,⟨⟨Z704,Z5145,Z704,Z704⟩,⟨Z1519,Z6752,Z1519,Z1519⟩,⟨(R u112 Z2285 112),Z7217,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3395,(R Z7672 u125 125),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z160,Z3715,(R Z7832 u125 125),Z160⟩,⟨Z993,Z5712,Z993,Z993⟩,⟨Z1765,(R Z6898 u122 122),Z1765,Z1765⟩,⟨(R u113 Z2552 113),Z7401,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z331,Z4751,Z331,Z331⟩,⟨Z1144,Z6174,Z1144,Z1144⟩,⟨Z1959,Z6992,Z1959,Z1959⟩,⟨Z2779,(R Z7509 u122 122),Z2779,Z2779⟩⟩,⟨⟨(R Z561 u73 73),Z5019,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨Z1360,(R Z6490 u125 125),Z1360,Z1360⟩,⟨Z2177,Z7100,Z2177,Z2177⟩,⟨Z3075,Z7603,Z3075,Z3075⟩⟩,⟨⟨Z739,Z5196,Z739,Z739⟩,⟨(R u96 Z1557 96),Z6794,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2334,(R Z7262 u122 122),Z2334,Z2334⟩,⟨Z3437,Z7734,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z186,Z3800,Z186,Z186⟩,⟨Z1028,Z5966,Z1028,Z1028⟩,⟨Z1813,Z6922,Z1813,Z1813⟩,⟨Z2628,Z7427,Z2628,Z2628⟩⟩,⟨⟨Z374,Z4789,Z374,Z374⟩,⟨Z1185,Z6254,Z1185,Z1185⟩,⟨Z1990,(R Z7015 u125 125),Z1990,Z1990⟩,⟨(R u127 Z2821 127),Z7537,(R u127 Z2821 127),(R u127 Z2821 127)⟩⟩,⟨⟨Z613,Z5068,Z613,Z613⟩,⟨(R u89 Z1402 89),(R Z6626 u125 125),(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨Z2217,(R Z7142 u122 122),Z2217,Z2217⟩,⟨Z3166,(R Z7622 u125 125),Z3166,Z3166⟩⟩,⟨⟨Z777,Z5247,Z777,Z777⟩,⟨(R u96 Z1604 96),Z6816,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2364 48),(R (R Z7291 u122 122) u125 125),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3500,(R Z7763 u122 122),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z213 1) 5),Z3860,(R u5 (R u1 Z213 1) 5),(R u5 (R u1 Z213 1) 5)⟩,⟨Z1083,Z6034,Z1083,Z1083⟩,⟨Z1853,Z6944,Z1853,Z1853⟩,⟨Z2676,(R Z7465 u122 122),Z2676,Z2676⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4866,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1203 32),Z6326,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z2025 u104 104),(R Z7034 u122 122),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R (R Z2887 u104 104) u128 128),Z7555,(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩,⟨⟨Z654,Z5105,Z654,Z654⟩,⟨(R u96 Z1456 96),Z6717,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2239,(R Z7162 u125 125),Z2239,Z2239⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z7653,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨Z920,Z5287,Z920,Z920⟩,⟨(R u96 Z1646 96),Z6846,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2428 112),(R Z7340 u122 122),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3577,(R Z7788 u122 122),Z3577,Z3577⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z3614,(R Z7800 u122 122),(R u65 Z27 65)⟩,⟨Z927,Z5317,Z927,Z927⟩,⟨(R u96 Z1653 96),(R Z6860 u122 122),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u127 (R u112 Z2433 112) 127),(R Z7359 u122 122),(R u127 (R u112 Z2433 112) 127),(R u127 (R u112 Z2433 112) 127)⟩⟩,⟨⟨(R u5 Z256 5),Z3866,(R u5 Z256 5),(R u5 Z256 5)⟩,⟨Z1095,Z6054,Z1095,Z1095⟩,⟨Z1864,Z6950,Z1864,Z1864⟩,⟨(R u113 Z2708 113),(R Z7473 u125 125),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z503,Z4910,Z503,Z503⟩,⟨(R u96 Z1229 96),(R Z6346 u125 125),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2035 48),(R Z7050 u122 122),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u57 (R u49 Z2898 49) 57),(R Z7561 u122 122),(R u57 (R u49 Z2898 49) 57),(R u57 (R u49 Z2898 49) 57)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5125,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨Z1480,Z6724,Z1480,Z1480⟩,⟨(R u48 Z2254 48),(R Z7170 u122 122),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3318,Z7658,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3647,(R Z7820 u122 122),(R u65 Z118 65)⟩,⟨Z979,Z5464,Z979,Z979⟩,⟨Z1752,(R Z6881 u122 122),Z1752,Z1752⟩,⟨(R u112 Z2483 112),(R Z7385 u122 122),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R Z298 u69 69),Z4536,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1130,Z6134,Z1130,Z1130⟩,⟨Z1930,(R Z6970 u125 125),Z1930,Z1930⟩,⟨Z2763,Z7494,Z2763,Z2763⟩⟩,⟨⟨Z543,Z4969,Z543,Z543⟩,⟨Z1307,Z6426,Z1307,Z1307⟩,⟨Z2146,Z7083,Z2146,Z2146⟩,⟨Z2999,Z7589,Z2999,Z2999⟩⟩,⟨⟨Z715,Z5152,Z715,Z715⟩,⟨(R u32 Z1530 32),Z6771,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2305,Z7229,Z2305,Z2305⟩,⟨Z3417,(R Z7677 u125 125),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3756,(R Z7842 u125 125),(R (R Z165 u2 2) u3 3)⟩,⟨Z1015,Z5743,Z1015,Z1015⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6904,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2602 113),(R Z7408 u122 122),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z344,Z4763,Z344,Z344⟩,⟨Z1159,Z6198,Z1159,Z1159⟩,⟨Z1970,(R Z7000 u125 125),Z1970,Z1970⟩,⟨Z2784,Z7525,Z2784,Z2784⟩⟩,⟨⟨Z569,Z5042,Z569,Z569⟩,⟨(R Z1383 u25 25),(R Z6566 u125 125),(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨(R Z2186 u122 122),Z7110,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3088,(R Z7609 u122 122),Z3088,Z3088⟩⟩,⟨⟨Z761,Z5203,Z761,Z761⟩,⟨(R u32 Z1573 32),Z6800,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R Z2344 u125 125),Z7273,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3455,(R Z7747 u125 125),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z192,Z3824,Z192,Z192⟩,⟨Z1036,Z5990,Z1036,Z1036⟩,⟨Z1819,Z6930,Z1819,Z1819⟩,⟨Z2660,(R Z7433 u125 125),Z2660,Z2660⟩⟩,⟨⟨Z382,Z4818,Z382,Z382⟩,⟨Z1190,Z6274,Z1190,Z1190⟩,⟨Z2002,Z7020,Z2002,Z2002⟩,⟨(R u127 Z2830 127),(R Z7543 u122 122),(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨(R u5 Z620 5),Z5078,(R u5 Z620 5),(R u5 Z620 5)⟩,⟨(R u32 Z1425 32),Z6654,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2227,Z7148,Z2227,Z2227⟩,⟨Z3182,(R Z7630 u122 122),Z3182,Z3182⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5260,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1627 32),Z6822,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2385 112),(R Z7306 u125 125),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3510,(R Z7768 u125 125),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3618,Z7806,(R u65 Z64 65)⟩,⟨(R Z933 u81 81),Z5353,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6865,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 (R u112 Z2437 112) 127),Z7363,(R u127 (R u112 Z2437 112) 127),(R u127 (R u112 Z2437 112) 127)⟩⟩,⟨⟨Z267,Z3876,Z267,Z267⟩,⟨Z1108,Z6074,Z1108,Z1108⟩,⟨(R Z1869 u104 104),Z6955,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u113 Z2720 113),(R Z7478 u125 125),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z508 u73 73),Z4916,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u96 Z1238 96),Z6366,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2050 48),Z7060,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u57 (R u49 Z2910 49) 57),(R (R Z7565 u122 122) u125 125),(R u57 (R u49 Z2910 49) 57),(R u57 (R u49 Z2910 49) 57)⟩⟩,⟨⟨Z679,Z5133,Z679,Z679⟩,⟨(R u89 Z1497 89),Z6733,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u112 Z2269 112),Z7196,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3337,Z7663,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3675,Z7825,(R u65 Z128 65)⟩,⟨(R Z985 u81 81),Z5603,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1757,Z6887,Z1757,Z1757⟩,⟨(R u113 Z2509 113),(R Z7392 u122 122),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u5 Z304 5),Z4734,(R u5 Z304 5),(R u5 Z304 5)⟩,⟨Z1137,Z6146,Z1137,Z1137⟩,⟨Z1943,Z6975,Z1943,Z1943⟩,⟨Z2770,Z7502,Z2770,Z2770⟩⟩,⟨⟨Z548,Z4981,Z548,Z548⟩,⟨(R u89 Z1336 89),(R Z6446 u125 125),(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨Z2156,Z7088,Z2156,Z2156⟩,⟨(R u127 Z3032 127),(R Z7594 u122 122),(R u127 Z3032 127),(R u127 Z3032 127)⟩⟩,⟨⟨Z721,Z5167,Z721,Z721⟩,⟨(R u32 Z1534 32),Z6779,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2313,Z7236,Z2313,Z2313⟩,⟨Z3424,(R Z7682 u122 122),Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z175,Z3761,(R Z7848 u125 125),Z175⟩,⟨Z1019,Z5875,Z1019,Z1019⟩,⟨Z1799,Z6910,Z1799,Z1799⟩,⟨(R u113 Z2612 113),Z7415,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z348 u69 69),Z4774,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1166,Z6214,Z1166,Z1166⟩,⟨(R Z1974 u104 104),(R Z7006 u122 122),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2797,Z7529,Z2797,Z2797⟩⟩,⟨⟨Z591,Z5060,Z591,Z591⟩,⟨Z1394,Z6586,Z1394,Z1394⟩,⟨Z2198,Z7116,Z2198,Z2198⟩,⟨(R Z3103 u128 128),Z7613,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z767,Z5225,Z767,Z767⟩,⟨(R u32 Z1578 32),(R Z6805 u125 125),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2350 48),(R Z7280 u122 122),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3488,(R Z7753 u125 125),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z200 1) 5),Z3831,(R u5 (R u1 Z200 1) 5),(R u5 (R u1 Z200 1) 5)⟩,⟨Z1040,Z6006,Z1040,Z1040⟩,⟨Z1828,Z6934,Z1828,Z1828⟩,⟨Z2669,(R Z7452 u125 125),Z2669,Z2669⟩⟩,⟨⟨(R Z405 u104 104),Z4839,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z1194,Z6294,Z1194,Z1194⟩,⟨Z2017,(R Z7026 u125 125),Z2017,Z2017⟩,⟨Z2841,Z7547,Z2841,Z2841⟩⟩,⟨⟨Z628,Z5091,Z628,Z628⟩,⟨(R u96 Z1440 96),(R Z6686 u125 125),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2231,Z7152,Z2231,Z2231⟩,⟨(R (R (R Z3207 u122 122) u125 125) u128 128),Z7644,(R (R (R Z3207 u122 122) u125 125) u128 128),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩⟩,⟨⟨Z883,Z5264,Z883,Z883⟩,⟨(R u32 Z1632 32),(R Z6826 u122 122),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2389 112),Z7324,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3524,(R Z7775 u125 125),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3633,(R Z7811 u125 125),(R u65 Z68 65)⟩,⟨(R (R Z957 u3 3) u17 17),Z5375,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1723,Z6869,Z1723,Z1723⟩,⟨(R u48 Z2462 48),(R Z7374 u122 122),(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z289,Z3881,Z289,Z289⟩,⟨Z1121,(R Z6098 u125 125),Z1121,Z1121⟩,⟨Z1900,Z6959,Z1900,Z1900⟩,⟨Z2748,Z7484,Z2748,Z2748⟩⟩,⟨⟨Z518,Z4932,Z518,Z518⟩,⟨(R u96 Z1245 96),Z6386,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2110,Z7068,Z2110,Z2110⟩,⟨(R u57 Z2952 57),Z7570,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z697,Z5142,Z697,Z697⟩,⟨(R u89 Z1504 89),Z6741,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u112 Z2279 112),Z7211,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3357,Z7667,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z141,Z3703,(R Z7829 u125 125),Z141⟩,⟨Z990,Z5638,Z990,Z990⟩,⟨Z1761,Z6894,Z1761,Z1761⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R Z7396 u122 122) u125 125),(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩⟩,⟨⟨(R u5 Z314 5),Z4744,(R u5 Z314 5),(R u5 Z314 5)⟩,⟨Z1141,(R Z6166 u125 125),Z1141,Z1141⟩,⟨Z1956,(R Z6979 u122 122),Z1956,Z1956⟩,⟨Z2775,Z7506,Z2775,Z2775⟩⟩,⟨⟨Z558,Z5014,Z558,Z558⟩,⟨Z1347,Z6466,Z1347,Z1347⟩,⟨Z2167,Z7093,Z2167,Z2167⟩,⟨(R Z3049 u121 121),Z7598,(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨Z736,Z5184,Z736,Z736⟩,⟨(R u96 Z1548 96),(R Z6790 u122 122),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2328,(R Z7254 u122 122),Z2328,Z2328⟩,⟨Z3433,(R (R Z7686 u122 122) u125 125),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z182,Z3793,(R (R Z7852 u122 122) u125 125),Z182⟩,⟨Z1024,Z5954,Z1024,Z1024⟩,⟨Z1810,Z6917,Z1810,Z1810⟩,⟨(R u113 Z2616 113),Z7421,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z353,Z4780,Z353,Z353⟩,⟨Z1178,Z6238,Z1178,Z1178⟩,⟨Z1983,Z7010,Z1983,Z1983⟩,⟨(R u127 Z2815 127),Z7534,(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨Z605,Z5064,Z605,Z605⟩,⟨(R u89 Z1399 89),Z6602,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2207,(R Z7136 u125 125),Z2207,Z2207⟩,⟨Z3163,(R Z7617 u125 125),Z3163,Z3163⟩⟩,⟨⟨Z773,Z5237,Z773,Z773⟩,⟨(R u96 Z1601 96),Z6811,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2361 48),(R Z7287 u122 122),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3495,(R Z7760 u122 122),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z207 1) 5),Z3854,(R u5 (R u1 Z207 1) 5),(R u5 (R u1 Z207 1) 5)⟩,⟨(R (R Z1064 u17 17) u53 53),Z6022,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1847,Z6940,Z1847,Z1847⟩,⟨Z2673,(R Z7458 u122 122),Z2673,Z2673⟩⟩,⟨⟨Z475,Z4861,Z475,Z475⟩,⟨Z1198,Z6314,Z1198,Z1198⟩,⟨Z2022,(R Z7031 u122 122),Z2022,Z2022⟩,⟨Z2867,(R Z7551 u125 125),Z2867,Z2867⟩⟩,⟨⟨(R u5 Z638 5),Z5100,(R u5 Z638 5),(R u5 Z638 5)⟩,⟨(R u96 Z1450 96),Z6714,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2236,Z7156,Z2236,Z2236⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z7650,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5271,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1643 96),Z6841,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2406 48),Z7335,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3534,(R Z7781 u125 125),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨Z87,Z3641,(R Z7815 u122 122),Z87⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5380,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6876,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2473 112),Z7379,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨(R Z294 u69 69),Z4344,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1126,Z6114,Z1126,Z1126⟩,⟨(R Z1920 u69 69),Z6964,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z7488 u125 125),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4945,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z6410,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨(R (R Z2135 u73 73) u121 121),Z7077,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨Z2959,Z7574,Z2959,Z2959⟩⟩,⟨⟨Z705,Z5146,Z705,Z705⟩,⟨(R u32 Z1520 32),Z6756,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2286 112),Z7219,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3397,Z7673,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z161,Z3716,(R Z7834 u122 122),Z161⟩,⟨Z995,Z5720,Z995,Z995⟩,⟨Z1770,Z6899,Z1770,Z1770⟩,⟨(R u113 Z2554 113),Z7402,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z333,Z4752,Z333,Z333⟩,⟨Z1145,Z6178,Z1145,Z1145⟩,⟨Z1960,Z6993,Z1960,Z1960⟩,⟨Z2780,Z7510,Z2780,Z2780⟩⟩,⟨⟨(R Z562 u73 73),Z5022,(R Z562 u73 73),(R Z562 u73 73)⟩,⟨Z1368,Z6534,Z1368,Z1368⟩,⟨Z2180,(R Z7104 u122 122),Z2180,Z2180⟩,⟨Z3077,(R Z7604 u125 125),Z3077,Z3077⟩⟩,⟨⟨Z740,Z5197,Z740,Z740⟩,⟨(R u96 Z1558 96),Z6796,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2336,(R Z7264 u125 125),Z2336,Z2336⟩,⟨Z3439,(R Z7738 u122 122),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z188,Z3813,Z188,Z188⟩,⟨Z1029,Z5970,Z1029,Z1029⟩,⟨Z1814,Z6923,Z1814,Z1814⟩,⟨Z2645,Z7428,Z2645,Z2645⟩⟩,⟨⟨Z377,Z4792,Z377,Z377⟩,⟨Z1186,Z6258,Z1186,Z1186⟩,⟨Z1992,Z7016,Z1992,Z1992⟩,⟨(R u127 Z2822 127),(R Z7538 u125 125),(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩,⟨⟨Z614,Z5069,Z614,Z614⟩,⟨Z1403,(R Z6642 u122 122),Z1403,Z1403⟩,⟨Z2218,(R Z7144 u125 125),Z2218,Z2218⟩,⟨Z3167,(R Z7624 u122 122),Z3167,Z3167⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5248,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u127 (R u96 Z1605 96) 127),(R Z6817 u125 125),(R u127 (R u96 Z1605 96) 127),(R u127 (R u96 Z1605 96) 127)⟩,⟨(R u112 Z2375 112),(R Z7292 u125 125),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3501,Z7764,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z247,Z3861,Z247,Z247⟩,⟨(R (R Z1089 u69 69) u81 81),Z6038,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨Z1854,(R Z6945 u125 125),Z1854,Z1854⟩,⟨Z2677,(R Z7467 u125 125),Z2677,Z2677⟩⟩,⟨⟨Z497,Z4904,Z497,Z497⟩,⟨(R u32 Z1209 32),Z6330,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z2026 u104 104),(R (R Z7035 u122 122) u125 125),(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R (R Z2890 u104 104) u128 128),(R Z7556 u125 125),(R (R Z2890 u104 104) u128 128),(R (R Z2890 u104 104) u128 128)⟩⟩,⟨⟨Z660,Z5110,Z660,Z660⟩,⟨(R u96 Z1457 96),Z6718,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2240,(R Z7164 u122 122),Z2240,Z2240⟩,⟨(R (R u127 Z3262 127) u128 128),Z7654,(R (R u127 Z3262 127) u128 128),(R (R u127 Z3262 127) u128 128)⟩⟩,⟨⟨Z922,Z5298,Z922,Z922⟩,⟨(R u96 Z1648 96),(R Z6847 u125 125),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2429 112),Z7341,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3578,(R Z7794 u122 122),Z3578,Z3578⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),Z3615,Z7801,(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81)⟩,⟨(R Z930 u81 81),Z5333,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u96 Z1655 96),Z6861,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2434 112),Z7360,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z261,Z3868,Z261,Z261⟩,⟨Z1101,Z6062,Z1101,Z1101⟩,⟨(R Z1865 u104 104),Z6951,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u113 Z2713 113),Z7474,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z504,Z4911,Z504,Z504⟩,⟨(R u96 Z1232 96),Z6350,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2039 48),(R Z7052 u125 125),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u57 (R u49 Z2901 49) 57),Z7562,(R u57 (R u49 Z2901 49) 57),(R u57 (R u49 Z2901 49) 57)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5127,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨Z1482,Z6726,Z1482,Z1482⟩,⟨(R u48 Z2255 48),(R (R Z7171 u122 122) u125 125),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3328,(R Z7659 u125 125),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3649,(R Z7822 u125 125),(R u65 Z125 65)⟩,⟨Z980,Z5488,Z980,Z980⟩,⟨Z1753,(R (R Z6882 u122 122) u125 125),Z1753,Z1753⟩,⟨(R (R u112 (R Z2487 u104 104) 112) u128 128),Z7386,(R (R u112 (R Z2487 u104 104) 112) u128 128),(R (R u112 (R Z2487 u104 104) 112) u128 128)⟩⟩,⟨⟨Z300,Z4656,Z300,Z300⟩,⟨Z1131,Z6138,Z1131,Z1131⟩,⟨Z1931,Z6972,Z1931,Z1931⟩,⟨Z2764,(R Z7498 u122 122),Z2764,Z2764⟩⟩,⟨⟨Z544,Z4971,Z544,Z544⟩,⟨Z1327,Z6430,Z1327,Z1327⟩,⟨Z2150,Z7085,Z2150,Z2150⟩,⟨Z3009,Z7590,Z3009,Z3009⟩⟩,⟨⟨Z716,Z5154,Z716,Z716⟩,⟨(R u32 Z1531 32),(R Z6776 u122 122),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2310,Z7231,Z2310,Z2310⟩,⟨Z3418,(R Z7679 u122 122),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z172,Z3758,(R Z7845 u125 125),Z172⟩,⟨Z1016,Z5744,Z1016,Z1016⟩,⟨Z1796,Z6907,Z1796,Z1796⟩,⟨(R u113 Z2603 113),Z7409,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z345,Z4768,Z345,Z345⟩,⟨Z1160,Z6202,Z1160,Z1160⟩,⟨(R Z1971 u104 104),Z7002,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2785,Z7526,Z2785,Z2785⟩⟩,⟨⟨Z573,Z5057,Z573,Z573⟩,⟨(R u89 Z1388 89),Z6570,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R Z2187 u122 122),Z7111,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3098,Z7610,Z3098,Z3098⟩⟩,⟨⟨Z763,Z5211,Z763,Z763⟩,⟨(R u32 Z1574 32),Z6802,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R Z2345 u125 125),Z7274,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3456,Z7750,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z193,Z3827,Z193,Z193⟩,⟨Z1037,Z5994,Z1037,Z1037⟩,⟨Z1820,(R Z6931 u125 125),Z1820,Z1820⟩,⟨Z2664,Z7444,Z2664,Z2664⟩⟩,⟨⟨Z391,Z4819,Z391,Z391⟩,⟨Z1191,Z6278,Z1191,Z1191⟩,⟨Z2014,(R Z7021 u125 125),Z2014,Z2014⟩,⟨(R u127 Z2833 127),Z7544,(R u127 Z2833 127),(R u127 Z2833 127)⟩⟩,⟨⟨Z621,Z5081,Z621,Z621⟩,⟨(R u32 Z1430 32),(R Z6662 u122 122),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2228,(R Z7149 u122 122),Z2228,Z2228⟩,⟨Z3184,(R (R Z7631 u122 122) u125 125),Z3184,Z3184⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5261,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1628 32),Z6823,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2386 112),Z7316,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3512,Z7769,Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3619,(R Z7807 u125 125),(R u65 Z65 65)⟩,⟨(R Z934 u81 81),Z5357,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6866 u122 122),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2456 48),(R Z7367 u122 122),(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z284,Z3877,Z284,Z284⟩,⟨Z1113,Z6078,Z1113,Z1113⟩,⟨(R Z1870 u104 104),(R Z6956 u122 122),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u113 Z2726 113),(R Z7480 u122 122),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z509 u73 73),Z4921,(R Z509 u73 73),(R Z509 u73 73)⟩,⟨(R u96 Z1241 96),Z6370,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2083,Z7061,Z2083,Z2083⟩,⟨(R u57 Z2947 57),(R Z7566 u125 125),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z692,Z5138,Z692,Z692⟩,⟨(R u89 Z1498 89),Z6734,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u112 Z2273 112),(R Z7199 u122 122),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3339,(R Z7664 u122 122),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3677,(R Z7826 u125 125),(R u65 Z129 65)⟩,⟨(R Z986 u81 81),Z5610,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1758,Z6888,Z1758,Z1758⟩,⟨(R u113 Z2511 113),Z7393,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z308,Z4740,Z308,Z308⟩,⟨Z1138,(R Z6158 u122 122),Z1138,Z1138⟩,⟨Z1948,Z6976,Z1948,Z1948⟩,⟨Z2772,Z7503,Z2772,Z2772⟩⟩,⟨⟨Z555,Z4989,Z555,Z555⟩,⟨(R u89 Z1338 89),Z6454,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2159,Z7089,Z2159,Z2159⟩,⟨Z3035,Z7595,Z3035,Z3035⟩⟩,⟨⟨Z723,Z5173,Z723,Z723⟩,⟨(R u32 Z1535 32),Z6784,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2314,(R Z7237 u125 125),Z2314,Z2314⟩,⟨Z3427,Z7683,Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z176,Z3762,(R Z7849 u122 122),Z176⟩,⟨Z1021,Z5879,Z1021,Z1021⟩,⟨Z1800,Z6912,Z1800,Z1800⟩,⟨(R u113 Z2613 113),Z7416,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z349 u69 69),Z4776,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1167,Z6218,Z1167,Z1167⟩,⟨(R Z1976 u104 104),Z7007,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R (R Z2809 u51 51) u53 53) u63 63),(R Z7530 u125 125),(R (R (R Z2809 u51 51) u53 53) u63 63),(R (R (R Z2809 u51 51) u53 53) u63 63)⟩⟩,⟨⟨Z593,Z5061,Z593,Z593⟩,⟨Z1395,(R Z6590 u122 122),Z1395,Z1395⟩,⟨Z2203,(R Z7117 u125 125),Z2203,Z2203⟩,⟨(R (R Z3104 u122 122) u128 128),Z7614,(R (R Z3104 u122 122) u128 128),(R (R Z3104 u122 122) u128 128)⟩⟩,⟨⟨Z768,Z5228,Z768,Z768⟩,⟨(R u32 Z1580 32),Z6806,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2351 48),(R Z7282 u125 125),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3489,(R Z7756 u122 122),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z201 1) 5),Z3832,(R u5 (R u1 Z201 1) 5),(R u5 (R u1 Z201 1) 5)⟩,⟨Z1041,Z6010,Z1041,Z1041⟩,⟨Z1834,Z6936,Z1834,Z1834⟩,⟨Z2670,Z7453,Z2670,Z2670⟩⟩,⟨⟨Z459,Z4849,Z459,Z459⟩,⟨Z1195,Z6298,Z1195,Z1195⟩,⟨Z2018,(R Z7028 u122 122),Z2018,Z2018⟩,⟨Z2864,Z7548,Z2864,Z2864⟩⟩,⟨⟨(R u5 Z632 5),Z5092,(R u5 Z632 5),(R u5 Z632 5)⟩,⟨(R u96 Z1444 96),(R (R Z6706 u122 122) u125 125),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2232,Z7153,Z2232,Z2232⟩,⟨(R (R Z3208 u125 125) u128 128),Z7646,(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨Z894,Z5265,Z894,Z894⟩,⟨(R u32 Z1633 32),Z6827,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2402 48),(R Z7329 u122 122),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3528,Z7778,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z3635,(R Z7812 u122 122),(R u65 Z69 65)⟩,⟨(R (R Z958 u17 17) u51 51),Z5376,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R (R Z1734 u2 2) u33 33),(R Z6871 u122 122),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u48 Z2465 48),Z7375,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z291,Z4096,Z291,Z291⟩,⟨Z1122,Z6102,Z1122,Z1122⟩,⟨Z1905,Z6961,Z1905,Z1905⟩,⟨Z2749,(R Z7485 u125 125),Z2749,Z2749⟩⟩,⟨⟨Z519,Z4939,Z519,Z519⟩,⟨(R u96 Z1247 96),(R Z6390 u122 122),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2130 u121 121),Z7070,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨(R u57 Z2953 57),Z7571,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z702,Z5143,Z702,Z702⟩,⟨(R u89 Z1509 89),(R Z6745 u122 122),(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨(R u112 Z2280 112),Z7213,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3359,(R Z7670 u122 122),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z158,Z3710,(R Z7830 u122 122),Z158⟩,⟨Z991,Z5658,Z991,Z991⟩,⟨Z1762,Z6895,Z1762,Z1762⟩,⟨(R u113 Z2549 113),(R Z7397 u125 125),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u5 Z315 5),Z4745,(R u5 Z315 5),(R u5 Z315 5)⟩,⟨Z1142,(R Z6167 u125 125),Z1142,Z1142⟩,⟨Z1957,Z6980,Z1957,Z1957⟩,⟨Z2776,Z7507,Z2776,Z2776⟩⟩,⟨⟨(R Z559 u73 73),Z5015,(R Z559 u73 73),(R Z559 u73 73)⟩,⟨Z1350,Z6474,Z1350,Z1350⟩,⟨Z2169,(R Z7094 u125 125),Z2169,Z2169⟩,⟨Z3052,Z7601,Z3052,Z3052⟩⟩,⟨⟨Z737,Z5185,Z737,Z737⟩,⟨(R u96 Z1549 96),Z6791,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2330,Z7255,Z2330,Z2330⟩,⟨Z3434,(R Z7687 u125 125),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z184,Z3794,Z184,Z184⟩,⟨Z1025,Z5958,Z1025,Z1025⟩,⟨Z1811,Z6918,Z1811,Z1811⟩,⟨(R u113 Z2617 113),(R Z7422 u125 125),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z354,Z4782,Z354,Z354⟩,⟨Z1180,Z6242,Z1180,Z1180⟩,⟨Z1988,(R Z7013 u122 122),Z1988,Z1988⟩,⟨Z2817,Z7535,Z2817,Z2817⟩⟩,⟨⟨Z611,Z5065,Z611,Z611⟩,⟨(R u89 Z1400 89),Z6606,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2209,Z7137,Z2209,Z2209⟩,⟨Z3164,Z7618,Z3164,Z3164⟩⟩,⟨⟨Z774,Z5240,Z774,Z774⟩,⟨(R u127 (R u96 Z1602 96) 127),Z6814,(R u127 (R u96 Z1602 96) 127),(R u127 (R u96 Z1602 96) 127)⟩,⟨(R u48 Z2362 48),(R Z7289 u125 125),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3496,Z7761,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z211 1) 5),Z3858,(R u5 (R u1 Z211 1) 5),(R u5 (R u1 Z211 1) 5)⟩,⟨Z1070,(R Z6026 u125 125),Z1070,Z1070⟩,⟨Z1848,Z6941,Z1848,Z1848⟩,⟨Z2674,Z7459,Z2674,Z2674⟩⟩,⟨⟨Z478,Z4862,Z478,Z478⟩,⟨Z1199,Z6318,Z1199,Z1199⟩,⟨Z2023,Z7032,Z2023,Z2023⟩,⟨Z2870,Z7553,Z2870,Z2870⟩⟩,⟨⟨Z647,Z5103,Z647,Z647⟩,⟨(R u96 Z1451 96),Z6715,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2237,(R Z7157 u125 125),Z2237,Z2237⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z7651 u125 125),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5272,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1644 96),Z6842,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2408 48),Z7336,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3569,(R Z7784 u122 122),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3642,(R (R Z7816 u122 122) u125 125),(R u65 Z115 65)⟩,⟨Z967,Z5401,Z967,Z967⟩,⟨Z1749,(R Z6877 u125 125),Z1749,Z1749⟩,⟨(R u112 Z2476 112),(R Z7380 u122 122),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨(R Z295 u69 69),Z4392,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1127,Z6118,Z1127,Z1127⟩,⟨(R Z1922 u69 69),Z6965,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R (R Z2756 u50 50) u53 53),Z7489,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4946,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z6414,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨Z2136,(R Z7079 u122 122),Z2136,Z2136⟩,⟨Z2962,(R Z7575 u122 122),Z2962,Z2962⟩⟩,⟨⟨Z706,Z5148,Z706,Z706⟩,⟨(R u32 Z1521 32),(R Z6761 u122 122),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2287 112),Z7220,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3399,Z7674,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3719,Z7835,(R (R Z162 u2 2) u3 3)⟩,⟨Z999,Z5727,Z999,Z999⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z6900 u125 125),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u113 Z2555 113),Z7404,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z335,Z4757,Z335,Z335⟩,⟨Z1146,Z6182,Z1146,Z1146⟩,⟨Z1967,Z6994,Z1967,Z1967⟩,⟨Z2781,(R Z7511 u125 125),Z2781,Z2781⟩⟩,⟨⟨(R Z564 u73 73),Z5025,(R Z564 u73 73),(R Z564 u73 73)⟩,⟨Z1377,Z6542,Z1377,Z1377⟩,⟨(R Z2183 u122 122),(R Z7106 u125 125),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3078,Z7605,Z3078,Z3078⟩⟩,⟨⟨Z741,Z5198,Z741,Z741⟩,⟨(R u96 Z1559 96),Z6797,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2339,(R Z7269 u122 122),Z2339,Z2339⟩,⟨Z3451,(R Z7740 u125 125),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z189,Z3820,Z189,Z189⟩,⟨Z1030,Z5974,Z1030,Z1030⟩,⟨Z1815,Z6925,Z1815,Z1815⟩,⟨Z2646,Z7429,Z2646,Z2646⟩⟩,⟨⟨Z378,Z4794,Z378,Z378⟩,⟨Z1187,Z6262,Z1187,Z1187⟩,⟨Z1993,Z7017,Z1993,Z1993⟩,⟨Z2823,Z7539,Z2823,Z2823⟩⟩,⟨⟨Z616,Z5071,Z616,Z616⟩,⟨Z1406,(R Z6643 u122 122),Z1406,Z1406⟩,⟨Z2219,Z7145,Z2219,Z2219⟩,⟨Z3175,(R Z7626 u125 125),Z3175,Z3175⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5253,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1606 96),Z6819,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2376 112),Z7295,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3503,(R Z7765 u125 125),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u5 Z249 5),Z3862,(R u5 Z249 5),(R u5 Z249 5)⟩,⟨(R (R Z1091 u69 69) u81 81),Z6042,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨Z1858,Z6946,Z1858,Z1858⟩,⟨Z2678,Z7468,Z2678,Z2678⟩⟩,⟨⟨Z500,Z4905,Z500,Z500⟩,⟨(R u32 Z1215 32),Z6334,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2027 u104 104),(R Z7036 u125 125),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R Z2891 u104 104) u128 128),(R Z7558 u122 122),(R (R Z2891 u104 104) u128 128),(R (R Z2891 u104 104) u128 128)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5116,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1458 96),Z6719,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2241,(R Z7166 u125 125),Z2241,Z2241⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7655,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z923,Z5303,Z923,Z923⟩,⟨(R u96 Z1649 96),(R Z6853 u122 122),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u127 (R u112 Z2430 112) 127),(R Z7342 u125 125),(R u127 (R u112 Z2430 112) 127),(R u127 (R u112 Z2430 112) 127)⟩,⟨Z3579,(R (R Z7795 u122 122) u125 125),Z3579,Z3579⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35992 ok35992)
