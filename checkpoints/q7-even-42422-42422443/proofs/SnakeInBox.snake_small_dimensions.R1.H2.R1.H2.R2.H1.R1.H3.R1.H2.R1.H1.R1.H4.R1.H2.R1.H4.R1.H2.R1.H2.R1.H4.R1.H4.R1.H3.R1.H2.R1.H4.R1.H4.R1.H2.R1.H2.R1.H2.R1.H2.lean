import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit033355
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
def fstPort (b : Bool) : Nat := if b then 0 else 62
def sndPort (b : Bool) : Nat := if b then 48 else 14
def common (b : Bool) : List Nat := if b then [16,32] else [30,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [54,58,60,63]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [6,10,12,15]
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
    (degree : ∀ p ∈ [0,62,14,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit033355
namespace Q7.Orbit033355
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

end Q7.Orbit033355
namespace Cert033355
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
end Cert033355
namespace Cert033355
open Q7.Orbit033355
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,62,14,48]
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
  if b then [7,11,13,19,21,22,25,26,28,31,35,37,38,41,42,44,47,55,59,61]
  else [3,5,9,17,18,20,23,24,27,29,33,34,36,39,40,43,45,51,53,57]
def which (s t x : Nat) := if x = 16 ∨ x = 30 then s else t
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
end Cert033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 62 14 48 = [0,3,3,3,5,5] := by decide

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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,62,14,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit033355
open Q7.Orbit033355 Cert033355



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
private def s17806 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 927827290380156956) (lf 57349) (lf 57349)) (node (lf 11289920813158002606098) (lf 1062964968028889170) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1990891) (lf 8707800062571324244042) (lf 1990891) (lf 1990891)) (lf 3162439)) (node (node (lf 13624254603) (lf 12080513088) (lf 13624254603) (lf 13624254603)) (node (lf 32439015923739) (lf 6567788564747913576460) (lf 32439015923739) (lf 32439015923739)) (lf 138554371817700) (lf 3473791)) (node (node (lf 12282159251) (lf 1044909887320743944) (lf 12282159251) (lf 12282159251)) (node (lf 1712327) (lf 8707908119275567382548) (lf 1712327) (lf 1712327)) (lf 8389615707) (lf 12080930912)) (node (node (lf 4362346525) (lf 860290894061338662) (lf 4362346525) (lf 4362346525)) (node (lf 62127843434513) (lf 7674728333653995716650) (lf 62127843434513) (lf 62127843434513)) (lf 3293449) (lf 12080578576))) (node (node (node (lf 1335435) (lf 837755300651417628) (lf 1335435) (lf 1335435)) (node (lf 103916265447603) (lf 666607514057605128) (lf 103916265447603) (lf 103916265447603)) (lf 15906709733) (lf 3359063)) (node (node (lf 5301739535) (lf 981884780365217846) (lf 5301739535) (lf 5301739535)) (node (lf 1423205656265465884) (lf 7674692288364302270476) (lf 1423205656265465884) (lf 1423205656265465884)) (lf 8255348851) (lf 10939531280)) (node (node (lf 10537361555) (lf 1004410478438940684) (lf 10537361555) (lf 10537361555)) (node (lf 129207314800843) (lf 882806686598234148) (lf 129207314800843) (lf 129207314800843)) (lf 68727329366077) (lf 102265521111098)) (node (node (lf 160531180961796) (lf 882810542673657912) (lf 160531180961796) (lf 160531180961796)) (node (lf 14161584277) (lf 8707908135768241799218) (lf 14161584277) (lf 14161584277)) (lf 3359007) (lf 8053850128))) (node (node (node (lf 882786900221427845) (lf 1134992876326813724) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 31339772796967) (lf 7453286321284087955464) (lf 31339772796967) (lf 31339772796967)) (lf 9076870068535266164902) (lf 3228003)) (node (node (lf 3422773267) (lf 6443155520) (lf 3422773267) (lf 3422773267)) (node (lf 1564855) (lf 8707800028486463782924) (lf 1564855) (lf 1564855)) (lf 13724936103172250681444) (lf 138551552344088)) (node (node (lf 33537050976269) (lf 860280997248581652) (lf 33537050976269) (lf 33537050976269)) (node (lf 663621) (lf 1098986069003108388) (lf 663621) (lf 663621)) (lf 115457138689183988937637950) (lf 10939662422)) (node (node (lf 1908903) (lf 945863680263340100) (lf 1908903) (lf 1908903)) (node (lf 9224371956382669815962) (lf 8707809059874974351416) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3162411) (lf 8053440536))) (node (node (node (lf 13745036271623) (lf 138546787516462) (lf 13745036271623) (lf 13745036271623)) (node (lf 9076653869361651925142) (lf 6789068428839538032652) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 16846266603) (lf 3195253)) (node (node (lf 1243006692703223812) (lf 1135026961187274842) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1459221259480481796) (lf 8707664924895688933396) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 7986896951) (lf 102265520603182)) (node (node (lf 188431) (lf 105015306240036) (lf 188431) (lf 188431)) (node (lf 114912858300615) (lf 7231952430489609371686) (lf 114912858300615) (lf 114912858300615)) (lf 8658034801) (lf 100059182202896)) (node (node (lf 1053944578863022218) (lf 936859779543466058) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1827035) (lf 8560181070686570725444) (lf 1827035) (lf 1827035)) (lf 3178813) (lf 102262098051096)))) (node (node (node (node (lf 155655) (lf 98966516006940) (lf 155655) (lf 155655)) (node (lf 100617462112403) (lf 1099005860212703327) (lf 100617462112403) (lf 100617462112403)) (node (lf 8929278100447367282850) (lf 8707908152260916215888) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3342663)) (node (node (lf 13624369291) (lf 12080513110) (lf 13624369291) (lf 13624369291)) (node (lf 7010609527555859234970) (lf 8707628891700623392780) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 7584211023) (lf 13087211555)) (node (node (lf 31337759301641) (lf 1098953083654496264) (lf 31337759301641) (lf 31337759301641)) (node (lf 1712325) (lf 891803990382395428) (lf 1712325) (lf 1712325)) (lf 16980599003) (lf 12080578595)) (node (node (lf 6509830169) (lf 1062954526560845862) (lf 6509830169) (lf 6509830169)) (node (lf 62128917192721) (lf 6936804531906789441586) (lf 62128917192721) (lf 62128917192721)) (lf 3440913) (lf 1135009369000722448))) (node (node (node (lf 2483101701) (lf 85769423683612) (lf 2483101701) (lf 2483101701)) (node (lf 134702859460787) (lf 9002677715489687502856) (lf 134702859460787) (lf 134702859460787)) (lf 1099008067021611204) (lf 3178845)) (node (node (lf 113259295359110) (lf 1135007169977516086) (lf 113259295359110) (lf 113259295359110)) (node (lf 16980091067) (lf 7305793435686459179020) (lf 16980091067) (lf 16980091067)) (lf 8255332435) (lf 138549404860432)) (node (node (lf 12550627475) (lf 936825694683004940) (lf 12550627475) (lf 12550627475)) (node (lf 1053955576127045770) (lf 1044936275599491108) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 139105067245805) (lf 119859854393408)) (node (node (lf 1315106069256880132) (lf 882810542942093372) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 2007189) (lf 7305793459875714990136) (lf 2007189) (lf 2007189)) (lf 3522847) (lf 819740897712504856))) (node (node (node (lf 4765048839) (lf 12080578606) (lf 4765048839) (lf 4765048839)) (node (lf 65424767508503) (lf 7231970428395444469768) (lf 65424767508503) (lf 65424767508503)) (lf 1621357445551800420) (lf 3211625)) (node (node (lf 10403094675) (lf 138546787385408) (lf 10403094675) (lf 10403094675)) (node (lf 11806492703664705601568) (lf 8707908114877520871436) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 1675407239156768868) (lf 878304192388087836)) (node (node (lf 86322065875085) (lf 882786895388991508) (lf 86322065875085) (lf 86322065875085)) (node (lf 663565) (lf 1062960569982205988) (lf 663565) (lf 663565)) (lf 2056439) (lf 119859854639194)) (node (node (lf 1908921) (lf 1062957271447494724) (lf 1908921) (lf 1908921)) (node (lf 1024091) (lf 7674728343549600366652) (lf 1024091) (lf 1024091)) (lf 3359023) (lf 119858847760408))) (node (node (node (lf 1188963496369373188) (lf 981884786405228598) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 35737953558553) (lf 8559955859918876213260) (lf 35737953558553) (lf 35737953558553)) (lf 16040943787) (lf 3252619)) (node (node (lf 10537312403) (lf 107764958093380) (lf 10537312403) (lf 10537312403)) (node (lf 12027736550504854511682) (lf 7231970434992514236436) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 135805928259766) (lf 13087014958)) (node (node (lf 1319055) (lf 107758515421220) (lf 1319055) (lf 1319055)) (node (lf 113813078204559) (lf 7674728331454972461094) (lf 113813078204559) (lf 113813078204559)) (lf 8657969217) (lf 138546786795536)) (node (node (lf 1548429) (lf 1062960575552520266) (lf 1548429) (lf 1548429)) (node (lf 876645) (lf 8560199085085080240196) (lf 876645) (lf 876645)) (lf 3326269) (lf 6442975256)))) (node (node (node (node (lf 1106053) (lf 98966516465692) (lf 1106053) (lf 1106053)) (node (lf 133602810945683) (lf 630578717038575624) (lf 133602810945683) (lf 133602810945683)) (lf 7047258181) (lf 3457359)) (node (node (lf 1140957195) (lf 1135026964945403994) (lf 1140957195) (lf 1140957195)) (node (lf 1548349) (lf 7231952416195958210572) (lf 1548349) (lf 1548349)) (lf 16040911055) (lf 10939121680)) (node (node (lf 10330428900450345598984) (lf 76972189581324) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1613961) (lf 846770192460890148) (lf 1613961) (lf 1613961)) (lf 16846250203) (lf 138550546030716)) (node (node (lf 1319068) (lf 860288695843356722) (lf 1319068) (lf 1319068)) (node (lf 12470404365078690807826) (lf 8707709977384637136946) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 3178773) (lf 138546787123216))) (node (node (node (lf 4630618117) (lf 981870487116922908) (lf 4630618117) (lf 4630618117)) (node (lf 134702591025301) (lf 1062924286098178056) (lf 134702591025301) (lf 134702591025301)) (lf 7986798631) (lf 3318163)) (node (node (lf 44531361882121) (lf 927843783054721082) (lf 44531361882121) (lf 44531361882121)) (node (lf 139100905971869) (lf 8707745985290935238668) (lf 139100905971869) (lf 139100905971869)) (lf 16846332147) (lf 10939269144)) (node (node (lf 14698373275) (lf 1044940126306500620) (lf 14698373275) (lf 14698373275)) (node (lf 7315529803) (lf 945859281344233508) (lf 7315529803) (lf 7315529803)) (lf 1153060609606910140) (lf 13087146048)) (node (node (lf 10847144907794593103878) (lf 891820491177246788) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12618104422856248573974) (lf 8560172056890246201400) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3260709) (lf 85768349646872))) (node (node (node (lf 13355786375) (lf 6442975278) (lf 13355786375) (lf 13355786375)) (node (lf 93696104730989123407855638) (lf 7674728314962298044424) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1908967) (lf 3244397)) (node (node (lf 14161207443) (lf 113256140816462) (lf 14161207443) (lf 14161207443)) (node (lf 581699) (lf 882786895388770324) (lf 581699) (lf 581699)) (lf 16980549861) (lf 107212853395484)) (node (node (lf 720662262378037388) (lf 936853735786283028) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 7315431437) (lf 1098992666072973348) (lf 7315431437) (lf 7315431437)) (lf 1958111) (lf 13087211616)) (node (node (lf 58827831894059) (lf 936857586962661446) (lf 58827831894059) (lf 58827831894059)) (node (lf 794653) (lf 9002893916859104002108) (lf 794653) (lf 794653)) (lf 3162419) (lf 138550545711128))) (node (node (node (lf 1812045835) (lf 102266661503034) (lf 1812045835) (lf 1812045835)) (node (lf 1405189058732695606) (lf 828739301008506892) (lf 1405189058732695606) (lf 1405189058732695606)) (lf 1941613) (lf 3506553)) (node (node (lf 12147990677) (lf 105012487553032) (lf 12147990677) (lf 12147990677)) (node (lf 98531217821735768159698950) (lf 8560172037099036901396) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 70926621122617) (lf 100067639058486)) (node (node (lf 1269903) (lf 114355585286180) (lf 1269903) (lf 1269903)) (node (lf 8781650092566125265038) (lf 8707755006783841157158) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 3187075) (lf 85768349646864)) (node (node (lf 129754989936780) (lf 945870277333106768) (lf 129754989936780) (lf 129754989936780)) (node (lf 942187) (lf 8707800059272789360708) (lf 942187) (lf 942187)) (lf 3473729) (lf 119853210615832)))) (node (node (node (node (lf 1138823) (lf 819740900531290140) (lf 1138823) (lf 1138823)) (node (lf 8929061901273753084066) (lf 7231754255613330292744) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 7315693605) (lf 3227987)) (node (node (lf 10537246859) (lf 12080578672) (lf 10537246859) (lf 10537246859)) (node (lf 68723839311901) (lf 8560117989505461846028) (lf 68723839311901) (lf 68723839311901)) (lf 13577380161132323242064) (lf 102265520603152)) (node (node (lf 3959660571) (lf 860288693293219852) (lf 3959660571) (lf 3959660571)) (node (lf 1044949476048404616) (lf 882803388063301668) (lf 1044949476048404616) (lf 1044949476048404616)) (lf 2072701) (lf 100066497790006)) (node (node (lf 417827) (lf 945860937054306354) (lf 417827) (lf 417827)) (node (lf 1089990970752647314) (lf 8560172053591711318066) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 3326229) (lf 6443155472))) (node (node (node (lf 9463472261) (lf 85769960816668) (lf 9463472261) (lf 9463472261)) (node (lf 1098979476296319124) (lf 7453250292487068925960) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 16040911015) (lf 3490145)) (node (node (lf 1543675923) (lf 1135009369001033786) (lf 1543675923) (lf 1543675923)) (node (lf 516155) (lf 7674755338759085572108) (lf 516155) (lf 516155)) (lf 16846315699) (lf 13087014936)) (node (node (lf 33537051025429) (lf 1098983321835044876) (lf 33537051025429) (lf 33537051025429)) (node (lf 5033730061) (lf 936856480001851428) (lf 5033730061) (lf 5033730061)) (lf 1056879) (lf 138546787147840)) (node (node (lf 15503515783) (lf 936856480001851455) (lf 15503515783) (lf 15503515783)) (node (lf 1126021967331868874) (lf 7674755362948341383224) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3211559) (lf 12079972376))) (node (node (node (lf 13355901063) (lf 6443155502) (lf 13355901063) (lf 13355901063)) (node (lf 100617327796375) (lf 8707754990291166740488) (lf 100617327796375) (lf 100617327796375)) (lf 7449960491) (lf 3482023)) (node (node (lf 7748434236364146507923) (lf 119853210615894) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1630403) (lf 7231871355800711905300) (lf 1630403) (lf 1630403)) (lf 2023543) (lf 107212853674012)) (node (node (lf 846764701413179532) (lf 1062930883168428052) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 44535523139655) (lf 1099008059235991588) (lf 44535523139655) (lf 44535523139655)) (lf 8658067577) (lf 138549404860528)) (node (node (lf 10994736881380117200906) (lf 1062958370959122502) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 794719) (lf 9002947960054632546364) (lf 794719) (lf 794719)) (lf 3326259) (lf 100062001020952))) (node (node (node (lf 2885902347) (lf 1135009372759359546) (lf 2885902347) (lf 2885902347)) (node (lf 33539064487979) (lf 936825693676011532) (lf 33539064487979) (lf 33539064487979)) (lf 8389533805) (lf 3539325)) (node (node (lf 3691192343) (lf 891817738707189768) (lf 3691192343) (lf 3691192343)) (node (lf 1035941177349128326) (lf 7748569341049868779540) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 13872496543863466164280) (lf 12080144448)) (node (node (lf 8191210140627507527822) (lf 129749620613156) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 7583965263) (lf 7453313361573549899818) (lf 7583965263) (lf 7583965263)) (lf 3293443) (lf 12080119824)) (node (node (lf 11142328850567594819598) (lf 1062972121565462608) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1990885) (lf 8707908145663846449220) (lf 1990885) (lf 1990885)) (lf 3178821) (lf 138546787385368))))) (node (node (node (node (node (lf 90117) (lf 85768349794332) (lf 90117) (lf 90117)) (node (lf 11289920815357025861650) (lf 1098993770618060882) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1925283) (lf 8560235120479169036368) (lf 1925283) (lf 1925283)) (lf 3211591)) (node (node (lf 11476787339) (lf 12080578624) (lf 11476787339) (lf 11476787339)) (node (lf 67623924949035) (lf 7231871351402665394188) (lf 67623924949035) (lf 67623924949035)) (lf 1957999) (lf 3506559)) (node (node (lf 12282159239) (lf 1062954524547579912) (lf 12282159239) (lf 12282159239)) (node (lf 14027382921) (lf 9003056024455457079316) (lf 14027382921) (lf 14027382921)) (lf 8389615675) (lf 13087703136)) (node (node (lf 6509830173) (lf 882810541465698342) (lf 6509830173) (lf 6509830173)) (node (lf 7584096337) (lf 8560172049193664806954) (lf 7584096337) (lf 7584096337)) (lf 3326217) (lf 100059853537296))) (node (node (node (lf 7158066364012550996100) (lf 927827290380304412) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 101716973740181) (lf 7231790284410349322248) (lf 101716973740181) (lf 101716973740181)) (lf 16443580645) (lf 3424599)) (node (node (lf 5301985295) (lf 100062001102902) (lf 5301985295) (lf 5301985295)) (node (lf 12685107381) (lf 8560136003903971360780) (lf 12685107381) (lf 12685107381)) (lf 7852679251) (lf 10939662352)) (node (node (lf 10537361547) (lf 909832137485139980) (lf 10537361547) (lf 10537361547)) (node (lf 120410416439435) (lf 891813885987192868) (lf 120410416439435) (lf 120410416439435)) (lf 8389566525) (lf 107214866939962)) (node (node (lf 160535408844834) (lf 909832140437930040) (lf 160535408844834) (lf 160535408844834)) (node (lf 16443400341) (lf 7231970454783723536440) (lf 16443400341) (lf 16443400341)) (lf 3440927) (lf 138546787385360))) (node (node (node (lf 1105927) (lf 12080119854) (lf 1105927) (lf 1105927)) (node (lf 65424767508531) (lf 8707664918298619166728) (lf 65424767508531) (lf 65424767508531)) (lf 1908841) (lf 3309923)) (node (node (lf 5570256915) (lf 1135026961187029056) (lf 5570256915) (lf 5570256915)) (node (lf 70922862567481) (lf 9002947933666353479692) (lf 70922862567481) (lf 70922862567481)) (lf 1675407239156768882) (lf 89620667023388)) (node (node (lf 1946329101) (lf 860285395295158292) (lf 1946329101) (lf 1946329101)) (node (lf 7315529797) (lf 936857579513495588) (lf 7315529797) (lf 7315529797)) (lf 2105595) (lf 13087211606)) (node (node (lf 12416508041) (lf 1044942878508122180) (lf 12416508041) (lf 12416508041)) (node (lf 794715) (lf 8707908139066776682552) (lf 794715) (lf 794715)) (lf 3244331) (lf 138546786975768))) (node (node (node (lf 13745036271621) (lf 138546787581998) (lf 13745036271621) (lf 13745036271621)) (node (lf 9076653869361651826838) (lf 6936642381429482881036) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 15906726091) (lf 3277173)) (node (node (lf 1243008891726479364) (lf 8053981280) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1876165) (lf 7231952420594004721684) (lf 1876165) (lf 1876165)) (lf 7986667575) (lf 10939269166)) (node (node (lf 86441664369572614215221262) (lf 105015708942372) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 131405666967755) (lf 7231970444888118886438) (lf 131405666967755) (lf 131405666967755)) (lf 8658034785) (lf 4295163920)) (node (node (lf 1548459) (lf 1004417079669555274) (lf 1548459) (lf 1548459)) (node (lf 1827023) (lf 8707755023276515573828) (lf 1827023) (lf 1827023)) (lf 3244349) (lf 102262634922008)))) (node (node (node (node (lf 155659) (lf 981883685282988060) (lf 155659) (lf 155659)) (node (lf 133602945179827) (lf 1099008064269221996) (lf 133602945179827) (lf 133602945179827)) (node (lf 1876069) (lf 9003056057440805912656) (lf 1876069) (lf 1876069)) (lf 3162443)) (node (node (lf 13624500363) (lf 119858847809626) (lf 13624500363) (lf 13624500363)) (node (lf 9224227824150620029098) (lf 6936777489418304241676) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 7584210991) (lf 10938941456)) (node (node (lf 18143619751945) (lf 860268902083624972) (lf 18143619751945) (lf 18143619751945)) (node (lf 15638077637) (lf 936839987327189028) (lf 15638077637) (lf 15638077637)) (lf 16980598971) (lf 12080930936)) (node (node (lf 4362346513) (lf 1098983323579875366) (lf 4362346513) (lf 4362346513)) (node (lf 1712334) (lf 7231952437086679138354) (lf 1712334) (lf 1712334)) (lf 3457297) (lf 6442975248))) (node (node (node (lf 4630585349) (lf 85769960554524) (lf 4630585349) (lf 4630585349)) (node (lf 134702322573461) (lf 846751500763168776) (lf 134702322573461) (lf 134702322573461)) (lf 1892455) (lf 3244381)) (node (node (lf 9346855575561) (lf 100063611977782) (lf 9346855575561) (lf 9346855575561)) (node (lf 139100906021021) (lf 7453367388276404027404) (lf 139100906021021) (lf 139100906021021)) (lf 8255332403) (lf 107212852920344)) (node (node (lf 14698111123) (lf 1004417075508805644) (lf 14698111123) (lf 14698111123)) (node (lf 1053962173196812426) (lf 1062950674377408548) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 141304224719085) (lf 10939531328)) (node (node (lf 1368103) (lf 945860937725395004) (lf 1368103) (lf 1368103)) (node (lf 16443285653) (lf 7453367412465659838520) (lf 16443285653) (lf 16443285653)) (lf 3178789) (lf 837755296490422296))) (node (node (node (lf 9597689991) (lf 138550545711150) (lf 9597689991) (lf 9597689991)) (node (lf 30239992635415) (lf 8707709954294892953608) (lf 30239992635415) (lf 30239992635415)) (lf 1621361843598311524) (lf 3228009)) (node (node (lf 12013707411) (lf 8053981248) (lf 12013707411) (lf 12013707411)) (node (lf 11806492703664705568800) (lf 9003056020057410568204) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 16980549875) (lf 89620667170844)) (node (node (lf 88521223348365) (lf 882810540257738772) (lf 88521223348365) (lf 88521223348365)) (node (lf 7315529741) (lf 945870276460675108) (lf 7315529741) (lf 7315529741)) (lf 2056431) (lf 1135026965952036954)) (node (node (lf 1908873) (lf 1062972120760156228) (lf 1908873) (lf 1908873)) (node (lf 745501) (lf 7748515319844572790844) (lf 745501) (lf 745501)) (lf 3457327) (lf 12080381976))) (node (node (node (lf 1122439) (lf 100067638509622) (lf 1122439) (lf 1122439)) (node (lf 66524816023607) (lf 8707529812508821061644) (lf 66524816023607) (lf 66524816023607)) (lf 16846250187) (lf 3375481)) (node (node (lf 12147925139) (lf 860264503768612872) (lf 12147925139) (lf 12147925139)) (node (lf 12027664488512300269574) (lf 7674692292762348781588) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 66528440393785) (lf 10939662382)) (node (node (lf 1564833) (lf 108864469516324) (lf 1564833) (lf 1564833)) (node (lf 8781650092566125297862) (lf 7748515307749944885286) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 8657838145) (lf 837755296490422288)) (node (node (lf 1941693) (lf 1062960569982378058) (lf 1941693) (lf 1941693)) (node (lf 942181) (lf 8707773037675025088580) (lf 942181) (lf 942181)) (lf 3350935) (lf 7516717080)))) (node (node (node (node (lf 1138821) (lf 1135006072613863452) (lf 1138821) (lf 1138821)) (node (lf 133603213631667) (lf 6567671468958578475016) (lf 133603213631667) (lf 133603213631667)) (lf 7047258149) (lf 3490127)) (node (node (lf 15944059559941) (lf 12080513120) (lf 15944059559941) (lf 15944059559941)) (node (lf 35738222026781) (lf 7453313345080875483148) (lf 35738222026781) (lf 35738222026781)) (lf 62129856946281) (lf 12080930832)) (node (node (lf 1269787) (lf 860278797688422412) (lf 1269787) (lf 1269787)) (node (lf 1908945) (lf 882798990016725028) (lf 1908945) (lf 1908945)) (lf 16846250171) (lf 138551552802940)) (node (node (lf 303139) (lf 860290894866645042) (lf 303139) (lf 303139)) (node (lf 12470512453668770955282) (lf 7305793456577180106802) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 3195157) (lf 113256140750864))) (node (node (node (lf 2483200005) (lf 981870488190664732) (lf 2483200005) (lf 2483200005)) (node (lf 134702859460757) (lf 8707610875103090622472) (lf 134702859460757) (lf 134702859460757)) (lf 6912794663) (lf 3375457)) (node (node (lf 10035389081661512728588) (lf 102261024358458) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 16980091037) (lf 9002893890470824935436) (lf 16980091037) (lf 16980091037)) (lf 16443662547) (lf 4496818200)) (node (node (lf 8043618171440365453450) (lf 1062954524816015372) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 5436432397) (lf 1062952873400696868) (lf 5436432397) (lf 5436432397)) (lf 1139548161054703804) (lf 10939727936)) (node (node (lf 10847144912192639614982) (lf 891820484734795844) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1794139) (lf 8707746009480191049784) (lf 1794139) (lf 1794139)) (lf 3309861) (lf 85769423388696))) (node (node (node (lf 11208351879) (lf 8053588014) (lf 11208351879) (lf 11208351879)) (node (lf 93696104730989123407757334) (lf 8560172030501967134728) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1908965) (lf 3285391)) (node (node (lf 12013756563) (lf 9298140911126400680014) (lf 12013756563) (lf 12013756563)) (node (lf 614467) (lf 936830091722522644) (lf 614467) (lf 614467)) (lf 16980549813) (lf 981891931620196380)) (node (node (lf 846764701413228692) (lf 936830092729516052) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 892941) (lf 1062964968028782628) (lf 892941) (lf 892941)) (lf 1958079) (lf 138551552344160)) (node (node (lf 10994520702000933650442) (lf 936857580520210502) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8389402653) (lf 7674755365147364638780) (lf 8389402653) (lf 8389402653)) (lf 3195187) (lf 837769590141796376))) (node (node (node (lf 2885787659) (lf 102266661765178) (lf 2885787659) (lf 2885787659)) (node (lf 12416639157) (lf 846753699786424332) (lf 12416639157) (lf 12416639157)) (lf 68727060930667) (lf 3539321)) (node (node (lf 12147925125) (lf 860285394489851912) (lf 12147925125) (lf 12147925125)) (node (lf 15503843527) (lf 8707745989688981749780) (lf 15503843527) (lf 15503843527)) (lf 66528306077753) (lf 102266662314042)) (node (node (lf 1564827) (lf 115461539381284) (lf 1564827) (lf 1564827)) (node (lf 8781650092016033906830) (lf 9002902911963730853926) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 3195139) (lf 1134992876326060048)) (node (node (lf 25841409253391) (lf 1044949475577888848) (lf 25841409253391) (lf 25841409253391)) (node (lf 106994141370981130044981282) (lf 9002947964452679057476) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3506497) (lf 1135026961187029016)))) (node (node (node (node (lf 1204359) (lf 819740902141902876) (lf 1204359) (lf 1204359)) (node (lf 8929043885775664726162) (lf 7674476113383164837896) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 7852564549) (lf 3277139)) (node (node (lf 10537246853) (lf 138550545711224) (lf 10537246853) (lf 10537246853)) (node (lf 1423172670715281436) (lf 8707691942095406694412) (lf 1423172670715281436) (lf 1423172670715281436)) (lf 13577380161132323209296) (lf 10939269136)) (node (node (lf 6107144219) (lf 860290892316508172) (lf 6107144219) (lf 6107144219)) (node (lf 1663051) (lf 936846584397053988) (lf 1663051) (lf 1663051)) (lf 68727732084797) (lf 102265520652346)) (node (node (lf 1368227) (lf 1044940128856637490) (lf 1368227) (lf 1368227)) (node (lf 1728709) (lf 8707746006181656166450) (lf 1728709) (lf 1728709)) (lf 3375385) (lf 119853210615824))) (node (node (node (lf 10000343173) (lf 1134992876326617116) (lf 10000343173) (lf 10000343173)) (node (lf 1098981675319574676) (lf 8707628889501600137224) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 16577781959) (lf 3514795)) (node (node (lf 1812111379) (lf 1135009369001164858) (lf 1812111379) (lf 1812111379)) (node (lf 516151) (lf 8707773006888699510796) (lf 516151) (lf 516151)) (lf 16309182643) (lf 10939662360)) (node (node (lf 4093878299) (lf 105013292859412) (lf 4093878299) (lf 4093878299)) (node (lf 893003) (lf 945863679390810148) (lf 893003) (lf 893003)) (lf 1007727) (lf 138551552344128)) (node (node (lf 1035927981061849222) (lf 936856487451033668) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 999919527894007962) (lf 8707773031077955321912) (lf 999919527894007962) (lf 999919527894007962)) (lf 3227943) (lf 100059182383128))) (node (node (node (lf 13356032135) (lf 7516979246) (lf 13356032135) (lf 13356032135)) (node (lf 135801968418983) (lf 9002920909869565952008) (lf 135801968418983) (lf 135801968418983)) (lf 8255266859) (lf 3506545)) (node (node (lf 1220629) (lf 7516979286) (lf 1220629) (lf 1220629)) (node (lf 1663171) (lf 8707610881700160389140) (lf 1663171) (lf 1663171)) (lf 8121147479) (lf 1134996726765027356)) (node (node (lf 221207) (lf 1098983322371915796) (lf 221207) (lf 221207)) (node (lf 61028331806791) (lf 7231889380094826070054) (lf 61028331806791) (lf 61028331806791)) (lf 8658067569) (lf 138551552344184)) (node (node (lf 12550758539) (lf 1098987173548294214) (lf 12550758539) (lf 12550758539)) (node (lf 778331) (lf 8707908141265799938108) (lf 778331) (lf 778331)) (lf 3424567) (lf 100063074762776))) (node (node (node (lf 5033517067) (lf 12080300096) (lf 5033517067) (lf 5033517067)) (node (lf 33539064422427) (lf 1044912086343516172) (lf 33539064422427) (lf 33539064422427)) (lf 13429788193594314408036) (lf 3359103)) (node (node (lf 5838675991) (lf 909832137216704520) (lf 5838675991) (lf 5838675991)) (node (lf 14027382981) (lf 8560226080294565445652) (lf 14027382981) (lf 14027382981)) (lf 13872528070710259417144) (lf 13087703104)) (node (node (lf 1318945) (lf 134153237332004) (lf 1318945) (lf 1318945)) (node (lf 5436465169) (lf 8707691958588081111082) (lf 5436465169) (lf 5436465169)) (lf 3318163) (lf 12080300048)) (node (node (lf 1466419) (lf 1098992671106433104) (lf 1466419) (lf 1466419)) (node (lf 1876131) (lf 9003056050843736145988) (lf 1876131) (lf 1876131)) (lf 3195205) (lf 8053981208))))) (node (node (node (node (node (lf 155653) (lf 819754098697355292) (lf 155653) (lf 155653)) (node (lf 92487031319406406267060242) (lf 1062977068226936936) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 1990851) (lf 8707809073069113884752) (lf 1990851) (lf 1990851)) (lf 3260743)) (node (node (lf 13624270987) (lf 138550545711168) (lf 13624270987) (lf 13624270987)) (node (lf 67623924949019) (lf 7674593209172499939340) (lf 67623924949019) (lf 67623924949019)) (lf 7584211051) (lf 3539327)) (node (node (lf 100065692762246) (lf 1062924286098661384) (lf 100065692762246) (lf 100065692762246)) (node (lf 1908935) (lf 9003074038853966594068) (lf 1908935) (lf 1908935)) (lf 16980599027) (lf 12080930928)) (node (node (lf 2214797329) (lf 936839988334166054) (lf 2214797329) (lf 2214797329)) (node (lf 6510223377) (lf 8707746001783609655338) (lf 6510223377) (lf 6510223377)) (lf 3293453) (lf 100063611633680))) (node (node (node (lf 872488965) (lf 981870486714056732) (lf 872488965) (lf 872488965)) (node (lf 134702591025331) (lf 7674512142180183867400) (lf 134702591025331) (lf 134702591025331)) (lf 16443613413) (lf 3473751)) (node (node (lf 13892706443) (lf 100063074844726) (lf 13892706443) (lf 13892706443)) (node (lf 139100906021045) (lf 8707709956493916209164) (lf 139100906021045) (lf 139100906021045)) (lf 7852679219) (lf 10939727888)) (node (node (lf 12550643867) (lf 1004413776973873164) (lf 12550643867) (lf 12550643867)) (node (lf 1053962173398212802) (lf 936849882931986468) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 8389500989) (lf 1135014320964337722)) (node (node (lf 1315106069256880132) (lf 936853738202202168) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 2007237) (lf 7453331383668640809016) (lf 2007237) (lf 2007237)) (lf 3473695) (lf 8053981200))) (node (node (node (lf 2617319431) (lf 119858847760430) (lf 2617319431) (lf 2617319431)) (node (lf 31339772698647) (lf 7231952413996934955016) (lf 31339772698647) (lf 31339772698647)) (lf 66528037642343) (lf 3342691)) (node (node (lf 5570453523) (lf 7516979264) (lf 5570453523) (lf 5570453523)) (node (lf 11806492703664705601592) (lf 8560235083095773691916) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 1675405039932162148) (lf 98966986522652)) (node (node (lf 4093878293) (lf 860288693830090772) (lf 4093878293) (lf 4093878293)) (node (lf 5436383245) (lf 1062958370958917668) (lf 5436383245) (lf 5436383245)) (lf 2105591) (lf 138551552344150)) (node (node (lf 15637733513) (lf 1062957271447273535) (lf 15637733513) (lf 15637733513)) (node (lf 8389402715) (lf 9003074058645175894072) (lf 8389402715) (lf 8389402715)) (lf 3309867) (lf 100067638165528))) (node (node (node (lf 9739988966106397196292) (lf 837769598329110582) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 9076653868811560468630) (lf 7231790286609372577804) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15906726059) (lf 3309941)) (node (node (lf 1243008891927830532) (lf 138546787516512) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 1613957) (lf 7674674278363839266836) (lf 1613957) (lf 1613957)) (lf 16577880247) (lf 13086752814)) (node (node (lf 1319067) (lf 105015977410596) (lf 1319067) (lf 1319067)) (node (lf 114912858300559) (lf 7305793449980110340134) (lf 114912858300559) (lf 114912858300559)) (lf 8658034753) (lf 6442647568)) (node (node (lf 1400973) (lf 945866985240674378) (lf 1400973) (lf 1400973)) (node (lf 12987084341976450596896) (lf 9002902928456405270596) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3277117) (lf 1135009369000722456)))) (node (node (node (node (lf 548875) (lf 98966516269084) (lf 548875) (lf 548875)) (node (lf 102816485367955) (lf 1099008059235991647) (lf 102816485367955) (lf 102816485367955)) (node (lf 7315726437) (lf 9003074071839315427408) (lf 7315726437) (lf 7315726437)) (lf 3375437)) (node (node (lf 7453250302387237781643) (lf 119858847940698) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9224227824150620029082) (lf 7231925394598193938444) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 7449731119) (lf 89620666875920)) (node (node (lf 31337759285257) (lf 666609717040283660) (lf 31337759285257) (lf 31337759285257)) (node (lf 14027366537) (lf 1062940778772611108) (lf 14027366537) (lf 14027366537)) (lf 16846315739) (lf 12080578627)) (node (node (lf 6509830161) (lf 882810541734133802) (lf 6509830161) (lf 6509830161)) (node (lf 1728595) (lf 7231970451485188653106) (lf 1728595) (lf 1728595)) (lf 3490065) (lf 7516717072))) (node (node (node (lf 1409392645) (lf 1134992876326354972) (lf 1409392645) (lf 1409392645)) (node (lf 103916265447573) (lf 882780298319003656) (lf 103916265447573) (lf 103916265447573)) (lf 7047274567) (lf 3293533)) (node (node (lf 44531361898505) (lf 100063612108854) (lf 44531361898505) (lf 44531361898505)) (node (lf 12685058205) (lf 7674728317161321299980) (lf 12685058205) (lf 12685058205)) (lf 7718199347) (lf 13087703064)) (node (node (lf 12550627467) (lf 945860934504169484) (lf 12550627467) (lf 12550627467)) (node (lf 5436432453) (lf 882808885621522468) (lf 5436432453) (lf 5436432453)) (lf 9445872513900345131196) (lf 13087014976)) (node (node (lf 30239724199943) (lf 1062952873400983612) (lf 30239724199943) (lf 30239724199943)) (node (lf 134154513055892) (lf 7674728341350577111096) (lf 134154513055892) (lf 134154513055892)) (lf 3195173) (lf 85766202163224))) (node (node (node (lf 10134560903) (lf 100059853537326) (lf 10134560903) (lf 10134560903)) (node (lf 65424633258023) (lf 7305793433487435923464) (lf 65424633258023) (lf 65424633258023)) (lf 1621361844068098150) (lf 3309929)) (node (node (lf 14161191059) (lf 138546787516480) (lf 14161191059) (lf 14161191059)) (node (lf 1597507) (lf 9003074034455920082956) (lf 1597507) (lf 1597507)) (lf 139104664576181) (lf 107212853215260)) (node (node (lf 103914386137229) (lf 882786897200971796) (lf 103914386137229) (lf 103914386137229)) (node (lf 892997) (lf 1044949469739221028) (lf 892997) (lf 892997)) (lf 2056383) (lf 10939662432)) (node (node (lf 127555698213000) (lf 1098986074036666436) (lf 127555698213000) (lf 127555698213000)) (node (lf 8389353501) (lf 8560172059089269456956) (lf 8389353501) (lf 8389353501)) (lf 3506479) (lf 12080513048))) (node (node (node (lf 1122437) (lf 100067638706230) (lf 1122437) (lf 1122437)) (node (lf 66524279136281) (lf 9002677717688710758412) (lf 66524279136281) (lf 66524279136281)) (lf 16846250155) (lf 3424633)) (node (node (lf 99516339626117) (lf 860268901815189512) (lf 99516339626117) (lf 99516339626117)) (node (lf 12027736546106338197510) (lf 8707709960891962720276) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 66528440295481) (lf 13087211566)) (node (node (lf 1826977) (lf 111063492804644) (lf 1826977) (lf 1826977)) (node (lf 8191291231262545068174) (lf 8707745999584586399782) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 2105596) (lf 85766202163216)) (node (node (lf 1941645) (lf 1062972121162809418) (lf 1941645) (lf 1941645)) (node (lf 876647) (lf 7748569367438147846212) (lf 876647) (lf 876647)) (lf 3375425) (lf 8053587992)))) (node (node (node (node (lf 1204357) (lf 6863008536317934354460) (lf 1204357) (lf 1204357)) (node (lf 133602945163411) (lf 6789032397843495747592) (lf 133602945163411) (lf 133602945163411)) (lf 7852630117) (lf 3162451)) (node (node (lf 1946296333) (lf 12080578656) (lf 1946296333) (lf 1946296333)) (node (lf 68723839311931) (lf 7674674273965792755724) (lf 68723839311931) (lf 68723839311931)) (lf 62129856913489) (lf 13087703056)) (node (node (lf 1946378259) (lf 860280996711710732) (lf 1946378259) (lf 1946378259)) (node (lf 1712265) (lf 936842186350477348) (lf 1712265) (lf 1712265)) (lf 16846119099) (lf 837769597188259894)) (node (node (lf 319523) (lf 882810542271004722) (lf 319523) (lf 319523)) (node (lf 16309248211) (lf 7674728338052042227762) (lf 16309248211) (lf 16309248211)) (lf 3277077) (lf 113257214492688))) (node (node (node (lf 4630683653) (lf 9298140883638609985564) (lf 4630683653) (lf 4630683653)) (node (lf 846777897163571348) (lf 6936741458422261956616) (lf 846777897163571348) (lf 846777897163571348)) (lf 16577798375) (lf 3440993)) (node (node (lf 10035389081661512728584) (lf 102262098100282) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 1564735) (lf 8707754992490189996044) (lf 1564735) (lf 1564735)) (lf 16443662515) (lf 119859854393368)) (node (node (lf 1286173) (lf 1062926485121916940) (lf 1286173) (lf 1286173)) (node (lf 614469) (lf 891820483057057828) (lf 614469) (lf 614469)) (lf 1153060609204256956) (lf 13087211584)) (node (node (lf 12282290311) (lf 909834889686761540) (lf 12282290311) (lf 12282290311)) (node (lf 6107586635) (lf 9002893914660080746552) (lf 6107586635) (lf 6107586635)) (lf 3326245) (lf 85769960259608))) (node (node (node (lf 13355835527) (lf 138546787123246) (lf 13355835527) (lf 13355835527)) (node (lf 101717107957911) (lf 8707745983091911983112) (lf 101717107957911) (lf 101717107957911)) (lf 7315742795) (lf 3375473)) (node (node (lf 14161240211) (lf 113257214640206) (lf 14161240211) (lf 14161240211)) (node (lf 680003) (lf 1062930883167944724) (lf 680003) (lf 680003)) (lf 16443547829) (lf 107212853477404)) (node (node (lf 846764701413228684) (lf 1044940126843371540) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12249124497688330010636) (lf 1062977062656868388) (lf 12249124497688330010636) (lf 12249124497688330010636)) (lf 9445859000902036996286) (lf 10939727984)) (node (node (lf 10994736881380318601250) (lf 945864786217418822) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1024029) (lf 7748569363040101335100) (lf 1024029) (lf 1024029)) (lf 3227955) (lf 100059853537304))) (node (node (node (lf 5033271307) (lf 102266661896250) (lf 5033271307) (lf 5033271307)) (node (lf 12416630964) (lf 882782497342259212) (lf 12416630964) (lf 12416630964)) (lf 7584194667) (lf 3187075)) (node (node (lf 810733704834072708) (lf 882810539452432392) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 13893165191) (lf 9002893894868871446548) (lf 13893165191) (lf 13893165191)) (lf 70926621024313) (lf 12080119843)) (node (node (lf 1237135) (lf 127556167467044) (lf 1237135) (lf 1237135)) (node (lf 1712209) (lf 7674755353052736733222) (lf 1712209) (lf 1712209)) (lf 3219847) (lf 6442827792)) (node (node (lf 61026049810471) (lf 1044949469739343952) (lf 61026049810471) (lf 61026049810471)) (node (lf 1892581) (lf 8560235113882099269700) (lf 1892581) (lf 1892581)) (lf 3522881) (lf 7516979224)))) (node (node (node (node (lf 1335431) (lf 837755299040804892) (lf 1335431) (lf 1335431)) (node (lf 8929061900174174208146) (lf 8707493781512778776584) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 7852564517) (lf 3293523)) (node (node (lf 85771370446980) (lf 837769590544482358) (lf 85771370446980) (lf 85771370446980)) (node (lf 1423205656265465914) (lf 9002839847275296391180) (lf 1423205656265465914) (lf 1423205656265465914)) (lf 1990771) (lf 13086752784)) (node (node (lf 3959644179) (lf 882810539720867852) (lf 3959644179) (lf 3959644179)) (node (lf 6107553867) (lf 1062947375842476068) (lf 6107553867) (lf 6107553867)) (lf 70926889558077) (lf 102265520832570)) (node (node (lf 1400995) (lf 1062954527366152242) (lf 1400995) (lf 1400995)) (node (lf 2007251) (lf 8707755013380910923826) (lf 2007251) (lf 2007251)) (lf 3424537) (lf 1135026961187029008))) (node (node (node (lf 10000375941) (lf 85769960947740) (lf 10000375941) (lf 10000375941)) (node (lf 1098981675520925844) (lf 6936777487219280986120) (lf 1098981675520925844) (lf 1098981675520925844)) (lf 16577781927) (lf 3539297)) (node (node (lf 3422724115) (lf 1135009369001230394) (lf 3422724115) (lf 3422724115)) (node (lf 516143) (lf 7748569336651822268428) (lf 516143) (lf 516143)) (lf 9224480056519836713138) (lf 10939727896)) (node (node (lf 33537319477269) (lf 860278798225293332) (lf 33537319477269) (lf 33537319477269)) (node (lf 614413) (lf 1044942872669356068) (lf 614413) (lf 614413)) (lf 974959) (lf 119859854393430)) (node (node (lf 1515687) (lf 936856481008582724) (lf 1515687) (lf 1515687)) (node (lf 1126021967331868826) (lf 7748569360841078079544) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3309863) (lf 4295344152))) (node (node (node (lf 7305658333200028598407) (lf 8053850158) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7010591510958326464662) (lf 8707800026287440527368) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 7181262891) (lf 3539313)) (node (node (lf 10182728842672787832836) (lf 119854284406874) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1728707) (lf 7231889370199221420052) (lf 1728707) (lf 1728707)) (lf 8121147447) (lf 1135014318951071772)) (node (node (lf 221199) (lf 105014500835364) (lf 221199) (lf 221199)) (node (lf 61028197556295) (lf 7231925408891845099558) (lf 61028197556295) (lf 61028197556295)) (lf 8658067553) (lf 85763786211344)) (node (node (lf 15772115115) (lf 1098987168514957382) (lf 15772115115) (lf 15772115115)) (node (lf 778327) (lf 7674737355146901635140) (lf 778327) (lf 778327)) (lf 3506487) (lf 1135007169977434136))) (node (node (node (lf 9597722763) (lf 119858847760448) (lf 9597722763) (lf 9597722763)) (node (lf 67624059232299) (lf 1062926485121433612) (lf 67624059232299) (lf 67624059232299)) (lf 16980484331) (lf 3383707)) (node (node (lf 3691175955) (lf 936853734980976648) (lf 3691175955) (lf 3691175955)) (node (lf 1630405) (lf 8707800032884510294036) (lf 1630405) (lf 1630405)) (lf 13872528070710125199416) (lf 12080930902)) (node (node (lf 2214830105) (lf 134148203995172) (lf 2214830105) (lf 2214830105)) (node (lf 62128917192783) (lf 7231970447087142141994) (lf 62128917192783) (lf 62128917192783)) (lf 3350935) (lf 12080381968)) (node (node (lf 11289668611578869858322) (lf 1098992666073096272) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1925351) (lf 9003074065242245660740) (lf 1925351) (lf 1925351)) (lf 3293509) (lf 138546787581976))))) (node (node (node (node (node (lf 90119) (lf 837768497206870044) (lf 90119) (lf 90119)) (node (lf 102816619602099) (lf 1099005865245966440) (lf 102816619602099) (lf 102816619602099)) (node (lf 1990819) (lf 9002956978249003581520) (lf 1990819) (lf 1990819)) (lf 3293511)) (node (node (lf 11476885643) (lf 113261778239566) (lf 11476885643) (lf 11476885643)) (node (lf 102816351084699) (lf 8707610877302113878028) (lf 102816351084699) (lf 102816351084699)) (lf 7584211047) (lf 10939662403)) (node (node (lf 13745439023113) (lf 1098983321566609416) (lf 13745439023113) (lf 13745439023113)) (node (lf 1630345) (lf 882796790993436708) (lf 1630345) (lf 1630345)) (lf 16980599019) (lf 13087703152)) (node (node (lf 4362346521) (lf 945860936248999974) (lf 4362346521) (lf 4362346521)) (node (lf 7583965201) (lf 8707800044979138199594) (lf 7583965201) (lf 7583965201)) (lf 3375377) (lf 102258876825616))) (node (node (node (lf 1409359877) (lf 85768349941788) (lf 1409359877) (lf 1409359877)) (node (lf 103915996995733) (lf 8707529810309797806088) (lf 103915996995733) (lf 103915996995733)) (lf 15906676933) (lf 3490135)) (node (node (lf 13892706439) (lf 100063611715638) (lf 13892706439) (lf 13892706439)) (node (lf 12685107357) (lf 9002857861673805905932) (lf 12685107357) (lf 12685107357)) (lf 7986896947) (lf 13087211536)) (node (node (lf 14698127515) (lf 936853735249412108) (lf 14698127515) (lf 14698127515)) (node (lf 981897982089117834) (lf 945857082320945188) (lf 981897982089117834) (lf 981897982089117834)) (lf 114852675792889672658419772) (lf 10939449408)) (node (node (lf 1315106069256880132) (lf 1062954527768805432) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1613973) (lf 8707709980683172020280) (lf 1613973) (lf 1613973)) (lf 3490079) (lf 98966515712024))) (node (node (node (lf 4764803079) (lf 12080381998) (lf 4764803079) (lf 4764803079)) (node (lf 65424767508519) (lf 8707691939896383438856) (lf 65424767508519) (lf 65424767508519)) (lf 13282196226605860044900) (lf 3178857)) (node (node (lf 10134659219) (lf 8053850176) (lf 10134659219) (lf 10134659219)) (node (lf 96718788228421268288241696) (lf 8707809035685718540300) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 1675407238955417700) (lf 107214464581660)) (node (node (lf 4093878285) (lf 860290892853379092) (lf 4093878285) (lf 4093878285)) (node (lf 893009) (lf 936859778536783908) (lf 893009) (lf 893009)) (lf 2105583) (lf 119859854442586)) (node (node (lf 1515657) (lf 1062957277017636932) (lf 1515657) (lf 1515657)) (node (lf 6510305309) (lf 7305793462074738245692) (lf 6510305309) (lf 6510305309)) (lf 3326251) (lf 12080119832))) (node (node (node (lf 1188959098322862084) (lf 100067638247478) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1515577) (lf 7674512144379207122956) (lf 1515577) (lf 1515577)) (lf 16040943819) (lf 3342709)) (node (node (lf 99516339626131) (lf 138546787582048) (lf 99516339626131) (lf 99516339626131)) (node (lf 1630279) (lf 8707691946493453205524) (lf 1630279) (lf 1630279)) (lf 16577781943) (lf 10939531310)) (node (node (lf 1319063) (lf 107764957872164) (lf 1319063) (lf 1319063)) (node (lf 131405532717255) (lf 7453367402570055188518) (lf 131405532717255) (lf 131405532717255)) (lf 8657969249) (lf 8053260304)) (node (node (lf 1941675) (lf 1044946177043005514) (lf 1941675) (lf 1941675)) (node (lf 843877) (lf 7674755369545411149892) (lf 843877) (lf 843877)) (lf 3309885) (lf 119852807749656)))) (node (node (node (node (lf 77978150488493595035746308) (lf 98966516400156) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 133603213615283) (lf 5460866824533992112136) (lf 133603213615283) (lf 133603213615283)) (node (lf 7852597349) (lf 9003074085033454960744) (lf 7852597349) (lf 7852597349)) (lf 3359055)) (node (node (lf 1155085) (lf 119858848006234) (lf 1155085) (lf 1155085)) (node (lf 9224227824150619963546) (lf 8707664920497642422284) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 16040943823) (lf 107212852920336)) (node (node (lf 10330428900450345598996) (lf 105012755988492) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1908933) (lf 828755793682972708) (lf 1908933) (lf 1908933)) (lf 16846315707) (lf 13087703160)) (node (node (lf 6510092321) (lf 882798991828877354) (lf 6510092321) (lf 6510092321)) (node (lf 12470512453668972421186) (lf 8560136024794692288562) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 3522833) (lf 8053587984))) (node (node (node (lf 2483134469) (lf 927827291588378652) (lf 2483134469) (lf 2483134469)) (node (lf 134702859493557) (lf 936823494652755976) (lf 134702859493557) (lf 134702859493557)) (lf 7047274535) (lf 3342685)) (node (node (lf 18143082815497) (lf 1135007169977974838) (lf 18143082815497) (lf 18143082815497)) (node (lf 16980091061) (lf 8560172032700990390284) (lf 16980091061) (lf 16980091061)) (lf 16577896691) (lf 4295254040)) (node (node (lf 14698111115) (lf 945832893937762316) (lf 14698111115) (lf 14698111115)) (node (lf 663627) (lf 936852081955274788) (lf 663627) (lf 663627)) (lf 1153060609606975676) (lf 10939662400)) (node (node (lf 56628540203047) (lf 1098983325056270396) (lf 56628540203047) (lf 56628540203047)) (node (lf 12618104422856248672278) (lf 7748515317645549535288) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3227941) (lf 981870486713761816))) (node (node (node (lf 11208302727) (lf 100063611633710) (lf 11208302727) (lf 11208302727)) (node (lf 65424633159703) (lf 7453367386077380771848) (lf 65424633159703) (lf 65424633159703)) (lf 1621361844068098148) (lf 3342697)) (node (node (lf 12013723795) (lf 138546787582016) (lf 12013723795) (lf 12013723795)) (node (lf 565315) (lf 828743699055018004) (lf 565315) (lf 565315)) (lf 16443662517) (lf 927848736091652124)) (node (node (lf 6936696433977169445004) (lf 909832138022010900) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 565261) (lf 1062963868517138468) (lf 565261) (lf 565261)) (lf 2023663) (lf 13087146080)) (node (node (lf 1400875) (lf 1098986069003329604) (lf 1400875) (lf 1400875)) (node (lf 1024097) (lf 8707746011679214305340) (lf 1024097) (lf 1024097)) (lf 3522863) (lf 12080578584))) (node (node (node (lf 1138699) (lf 1135007173736103990) (lf 1138699) (lf 1138699)) (node (lf 66524816023577) (lf 747674506507878412) (lf 66524816023577) (lf 66524816023577)) (lf 15772246187) (lf 3449251)) (node (node (lf 10537312389) (lf 666607518017028104) (lf 10537312389) (lf 10537312389)) (node (lf 12027736550504384708614) (lf 7674728321559367811092) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 70926621122665) (lf 138549404860462)) (node (node (lf 1269911) (lf 114362027737124) (lf 1269911) (lf 1269911)) (node (lf 8781650092566125297806) (lf 9002893904764476096550) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 3162371) (lf 981870486713761808)) (node (node (lf 15906349197) (lf 945870283775557712) (lf 15906349197) (lf 15906349197)) (node (lf 942183) (lf 8560226106682844512324) (lf 942183) (lf 942183)) (lf 3440961) (lf 138546787123224)))) (node (node (node (node (lf 1335429) (lf 819740898383806492) (lf 1335429) (lf 1335429)) (node (lf 6863008549520194945170) (lf 6936606350433440595976) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 7315693637) (lf 3195219)) (node (node (lf 9887580933094851559428) (lf 138550545711200) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 68723570860061) (lf 7748461250260765179916) (lf 68723570860061) (lf 68723570860061)) (lf 62129722695761) (lf 100066497314832)) (node (node (lf 1946378251) (lf 860285394758287372) (lf 1946378251) (lf 1946378251)) (node (lf 1908873) (lf 846774590507466788) (lf 1908873) (lf 1908873)) (lf 9298289549712696230074) (lf 100066497658934)) (node (node (lf 352291) (lf 891817741525762098) (lf 352291) (lf 352291)) (node (lf 14698569875) (lf 7748515314347014651954) (lf 14698569875) (lf 14698569875)) (lf 3293461) (lf 119852807929872))) (node (node (node (lf 4630814725) (lf 85769423945756) (lf 4630814725) (lf 4630814725)) (node (lf 1098981675520925874) (lf 7231889363602151653384) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 16040911047) (lf 3473761)) (node (node (lf 1204243) (lf 102262634971194) (lf 1204243) (lf 1204243)) (node (lf 532543) (lf 9002902897670079692812) (lf 532543) (lf 532543)) (lf 16577880243) (lf 10939531288)) (node (node (lf 15944730714125) (lf 1062972117002059788) (lf 15944730714125) (lf 15944730714125)) (node (lf 7315480645) (lf 909834881834975268) (lf 7315480645) (lf 7315480645)) (lf 1056887) (lf 138549404860480)) (node (node (lf 15503646887) (lf 909834883244310596) (lf 15503646887) (lf 15503646887)) (node (lf 8255135827) (lf 8707755016679445807160) (lf 8255135827) (lf 8255135827)) (lf 3162407) (lf 1134992876326060056))) (node (node (node (lf 11208417415) (lf 1135020364117164078) (lf 11208417415) (lf 11208417415)) (node (lf 135802102669491) (lf 9002893888271801679880) (lf 135802102669491) (lf 135802102669491)) (lf 7315742763) (lf 3457393)) (node (node (lf 14161436819) (lf 1135020364117311566) (lf 14161436819) (lf 14161436819)) (node (lf 1614019) (lf 1098959680723779604) (lf 1614019) (lf 1614019)) (lf 1135041812513980596) (lf 89620667564060)) (node (node (lf 846763051944411276) (lf 1062954525352886292) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1695823) (lf 1099005860212703268) (lf 1695823) (lf 1695823)) (lf 2105473) (lf 13087211632)) (node (node (lf 10994736874783047434250) (lf 1062958376529264710) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1567320846489042972) (lf 8707800054874742849596) (lf 1567320846489042972) (lf 1567320846489042972)) (lf 3277107) (lf 981884780365135896))) (node (node (node (lf 2885804043) (lf 102266661961786) (lf 2885804043) (lf 2885804043)) (node (lf 1531963) (lf 909804095509135372) (lf 1531963) (lf 1531963)) (lf 8389501035) (lf 3219847)) (node (node (lf 1237015) (lf 882780300131205128) (lf 1237015) (lf 1237015)) (node (lf 127007486173319) (lf 9002902902068126203924) (lf 127007486173319) (lf 127007486173319)) (lf 13872528070710259515448) (lf 12080930880)) (node (node (lf 1564815) (lf 129755190755364) (lf 1564815) (lf 1564815)) (node (lf 6510223439) (lf 7231952432688632627242) (lf 6510223439) (lf 6510223439)) (lf 3285391) (lf 138546786975760)) (node (node (lf 11142328850567594852366) (lf 1062963868517261392) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1925349) (lf 8707809066472044118084) (lf 1925349) (lf 1925349)) (lf 3547567) (lf 8053850136)))) (node (node (node (node (lf 1204363) (lf 837755300114546716) (lf 1204363) (lf 1204363)) (node (lf 8929061901273685835922) (lf 9002641686692668473352) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 6778560549) (lf 3342675)) (node (node (lf 3154255887) (lf 837769594302578742) (lf 3154255887) (lf 3154255887)) (node (lf 1423205656064114716) (lf 7231970430594467725324) (lf 1423205656064114716) (lf 1423205656064114716)) (lf 7986913395) (lf 10939449360)) (node (node (lf 3959644171) (lf 882782499154460684) (lf 3959644171) (lf 3959644171)) (node (lf 99740291233317385788735498) (lf 846777889042399268) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 8389566573) (lf 102265521045562)) (node (node (lf 1466531) (lf 860290895269298232) (lf 1466531) (lf 1466531)) (node (lf 1728661) (lf 8707800049377184710706) (lf 1728661) (lf 1728661)) (lf 3490073) (lf 7516979216))) (node (node (node (lf 13221601413) (lf 1134992876326748188) (lf 13221601413) (lf 13221601413)) (node (lf 1499191) (lf 7231925392399170682888) (lf 1499191) (lf 1499191)) (lf 15503777959) (lf 3162467)) (node (node (lf 5570207763) (lf 1135020364117164096) (lf 5570207763) (lf 5570207763)) (node (lf 1564859) (lf 8560226075896518934540) (lf 1564859) (lf 1564859)) (lf 2007157) (lf 13087211544)) (node (node (lf 33537319477261) (lf 747678908379611156) (lf 33537319477261) (lf 33537319477261)) (node (lf 7315480589) (lf 1062957271447273508) (lf 7315480589) (lf 7315480589)) (lf 909407) (lf 13087014998)) (node (node (lf 1368201) (lf 945863686705791044) (lf 1368201) (lf 1368201)) (node (lf 1126021967331803290) (lf 8707800052675719594040) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3326247) (lf 6442827800))) (node (node (node (lf 1122313) (lf 138546787385390) (lf 1122313) (lf 1122313)) (node (lf 9076653869361651925158) (lf 666609713080860684) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 16040960235) (lf 3178869)) (node (node (lf 1243008891927830546) (lf 1135026961187078234) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 1613893) (lf 7231925398996240449556) (lf 1613893) (lf 1613893)) (lf 7986896983) (lf 12080930862)) (node (node (lf 778267) (lf 105014769303588) (lf 778267) (lf 778267)) (node (lf 100949364644900102929465358) (lf 8707664934791293583398) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 8658067521) (lf 12079792144)) (node (node (lf 15771984011) (lf 936859785985917002) (lf 15771984011) (lf 15771984011)) (node (lf 778319) (lf 7748524331441874059332) (lf 778319) (lf 778319)) (lf 3277113) (lf 102258876825624))) (node (node (node (lf 11476770955) (lf 12080382016) (lf 11476770955) (lf 11476770955)) (node (lf 67624059232283) (lf 1098955282677268492) (lf 67624059232283) (lf 67624059232283)) (lf 16980484325) (lf 3441023)) (node (node (lf 5838921751) (lf 936823495659749384) (lf 5838921751) (lf 5838921751)) (node (lf 13356277897) (lf 9002947938064399990804) (lf 13356277897) (lf 13356277897)) (lf 2056315) (lf 119859855130714)) (node (node (lf 2214830097) (lf 860285396503117862) (lf 2214830097) (lf 2214830097)) (node (lf 53331750412305) (lf 7305793452179133595690) (lf 53331750412305) (lf 53331750412305)) (lf 3211529) (lf 12080513040)) (node (node (lf 11289920815357227327522) (lf 1062964973599031378) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1990887) (lf 8560226109981379395658) (lf 1990887) (lf 1990887)) (lf 3342661) (lf 98966515859484))))))
set_option maxRecDepth 524288 in
private def p17806 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12e025804d02f1304600785a68d0b058c322458f816612642c7865c8d07106c643468181ae12ec10e44e1857e1382029c03d00a519fe1608c5e8cfb00a46234675882a30fa337c41d187519a60158c6c8cc70af463946418326190232cc45d18cd192616886488c7700cc61a4631883a06920d3c193034d184e01a8c4a83fb06640fe41a183260682165c2b7059507de15e81f683ab065c0ea41d9832e07620ebc19703ad0c7e169831e85d30b4417442ef85a20bba129c2bb04a506ce0ca81b2836306540d841f9857a07e20e9c19703a508160cc82048407066410141ff833207fa2fbc2b718210b1e15b82c6858b0adc16242eb85a20baa176c2d105d90bc616882f0871f0b541c7439185aa0e421afc3df06bd168e2fb85a28beb17dc2fa45cf8bee173a2c7c5f70b1d058e31d81628bd718ec309458d8c7616322cfc63b0b3d17a62f585e88b6b17ac2da45838bd6160a2ecc5eb0bb1003e318800e8c5b18c431645858c62161230ec6310c39195e32c86568c23196430845cb8cb2172a311c66f0c4518fe33e863e8af319f42bc46218cfa1882307c67d0c1d194e32986628bcb194c2f245df8ca6177a315c6690c55178e33485e287e719d41f9456f8cea15ba30ac6750c29150634085408cf71a142a046458d061502321c67f0a8118fe33d854087e718fc1f945a98c8a0fca2d3c64307e5058e2d381628b4b16940b145a38b52058a2d0c5a302c515e62d08162801f15e400745738ae6003a2b7c56f001d06a60c9841503510ebe1ee83ae87630f741d8439385aa0e4a63fc3e118fd31e615f8c78985b0f8461641658ad60592635c45d18d5316e16d8c5a98bb0b6c62e4c638976318a62ac2db18a9324e20c8c3c98af0b6c62b4c4985a23122629c3e118a514d615f853486e70f8c1b943b987c20ee2193c2db064d0c9616d832486db0f8c1b6436b87c60daa1b8c3e306e1097e160825e84c70b04131426585820992145c2bf05150a2615f82888377066c0dd4217833e085a10dc19f04350e6616e839884bb0b0412e42618582098210fc19f043d08660cf8218843b067c10e41e1833a078217cc2d905f10ca616d832886570b6c19543c187c20f021dec3e107790eee1f083ba877f0f841df4c1585b6305263ec2d918f905660cf81589923108c26b4c8f821e323631a859d8cde1672645c03505c116ee07185bb05c1322605f87228c4f18ec31345db8cde176a643c4c5190b0b84641c5fd0cc932062cb866498ff04bc6164c7d80b610fc17c4c7b833e142c282821e85c30b3c1704c798a160a2a1f2c3d907c931de31a866d8cde19b239ac5d10bf11c8e167803501c216ec17045c78db21cd41498722851b0afc146443d8bd6171a21cc43d08721552100c199040131d6034860b8c9a160631885808b93182c2e44c73813e07e2147c2bf051d31c615f850b051d31be208844a90db065c03981d88f9f1f3c4368335156131b620882e090db0cec3e7cabb069a2aaa3e2c7c50f9e219c137886c8f9f09a413688828f8b1f3c3e2826b0f8d31ae0cb807b03b117f631885fc8c8302fc0198c350b8730bc07045978c62165a2ddc5ff0b3317ac2cc458b869a0d3c50e44e1871206342b383d909160af404f82770c6618dc33e86590b42172433d858b0cae015c0fc80b3016a126424d81cf085e0114039802508ae10340ec85c50b8618c433485790c8216ec00783f3036603f427081630a82044c27f828e80af122c15e809f03ed014e04c805700a6008a634c5c10b55319e03d81d68ba319d42e84c6598ca107420c8bfc98cb2cfc20a8b4098c7035c1cc425185760942630c57f0bf5059615b816498bf008c60f821504c13176040832698b7049c091832698b319f42e445078a0e14142044c5781020ca2560cac117e2315c5f34ac198b20ce419b8ac098b330041a88ab898af0cfc19b8aac98ab02041954c538a1a0e541de4c51856614ca50dca5114ba0d4450d4c4f989e2fc41a78ac0989f0d341a98aac989b17cc31cc63b0c7105960c782ca82b312ec06b821a82af055c0b28158989702f407141a78826069a624c43300920bba623c1a5188b019c33bc5ad0aff19dc2bf4c4380720272620c5710bf130fe28f84c68347064c0d14c3d832600bc0d446518cd2194261dc521098d15ee2fe857b187316cc0d24c37817e038a61ac41d035130ce16a84a3017e0e4a618c0e3185f16c42cac6530b2919c62cf863b0ce130b628483bc98370b6c237808b065114d6289828a81930fb422440c78192031c0bc40578292052c04c8179018e015a299c5330a8614d202bc19b013a008c0a4814b00ad16fe0cf822b18350dbe1f1836e8afb15f42df45bd8b7a181e31886069857150424d867b0c1719f432a46018cea182a2b8c5710c01170633a85c08c370cec59b45778aee186a324c42d05d9180e22585758aea19222ebc5770bad174e2ba86028b7316e433b85d2985319dc2dc4c2783d22cb2612c56109ed16de33a85b68bab175433485c2984718dc610c6590b15307e081810100453076284812707790b2615b82c89837032c25a821a9833059c0b78154982f0cf41a78baa982b048c093832a982705a40b88154954b0d341a78aa4834b064c0d2405780ae05e2507cc13141e00940148a5e941f304c510802f141d304e013802d00662842608c18f058d) (ReplayFast.packedGroup 6 0x85e4c18a0718aa085c479c961133a00dc0d282f7037e23ca10bc2bf0582086410b83ff003606ea62ac2bf0582273466e8994940f0afc160899719ba276a4cdc2bf0582270c4ba8a07140a266c01b84b50432087c1158015016e007c4aa81a50b66165c0718351026a027449844a7894e270c61cc34d140927ee03f81e093cb0ff42158c5706ae0bb2253c4a713ca25744f7c1bf11e9279e66485a891f3260c160842b085a06ec02788f893cb129c4efc1bf11e1129e4c184a7136227464b5895d806e2572253c4a712ce26ee1a689768af700ac2fe82e085ef00ac1a18351066e0bda253c42d008e0b444c1855302ee0ad4014849311d2271c0d284a70b5616cc2d6898d0ae216042ba89a30c92019c224837307020e2c4dd449380520b442bd866885ef10b402385ab0b6616b42b885810aea1924034806708920614050849305ed268e15f899188de022c0f044a7885a011c0cc8457034a16ac2d985ad0ae20fcc2c085750c920bbc25684ab094e01a4224844b091232342b086270c89262e21682d10ae20fcc324845d08ae0d5c19489e8931332cc224498188ae0fca4a8c029004e24ea47dc2751321042e0f788fb037e2604184810a8c0b15dc302458f882632d40d3435d8052069a085c98313a223f402381770aa60dc4493830f07360e9c1d2898713e627bc4a889fb18ba10b405f84a3004e103c4ef83b506760e4c30f86170b06174c2ba806900ce1924224844b021602841ae85610b1d26060f788fb13011d863b0826b0ec526064c1855302ee0c244c3837113020cf44ef493d801e16ca47dc375127a23ec4c089878a9a05cc1cd83bc91f70e9c197894f0382279c1cd831113ca23ec05f81bd134603844b64983858210fe21f805b03750386019810d01c126061608325064e0ff400c81ba927b154c0bb82c106e20bcc17a81ba9227118c62a41ef83de24f44898cd492ff006404e4913869a0d3c489495d99520692174c42d05d107be4ae819303de262c31d81ef131625fc4ae8987006616cc2d885970ca626020f7c95d00660e944c1841f187225744c380330b2e038c1a681ef1311260633a898903de038a489c91303da2622426c5b10ca613023dec84d04da1ef20f7c143028a26040f7891292ff1294670897e930f02fc05e898712fe33a615f82c119cf035c25d821e99cb118c2404ce383d208f2670c2bf05821274251821f01ae261a465c65108f51756001800503b2175410148a5919609b44524cdf8caa126a66ec4b5043121e6149887899b7115c4364cd9858209d2403c809100e0a544094c2f8286038a070c0e1185e069a66bc42d008e0bba667c033199d31be2168c6e99ab0e9c4c14cd3898a334632985b0999f0384666c5950b620692665c667199316d40d24cc78916126265cc2b90a0618fa25cc4b91971331610880d9096608e2660c033034132ee0518cba90930634050884907c932fe0348677034932ae09885150779326664a82ca85530aa46384c8d81f6136c1d74c8783f612fc11d4c47983e008c104826091370f143db41118312044206ac4db09ed034606a80d102f120d61e783d1078620d244cc3cf07a21eda44ac56303123232155c2ab197d1e960c78c868f4322543d083830f4922561c2838711c5223e0c580570ad231642f682ca910f05fc2ad80951985177631f8cc081ff03fc27181630bba09422d2c5a5016501361ec80fb009a0f92441c42509ad21de02281b290730f3c1ea883890930d7c30886369023032c10b478187320eb2387c18519891c2e16e82db07751c2600d80f48b8b017c05a457982e20efa1cbc1d9008a003c2e2431b8076012c011416d8f0205b41c3889885ef311c1af416d91322124384889b02da07b465587811022220c0c5809b011e026444a85330ad61c3c385809f091632b418d85870b1a221c62c865b07c607e424d81ab07863264221888f0a8a150c2a384cb09a2049c60e83bf064210241cb844105ee008a0b6c89910221e046638895109221dc0b68578998f1c2444d4ca999520b82662c4890142163a661c479195d048e310863307c904860908123004515e665583c30af1169661085a48637163c05984790b0e0c6c44d4cc18caa126265fc12518e1326665583cf0786326444d4cbd824203a40a948778916159c0c68cab02ae0f0c4478c1d074614cc2388c5e8e1b15142a485308e13225444c85670f020634655870d0e12212444183e50c7a13842fa8877052a321a65dc48d06bd32e625b8554996f12340fb4cb5889632ce2ba85ac996317cc31c83e488db11b40f045798af20552657c09f0916163a64dc2991935311e62380b2995b027c0594c998a621424447431d839e015a18dc60f06be0c6c18e888f0a123262655c89919560e1c3c04cab8f022044159888303160a4444c8c97113611e42f886570ab61264245884898bf317c24c4c8d87ca32340884811912a0f444084ca98b6a17fa653cc2307c9329660f8262878314541e04ca1813e3282651c03d013932861648c950165327e6298c54993b03ec0884c9b8abe0b2264cc127077d325e2b482c8992b16342f94c878ad60b22639c6390b9931b661080b498cf195c24d465d8bea197262fcc4b07c9167e2cf85f2989718e432d4c478c1e161a61fc339167130d62fe85a6887b10f42d44579824e223a026c5790c65)) (q (ReplayFast.packedGroup 6 0x1fc41e987f28ff30f1c1e687f893ab09843e249d187c60e2a4ddc0a3196d26be4cd83ac933f267c16549ab9896126a162c5690589267e63385f093370b74631499987c20f8c192c4630649265e28a8131051d226e14c82970fbd1ebe3d7889b0f61264e0a18c3692e701240d84961883206922c8c6150b2125760a08c368a1314241dc495b986206924aac463065111be237832a81870b5406180710add253e216804705d919264b581410cca165c61b4605872618143244947885e21da4a2c42d0895250e24b84489283115c0d28c6910d9178e0d2829f0bc616ba485c02f0052286247dc1db025a0a222eac0c5040626ec0d2454d8baa0fac0d185ab0b8217442a645d583fe17542eb85b10341184e61485ac8a9b07fc0fe83f100160762232c97b0c4a274401b841f1336184c23289171216251448d446591f6107c01b8465128e069405e85ab0b6618542cb80e3073a265c4d54465806e107c0d285b30b2e16ac2e088fb128611944a0827918d6253c2a68173073a0ef448989da928702f44ae48fb883e00dc4a18993034a16cc2cb81451331184e20f803702d605cc11d89d50c26264c0d285b30b2e23ec0a9880491f7264c4a18145128605ac0b980e511f6054c40448fb858209a447d4613883e00dc309895b135e251605e89730349184e00082bf0582184c4a384651282258413c895510ca09044a24613894a107c01b8001058202f430981a50b561744100824104ea267a309c0bd094a107c01b86130349275620f8037122e242c48d8939017a069425286138b5616cc2d885d10b2e194c1018613052e131a4cdc9d112f618944ea89e503d2245c485899b1271279620f803703d227924ccc0e3017e0e744cc49ef883e00dc0d249978796265a4f2c001122e242c48c80bd048206942d585d1040212b41ce892c93ab25ec4e8862503d2245c485899b13aa24e24cdc41f006e266c0d249db869a255a4eac22f19b127464bd862513a207a448e49d1929633044d48995129602f40198972937717442d549a3866e24ca4cdc4a50b6616c42cb86530c260f542634961883e25824cbc0c5095a0e4a303c00b040511964d18465129e0cdc4ab45d98bea19ca2d4c2030bb216a22f3c6070bcd262e2b284f70ce617d416549838aca0b2a402c2bf058221944338293100915f62be85fe8c4b18944bdc967121e07b44dd46478ade1642312c1fb0c8e107c20e8c55139a08a411589a9129600cc3128cc112e716cc2cb895d828a038a323c95d0c8d25160e489448c4b02dc31246478c8e24744b9894a80cb0114086806492e725cc0f489a892e700cc67489bf034a16cc2cb8145186d25ae2518c3a8c8f0afc16085bf0c8e204424e822712ba24740d185b10ca626a44e681ed0cde271a260c2950981258e22b847a8f7709ac13787ba92bf13cc2624951843e005600a801f013924ee217844888cb0afc23289fa922b10b4023844900ce0e0417649078b6a068a47cc2790ba923ce48a89a3124523c6216844891db19dc66041ef80662544476400183de0704000464d88020782312c0bf057e0b04674821f096a280a03ac07300ea26344d189b48b4f00ac1708c6100cd10f630385a6842f17e4170410b88ba10f463540018216000410b84130822259a10bc9c3083e25d2000c10b03de000410b895d1385129e2ed85a086b30ff4240421783de042c0008217094e0d62308c6110c49129e4ae800086b307bc08583590c9a06921acc5ad0aea07bc4c1810b136210b41ac844a88ef08f4323823686b311dc0f7421783de042c00084a7042e257408589cd084a134c0f78983021626c4216819308e20b040d185ab0b6616b42e085710b0215d422584490ac212041fe846308ca06ec4da898d0086013c32c82ed11ea122c1ac80290386019a338c0c50add193601489ee8c8f0afc16080cb043d172607d80d50ce2043a0e1ccc70b92198a000c4a7042e259c4ba898312d60b0447988f1009e070c0dd896307ea0ff447c86470c9a15c42fe82e1000200c448789e5066a25b247ccc6f09e625ec269848091e710b402382cf0cd217e42b882ed06ae17ec2ba85ff0b0600ac033844907020e2c4b744a7894e0b043e2827512c51c8e02380688af700cc0868cbe894f2574249c2c10f8a09d44d043ff8802135a10bc21713060ffc4d889c312ce10b40df88f5005206942d68575089611de27981bd13410ffe10b898307fe274461c847712ee00dc24989030386269c0d284f30b5a15d46374477987212944ae81bf11e210b40cc82cf066e25b44d1895f08ae15ec2d343ff842e30e4167898307fe25ac4cb89d7032600dc67489d5094606942d585b30b6217f43298669098e23e423b83f287ff23cc1ff895d12ed0ffe674842d059e0afc160895d12e6128c25381bb07fa0ffc10f801f0196078449d895f006a065c22b8c3505c1129e16782bf0582010c00c801b009e087c47884010cd207842fc895f032e262a17bc47507e5085e4c182bf0582129c4cd88f3042e006c027821f096a27344ed890712f6282c01582f70349085e10b88f313060afc16081bb07fe087c0658723139a26c44b3894b044a068c01989a10b6616040df88f513bf011c08680688e470afc16081bb07fe087c06580b712c225ec49d82250e46258c08689de92c300dc65481a691e7260c4ca88f3132d) (ReplayFast.packedGroup 6 0xb2c2f785ed0b3a188c31f8c8119f6323425483b7017e011c302411184de0442693c48b0cc51e3e23e878e8b3f136c27d41118222167c0b24cfb81f633ea692c59f1171346e2b3818d07120f9268cc26f02c910ee21d85549977062c68c48bf83160b22246c48d197622fc0fc4cc58cda162264ccc990165037601980dc880b10142038cc50045277e2698532937706f4132496b811e07c249ec2af0a6522be0c788ae91bb26ec65d88bf8bd61732072c41f13bd037e072800501bd22c60c98045107f24f40d04823904622c414b88be904f0a5441f481b9036209a41bc8dd11ca0f3441b4065804e019246ac41512d51926016864883b7076c68d4417883e105a45ec4711179142e2b188d4854b142c15248c58ac22312128c26d04a10e56286839499870e1c6614ac189a608f255dcac115760d0c1a58331155534866908d239a460d0c1a58a909a472a541a88bac9a432efc5d9834515352fae1988baa95772aec199834517d52aee558832d157504ce043828701a604ca68fc1a319a2132255cc3351571347653c832d14ed346e0968b788cbb197445c4d19992e197632e88b298ff09e42ea495598fe2552608c0491821345e0a087f28cef19dc0d04ca993de107c01b8ca89a2b106c5ab4b09808a011c5844d138826303a20bc41708222d52688c4130832107c5fc4d0f885e163a684c4a5098d340e25184c69a03011420c867c99e7011c0228b70996300cc5114c7797c627ec5b648bd882e3192410c75d10411ed618981cc854b0a9414747a98f521ed243ac18704de22e2410cd0310e913e62b284f905951ea613787a88fef063c0c386b68fb31fdc410826f0fb122e62b482ca916715a424c48af99620592455c56718bd21060c787a58ad60f9462687a4903b197464b47f184e6256c3f8481b90360a5414c881c903722e4149883a8f6b206c13487b490431fdc45547e38fc609a444f47fd8ffa0a5414c88208ffb210414988bc8f071e0c11e47cf8ffa09a445744d7884a135a3c8c56318ee319a2a8c76b0f2111a62a9855108d20784459808302f117663e7833d06a60d3c5f544f98bb213e208dc11b00991e1e02481b28edb03c40ab476b8ed61db414b8786974f133411d4ba597462e9c19b8ba491ab1594684476b852a0a643b5437b86f623525bdc45f09012de6151828e8f1f11fc204478d87061e323c2c16d0ef209bc3af4783854634023b3cb7916ee0cdc5bd4761809233ca010c0210ec209bc136878280431e3c3b382690f09005e00b80210139343617a805c92ff00444bf4d0b9966068a3d4c7ad04d61ea23e9c7df04d61f4a684c5591191341e151820711f52a66266820b046d23865e18a9906a22ec2459c087196920e64708838904f209c4598297119120e641c88e691c320e44704d058b6e251a407c80f110123162b18565118922b6023867c8fb71f6c13587ea914b22b4452483387a20f0c4194d03831e060c0c487ac99ab32146234c4587ba311265ac46903c1007600e8019002206d460f805c916b23344148297116919fe642867e8df71bec0b6826f0d5921d63f4817d104d203e407829310e931a616e8cab0e95189e31385f28b4333542d04c4589b632e22d4c1990b5103d601e80f492b7066c0cf825e8a6f00a4622835c89231244634420f841e0a321cac3951969035625f80d489fb067c16e84bb081113e627e853709f102a605f895a8037007c00d80a89a03087c11c48ad84de09a44564cff84e608f267ec16f04c9094607c82508ae7019c2bf857299f7136c1d84cf998fa0c6267bc42d0b1d182e023860b11e133d617184d5085133ce21982f099e300a41ae8047188933be014802f1439232e46585ae92e710cc4b94cd58bb609425a4cb3f14fa0ce45a4479f99aa2cfc1a28a7c8c37186c5a48335167d1e561a68a7486ef1e541bb879e99db137407c868499d7158c0c483e48afb15f46644ce9867e0d7a2fbc18f0bed33860138a2c991f323c1f240c7818e03d22fbc56b196217da305c60b00cd186e1a6861a98ef31dc1f24cdd99ba2cdc19f8a7499bb0d4419b8a7699ab0d0c1a58a74999b129405e820298c702f463140538336014a2d4c2d50b51175625685d482170b4c08540ff87ba03fa026c189009919fe202867e92bf103c4af4943881a250a324c4150c9121261bf88488387122c0e14887870e221a650c18b194133262088c8a92bb00b44ae4cb7831632b2642c1031909242e01b890a9937060464d4669859e19a232cc1970cb118ee0c9863a8bef15ac2fb4c1d87c23072128c4dd04a132d609383bc80ab01540bc4c85836a098a640c187021d1d760c0818b030e1d72637c293101931a624784088fef09ac13487f698cf158c06a4c63894a0802091c5630312048c64649df817e333a26bc4b509ad256e019895a8cd70354310866a8af7009c4ef40e188260384004857a98c300cc0d24c4b8052312a62ac4c7006e3212625c045197d26060cb840d130123861e188e08b53031425685a8898b128c2624c3b808a19f24c4c989034930e606580f4986b17440ff4c31885e01140d84c2987de1312505c0cb0439281e13c8c6a940712d4065822b043927ee024843305d91fce25187f3186d279606d83ac93b712d410e40dd999a03723fcc4d30a5d1fce64084c68fe30984131820b036e10223d7c7af0ff2))) (q (q (ReplayFast.packedGroup 6 0x1c0c07d82d705ba158c0c48791191e12fc4f2455d85ae0b74269877e8a2307b4280c3a902ad0f0615982db83da055a0bec17d030a1a3a163c2db058e1c4a16dc2c70e060f141e986ff0c221b1a16cc2a3040e08d2163c2c705b21b54078874f0e761d4c3a885590dd21ae416b82dd0c220eb43a384bf0e7e0b6c28084db0c8619b433984f686b71a9c04f86ec85b70f741ed873c85b30b1c1ea8752858f1b041e982c705ae0b7416c877f0d550b6616382d705ba0b643bf86d885b31b042ae82c707b20b5c16c82db05ba1b742cd859d0c4218d46758375075a03c43fd86d30782144436486cf19720d6c67d86d08dbb0b1c16b82dd0ce61dfc0c482d705ba1b4407d89e5021d1b0616382d705ba0eb407883d10db90b1e1e782c70c220f0c3a5467384de1a72163c3cf0eb61b0425f86dd0d3a158c0c4826f058e319c3a242c78ce617d41e382c718d20a4c39247fb89b61b42374c2bd0dd11e1e2b4849a8e77122c3744421870e1082396c5b70e51168e092828888ab064c20c845513cd16162d185848e5310cc3c3469d8e5a1a7439d850907861ca2398c09f0dcb063405946cd811e02ca34ec69d0d9a18441e487288d3b1cc437288870d39142616d82dd0a111f7e24488aa8da71b4c1e683d30e8d1b4e36a83c50da51dfe07883ac8e17081c11b416782de059c0a94611824e1c2a303c9db0d02034c61645df99ba2d222d1c299100d161643c88068a9b0d4419c89e888bf117c230855487ff22d41ff881f053222ea1ffc293104d0fde1fb83fe8a1f0cdc5dc44179a22105c59f840d1679130644983850efd129e2ba893a835b06b456481ad157e06b41a18aae827304e405d80e2892709e430381d8875f136c07d8381091202841af8611075d11be1c38cc688b7221c3bc40df812a037a22cc0f9094e0942210c17f012a32ba1fcc2690cb90b0e4838666856b1084240428d87f21202066c8a50ff500ee01d80cc84e30aec07c85a2841f0c041b942098a1e083a100c48b0ace346c1c489aa835f06bc5668ab306862b0a0ebc349068e2ac20e9c0c50401074620981a2836306c461f8b4683630ccc1a28b36835f06bc1a28351181906be5fe834b17e506b60d6834506a230220d6cbf906962fba0a7c463065504fe2a4828c81fb107c2098bb08187104468a4097868a0d445a7407584120972007c00f135207a40f589b51239003e15f898d12ce00040ca82bf0582003c13c899519ce18944df8075005e0b5404b89cd1406252c05f81a1116216ac47a856f00920c1c4d84097801e09e44ca862512ce00bc16082bf19ce26fc2498001083a18c425185ab0b6616c42db85970ca6177c4ae894b0446268404b80c309e6270c18b830511ea26c4219887681871304138409792ce003c13c89950c4a0b0415f8ce7137e00bc31880010b5616dc2e084a3083a0b5403a8195012e0fcc0d781d6812f00041f681d1036225cc02289b1060e23d2007c49312ce0afc16080fd132a339c31289bf005e003c1118459129616cc2cb895c801f0b0415f80fd132a339c4df82d512ce189401780750002065447482b5134206842d585b30b6217042c285e503a607640fa81f307da116c0a781ad048e091400780c3016e087c25a89cd012e04fc0b186450586147414e4097853e025c14d851d03161a120a7c9670c4a00bc2498001134206842d585b7057e0b0443b88f50396270c0a7822b113d053e0478291057e05ac0b982c11296053c0a0881481fb259c00080fd08de268412081a307d21532237c0fd12ce11640148d2e88b306844b340fd92ce00042d585d108b203f44d04459848211bc00281fc81fb16ac22c83e901f911662e885c1092621b40ec8465001608c4696820281fb16ac2e885c1092600041f683f108b2116c22b820303fe002c07e80bd018209340e9894b03e608c44e689c703da24742d685750b6217944b388e900020afc15a81c9038e270c47a84491a620a6c14e88b70fbe04fc28e8cec9a6315a43228163030e312a4dac353138d26364c6899103ce07944da89c7067e2472697c1c711e9227e4e684f3113d34b625289cc9a570b7c1a08c4e9997061c0c58764989b065c039856e982306546084c35883a332c681439389460e4a488c42719c92286209835d196625123f3cd1b189a22e22d2c09f0b4904ae097812a8c0b00e430247d78fce09bc13587d68fcf1f9c13688a08b870f741ec8c34877f109424043218a1a102419083be8a2b330401980bd0b8504c60988515051915e616d8425122104ae09580228a230dac1b6854b0af10f0609883c08a1b143428884089a5310742918d02986b1e641c388da9223118c204461d83da244222ec61d0cc90c7e1ef83db00f6117418f48d9807e0272468c3db07ba0f6446c463987be0f741ec88d08b23164461b44b1807212c230fc4a307b60f741c746098c3e16d431d46058102008a254c0b109510ba61ef83dd05d116861ed83dd017e0e42066c0cd004513ee2b88cd685d7011c17544b181020272257c04500d1080625682008953009403344958c1216d41ae447b8a42105423d448d81461232237c241034215342d583f1186902e605d80b9017a1682045c08b08dd0ac61588532876f12c42578554822315ac0c782cb0bde19b426d84fb0be618e41f280fb022209bc26d856b031e0f6415b837d092a) (ReplayFast.packedGroup 6 0x32ea02ac05900a91596489832b08d614c229fc63d0bea346229ec0a70045113e15789de85871074161895e887b10f4176444d832620fa21dc2b302ad0f9e22783e7089910de21b843a8237046c3c7403b823600ea29dc11b0c090c8608d83208a1b046c286412b823604aa090c11b0241149e08d8ca48a0f046c3f8401d8236007227fc11b19a9124608d849089c7046c623431b82360c6a029c11b00a5137e08d850689b3046c60f40238236008a204c11b081110c62ad8cc2880f062c165440389161e1a1fdc3751a55044620381108187107c061418f831e332a080c08111b101d60808074854f170c4a9427f8b8626f2132c5c311fd094e2e189f4849f170c4c242058b8625c20cec5c31251057e2e189f682bb170c4f0415b8b8627c208fc5c313f904762e189d28223139433f410b832e042a07fc2bb01fd01360538d0c802f005c02686a30d361a841c18840809b0134088818b002e1d341c287a48223062c00b82510916047c64b404d8e5e013439540d597360d4c5464017802e1c043498705009b0634128848b013e06741c48d1b115618dc2388c210d9a07c200bc017009a1cba00bc19f002e094406a86bd0f421a943aa818509160fec45c8267023903560ad8565033e057c088868b030e09bc45c85ef0cda043c34b82730d3e035411b411182be04441c3815c8223062c13781110d6d05760c5825109160fec45c411182ba1a2c13781110d3d0576128848b0336027c1c483fb02ca099c0e685271a3501360cf819d002e31e4395871b0d361ac40ae872b0712094404f83d909160af43938d1b0e66013426d827f0c65057e3a68017033e047435d818f0ad6099c0b285ef04e61d54087871882b707240ad415d8ad6159c397415b802e067c08ec4d3046d005e08e80170eb21aa439b8251091615a4133818b023e0b2a08ec5f70fee17dc2af801704ce067c0ce82cb023a13fc29d850305161c7c34c811f870e0fea08ec5f70abe005c13382cb0bda094408e811f02b6057c245826702ba0b2a0afc15f0e310576128809f0bda17cc15e819f03360fec2e183890c7e058c26c80f704ca1c5a0adc2510d461a5c24584030d3e1a6462286a4823f17dc2af801704ce0b2c08e85ef0be6047c0ad868b0d26043c352415b859617b412882bd02b60fec2e1824f0c7d056e128809f059617cc15e86bb01f2058c1ec874c823f094415e853f09161a8c35d809f01f2058a08ec5ef0bb617dc00b81c704ce09440cf819d02b6044c144815d0a7a122c38f8687052a047408f815f0e32094c0fa8b11058a28d20afc2730e0905760cf819d02260a240af815d0bda31642fb855f002e07240e38251057a07e40fb863f0862188427184db09be0a9c1028721050228f443b86130c8508160cf8a2b162e21dc2dc8204854f0a5415382730e29081614080c10409190e01481a08c4317b462c815d04a207dc0cf819d02260a2434f871d0e820fec14a8281147a2e3c0588497151607b45c843fb8be2195c2f9858d04a2067445983fb196d17de128819d0d361cbc245855b0c42190c0f884710e560e2462f45c78cae331a00bc0170dee1a2400b8251033e066c0ce855f054e1a4c37e8705031622fc1ee848b0be617b462c85f7022619e4144825f0b8e1bca2fbc2510d26027c15e819f033619cc2fb81628d13005c388467998b2067c0ce81130512094415e86930de21c1437980570916140c140863f0cc6091c5c4467384a20af40cf86930de21c1404f848b02c607e412582451711093e2f68c590be60af404f818b0cc6093c0b146438ab609440478cc2802f067c11a80f1002d0b1601488b0854f0b1415382990d89188639581890d61184625688f90ba9100e0cf819b033a0a2c144854919f90fee238896a802f0fec201819d0902005c0f845f781ee097213fc27f0c7d171e26c8cb88b47110c0e642b189a60ac2141c2830496093434245278c6e017c63644f7831622e2162c6f70e220a543794251858a094429386c30566168c0cf826709ed168e37386eb0dc6063c3f386908a4f0f4437342518dde09441ea86c284a31b7c162819f055a0942162c6e30b8e1bbc1628299052a1b0c15386e0858b1bac2e386df0dde12fc37185690b461b0c15382ad0dc211e428185270cf217d4162819f04ce03c411a45a38b8e0f5437742a7833e067415385a28b8f134c36f44f7846e1b7a128c0f10475043e26e80f90b3a176c336810f04a213dc06d8c8683ff06cc1f781fe8b3702046514563885e104c2254433886630422aec2971109060e550814315d506060c1818102fe1e2a284c569133d13860c38d2519010df620d82e086b715ac45742c789160b1a166c54b0a5d0b1e0d581f8856f1524297417d955e0cf45f4411b8d3a05f43a886a70dda046c68d8756823705f4353875102360df41488689059a13843ab411b82fa1d440be835b0d4e046c1c4875682370adc0be86bf058e14243a4856b0bee1bec2ae874302361b621bec17d058e171c2ae816c85bb062464742d786fa1f7a0bec17d05ae0b1c28483c30e790b5e39f817d82fa158c35582c70a120f2c35a417d8ac60b5c2ce85ef02fa1a742b2826f05950b5e163859b01f61a7426982d705ba09bc4f28c808b37158c16385090d8e1bfc1e387028ac70b1c2ae86ad0df6158c381869507121c1a2b1c2c70aba)) (q (ReplayFast.packedGroup 6 0x1d2e54f834115411cf6022842f0e790a260b882888e93137c296468781061a1a365c26d1139055660c815518261b2a3a3c7a9102e1eb4136882a8e8b101c64a8cb6897305d425c41dd83ba0d3c1a68a9a864f31c44cb83268e872a9454f8353179d1cfe0b6887f04de1f2a39bc73f069a1cda2a4c54908811d06074814900aa008a39fcbb3066a2eea350c39f073a08f40ac41db83b61a84145473d98ea112239dc4cb09a21022293c09b0132149a39bc33b175507765d983531521039e0ee8b7880a7039c02947358a421fca366cbbf06a62a52196c32d17662fac5d645f78bee1b343f782930fc90a5e3fe82968e6732a45d143e7892e0f9a397c4e504c513262aa843709d1097e272825e898713241f584c28e5b0f343cd46e1891622aa10ec6e104391cae1c383830ef91c9e248836a877f0efc1ac84cf0d511c5653e814115a9034606883ac8e0b22e416588c511c50a5e38a88b7052e233a1fdc997029d075e62783fb03ad0dee1c3837a867b104c2178988865f0cbc382833c8e4b117c15a472190360ffc1c4876a8da31b4458d471f883a303a38ec57113f51c6e245848910011c6624b8b3c812f1e7c04b4717828e051453247158ffa20aa389c20b174d1c466548709869e29e235ec52b0a521af2383c3bf0ada117a382c34f15711c0e1c1881a8b7700d42dd46e1819e1b8237fcbcf0a3e2f42235cc170dfe0cd454940979672025c53c446788ce11aa234c3f7077d0cf6556833d17cd0ce65f7833917fd0fd6137816c82d30db41b5816902ea11a21acc3f506b11c0648c8351134d1bfe60b8a908dfb2a041a98b5e8df72d9c19e8a828d7b0b0435e433986722afa199c333150a0ce45ba46f78ac21082143c2870c9b193410f4131811604c44c84433817a01cc22b84328de712441b8428d88020a32378c6f1066a0cf453a46f194ee0d3c59b43f9830e0fe2346c0350d1904de01681368ddf01b4035860580b2008a21cc1ab0871116615d845887f3122c1fc40b9857602e2271c95b09c50cce5b48b6706662a0a287c42f0c090cb619683430a1d0cb65dd832d177d1bb64cb899a8dd7225c43f8299101915be1a48341153d085e2b782168dc71b8c1a0834717651ba65928ca91759149e4ad85268dcf128c16146e3977e0d345d6426b84de09ac3ee44e78fb2139a347c68f02f11b8606981788dbf0d341a789328dbb21fc63788728db7083414446d99006028c41746c18d8208ea2aec55d10e11b5e007834f08c90c9e044832689b3152c29844559196069221cc00108710b4e1698454825704ac1dd44b982de023426c428f851e04a425c828a8dab0ea4232468f82561a3a0d8c1b10daa29d2197c349065e0d04555469f80961a7a36ac1b11a391b4e1d2831888670b4421946d1894a2d42367c3a7047910d621a84e88d9b17dc3db46cb80ba0482364c59902711b1e4858c348d8b004c06346c38836107c45e8b5881cb04340724399975a13cc5f940d181a20e62360cce70759007e00c801e8d7f20d441b4123824605b235ec4e50aa91aee46483c311851ae606c80228d4b1a9446744e791461ae4463418983121d8a272c4e709ca1022082c383020911ae2358554820b0e141bb401f803e0412091c7cd1112048c44946b984da1fa235bc84f04d21f02358c6b115411ad62798bd08d630cf45e946ad8882137a355cc1b15751aa6274845e8d4f298c54f8aa71516318c39a837c8d4b22a413687ee8d4705c40b481528d430834011469f820a05e21dec12b077905460b9816b02a11a7628683b88d3708fc3964699819e0412066c8a50fb6033234bc5250a46303234accab13211a4e2518cd2897312e410d410b8946042a348c12d0252008a347c089065514fe29f8cea891f05c462d8c15091e0dc2346c40f05c11a2e01689928d13106c6454687810e05e227fc27309fd0ca6194832708d60ef233fc1790242031a1f0c419034501561f08054886f0f8421b40c787c2031a22fc3e108bd0ede1f083b689730f8425c40d187c2034218dc3e10635012e1f0804a88730f8421c405387c2014a2aac3e10aa905e61f08178826f02ec09b80e28b87128c2e146798b5a15d447844ad895a080a339c0290b1d190e25189808afb15f439444af805212ba008c0110e1118fe12081d28c430904394461184f21842309c41d1a110f163b9876f078a1dc2302c0330b1d0f8e07d82dc87c30f8c1f08621067a0cbc4e8861287c70f8c1f0c99907c10f8e1f1838b0c0918861f1838b0c0a278c1a481ed1249184e0f6892a8c0b18141a3833b13c518164f6832f13f10f861f083e318ba1814309834706a60c2449546138c0a24dc1a4830913f1181630289cb06a62482302c34d069e24da2fbc89b0f560a543d645c3883e31522afc21f043608844cb4251879e0f244454059802e016412886a9055e1a4a128c059002e157c15682af04a21b6c2e187588abf016400b871105661bdc36285c30e09094600b82af0e6d016600b80590d260ab41ea868c80b3005c02c83870e0a0ab41ea86d680b3005c148825100b21c1415686d70e5e02542af8ca080b3146402c82510916005c148888708f232ec3654059802e0ab402c45db8ab611e423745c38ad2005c1488251070e025465045b986ba16ac2db8947047e09d22b5c353198d0166128848b002e0a4438886f708f2) (q (ReplayFast.packedGroup 6 0x132207bc0a50ada0044213848103d60b3411d825703da0a341ac8b7b122211c418482fd06d603dc15f86a881ef0c240ab86b110420ffc40d80f711550b361d38010851f118415f8535051e095e160825708bd02960f582cd056e07240de847d00b20044213830905fa1104204836301d60dc41b58171014a314c195436383d607b400883a702ae11c41338363041e0d6c1e8880886c7004418483a703d611f4213805903920adc16681bd05fa110420481ed038e283c0ab851908e2099c139823b104213f410882e506d20c9c19286390d3a051c1d6836506c6206436c80b8875b20cc1e883c30e361974412438d87860f444054383911a21f443487c907f2211204ec6a301390dee1e583d511850dde26d80fb0cd60ec21b9c3c910490d961b480e30b2a16c40d0836516a2103c5a6436995fe2b4c61a8af886cb0d940d18a79005a2b4a1b2c1a1165e29e45698b4b1a2e2d420a3c14703050d8e41e871b0eba20aa19cc059051a339439380ea81871d540618b41081e2cf2199c5c10b6e19645bf897316b50c9e21b83708647129417ac84d03450b1621b853b06d90aa63be875f07c61dea145c14b0e810a261e588de82d326440b44255851a10d43924147828a051c53342138ac21262107c16d108e203444986f70ef906c60158035144105f6370888082ab026404d8022820b14a429584cd0871014e0d5800100a503ae08280ea8247083c1c5410b870612f207bc4890916208c38d829910ad01362c2855d100d004e5778ca915a50046009804d03d6005c0f68359051a0044068c579065d0046008827300260342075c37b0f260de41bb40e9867206c4199842f19522fcc5f38b8102162fb2068c04d051a071c0f381eb03da1db4376839f04460344197856f08c6031c4cb8505051503463a982f50e222fcc29182a8818f1c0c1ff40118026071c0e4804d04ea0b040f381eb03da099c1468883063200440ab839f09821d4c17a890b19522fcc5f6852318690046146888306b211c40c880c7075a004417c80d10a86265c197836904a903463a983270dd6265c41a40c783220e341cf80c70a86265c4cd828901a1004e026828d06b207240de8301002609cc274851704ce01341ba81ed03d61db41ac828d09d20e2c2b681c7002e079c37680db073e03ac11180f3086e03a41b18123132e0c8c011805d01ee055414b881b0bee231416e41558efe0d3c5968b63178e2e345e58b7d14920b44162412388c6053c28288fb0aaa1d8c41a881a81d320841ab847106e6120c2a58b7b0e9a0ee420588d104261bc43a582bb121632a42d585ad02fa1d643ad85710aea10bc68784db13f611244628be5178e146c2ee401383da07ac026828d06ea11c413388830026055c1d6838d018f20840918751110a210c22d8808802707b40f581e7038e01340e481bd071609d4160828d11060c041ba801708e214bc1b2801d0026055407780e902f6008c19187a8802711c40c880c700260fec3c8452f847e0d5c109451784621b5c38345058a2e23ec0a74437814a14f2109c6f112161bea0aac15501de055a026c2130a56134c02681c703d6005c13a82c1039210dc18c4213842609cc0e4804d038e0c640f5801703ce07b4376839f044631e4282811b05e614ba193c4bd0ea50bd63848b388427072402681c703ce07ac0f6826704ea084c17a832f064e0c942a1839f02ad0bd6238875305ea10ec1cf852f864a0cba17ac4bd064e0cba109c2c10632005c23882f305ea046c10984c10a5d150e2b783838dba0e0c407452f802e1d4c25e8c19182610ec1ca80ef0cfe05ec3d244bd90421dc2109c21318f1013623e847f03d6005c02684cb09a60e2c35e8274859b151c16642a9921630d45cb890b083a0694668861284ab1b140a7404d88fe079c0f58713009a265c63c82a902e204b40a7801707160c0413a837304261242026c71303920dd40e381eb03da11c4133804d141e10ec1d6868104ea208411f81bd0ee21e1c353404d83d60adc38981c906ea071c00b81ed08e20e7c13a82c1037a0e2c180852f0a86151c220811b097a0954026879118263074077867f02f61ea613387a58ea21e7e43f83c310f91d461ad88930ea2211a3c8c26710421dc43bf8787869e1e1a3c7cd050bf11e1e5968b63179a16e4524477f94e632a454f4771901e1b741ad88ab0916210a37dc6f10eaa32a40d286fb02fa16ac21785710b6e27ec43b8a4c8e271c4c0f581e7132e31e4111877e8e2707ac3b885058a0a0adc3c387130d811e1e1cf822309791dfe4d7823a8ee307ac00b811b03d60adc0e48301037a14bc3b7c54708810ade2a282b68ebb1d7432e432592aa0c9221cc43902350b16062807305891d8e0078ca912c91d6e48581a50eb216ac2b88c4917262f7c5e38c7f16fd179e2f3829e8eb32d745b18b6b18fe2d6a3abc2cf05aa2fb2356c87f10d6211c3e583f9112514be00b847f0a5e152c3564755818610742098bfa8ea72cbc6548bc88e9b1d3446488ab11991d361ad874c8e971bc448589ef034a104c0be456f8e9615bc1a78bc88c4f189c67d4751891619723a7c251112d049e09383ba8e9b197447245a5857a169235ec4910d7916f62de8728886f132c294843702351bb611d83ad0dda1b02395c03114f11a3e23183650d1d130639584c08b17162c52a83531431) (ReplayFast.packedGroup 6 0x32a44bd44358ab615a414e442791a60f0c46b442589ce1d1c1e387d68437086c5d144219652125c592401f803e1a1a20ac08f039e07c2205c27713210a16086851484070a1410143af928a23c44a78cd7075e1c8a201c677095d0f96209867906b90d86209804707310ac615881db04be04b402686e3062a1cdc1c5835706c20d345d88a4517522c841f1c495129d0ac60ed825f025a0ac418a86e28563097c0ed8a47009a2f0c0968b2b06ba16ac2b886e307160d5c180894f176d076e15887c50562097c15980170a661344386873f080606dc26f85310aae0f8c0478189029e0f9431b8c210f0a32b40ed43e38566097c1f185328807149c60c8262875731cc02b42b184be0ac2096c12d074a3142155c1e50555083e3b287e90f7e223c3fa404d85660134299804d0566083c0f8843b07463074045804d041e10ec1d585d8841f07241d4820e87f702cc37282f2841f0acc026870d0382149c10782350f8a0c3c18986e2841f070402682b30e1a12d40f281c90a4e134c10743f9804606d410f418f831e0b2a1f1c3a908750f2e3e289a4809b0acc02643c98832115200ec01d04e90de6244837881db03b402043c185aa190a0b0c63702c231b21bcc0a1030a0de413788750cba17cc2c685eb19d202ca1dfc45703b10ee640e8402876f15344d1892285eb107417a43b197e20cec5f343ad8a8e13621ccc029197d0be60b882f8871b148461a4383874e0c621b3cb2d16c630ec524436385a2011c2b94359885e06ca19cca1306a6290a15ac3390569077e0ef81f08673151c2a5852c83371b0c632405b8336016c011432f865e2abc1a68ac8865f0d4c1a78bf886570cac5aa841516ad0cae209840f081a2d62128c38d04a10c9e22b8610864b06944b0871e84a309441e5888a8313063c0c442f3831e0bcc0c2878a85f305d406c843685e7063c0c487e885730d0c50e42b58a5a15243a442a98ba6164a143cb8500e62ac205bc0b701c506260c6818884c30ca41dd410b82161d3a12fc1eb009909461c6880c82fb15143b7411b82421ae2085c25107862242082c287106a20ec1e4883080db01b43cd83c90f450346195816c80db0f3c1e1879c809b01b4008c011074a0132046c8990f6102262c0800900d102162098d0b089501b604283a5010a01b426980d1062a021421281ed01d101b6068806d037e0ae4042842503da079c2388059073a11a4265847d0112083c154808d0649022602c8c7904be1f14085808881a302140f68059020a046c26984cf075208d40be81cd08a203420bec56d064d046e02c8085020a07b41d4804102fa073422882610996046a130c3f7056905f621281ed03ce06ac0e082f302fa000418c828f09ae0fdc441856d076e1394130836709710416042825505f204142b683a9046a0c9e0d580010e0e096c1df42f9810a095402c846905e7132c294852b08710ae6288808485130244030844c850f0f44144410583360412043c087050d039e28980e685070ae4141410f84da043a16dc2d108790b360408564856f121424383f2855312e4397428d8d6e214a12ac3150f69086e35a8bcc84330e143c6420f843608640698c70837706ac0e64085809a02120bec1bf038233e2077c4e7070a0082042c17d01de03c4042417d847a03be0b6820f0376036c07784710982142c154817d031e063443f420f81de070a0edc33902d9070e260816d0e7e0f3c442853f0fa106ee16d808482fb1d44421817d10fd03be02684c101dd053e39f83850f0904b60f683a7087503be0a781ed010a11c4077839f056e306460e826107060f0c35640ef829e02140f382ab03da11c43408a0b1022307425b8c85058201640778c13183219fc131817b03561e940b688c50e7e1e14166812d038614fc421414f87820212096c7cd0dc21ee2046c4e50812124422881b705e61102044c733163d0216042847102da1304462820f104202241f2835b0c6e210c2e3888081130d8c3c24085809a08f411b80cb074e02341468477010a081c07981ed025a022418a814f018e15ba0a7c7530e220a5c097c39917dd02260c8835900b207340da8259004604bc18c82f9086e05e4044832e825f01640118191071610dc3478179025e11ac3d7883904de0292096c453062603a6672832e810b0134046828d08ee08f42b683a7046e032c02c821f03ce07b413b899701e61a840c882550186053c183831500d606fc37781db025a152c34f8327010a03ac074414f86b207340dd8019029e0dec235408d809a08f411b80cb00b211f423f81e703da0eb454c84e50236141c1b2816f02ea0c1c18a86ef011a0e7c3798324875b07b4026823d074e08dc065805918f61fe407986a10a8e0dec1d68307062a0ec21d6c519075a0d3c5908baf0d8e2ed21d8c32701d61ba21d6ca71153a2a442e18a9686f7139c1e8874686e713942834369804202543a3436588a206dc0e6436382da0b342b0832b08420ce6421826f0f710cae404826f0f4d0b36440826f0f990a3e18c843f03990a261ea828884af15443b5878905261dca0c1c9bb04e903de04a882c814b0dec1b9882c809b02942b681e703d607b4008842716f61204166815701ee0a3c02684c10612060c40683cf102503de1668011084e02942408461051a2dec2b6891103d608ec12b80f706ea03ac19c836f02ee))))) (q (q (q (ReplayFast.packedGroup 6 0xea0aec2e9048224020adc03b02b60ea4486415b8076056c2bb85a1073a24ba0adc11f123e0d3449a85b10c3a107c630411f874a00ea025c2eb199100ee01d830902b500ee12f804b033a00ec192834d054e097c08f83db07b2166c09a814d135a148c1eb82d313dd00ee025803b023e0574141815f0602056a0afc25f069a27620aec25f069a2562025c30b04be047c1ed83d9123e272428f833b136e012c2d5862907ae04d42cd815d1299012e185891f023e097c4e4833b136e147c1ed83d905e20f5c09a859b129a057c025866685e318b4332815f823e15c40ad825f139200ec0af83011365057e1ef83dd008e0bc41f7867480770164185825f023e0f6c1ec82ff123e272447b851f067626dc258813500760f5c4a6862f009716d40ae403b87b60f6409a814902960f5c02586290c0218540af861f00762702192c25f069a25e217fc15b04be0d3418a8904854f0cd44f5428384823104344419d8616097c1a6893482bf020403f82fe82bb18ec4b4415b84be057c0ad834d04fd056e08f815d054e0f6c10282830736056a0aec30b033a097c0af811f0a3e0f6c1ec83a102b6187c19d861902ba18ac04083d7063f04d4651430b86a60c2a18dc3df07ba1d82185c25f069e27241d38959005a050c12f83a712b2047c1cd8a010b22187a17fc98f063e26da17dc41b06fa1a0c2fd83ef0c050bae62082e885a716d4317411f823e097c506411f92fa047c1a689ce84830f7c1ee82ea823f047c120830b14110906120811f07be0d742d58571129e0bec4ee424192120d344e7830d023d07fe12081fe8583062c64c401f834e0c92000c001003d0a2e000828a843b000410e42bf8002119a02ac00100a907be000831a8097000402541a1800215520bcc00102f105de12f81f082e70434042416b966632a45e741538bc217942e085b1034606841f4800303b1054613c84190a4a115c14f85e10bca17042d881d900060692087c0330bc5037e1d8834d066a3002042c0df15d602141848ae881bf097c1a38aec81a7253c66f408584be0d3457640678a3e130a032c4f30879003e20e80888003019c0e4800f02a20004032896f087205ac0b98975066225dc0f482bf02a60402033c00f0622003c18780de8003003c18780650662054421c8001076e07bc0d085ad0aea05dc21784130892019c47e84971205019e198800102ee10bc16083b702a210e40f78085118a06842d68575082611242d985810b5616dc0f4800f008a312c4a38c3100ce027c0698381092e0bf44eb40d381a6054404783fb021e16220bbc065001e154c0bb89f305fa0b4a160c065001e154c0bb82c107820bfc1b881c701d60f2a1e0c001035633640e6433183da054612f806502a2249c198800112660f04498842f1286193c2da835d121d0f06187800e82a30cc40008045004a097c1e081c902a202c403385830afe193c2d68437140a324c4ba4437800201142178537128625da0a8c00f05fa0cc402f806504be0f044b78001039227cc2dc800f0da60e0c4c3893d02a204121e0c00f061e0cc402f80de8663019419888fd076f0c440074331801e0cc417f88eb04be0d2c481433182ee154c03282d386e203aa15fc001085e10344a1864f0b6a068c198896c852b10bc1e040658612003e03281eb00ca07a436f800e80cb097c03240df83760002032c00f00ca037c36a406580ca003c00082950c4a25ec2328037087224c448b8933127207c421784a5039e0b4c4794295801e037e15f808f12d626441db406580ca10dc00082bf0582037c36a891b0c4a245c0e48919046e0904402886710ca0a54026886e81bf0d3c0074065801e11ac20f803700ca07240d285ab0ba211dc21b835101be000448b89190c7e0e7c4964477801e0194235841f006e06942d585d101be07ac000899d134e09040e9839f13fd11ae21b890f03d60d4c4bb40df857e0b04113881080cb0194232800f03d60d444bb406583d6003c20f8465187a16cc2c08597086e072c0e480010e020d444818957021a037c032446989e62512167c31304fd085e1678047042d118e1a98ab280f709e403d83be8897103c225441188221294225c523089511862e085d1094a124a225c4c7190619a2013c44b15a6009c517445f891607e222dc6530cdd11561a9845514f50c9e20c832688ab11541d38a6888ab0e94565863b08aa0e6c56244558b62194c2518674811300cc31d8ccf011216ca179c33b05e60d345f442f3868e0c245ff42838c1230ca0ccc2d50331076e20888f08313099c0ed412982521b6a069c18905e5021e069808685030a04141416582ca1c12229c5190e410b1601c82c4851700f41454323883a0c8a226c5bd13f50b6613982d885770aec2ac84dd0a8105860b08894889700a40198a24817702ec32381368883063465383fa887b2b5c21e8ca915e910f6187843c870300a40d28c3b0b560e0438e432198a60c8221ec43d14520c3457f825f068e2c1221ecb0315ae10f4536844b06ba16b42ba85b30b0216ac2b88413004a2454220443d960610f40f68b05092e112e1848afe887b10f4220c2fd15ed10f658183e515ad10ee02380290732069433e88a107ca06142d585610b9213ea1e9c4130052011429b81a70b5a0e1c253425d87a61cb20ccc1990ce1040e081825c88730e9c21bc00f011e) (ReplayFast.packedGroup 6 0xb0614c8aad172a09e415bc1e91791057615b815c853311c404781d682bb13ac27884f302b904be32084c505b2072c09742638d9a0d241a38a9a83ef097c0ee417b85762bea0bac17b177905c60868cce82df104c6148672824f134c08040f5802e03d208dc59b0c3503a6590834d1655039608f85cd08bd037e02c811a81a3027c20382c103ee17b2046c029080500d601a8ad0809b02841bf844080270c5c18783130846004c1ce825f01d215b402680d101d60b8406f83fd08020fdc15f82990b3613a4139808d0dc603941a682d881a30c4c182825f0846016418780d102de05c41b886f30a9e12d40e484cf13aa1b8a068c013009a0164228842306420412026c42300260e7412f830f062603a402c8317060a026c04c804d024e123c06882ad039207041d486a302ce1bcc02e8404824f0ea4093404d81d60132068cc9107ee327a026c0df0102123c1944013860a0c3c189825f03ae004c06f80eb06d607a41d6401388a2016439d8013061e0c4c12f8059060a108c20086f302ea01340eb81c9038207a4371870d04c60dea009c30f0626097c0eb804d03921b8c269801301a10b860758c5701bd0b66528810d15dd0aee5a68c0b02f6300a15cc17b15790a661c58013826a166c075801303d205143a94187830e189c4c1428b84a2094a0bfc09f02fe326c14c82758be609d42c685c483ef316420a81f68213042405a421d8912159c424420383a227bc6608af0818303041014207885e10b45b941ef8832344a0a5c21d1051052650c82b9143504fe331839703ed029e151820705b2341c081803d0d2204fc271408b8d2a022a00ec2bb17b1005e0a5814d197a005c0a4809903de0a2c0aa80f1014e00741c540a78296053465e8017029202640f7828b03920e0a00ec0a700390b4e0f1823c859f0e941d3823a859b0c2457e42c78162182a15ac4f316a1094e1c487308247103c23440bb84be048a01bc03704a501c603880ba8503005c15a419f833e0fe213dc421165503fe2ed84310caa023c62c831d03e101fe1d2823c80f712c40e581ed00f6071c1798bc280f706fc0138c4304be0a04181807f038e07a44108ba50ece32a45d58bb316c22ea4217804907c216ac2e085710b6e0ccc03d8c6b05de1ca40f9827b01fd0a060e3832c84c32da43948bdc8403027c1008d1b088609843194275813e062c2b488bf077217b4221826198b20b1c0e642518916161c2c68c590cb6117c24d81ab0b45090644083f50f99087641e826f0f6503a607481d6842b107c456402f842a00dc0178aac842b1cac59c40318062242c516802514e908465188ca914a906c61a98aa2824f1c9c1b684b3096a0be2090c6930c75042e2798cf681b31e3c334406d806e06c201ac0350066338201fc28300da0d4c01f409d806623b4034407d84be009c1d2839b074e0c441a48347043901b654b8a9d02f629c201fc2811781009e04e810b03d2071c01383a702cd009e08581bd0612049c0f4801704ce027401f83a5011e0bf41cd83a705c601f402e8121020201b406c81ed042a09d41088026842b005c1338215004f1bcc075802680db07a404e801702a9009e0138261048201b434b86bb084e0d6c05088e70a160b02085c1e9074a1b3c093810b0203097c299409d813a07a401f897f03da040402c839b13be04ac082409d824e094203ec07d01390a9e5a88ad3169e2cbc39a8b4a84c32bf421e8ad3010a0e3457c4127874e07a400b803f04c2049c4bf839b0255049e130839b024d09860f4801706120bf40408101091e1a8c18482fd07360b8c1ca86f304c10a0657382a7178909fe140827e8577147c5eb42ab83d208ea153c17b16550a362e7811c85070a0c571828d06122b92146c34914c207b41a38ae6850732a45674031806200ac01b8a1085031f4c13786ca84ff1f8c45b427184be1c32081c1b50205099614687bb0f790226207808884bb17d408e4253805232c2127c09b008109065ec8bd5165e05ee019817a843308641e2421d94fa29ac5668a0f02f62b1a10cc25d0f3a0f1c3d1417b8c7616cc2cb85ab0c2a30d461983cd186d0596579835314c9048e159812281cb30145a78bbf15fa2fc40728a5c824713440918500825b308c68d41238556280c351808f075a12d40cf84bf04820874303817b025a06240918c5d059a155c12783750f421bcc1738165043223041bb87e882cb1e840b284f9131617c426d865704a60e141e1879684a7236c3cc8859092e11ba127c79f06b61df43a288468247048c1b780eb01bd090611282b0800b001415d4205800a16920e2c00505010676002868482c700142ee415f800a11620aec0051855056e00282708173001405c411f800a058a08ec0050cf5012e002864480770e2c3554005800a00ec08e804b061226ca025c00502be00ee1808205023e32a413f4005800a047c01d89c102b607b41a68a0080770e7401d4005823e001401d804b07522532025c5a10c2e174c002827f059e0c540ae4005800a17e42b886150b420672002c3db07ba012c1c8838f000a0fac170404b8c2e174c025819d85d20c6c01d819d048207141d4893e84830c54129419d84820674477404b8c2e174c120804b049e09941898900849f012c30b85d306360c5412781c504a5056e141834f02b50a0e0ad811f04be0d4c4e4419d8752)) (q (ReplayFast.packedGroup 6 0x253c66b88f10142136c6128cc5016505ee27983e682b7128c1d741538ad6094a09fc183056104ce0c9842d081a0d741f282f70b55045614f827719cd043e04f818502bd03f644b84791125032e03b8b410a422cfa054c077166232240424081976601ee6548b2a806700cc0e58060806700cc0308b21010204d403d81f6810300cc03080f9022a2a440f48ba303ca2ddc0998bb3164203f42928151171606fc5b08737060602045d480cb0506043c0548c6104ee2ebc2d5869b19cd032e06586ee822b00cc04781f681f300cc12f86e28067018407c839b074e0e940e5807d006503e6186806180c2097c523406180c229141a9802714290186030834d03da291a030c34f1429013604f8119022a04fa016c7790f8e0614016888110fe159c10e82d7067e0132016c8810ef20e1c43f816d005a1f1c1368ceb0c6a18cc3118c5910f633ec22688810ef2349c421402d82da1f1c43f884319d618dc610863318b218d43118779030a054c030863d1102158437a86f9013e122c129866302f6056c07c802d05b905ee2268cfb10f500de2b48036809f0a8c02740ed813603b20bcc26f030d05d600881f0814f09cc053414984be2c720a1c029051101c60158216805b00b4038403b84be00ea072c2bd048e0924072412d871204b4372413383da07da068c191026605e203bc1211659019e00981cc809f0824073815c806700cc0bd80d102920192019c17500662d445a58b4d081e131416a84a3017e197c3328661009e165c2ba83b3076a1a2c5a380dd12262d3c0df8b0b032a10bc17b8446806705d415d841302ea050c01981a70b62194c03b806704be30120bac283087a2bec57c86e715a503460688b4c829305ec209814309e605d20a1cc07015205140a18bd903d20372032c0650505034615a8b2480db01b40a4834b14a901b60a48345143500be1ae8cb3005d00de24580d0806b01b401b803483ab2e7c6028b4f170e31fc5eb4059869a2d3a006c0590019029e02c80a682ab01640aa41d180b20dca095c059025506ce02c82c48363016428641a980b213fa0b0c0590921057602c840882b305640ae8353142d05760138a4903da0d34525415984be292a0a9c16119d504f6209840d1665008e01185a90bae16c40d28b1308ae2cfa097c23f087d0486090802714e5048612f83531665044600b859a81eb044407a834d179903d607a811184be2f6a07ac0270361007634b801c80b706a402d85b107e2116a06ec0d7195229e206bcaad074a29e45618aad074e299c556839b0571034e0c5809f04ea0b22064c09f023a06742e782450cc50316216842f16c901de20e812080df10740f7405b8a420f22028ca7906a62d3a027c4c508ba0e4a01cca7d069e2cfa017c40d01920f22011c0c50959003628683bc80171294161400788ae1182001c003170207940eb800303ce2e02001c00304be2fc2001cb3908ae03d4011800714a200345e4800b00062fcc0098bef03a2054c2d585c103b201bc292829f026a310a001c4570832148401785c103b2000c03781a50b62179418f829e805f16ac1f0400b81ea2ce420c800a801b03d459c841903d2002e556802f1281001e0278aad056e2ce407a8029083201445d681a50b561704635803908ae075424581d900ee01bc00680070b6217942e885b70ae2008c0278aad007a26e421a800b172a032c06b80dd07de06cc5b4848d03f2016c62c80d317b9037659c8029083206942d886530b5616dc01e819307e603745f780130cde2fca06ec359085a2da402d8bdc81af08fc2df80d68017076403b800b000e075424981fd03fe090c255828d03f1035e59c8291005210640d285b10ca60ba2028c023167200a407a841900a22fcc0098bef06ba16ac2db81bd16d2251c11f85bf172a17541d18bec80a3008c0278aad002e2ce401480f508ae18c42d585c103b201bc651404f967200a407a8419128100e659c802901ea115c20c81a5079216ac2e08cdb155a07a42928bc8804703d422b8b3908322bbc019802300722eb416c81a50b5617040ec800b199d00e60118a5115de03d459c803917de0d742d585c119b62ab415b8aef1672106407a8525028a043a01cc26701ea115c59c84190886004c5f9863b0b5616c42d785c10bca194466d81d5155a07a45e4852108f6043c14e848b027a1422011c1c716722bbc01980f508ae10645d681a50b56170466d81d9155a001c005806f0046004c5f782b715de051459c8aef006606942d885e50b5616dc06e829b05c209a41ac8b688047016401c8b3915de00cc0d285ab0ba216dc5f9812f199a2fb45ca84bb01ae008c028804f04c208fc3c1815881eb2ce420c827705322ab416082e701ea04440978bed19c61a02097cb3917e62bbc31d85b10ca604bc5d6411185ce2fcc59c80f5175a0b0413b84570832064c4dc80cb02222044673821f044e1d5c24e8bc904fa14841f082f50b5616bc328815d08f504461608299155a00f417380f504ee0bac5058111013230e2175cb3907c216c4329822705d32f245f98b39073e34a45f640f585820a6455682e90196088c07a42e995de0b9c5f982c1053209dc1748bed0d02339c1108cfe85d32ce431d85b10ca62ab446a82b685cf0b0413b8a0315de0a6455682b7028a0b0413b8a0315de2ce420c80a9073a2fb2170c1bf05b1) (ReplayFast.packedGroup 6 0x251a000c06700020794410801100b2088c01a81c9044a007c2d885e50ca616cc2cb85ab0b6e09cc0de819b04ce00cc15e800903f600ec13b804300820134290805b0cde0a7424584351172128424f825c809b32a402c803515e62fe4026821116da04e40448947021e30ea021cca900b200d400f85b10ca616ac2db85c10336056404280f502d62f445be836716c605bc00783bf013e251c03c815e807732a40478067002201641118035044a007c2d886530b56066c019800903f6339c01d8041008612744a84043898e19bc28c876b08a6147465783fe808332a402c8035003e16cc2cb85ab0b6e10f45fd8bfd14ae2dbc09c8d0f128e02340878d00807703d40b58bd116fa2d8c14a8bca8003019c139800902ea021c0c881c9037a000401d81e10802029201dcca900b2019c1118041002200d4112801f0b62179432985b30b2e16ac2db85710852066c1338033001207ec13b820d009e1814215804300aa05f418c828106ea02ec04e803b15b229945798af114460cf46808521006e03da01dcca900760d5c1768c771552148402b409d9952016401a843d17f6295c5b7809d0272163c05b8536817732a402c8159010a03d454f836717a22d8c0b78399026e02de0878946814b019c0c88273001205d40008cb503c211b41fe84e90342049c2b64067805a029407880668163008427382010199019e00480bb014a144405280090176004c06180d30132023c02c824f040616cc2cb8067096a00d409a803301620a0c05b819f0c0a049407381b909aa0572069c0090176140405240c380b20024052824f0176019c12d84d504b206a40e8809903bd02c602c80ef0042139c066809f0ace0a2a052c25f014a070406182551952000c07786e2814b097c0618059039a10fc05885bf0012034c1cf85330149034e0048ca901c1030e01680c30012004c12f870b0066277c06983130ea60d1c0b540c38162030c115802c818702c400480c281c303d402c8159043622845e340c384be00b438580330186277c06940c384be030c0d185b10ca616cc2fe805902b203d433486ff17a20e7c6818bca8163002405d802d09a6002405d8013005a02c405d839d195201640528159010a03d40708ba2814b097c019805901a632ac052883904321afc147842506ea00da069c059016b0ffc12b8201103502c600480bb0026002405d84d509a60164033825b096a02ec02c8067036e02c463e838b063102c60b0856d034206c408240098012089c0164009801208a4016406d84b606a2004c1e90011019604f80b30ac20942004c009044200b2004cca904be066c02c8035034a16cc2c0802d032601941898305000601b469082d301a60d2c05884a9050e2f8c004836280cb066c02c8035034a02d40eb830100ca066c0d285ad0aea16cc2c085ab0ae22ecc5da8a911752238419f82d10266056c67840d394ca15ec55440658b62194c2d9858100ca2bc42bd8be0816b01640308a1914aa295c529834b0216000c1808a4c80db01b450d406581c210f4032816e809b2bcc5fc850f16d9012e0f889910bb10016066805f04fe00842ad850301a60012019c0b510a200cc05a87be806700b4019804d009500ce05a87750226045c137856907aa0de40198858822f02d442e404b8096217a05ac0b50095044e08980b510c1044e42d85190097012c1e788628097012c1e7885510c20e2429f87c2809700b41e7804d0eed0016025800480f72cfc03d8b548213080439f41018756346a07fc3a7019103f61d480d881f70e941d380ba81f308dc01640eb81e200b2072ca7d156a33bc67b40d9846a00b2064c239005902ee11e802c812b02d404a8768816b097c227802c812b0f3c3b24063802e053411b403383160b2c2f7866d0c46167407d8c9d0b3e05e464684e1008e018c22282ed055230da016c16d012a1d7c26080330a7e00b204ac095098200cc01680b502da14fc06c80bb011e03243dc40bb8566040405d8271183204fa06cc033012a130406c80c9031a0d4c37040d987a21ffa064c09f025902d60e180b5012a00b427b85f10cae17cc2c684c10066159c0a940b590960f3c0194095898200b43e6816d0a7e00ce39f8847016a1df4449802d09ee17cc2c680330982223c65b81cf011e05d43be80fd012a0acc40640b58efa224c01684f70be2195c2b484c1198e211a019c89309821df40198847091600b40c584f70a1217b42218c590376198a050c0a119e1024e1a9879480f70364586405782820a7a026c25f089d012e06680210096013402f8021030a033412f807501fd012e0c2848b013e0af402b88a7009613b424d865b0b1a042408f404b830a012c0ce858d0211015e245809f057a0394064404d83121d1c41087c5019a008404f8113023209fc15281cf00ae17342c68369016500163a38821019a122c010809f057a099c0bf87ed0faa1acc357807b09ba001408b81631842172c23980b3016a024c026407b819a122c01082bd0fda1f5426e80c880eb099401087c5055e017c06682ad110e1d1a02fc6a504d61f3a019c05f00660d3402f803304be01ea035c719167d016612f8059062a0c440eb405986220c54035800319520162035c31500be071c07c806b060e03ac0d981bf029e01d407740df873a037a02cc027000607b402c41838e4633c40c280a199ee))) (q (q (ReplayFast.packedGroup 6 0x1e03b834316650006003800b000203f40f48008801700bc004c007001200040f5800f01f1002600580590012162a005c3a5000e000407f40098012002c003800f800207ac07e400b8012001c00081eb01f1002600780070002002400980f903d200da004c009000e000400c8029005a003c20b81a50b5617440038059039a007400480110002002c119839f003e006c1a28301157604c40ea401b800204bc00d401f882e06942d585d1000e01640e6800117362fdc09781d28017003c0088ca90002001c5d98b9b17f2002c5fe401d801e004401480070002007c0e08013033606942d585b71952007200fc009000e000400f801983d2006200fc0090022003c0148417034a16ac01d801f069e0024008800f0052105c0d285ab0076007c25f803d0b5a15d42d985810ae201645648ab501ca08540ed89150e46253c27a870e803f00a40008bf915622f8c0238cf101220e8c00f403d800e003c20b80110012036c470843b176d00ee014800f082e06942d68575002200ec6548bf917fa048c5f1403b801e001c0088080806f0c4c0eb402f800e00040f480f8803f2e6c0cc8bf6803b2ecc5cd8be30c422db200dca8f03a62b1a00cc3a901f100460038001002203e41d48008802300b4004823303d200440e08353001e00a44b085ad0aea001c00c830119522acc5488aaf02462aa200cc1ad035e348c0bd80dc8023001c12a81d7001f0e9c004cca9000e0004007800917362bcc1428bb2801f0d340048419000e000406c81e901aa059405e817103ed00260038001074a0322003cca90022003c02c800714aa00a40008b9b039206f420b8bf916da06942d585ad0b8215c42db85d10aea251c618824d04960f4c0018009011e07a40f28bcf170a281c0fa81f306aa1834307835f129e0c045f1400997f2105c02c8a55005227140008b9b15620cf42b18c3b0916158410980af0156058c32d84ab0182047a003c01d000e00b4004822d00b2006c0ac83e10b5608c40f2833702220062003c02d001208b402c801b02b20f842d58231001e000451f8a57000e28dc0f2801d80b2007c00dc34d039200b40048231045a0044000801b00c600f44bf859b073e14cc095810480370044007800101aa00b4004822d005225842d585b7046210641338193037a0cbc3a1853308c6001c29084a5005e0c8c23a8445003a0fcc6188c3b111e1ce2004c34d005a003c02c801b001200dc511822f02b2000451f833b028a293c0a88131146d00de00082aa80130d340e4803b0012003c000802d0476006c0f28001173203d45c18327073a2fd2004c0330036003c0168059006a25842d585c10ba216b42ba803b037a00fc000823b097e002404785b10bca16cc2c085710832004413380410306000c20c8525028a0a840178037060230ec5b24041801e000c047826703060c045e3403f8002250c1e983ed07de2d8c5ae81e509262d6a004c00f0076021400081c915e2252456f801b00b200d44b085b10bca16ac2e885b70b8206f40048ad90496093461881e515ba054422b8279092607d40f98525030204ec1e484350956067201dc1e900370d341a9800f00b200d44b0801b0b62179454f81750e2e149419d829f08162aaa00fc00f0022162a00ec3531505006e0168011045e0164007803512c232a400080d50082118a00cc00100b2296c52080071471003e016800f00020b3a007c1e9005a0064117830f002208b402c8a0f003e16c432985ab037a000419c82fd001e28cc50e8a2714b202f41688049189a078c51d400f80b200fc0074019805a08bc1878011045a0164507801f0b66165c0008019003600745d0401b861e115200cc2fd005a08bc1878011045a0164507801f0b66165c03781bd00760064021801b15b62dc405e82d106c2050c678401b87a6006c16640438b5a15d42d585b70022099c0008ae116be2e744a38c3105a20d841f18cf1128a061405180b902850066008800100322a3a01dc02d045e0c3c008822d00b2283c00f85ad0aea0bf40de803b040e250c2d5857100de099c156882106a6028455b403b802206f4016803b045e0c3c1168059141e007c020c5b10ca600fe252867480770b7c00086fd06a60f4c18480d6803300b41178011045a0164507801f0b5a15d42d585d10b6e01bc00c401d861e2c04564801b817a30ba00cc02d045e08b40de8011159a29ac5438c63199a143c618808d127630ec27781850916027c0e281e31511003e1a98a1e800300b40008027001e00ec0ba82230022089400c8001073609dc187806f034616c42f2808b00fa0c24358801d028e0a7a00cc0010eda0e6c1398175010e26441dd801b0032020c34c80d0803700041cd827302ea021c4c883bb0eda193406782fd061205a400d80d0807700041d3800f00fe0002007c1eb0546003c6738221044e07a4114803f001e00cc15682af05460884148800100fa0012007c2ad00020c3c1108059039a06dc0da82af00020e6c17182e5001b0034082400980122bc2000c0010059002656c89471445000603380010022088c0e48225037a099c019800903f604d402c8035003e16c42f286530b66165c2d585b703360af4654800f00820134337805b0a42128424f848b1a3e0a842b0811d0bea063a007c059006a056404280f506ce2d8c5e8800f01c605bc04f81850172) (ReplayFast.packedGroup 5 0x2c9c5918b21032e01cc05f807080130c2403e800100a1000e0e38001005a0054118800f003200240ab802700160d1c1a68002802b0004016800904e6003c00c8135002a2d545188b4f16b22ccc00b8b3f004e0d2453e4015805a00240078019037a0054078801f02ad005601680090032009c3b6400f8012003c1848301003206f4016823102ce1a8c02e8157044a03b404c80de801f000401683090032002409a8273001e00545aa8a3116b22cfc00bc0010896148c33484a5094617fc0a48b530bd2045200ac1bd003200b4004827306020c2400a80170d46059c02e81e502aa04a4360401580020c24049400f800201dc1a68b3280172d3c1a08b3e801300040de802d00320024013800b002a08941188035001e0d341a08b4e802b00040138821037a00b400a802316aa2ccc5188b4f16b200740008b0d008a00ac5ac8b33082e00b411d8ad503f61a242ff807b0b4e0bec2cc8583015a04e40af8068804706f4013801f869a00560008417167e2c1c59e8003019610bc03589430c96079432889631625002e000802d0012009c20b808f003220840de83750602002c5aa8b3314622c345a28cf3167e00545ac82250462052456a80bd028a16ea00ac001005a2ccc00a8ad5003b088c2088148802b00ac34685f90bf6169c17d85b70aea13bc6188caf03b5002e0048019037a002c1a6802d004e08c401a8225001f009c0f2839d003d002e000802702360d34000802d0476009c180841704e606f45168b07166a2cf40628b09032a07945898457002a0e2c1ab82db093a157c3c040098002007404b801d003200b400482250002002c0f84009800200b400e80190012088c0078b55166628c45ac814908222cfa007c00101250026000830106ea00b400e8031082e00641398821037a099c0048b5514fa2ccc5188ad5161a1c545ac8b4519e62cfc2dd857d05f6169c05580b88013105c4108023000200c40f88033039e00a40048351142229bc52f8a7f1612003c1be81070b4e17fc364820480530004016823b145a2cd453a8b4100ee032c56881410c920cfc59d88dd19ce253c13b85e68047000453d8351167900761d2802d0032008c1118001141e0cac184812105be01f41cd801c80470c2417e802d00320e0c11d401983d200b40de8221045a08bc00c801b8002024c00d401983c6000418482fd05be283c195807d0031007e0008417160e2c645898c27167a2cec21782790045007600080d715a60504153401b800200e200cc0010da22c6c06b8b0b15a62d3c58a84331685004600080f5027a02a2007c033041e1cf40808094801704c42ef4009800201dc599835114e5)) (q (ReplayFast.packedGroup 4 0xc3c12f801a800b000c009800d00060c3c12f8005006d00360e4800384be000c016400993be00b2003c70b00590016671802c8007016400280030012003400380f1039a0364007802701360264036828e801b000c0028009000e073418480ed001a006a007c5010479003601980530132036403680b0800f001c0f280fb0035001e0bb80110019000600780b50002001a008c00101f6046a006c177158208f404781cd01f620840d58033001a0a3c053839d001e031c0ac8085021a0042007c001001e2cba006c08f10420dd400a80a7001e00340b98158802b03340108747110e017a007c29707fe019412b400d9042025404f80b30b0e3164331845f0a72052c3f587e105263282004c001000a000c030800903ca29c40ee8001004a2ca4595840d05fa0c245918b2504f60b1a004c001165605dc00080270011002e00080e880130d34590400580b2000c00281e9055e002c0048032801700045958a7104c60c240054009848204243c24005800a07a41d2801a800b00b41568003000a0e9c214802d044e07a4079839f03ba01d40818365001900160f181e9005a0a8c14880010ada000c064832b039a00b467a8009000a0d9412d820b02ba0afc00080090bbd002e1a88b20800b000401981cd087e339c1478375000a01845878a710506) (q (ReplayFast.packedGroup 1 0x97c019800b000e004404780eb10420c4c004800080230034001800f0026097c187800b000e012a005c00d0006097c187800b016200ca007c00303d2) (ReplayFast.packedGroup 0 0x59000a000c009800f001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17806 : (runProg 6 (evenMask 217) (s17806,get4 s17806 0) p17806).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 33] [30] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h38 h46 h82 h84 h86 h88 h100 h106 h108 h110
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u36 := (R u100 Z1818 100)
  have u102 := (R u38 Z1924 38)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u106 (R u100 Z2270 100) 106) 108)
  have u112 := (R u108 (R u106 (R u100 Z2279 100) 106) 108)
  have u124 := (R u108 (R u106 (R u100 Z2282 100) 106) 108)
  have u76 := (R u108 (R u106 (R u100 Z2283 100) 106) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s17806 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5094 u87 87),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1259 u26 26),Z6667,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u113 Z2534 113),Z7801,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3642⟩,⟨⟨(R u65 Z227 65),(R (R (R Z5539 u26 26) u96 96) u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1464,Z6919,Z1464,Z1464⟩,(R (R Z2800 u102 102) u120 120),Z3884⟩,⟨⟨(R u79 Z550 79),Z6019,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u108 (R u100 Z1849 100) 108),Z7170,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,(R u63 Z3127 63),(R (R Z4406 u26 26) u112 112)⟩,⟨⟨(R u15 Z761 15),Z6250,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2040,Z7446,Z2040,Z2040⟩,Z3357,(R (R (R Z4824 u26 26) u72 72) u124 124)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5136 u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1315,(R Z6731 u82 82),Z1315,Z1315⟩,(R u113 Z2568 113),Z3716⟩,⟨⟨(R u15 Z309 15),(R Z5603 u96 96),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1526 u22 22) u26 26),Z6985,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,(R u49 Z2917 49),(R (R Z4034 u72 72) u112 112)⟩,⟨⟨(R u79 Z645 79),Z6064,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1911,(R Z7228 u82 82),Z1911,Z1911⟩,Z3195,(R Z4506 u124 124)⟩,⟨⟨(R (R (R Z885 u20 20) u22 22) u26 26),Z6454,(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨(R u106 Z2171 106),Z7630,(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3460,(R (R (R Z4899 u72 72) u112 112) u124 124)⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z5192 u124 124),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1343,Z6810,Z1343,Z1343⟩,Z2645,Z3769⟩,⟨⟨(R u1 Z423 1),(R (R (R Z5739 u96 96) u107 107) u112 112),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z7020,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R Z2987 u26 26),(R Z4120 u76 76)⟩,⟨⟨Z688,Z6110,Z688,Z688⟩,⟨(R u46 (R u38 Z1935 38) 46),(R Z7256 u82 82),(R u46 (R u38 Z1935 38) 46),(R u46 (R u38 Z1935 38) 46)⟩,(R u63 Z3247 63),(R (R Z4682 u107 107) u120 120)⟩,⟨⟨(R u88 (R u84 Z1003 84) 88),Z6547,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z2347,Z7676,Z2347,Z2347⟩,Z3517,(R (R (R Z4964 u76 76) u87 87) u124 124)⟩⟩,⟨⟨⟨Z146,(R (R Z5507 u87 87) u120 120),Z146,Z146⟩,⟨Z1390,Z6889,Z1390,Z1390⟩,(R u113 Z2731 113),Z3843⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R Z5868 u124 124),(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨(R (R Z1736 u36 36) u42 42),Z7105,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,(R u63 Z3031 63),(R Z4322 u87 87)⟩,⟨⟨(R u15 Z735 15),(R Z6182 u82 82),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2004,Z7333,Z2004,Z2004⟩,(R u63 Z3269 63),(R (R Z4738 u72 72) u76 76)⟩,⟨⟨(R Z1075 u87 87),Z6603,(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7738,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3598,(R (R Z4999 u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5104 u26 26) u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1264,Z6707,Z1264,Z1264⟩,⟨(R u113 Z2540 113),Z7830,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3651⟩,⟨⟨(R u65 Z238 65),(R (R (R Z5574 u26 26) u107 107) u120 120),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1494,Z6944,Z1494,Z1494⟩,(R u63 Z2814 63),(R Z3966 u124 124)⟩,⟨⟨Z573,Z6027,Z573,Z573⟩,⟨(R u108 (R u100 Z1855 100) 108),(R Z7179 u82 82),(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,(R u127 Z3153 127),(R (R Z4413 u26 26) u124 124)⟩,⟨⟨(R u15 Z765 15),Z6286,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2050,Z7567,Z2050,Z2050⟩,Z3394,(R Z4848 u72 72)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5145 u96 96) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1321,Z6747,Z1321,Z1321⟩,(R Z2593 u82 82),Z3742⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z5607 u96 96),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R u86 Z1535 86),Z6992,(R u86 Z1535 86),(R u86 Z1535 86)⟩,(R u49 Z2929 49),(R Z4046 u72 72)⟩,⟨⟨(R u79 Z656 79),Z6075,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1920 u102 102),(R Z7235 u82 82),(R Z1920 u102 102),(R Z1920 u102 102)⟩,Z3208,(R Z4536 u96 96)⟩,⟨⟨(R (R Z889 u22 22) u26 26),Z6494,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R u108 (R u106 Z2178 106) 108),Z7643,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,Z3467,(R Z4908 u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z5429 u26 26) u87 87) u124 124),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1351,Z6829,Z1351,Z1351⟩,(R (R Z2670 u20 20) u36 36),Z3794⟩,⟨⟨(R u65 Z437 65),(R (R Z5749 u96 96) u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1630 u24 24),Z7034,(R Z1630 u24 24),(R Z1630 u24 24)⟩,(R (R Z2991 u26 26) u42 42),Z4144⟩,⟨⟨Z702,Z6129,Z702,Z702⟩,⟨(R u46 (R u38 Z1939 38) 46),(R Z7270 u82 82),(R u46 (R u38 Z1939 38) 46),(R u46 (R u38 Z1939 38) 46)⟩,(R u127 Z3253 127),(R Z4704 u124 124)⟩,⟨⟨(R u88 (R u84 Z1014 84) 88),Z6563,(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R u46 (R u38 Z2356 38) 46),Z7690,(R u46 (R u38 Z2356 38) 46),(R u46 (R u38 Z2356 38) 46)⟩,Z3536,(R (R Z4974 u26 26) u76 76)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z5516 u26 26),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1400,Z6898,Z1400,Z1400⟩,(R u113 Z2739 113),Z3854⟩,⟨⟨(R u106 Z492 106),Z5915,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R Z1786 u36 36),Z7118,(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R (R Z3068 u107 107) u124 124),(R (R Z4356 u87 87) u112 112)⟩,⟨⟨(R u79 Z744 79),(R Z6195 u82 82),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2016,Z7355,Z2016,Z2016⟩,(R u63 Z3273 63),(R (R Z4750 u72 72) u76 76)⟩,⟨⟨(R u88 (R u86 Z1116 86) 88),Z6622,(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R u49 Z2510 49),Z7745,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3604,(R (R (R Z5008 u76 76) u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5113 u26 26) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1271,(R Z6714 u82 82),Z1271,Z1271⟩,(R u49 Z2544 49),Z3684⟩,⟨⟨(R u38 Z251 38),(R Z5580 u26 26),(R u38 Z251 38),(R u38 Z251 38)⟩,⟨Z1500,Z6972,Z1500,Z1500⟩,(R u127 Z2849 127),(R (R Z3990 u72 72) u87 87)⟩,⟨⟨(R Z590 u44 44),(R Z6035 u82 82),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R Z7191 u82 82),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,(R u127 Z3164 127),(R Z4418 u26 26)⟩,⟨⟨(R (R (R (R Z810 u72 72) u76 76) u96 96) u112 112),Z6402,(R (R (R (R Z810 u72 72) u76 76) u96 96) u112 112),(R (R (R (R Z810 u72 72) u76 76) u96 96) u112 112)⟩,⟨(R Z2105 u42 42),Z7586,(R Z2105 u42 42),(R Z2105 u42 42)⟩,Z3412,(R (R Z4858 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5183 u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1330,(R Z6762 u82 82),Z1330,Z1330⟩,(R u49 Z2609 49),Z3756⟩,⟨⟨Z366,(R Z5655 u96 96),Z366,Z366⟩,⟨Z1545,Z6999,Z1545,Z1545⟩,(R u113 Z2943 113),(R (R Z4078 u76 76) u96 96)⟩,⟨⟨(R u79 Z660 79),Z6090,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u38 Z1927 38),(R Z7242 u82 82),(R u38 Z1927 38),(R u38 Z1927 38)⟩,(R Z3227 u110 110),(R (R Z4544 u96 96) u120 120)⟩,⟨⟨(R Z940 u20 20),Z6534,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z2214 u44 44),Z7649,(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3493,(R (R Z4917 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z5460 u87 87) u96 96) u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1364,Z6841,Z1364,Z1364⟩,(R u100 (R u84 Z2683 84) 100),Z3813⟩,⟨⟨(R u65 Z447 65),(R (R Z5824 u107 107) u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7043 u82 82),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u106 Z3008 106),(R Z4168 u107 107)⟩,⟨⟨(R Z719 u110 110),Z6142,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R u38 Z1943 38),(R Z7277 u82 82),(R u38 Z1943 38),(R u38 Z1943 38)⟩,(R u127 Z3260 127),(R (R Z4716 u112 112) u124 124)⟩,⟨⟨Z1038,Z6574,Z1038,Z1038⟩,⟨(R u46 (R u38 Z2363 38) 46),Z7696,(R u46 (R u38 Z2363 38) 46),(R u46 (R u38 Z2363 38) 46)⟩,Z3553,(R (R Z4978 u26 26) u76 76)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z5521 u26 26) u96 96),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R (R Z1416 u20 20) u26 26),(R Z6905 u82 82),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,Z2753,Z3863⟩,⟨⟨(R u106 Z504 106),(R Z5962 u82 82),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1791,Z7134,Z1791,Z1791⟩,Z3084,(R Z4370 u26 26)⟩,⟨⟨(R u79 Z748 79),(R Z6207 u82 82),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2028,Z7368,Z2028,Z2028⟩,Z3318,(R (R Z4764 u72 72) u112 112)⟩,⟨⟨(R u86 (R Z1127 u82 82) 86),Z6631,(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨(R u49 Z2518 49),Z7752,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3617,(R (R Z5047 u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5123 u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1283,Z6721,Z1283,Z1283⟩,(R u49 Z2548 49),Z3701⟩,⟨⟨(R u86 Z281 86),(R (R (R Z5584 u26 26) u120 120) u124 124),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1516,Z6979,Z1516,Z1516⟩,(R Z2883 u24 24),(R Z4002 u72 72)⟩,⟨⟨(R u15 Z621 15),Z6054,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u100 Z1867 100),(R Z7217 u82 82),(R u100 Z1867 100),(R u100 Z1867 100)⟩,Z3177,(R Z4458 u120 120)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z6426,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2135 u107 107),Z7594,(R Z2135 u107 107),(R Z2135 u107 107)⟩,Z3420,(R (R (R Z4890 u72 72) u107 107) u112 112)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5188 u112 112) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1338 u82 82),Z6785,(R Z1338 u82 82),(R Z1338 u82 82)⟩,(R u113 Z2633 113),Z3762⟩,⟨⟨(R u1 Z408 1),(R Z5704 u112 112),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z7009,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u113 Z2956 113),(R (R Z4108 u76 76) u112 112)⟩,⟨⟨Z677,Z6098,Z677,Z677⟩,⟨(R u38 Z1931 38),(R Z7250 u82 82),(R u38 Z1931 38),(R u38 Z1931 38)⟩,(R u63 Z3234 63),(R Z4551 u96 96)⟩,⟨⟨(R u84 Z953 84),Z6541,(R u84 Z953 84),(R u84 Z953 84)⟩,⟨(R Z2342 u110 110),Z7660,(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3500,(R (R (R Z4952 u26 26) u76 76) u87 87)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z5495 u87 87) u107 107) u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1381,Z6854,Z1381,Z1381⟩,(R u49 Z2713 49),Z3830⟩,⟨⟨Z455,(R (R Z5853 u107 107) u112 112),Z455,Z455⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7058,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z3018,(R Z4184 u124 124)⟩,⟨⟨(R Z723 u110 110),Z6163,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1978,(R Z7292 u82 82),Z1978,Z1978⟩,(R u63 Z3265 63),(R Z4726 u120 120)⟩,⟨⟨(R Z1048 u22 22),Z6595,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7717,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3561,(R (R Z4987 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z5531 u26 26),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1452,(R Z6910 u82 82),Z1452,Z1452⟩,(R u38 Z2767 38),Z3879⟩,⟨⟨(R u15 Z518 15),Z5994,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1817 u107 107),Z7152,(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R Z3095 u44 44),(R (R Z4379 u26 26) u96 96)⟩,⟨⟨(R u79 Z757 79),(R Z6227 u82 82),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u38 Z2033 38),Z7426,(R u38 Z2033 38),(R u38 Z2033 38)⟩,Z3325,(R (R (R Z4815 u26 26) u72 72) u96 96)⟩,⟨⟨(R Z1154 u24 24),Z6648,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u113 Z2527 113),Z7766,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3632,(R (R Z5053 u76 76) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5098 u87 87) u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1260 u26 26),Z6670,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u113 Z2536 113),Z7820,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3644⟩,⟨⟨(R u65 Z232 65),(R (R (R Z5540 u26 26) u96 96) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1465,Z6922,Z1465,Z1465⟩,Z2806,Z3885⟩,⟨⟨(R u79 Z555 79),Z6022,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u100 Z1851 100),Z7171,(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R u63 Z3128 63),(R (R Z4408 u26 26) u112 112)⟩,⟨⟨(R u15 Z762 15),Z6254,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u38 Z2044 38),Z7450,(R u38 Z2044 38),(R u38 Z2044 38)⟩,Z3359,(R (R Z4827 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5140 u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1317,Z6738,Z1317,Z1317⟩,(R u113 Z2569 113),Z3719⟩,⟨⟨(R u15 Z320 15),(R (R Z5604 u96 96) u112 112),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u86 Z1531 86),Z6989,(R u86 Z1531 86),(R u86 Z1531 86)⟩,(R u49 Z2920 49),(R (R Z4038 u72 72) u120 120)⟩,⟨⟨(R u79 Z646 79),Z6070,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1912,(R Z7229 u82 82),Z1912,Z1912⟩,(R u46 Z3196 46),(R Z4508 u124 124)⟩,⟨⟨(R (R (R Z886 u20 20) u22 22) u26 26),Z6462,(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨(R u106 Z2172 106),Z7633,(R u106 Z2172 106),(R u106 Z2172 106)⟩,Z3463,(R (R Z4900 u72 72) u112 112)⟩⟩,⟨⟨⟨Z88,(R (R (R Z5420 u26 26) u87 87) u96 96),Z88,Z88⟩,⟨Z1345,Z6816,Z1345,Z1345⟩,Z2647,Z3773⟩,⟨⟨(R u1 Z424 1),(R Z5746 u96 96),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1619,Z7021,Z1619,Z1619⟩,(R (R Z2988 u26 26) u42 42),(R Z4130 u87 87)⟩,⟨⟨(R u46 Z689 46),Z6118,(R u46 Z689 46),(R u46 Z689 46)⟩,⟨(R u38 Z1936 38),(R Z7258 u82 82),(R u38 Z1936 38),(R u38 Z1936 38)⟩,(R u127 Z3248 127),(R (R Z4688 u107 107) u124 124)⟩,⟨⟨(R u84 Z1004 84),Z6558,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u46 (R u38 Z2350 38) 46),Z7685,(R u46 (R u38 Z2350 38) 46),(R u46 (R u38 Z2350 38) 46)⟩,Z3521,(R (R Z4965 u76 76) u87 87)⟩⟩,⟨⟨⟨Z152,(R (R Z5508 u87 87) u124 124),Z152,Z152⟩,⟨Z1392,Z6890,Z1392,Z1392⟩,(R u113 Z2732 113),Z3847⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R (R (R Z5869 u112 112) u120 120) u124 124),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨(R u106 (R u100 Z1752 100) 106),Z7108,(R u106 (R u100 Z1752 100) 106),(R u106 (R u100 Z1752 100) 106)⟩,(R u63 Z3037 63),(R (R Z4326 u87 87) u96 96)⟩,⟨⟨(R u15 Z741 15),(R Z6186 u82 82),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2006,Z7343,Z2006,Z2006⟩,(R u63 Z3270 63),(R (R (R Z4740 u72 72) u76 76) u96 96)⟩,⟨⟨(R u88 (R u86 Z1104 86) 88),Z6604,(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7739,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3601,(R (R Z5000 u76 76) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5110 u26 26),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1265,Z6710,Z1265,Z1265⟩,⟨Z2541,Z7831,Z2541,Z2541⟩,Z3661⟩,⟨⟨(R u65 Z239 65),(R (R Z5577 u26 26) u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1495,Z6960,Z1495,Z1495⟩,(R u63 Z2815 63),(R (R Z3974 u72 72) u76 76)⟩,⟨⟨Z576,Z6030,Z576,Z576⟩,⟨(R u100 Z1856 100),(R Z7181 u82 82),(R u100 Z1856 100),(R u100 Z1856 100)⟩,(R u127 Z3154 127),(R (R Z4414 u26 26) u124 124)⟩,⟨⟨(R u15 Z766 15),Z6290,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R (R (R Z2080 u72 72) u102 102) u112 112) u120 120),Z7568,(R (R (R (R Z2080 u72 72) u102 102) u112 112) u120 120),(R (R (R (R Z2080 u72 72) u102 102) u112 112) u120 120)⟩,Z3395,(R (R (R Z4855 u72 72) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5146 u96 96) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1324,(R Z6753 u82 82),Z1324,Z1324⟩,Z2594,Z3745⟩,⟨⟨Z354,(R (R Z5648 u112 112) u124 124),Z354,Z354⟩,⟨Z1536,Z6993,Z1536,Z1536⟩,(R u49 Z2930 49),(R Z4052 u76 76)⟩,⟨⟨(R u79 Z657 79),Z6076,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1922 u102 102),(R Z7236 u82 82),(R Z1922 u102 102),(R Z1922 u102 102)⟩,Z3214,(R (R Z4538 u96 96) u112 112)⟩,⟨⟨Z917,Z6510,Z917,Z917⟩,⟨(R u106 Z2182 106),Z7644,(R u106 Z2182 106),(R u106 Z2182 106)⟩,Z3488,(R Z4909 u76 76)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5430 u26 26) u87 87),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1355,Z6837,Z1355,Z1355⟩,(R (R Z2671 u20 20) u36 36),Z3795⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5750 u96 96) u120 120) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1631 u24 24),Z7035,(R Z1631 u24 24),(R Z1631 u24 24)⟩,(R u106 Z2997 106),(R Z4146 u96 96)⟩,⟨⟨Z708,Z6130,Z708,Z708⟩,⟨(R u38 Z1940 38),(R Z7272 u82 82),(R u38 Z1940 38),(R u38 Z1940 38)⟩,(R u127 Z3254 127),Z4708⟩,⟨⟨(R u88 (R u84 Z1015 84) 88),Z6564,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R u46 (R u38 Z2357 38) 46),Z7691,(R u46 (R u38 Z2357 38) 46),(R u46 (R u38 Z2357 38) 46)⟩,Z3540,(R (R (R Z4975 u26 26) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u100 (R u84 Z177 84) 100),(R (R Z5517 u26 26) u112 112),(R u100 (R u84 Z177 84) 100),(R u100 (R u84 Z177 84) 100)⟩,⟨Z1401,Z6899,Z1401,Z1401⟩,(R u113 Z2743 113),Z3858⟩,⟨⟨(R u106 Z495 106),Z5954,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R Z1787 u36 36),Z7121,(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z3075,(R (R Z4358 u87 87) u120 120)⟩,⟨⟨(R u79 Z745 79),(R Z6198 u82 82),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2024,Z7356,Z2024,Z2024⟩,(R u63 Z3274 63),(R Z4756 u72 72)⟩,⟨⟨(R u88 (R u86 Z1117 86) 88),Z6623,(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨(R u49 Z2511 49),Z7746,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3613,(R (R (R Z5009 u76 76) u96 96) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5114 u26 26),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1274,Z6718,Z1274,Z1274⟩,(R u49 Z2545 49),Z3686⟩,⟨⟨Z258,(R (R (R Z5581 u26 26) u112 112) u120 120),Z258,Z258⟩,⟨Z1503,Z6974,Z1503,Z1503⟩,Z2860,(R (R Z3994 u26 26) u72 72)⟩,⟨⟨Z618,Z6038,Z618,Z618⟩,⟨(R u108 (R u100 Z1861 100) 108),(R Z7192 u82 82),(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,(R u127 Z3165 127),(R Z4420 u26 26)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z6406,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2108 u42 42),Z7588,(R Z2108 u42 42),(R Z2108 u42 42)⟩,Z3413,(R (R Z4879 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5184 u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1333,Z6777,Z1333,Z1333⟩,(R u49 Z2610 49),Z3758⟩,⟨⟨(R Z377 u24 24),(R (R Z5659 u96 96) u112 112),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R u86 Z1546 86),Z7000,(R u86 Z1546 86),(R u86 Z1546 86)⟩,(R u113 Z2946 113),(R (R Z4079 u76 76) u96 96)⟩,⟨⟨Z669,Z6094,Z669,Z669⟩,⟨(R u38 Z1928 38),(R Z7246 u82 82),(R u38 Z1928 38),(R u38 Z1928 38)⟩,(R Z3228 u110 110),(R (R Z4546 u96 96) u124 124)⟩,⟨⟨(R Z941 u20 20),Z6535,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2295,Z7650,Z2295,Z2295⟩,Z3495,(R (R Z4918 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z5462 u87 87) u96 96) u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1366,Z6845,Z1366,Z1366⟩,(R u100 (R u84 Z2689 84) 100),Z3823⟩,⟨⟨(R u65 Z449 65),Z5831,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7046 u82 82),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u106 Z3010 106),Z4172⟩,⟨⟨(R Z720 u110 110),Z6143,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R u46 (R u38 Z1944 38) 46),(R Z7281 u82 82),(R u46 (R u38 Z1944 38) 46),(R u46 (R u38 Z1944 38) 46)⟩,(R u127 Z3261 127),(R Z4720 u112 112)⟩,⟨⟨(R Z1044 u22 22),Z6575,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u46 Z2364 46),Z7705,(R u46 Z2364 46),(R u46 Z2364 46)⟩,Z3555,(R Z4979 u76 76)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5528 u26 26) u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u84 Z1422 84),(R Z6906 u82 82),(R u84 Z1422 84),(R u84 Z1422 84)⟩,Z2755,Z3864⟩,⟨⟨(R u106 Z505 106),Z5978,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u100 Z1797 100),Z7135,(R u100 Z1797 100),(R u100 Z1797 100)⟩,Z3086,(R Z4374 u26 26)⟩,⟨⟨(R u79 Z749 79),(R Z6210 u82 82),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2029,Z7369,Z2029,Z2029⟩,Z3319,(R Z4767 u72 72)⟩,⟨⟨Z1141,Z6642,Z1141,Z1141⟩,⟨(R u49 Z2524 49),Z7753,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3618,(R Z5050 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5125 u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1285,Z6724,Z1285,Z1285⟩,(R u49 Z2549 49),Z3703⟩,⟨⟨(R u86 Z290 86),(R (R Z5586 u26 26) u124 124),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R (R Z1521 u22 22) u26 26),Z6980,(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,(R Z2884 u24 24),(R (R Z4006 u72 72) u96 96)⟩,⟨⟨(R u15 Z622 15),Z6058,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1871,(R Z7220 u82 82),Z1871,Z1871⟩,Z3184,(R Z4470 u96 96)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z6438,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u108 (R u106 Z2164 106) 108),Z7595,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,Z3432,(R (R Z4894 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5189 u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1339 u82 82),Z6791,(R Z1339 u82 82),(R Z1339 u82 82)⟩,(R u113 Z2634 113),Z3763⟩,⟨⟨(R u1 Z411 1),(R Z5706 u120 120),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z7014,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u113 Z2958 113),(R (R Z4110 u76 76) u120 120)⟩,⟨⟨(R u46 Z681 46),(R Z6102 u82 82),(R u46 Z681 46),(R u46 Z681 46)⟩,⟨(R u46 (R u38 Z1932 38) 46),(R Z7251 u82 82),(R u46 (R u38 Z1932 38) 46),(R u46 (R u38 Z1932 38) 46)⟩,(R u63 Z3238 63),(R Z4552 u96 96)⟩,⟨⟨(R Z969 u87 87),Z6542,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R Z2343 u110 110),Z7665,(R Z2343 u110 110),(R Z2343 u110 110)⟩,Z3501,(R (R Z4953 u76 76) u87 87)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z5503 u87 87) u112 112) u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1382,Z6862,Z1382,Z1382⟩,(R u49 Z2718 49),Z3831⟩,⟨⟨Z459,(R (R (R Z5857 u107 107) u112 112) u120 120),Z459,Z459⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7066,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u63 Z3024 63),Z4186⟩,⟨⟨(R u15 Z731 15),Z6166,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1983,Z7297,Z1983,Z1983⟩,(R u63 Z3266 63),(R Z4732 u124 124)⟩,⟨⟨(R u86 Z1057 86),Z6598,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7730,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3575,(R (R Z4988 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R (R Z5536 u26 26) u96 96) u107 107),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1455,(R Z6914 u82 82),Z1455,Z1455⟩,(R Z2775 u22 22),Z3880⟩,⟨⟨(R u15 Z519 15),Z5998,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u100 Z1845 100),Z7155,(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R Z3096 u44 44),(R (R Z4380 u26 26) u96 96)⟩,⟨⟨Z758,(R Z6230 u82 82),Z758,Z758⟩,⟨(R u38 Z2034 38),Z7432,(R u38 Z2034 38),(R u38 Z2034 38)⟩,Z3326,(R (R (R Z4820 u26 26) u72 72) u107 107)⟩,⟨⟨Z1235,Z6650,Z1235,Z1235⟩,⟨(R u113 Z2529 113),Z7767,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3633,(R (R (R Z5054 u76 76) u120 120) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5102 u26 26),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1261,Z6702,Z1261,Z1261⟩,⟨(R u113 Z2537 113),Z7821,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3647⟩,⟨⟨(R u65 Z233 65),(R (R Z5541 u26 26) u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1466,Z6925,Z1466,Z1466⟩,(R u63 Z2808 63),Z3886⟩,⟨⟨(R (R Z562 u76 76) u107 107),Z6023,(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,⟨(R u108 (R u100 Z1852 100) 108),Z7172,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,(R u127 Z3151 127),(R (R Z4410 u26 26) u120 120)⟩,⟨⟨(R u15 Z763 15),Z6267,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u38 Z2045 38),Z7451,(R u38 Z2045 38),(R u38 Z2045 38)⟩,Z3378,(R (R Z4836 u72 72) u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5143 u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1318,Z6741,Z1318,Z1318⟩,(R u113 Z2572 113),Z3721⟩,⟨⟨(R u79 Z341 79),(R (R Z5605 u96 96) u120 120),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1533,Z6990,Z1533,Z1533⟩,(R u49 Z2921 49),(R (R Z4042 u72 72) u124 124)⟩,⟨⟨(R u79 Z647 79),Z6072,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1918 u102 102),(R Z7231 u82 82),(R Z1918 u102 102),(R Z1918 u102 102)⟩,(R u46 Z3197 46),Z4512⟩,⟨⟨(R (R Z887 u20 20) u22 22),Z6466,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R u108 (R u106 Z2176 106) 108),Z7635,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,Z3464,(R (R (R Z4901 u72 72) u120 120) u124 124)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5426 u26 26) u87 87),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1349,Z6819,Z1349,Z1349⟩,Z2652,Z3774⟩,⟨⟨(R u1 Z426 1),(R (R (R Z5747 u96 96) u112 112) u120 120),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1628 u24 24),Z7024,(R Z1628 u24 24),(R Z1628 u24 24)⟩,(R (R Z2989 u26 26) u42 42),(R Z4134 u26 26)⟩,⟨⟨(R u46 Z690 46),Z6122,(R u46 Z690 46),(R u46 Z690 46)⟩,⟨(R u38 Z1937 38),(R Z7263 u82 82),(R u38 Z1937 38),(R u38 Z1937 38)⟩,(R u127 Z3249 127),(R Z4692 u107 107)⟩,⟨⟨(R u84 Z1006 84),Z6561,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u46 Z2351 46),Z7687,(R u46 Z2351 46),(R u46 Z2351 46)⟩,Z3524,(R (R Z4966 u26 26) u76 76)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z5509 u26 26),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1393,Z6891,Z1393,Z1393⟩,(R u113 Z2733 113),Z3848⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R (R Z5870 u112 112) u120 120),(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨(R u106 (R u100 Z1753 100) 106),Z7111,(R u106 (R u100 Z1753 100) 106),(R u106 (R u100 Z1753 100) 106)⟩,(R u127 Z3057 127),(R (R Z4328 u87 87) u96 96)⟩,⟨⟨(R u79 Z742 79),(R Z6190 u82 82),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2007,Z7353,Z2007,Z2007⟩,(R u63 Z3271 63),(R (R (R Z4747 u72 72) u76 76) u112 112)⟩,⟨⟨(R u88 (R u86 Z1105 86) 88),Z6606,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R Z2479 u44 44),Z7740,(R Z2479 u44 44),(R Z2479 u44 44)⟩,Z3602,(R Z5001 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5111 u26 26) u112 112),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1267,Z6711,Z1267,Z1267⟩,⟨(R u49 Z2542 49),Z7832,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3671⟩,⟨⟨Z244,(R (R Z5578 u26 26) u120 120),Z244,Z244⟩,⟨Z1496,Z6961,Z1496,Z1496⟩,(R u63 Z2826 63),(R Z3978 u72 72)⟩,⟨⟨Z579,Z6031,Z579,Z579⟩,⟨(R u100 Z1857 100),(R Z7186 u82 82),(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R u127 Z3162 127),(R (R Z4415 u26 26) u124 124)⟩,⟨⟨(R u15 Z767 15),Z6310,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2083,Z7578,Z2083,Z2083⟩,Z3397,(R (R (R Z4856 u72 72) u96 96) u120 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5147 u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1326,(R Z6754 u82 82),Z1326,Z1326⟩,(R u49 Z2597 49),Z3747⟩,⟨⟨Z360,(R (R Z5650 u120 120) u124 124),Z360,Z360⟩,⟨(R u86 Z1543 86),Z6994,(R u86 Z1543 86),(R u86 Z1543 86)⟩,(R u49 Z2932 49),(R (R Z4068 u26 26) u76 76)⟩,⟨⟨(R u79 Z658 79),Z6078,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u38 Z1925 38),(R Z7238 u82 82),(R u38 Z1925 38),(R u38 Z1925 38)⟩,Z3225,(R (R Z4540 u96 96) u112 112)⟩,⟨⟨Z934,Z6527,Z934,Z934⟩,⟨(R (R u106 Z2187 106) u110 110),Z7645,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,Z3489,(R (R Z4910 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5432 u87 87) u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1356,Z6839,Z1356,Z1356⟩,(R (R Z2672 u20 20) u36 36),Z3799⟩,⟨⟨(R u65 Z441 65),(R (R Z5751 u96 96) u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1659,Z7036,Z1659,Z1659⟩,Z2998,(R Z4148 u96 96)⟩,⟨⟨Z714,Z6131,Z714,Z714⟩,⟨(R u46 (R u38 Z1941 38) 46),(R Z7275 u82 82),(R u46 (R u38 Z1941 38) 46),(R u46 (R u38 Z1941 38) 46)⟩,(R u127 Z3256 127),(R (R Z4710 u112 112) u120 120)⟩,⟨⟨(R u84 (R Z1020 u82 82) 84),Z6566,(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨(R u46 Z2358 46),Z7694,(R u46 Z2358 46),(R u46 Z2358 46)⟩,Z3542,(R (R (R Z4976 u26 26) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),(R (R Z5519 u26 26) u124 124),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨Z1404,Z6900,Z1404,Z1404⟩,(R u113 Z2744 113),Z3860⟩,⟨⟨Z502,Z5958,Z502,Z502⟩,⟨(R Z1788 u36 36),Z7126,(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z3080,(R (R Z4364 u87 87) u124 124)⟩,⟨⟨(R u79 Z746 79),(R Z6202 u82 82),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2025,Z7360,Z2025,Z2025⟩,(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124),(R (R Z4757 u72 72) u96 96)⟩,⟨⟨(R u88 (R u86 Z1118 86) 88),Z6624,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u49 Z2514 49),Z7748,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3614,(R (R (R Z5010 u76 76) u96 96) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5115,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1277,Z6719,Z1277,Z1277⟩,(R u49 Z2546 49),Z3697⟩,⟨⟨(R u38 Z262 38),(R (R (R Z5582 u26 26) u112 112) u124 124),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1504,Z6975,Z1504,Z1504⟩,Z2865,(R (R Z3996 u26 26) u72 72)⟩,⟨⟨(R u15 Z619 15),Z6042,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u108 (R u100 Z1862 100) 108),(R Z7195 u82 82),(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,(R u127 Z3166 127),Z4422⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z6410,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u106 Z2115 106),Z7590,(R u106 Z2115 106),(R u106 Z2115 106)⟩,Z3417,(R (R Z4880 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5186,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1335 u82 82),Z6782,(R Z1335 u82 82),(R Z1335 u82 82)⟩,(R u113 Z2622 113),Z3760⟩,⟨⟨(R Z378 u24 24),(R (R Z5660 u96 96) u120 120),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1553,Z7007,Z1553,Z1553⟩,(R u113 Z2947 113),(R Z4104 u76 76)⟩,⟨⟨Z671,Z6095,Z671,Z671⟩,⟨(R u46 (R u38 Z1929 38) 46),(R Z7248 u82 82),(R u46 (R u38 Z1929 38) 46),(R u46 (R u38 Z1929 38) 46)⟩,(R Z3229 u110 110),(R (R Z4548 u96 96) u124 124)⟩,⟨⟨(R u84 Z951 84),Z6538,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u46 Z2300 46),Z7651,(R u46 Z2300 46),(R u46 Z2300 46)⟩,Z3496,(R (R Z4919 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5463 u87 87) u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1370,Z6846,Z1370,Z1370⟩,(R u49 Z2706 49),Z3826⟩,⟨⟨(R u65 Z450 65),(R (R Z5832 u112 112) u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7051 u82 82),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u106 Z3011 106),(R Z4176 u112 112)⟩,⟨⟨(R Z721 u110 110),Z6158,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u38 Z1947 38),(R Z7290 u82 82),(R u38 Z1947 38),(R u38 Z1947 38)⟩,(R u127 Z3263 127),(R (R Z4722 u120 120) u124 124)⟩,⟨⟨(R Z1045 u22 22),Z6578,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u46 (R u38 Z2368 38) 46),Z7712,(R u46 (R u38 Z2368 38) 46),(R u46 (R u38 Z2368 38) 46)⟩,Z3557,(R (R Z4980 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5529 u26 26) u120 120),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R (R Z1443 u76 76) u96 96) u124 124),(R Z6907 u82 82),(R (R (R Z1443 u76 76) u96 96) u124 124),(R (R (R Z1443 u76 76) u96 96) u124 124)⟩,(R u38 Z2756 38),Z3866⟩,⟨⟨(R Z506 u76 76),Z5990,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u100 Z1798 100),Z7136,(R u100 Z1798 100),(R u100 Z1798 100)⟩,Z3089,(R (R Z4377 u26 26) u96 96)⟩,⟨⟨(R u79 Z751 79),(R Z6222 u82 82),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2030,Z7370,Z2030,Z2030⟩,Z3320,(R (R (R Z4809 u72 72) u87 87) u112 112)⟩,⟨⟨Z1142,Z6643,Z1142,Z1142⟩,⟨(R u113 Z2525 113),Z7756,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3619,(R (R (R Z5051 u76 76) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5134 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1286,Z6729,Z1286,Z1286⟩,(R u49 Z2550 49),Z3704⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z5587 u96 96),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R (R Z1522 u22 22) u26 26),Z6981,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,Z2912,(R (R Z4008 u72 72) u96 96)⟩,⟨⟨(R u15 Z630 15),Z6062,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u38 Z1873 38),(R Z7225 u82 82),(R u38 Z1873 38),(R u38 Z1873 38)⟩,Z3190,(R Z4490 u107 107)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z6442,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u108 (R u106 Z2165 106) 108),Z7603,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,Z3434,(R Z4897 u72 72)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5190 u120 120) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1340 u82 82),Z6807,(R Z1340 u82 82),(R Z1340 u82 82)⟩,(R u113 Z2635 113),Z3764⟩,⟨⟨(R u1 Z414 1),(R Z5707 u124 124),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z7016,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,Z2961,(R (R Z4114 u76 76) u124 124)⟩,⟨⟨Z683,Z6106,Z683,Z683⟩,⟨(R u46 (R u38 Z1933 38) 46),(R Z7254 u82 82),(R u46 (R u38 Z1933 38) 46),(R u46 (R u38 Z1933 38) 46)⟩,(R u63 Z3241 63),(R Z4676 u107 107)⟩,⟨⟨(R u88 (R u84 Z1001 84) 88),Z6543,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R Z2344 u110 110),Z7667,(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3505,(R (R (R Z4955 u76 76) u87 87) u96 96)⟩⟩,⟨⟨⟨Z139,(R (R (R Z5504 u87 87) u112 112) u124 124),Z139,Z139⟩,⟨Z1388,Z6867,Z1388,Z1388⟩,(R u49 Z2719 49),Z3832⟩,⟨⟨(R Z480 u26 26),(R (R Z5863 u112 112) u120 120),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7072,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u63 Z3025 63),Z4188⟩,⟨⟨(R u15 Z732 15),(R Z6170 u82 82),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1989,Z7322,Z1989,Z1989⟩,(R u63 Z3267 63),(R (R Z4733 u72 72) u76 76)⟩,⟨⟨(R u86 Z1058 86),Z6599,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7734,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3578,(R Z4990 u76 76)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5537 u26 26) u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1456,(R Z6915 u82 82),Z1456,Z1456⟩,(R u86 Z2788 86),Z3881⟩,⟨⟨(R u15 Z524 15),Z6002,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z7156,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,(R Z3097 u44 44),(R (R Z4398 u26 26) u107 107)⟩,⟨⟨(R u15 Z759 15),(R Z6231 u82 82),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2038,Z7434,Z2038,Z2038⟩,Z3328,(R (R (R Z4822 u26 26) u72 72) u112 112)⟩,⟨⟨(R Z1256 u26 26),Z6651,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u113 Z2530 113),Z7768,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3639,(R (R Z5056 u76 76) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5103 u26 26),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1262,Z6706,Z1262,Z1262⟩,⟨(R u113 Z2538 113),Z7822,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3649⟩,⟨⟨(R u65 Z237 65),(R (R Z5564 u26 26) u124 124),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1490,Z6930,Z1490,Z1490⟩,(R u63 Z2811 63),(R Z3963 u120 120)⟩,⟨⟨Z567,Z6026,Z567,Z567⟩,⟨(R u108 (R u100 Z1853 100) 108),(R Z7178 u82 82),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,(R u127 Z3152 127),(R (R Z4412 u26 26) u120 120)⟩,⟨⟨(R u15 Z764 15),Z6270,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u38 Z2046 38),Z7472,(R u38 Z2046 38),(R u38 Z2046 38)⟩,Z3392,(R (R Z4838 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5144 u96 96) u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1320,Z6746,Z1320,Z1320⟩,(R u113 Z2573 113),Z3722⟩,⟨⟨(R u79 Z344 79),(R (R Z5606 u96 96) u124 124),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u86 Z1534 86),Z6991,(R u86 Z1534 86),(R u86 Z1534 86)⟩,(R u49 Z2927 49),(R (R Z4044 u72 72) u124 124)⟩,⟨⟨(R u79 Z648 79),Z6074,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1919 u102 102),(R Z7232 u82 82),(R Z1919 u102 102),(R Z1919 u102 102)⟩,Z3199,(R (R Z4530 u96 96) u107 107)⟩,⟨⟨(R (R Z888 u20 20) u26 26),Z6486,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R u108 (R u106 Z2177 106) 108),Z7641,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,Z3465,(R (R Z4907 u26 26) u76 76)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z5427 u26 26) u87 87) u112 112),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1350,Z6827,Z1350,Z1350⟩,(R Z2669 u20 20),Z3793⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5748 u96 96) u112 112) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1629,Z7025,Z1629,Z1629⟩,(R (R Z2990 u26 26) u42 42),(R Z4136 u26 26)⟩,⟨⟨(R u46 Z691 46),Z6126,(R u46 Z691 46),(R u46 Z691 46)⟩,⟨(R u46 (R u38 Z1938 38) 46),(R Z7265 u82 82),(R u46 (R u38 Z1938 38) 46),(R u46 (R u38 Z1938 38) 46)⟩,(R u127 Z3250 127),(R Z4696 u112 112)⟩,⟨⟨(R u88 (R u84 Z1013 84) 88),Z6562,(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R u46 Z2352 46),Z7688,(R u46 Z2352 46),(R u46 Z2352 46)⟩,Z3525,(R (R (R Z4968 u26 26) u76 76) u96 96)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z5510 u26 26) u96 96),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1394,Z6894,Z1394,Z1394⟩,(R u113 Z2738 113),Z3849⟩,⟨⟨Z491,(R (R Z5871 u112 112) u124 124),Z491,Z491⟩,⟨Z1765,Z7116,Z1765,Z1765⟩,(R u127 Z3062 127),(R (R Z4354 u87 87) u112 112)⟩,⟨⟨(R u79 Z743 79),(R Z6194 u82 82),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2015,Z7354,Z2015,Z2015⟩,(R u63 Z3272 63),(R (R (R Z4749 u72 72) u76 76) u124 124)⟩,⟨⟨(R u88 (R u86 Z1106 86) 88),Z6618,(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u49 Z2509 49),Z7741,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3603,(R (R Z5007 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5112 u26 26) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1268,Z6713,Z1268,Z1268⟩,⟨(R u49 Z2543 49),Z7852,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3680⟩,⟨⟨Z247,(R (R Z5579 u26 26) u124 124),Z247,Z247⟩,⟨Z1497,Z6969,Z1497,Z1497⟩,(R u127 Z2846 127),(R Z3980 u72 72)⟩,⟨⟨(R Z588 u44 44),(R Z6034 u82 82),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u108 (R u100 Z1858 100) 108),(R Z7190 u82 82),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,(R u127 Z3163 127),(R (R Z4416 u26 26) u124 124)⟩,⟨⟨(R u15 Z768 15),Z6311,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z2104 u42 42),Z7585,(R Z2104 u42 42),(R Z2104 u42 42)⟩,Z3399,(R (R (R Z4857 u72 72) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5168 u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1327,(R Z6757 u82 82),Z1327,Z1327⟩,(R u49 Z2598 49),Z3749⟩,⟨⟨Z364,(R Z5652 u124 124),Z364,Z364⟩,⟨(R u86 Z1544 86),Z6998,(R u86 Z1544 86),(R u86 Z1544 86)⟩,(R u113 Z2940 113),(R (R Z4077 u76 76) u96 96)⟩,⟨⟨(R u79 Z659 79),Z6079,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u46 (R u38 Z1926 38) 46),(R Z7241 u82 82),(R u46 (R u38 Z1926 38) 46),(R u46 (R u38 Z1926 38) 46)⟩,(R Z3226 u110 110),(R (R Z4542 u96 96) u120 120)⟩,⟨⟨Z935,Z6530,Z935,Z935⟩,⟨(R Z2212 u44 44),Z7646,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3491,(R Z4916 u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5441 u87 87) u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1361,Z6840,Z1361,Z1361⟩,(R (R Z2673 u20 20) u36 36),Z3800⟩,⟨⟨(R u65 Z446 65),(R (R Z5752 u96 96) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7041 u82 82),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u106 Z3001 106),Z4160⟩,⟨⟨Z718,Z6138,Z718,Z718⟩,⟨(R u46 (R u38 Z1942 38) 46),(R Z7276 u82 82),(R u46 (R u38 Z1942 38) 46),(R u46 (R u38 Z1942 38) 46)⟩,(R u127 Z3257 127),(R (R Z4712 u112 112) u120 120)⟩,⟨⟨Z1023,Z6567,Z1023,Z1023⟩,⟨(R u46 (R u38 Z2362 38) 46),Z7695,(R u46 (R u38 Z2362 38) 46),(R u46 (R u38 Z2362 38) 46)⟩,Z3543,(R (R (R Z4977 u26 26) u76 76) u124 124)⟩⟩,⟨⟨⟨Z194,(R Z5520 u26 26),Z194,Z194⟩,⟨Z1413,(R Z6901 u82 82),Z1413,Z1413⟩,(R u113 Z2745 113),Z3861⟩,⟨⟨(R u106 Z503 106),Z5959,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R Z1789 u36 36),Z7130,(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z3082,(R Z4366 u87 87)⟩,⟨⟨(R u79 Z747 79),(R Z6206 u82 82),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2027,Z7361,Z2027,Z2027⟩,Z3317,(R Z4763 u72 72)⟩,⟨⟨(R u86 Z1122 86),Z6630,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u49 Z2515 49),Z7751,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3616,(R (R Z5011 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5116 u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1282,Z6720,Z1282,Z1282⟩,(R u49 Z2547 49),Z3699⟩,⟨⟨(R Z268 u22 22),(R (R Z5583 u26 26) u112 112),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1510,Z6976,Z1510,Z1510⟩,Z2871,(R Z3998 u72 72)⟩,⟨⟨(R u15 Z620 15),Z6050,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R Z7216 u82 82),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,Z3175,(R Z4454 u112 112)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z6414,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u106 Z2116 106),Z7591,(R u106 Z2116 106),(R u106 Z2116 106)⟩,Z3418,(R (R Z4889 u72 72) u107 107)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5187 u112 112) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1336 u82 82),Z6783,(R Z1336 u82 82),(R Z1336 u82 82)⟩,(R u113 Z2632 113),Z3761⟩,⟨⟨Z406,(R (R Z5661 u96 96) u124 124),Z406,Z406⟩,⟨(R u63 (R u15 Z1563 15) 63),Z7008,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u113 Z2953 113),(R (R Z4106 u76 76) u112 112)⟩,⟨⟨Z676,Z6096,Z676,Z676⟩,⟨(R u38 Z1930 38),(R Z7249 u82 82),(R u38 Z1930 38),(R u38 Z1930 38)⟩,(R u63 Z3233 63),(R Z4550 u96 96)⟩,⟨⟨(R u84 Z952 84),Z6539,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u46 Z2301 46),Z7658,(R u46 Z2301 46),(R u46 Z2301 46)⟩,Z3498,(R Z4920 u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5487 u87 87),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1371,Z6847,Z1371,Z1371⟩,(R u49 Z2707 49),Z3829⟩,⟨⟨(R u65 Z452 65),(R Z5834 u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7052 u82 82),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R Z3013 u124 124),(R Z4178 u120 120)⟩,⟨⟨(R Z722 u110 110),Z6162,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1977,(R Z7291 u82 82),Z1977,Z1977⟩,Z3264,(R (R Z4724 u120 120) u124 124)⟩,⟨⟨(R Z1046 u22 22),Z6594,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u46 (R Z2371 u42 42) 46),Z7716,(R u46 (R Z2371 u42 42) 46),(R u46 (R Z2371 u42 42) 46)⟩,Z3559,(R Z4986 u76 76)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z5530 u26 26) u124 124),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1447,(R Z6909 u82 82),Z1447,Z1447⟩,(R u38 Z2761 38),Z3868⟩,⟨⟨Z512,Z5991,Z512,Z512⟩,⟨Z1810,Z7144,Z1810,Z1810⟩,(R Z3094 u44 44),(R (R Z4378 u26 26) u96 96)⟩,⟨⟨(R u79 Z754 79),(R Z6226 u82 82),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u38 Z2032 38),Z7424,(R u38 Z2032 38),(R u38 Z2032 38)⟩,Z3324,(R (R Z4812 u72 72) u87 87)⟩,⟨⟨(R Z1153 u24 24),Z6647,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u113 Z2526 113),Z7757,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3620,(R (R (R Z5052 u76 76) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5135 u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1287,Z6730,Z1287,Z1287⟩,(R u49 Z2551 49),Z3706⟩,⟨⟨(R u15 Z308 15),(R Z5596 u124 124),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1525 u22 22) u26 26),Z6982,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,(R u49 Z2914 49),(R (R Z4026 u72 72) u107 107)⟩,⟨⟨(R u15 Z632 15),Z6063,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1897,(R Z7227 u82 82),Z1897,Z1897⟩,(R u46 Z3194 46),(R Z4502 u120 120)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z6450,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u108 (R u106 Z2166 106) 108),Z7616,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,Z3437,(R (R (R Z4898 u72 72) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5191 u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1341,Z6808,Z1341,Z1341⟩,(R u113 Z2636 113),Z3765⟩,⟨⟨(R u1 Z415 1),(R Z5731 u96 96),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z7019,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,Z2965,(R (R Z4116 u76 76) u124 124)⟩,⟨⟨Z685,Z6107,Z685,Z685⟩,⟨(R u38 Z1934 38),(R Z7255 u82 82),(R u38 Z1934 38),(R u38 Z1934 38)⟩,(R u63 Z3244 63),(R (R Z4680 u107 107) u112 112)⟩,⟨⟨(R u88 (R u84 Z1002 84) 88),Z6546,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R Z2345 u110 110),Z7671,(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3506,(R (R (R Z4962 u76 76) u87 87) u112 112)⟩⟩,⟨⟨⟨Z141,(R (R Z5505 u87 87) u112 112),Z141,Z141⟩,⟨Z1389,(R Z6884 u82 82),Z1389,Z1389⟩,(R u113 Z2727 113),Z3842⟩,⟨⟨(R (R Z482 u26 26) u42 42),(R Z5865 u112 112),(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨Z1712,Z7097,Z1712,Z1712⟩,(R u63 Z3030 63),(R (R Z4314 u26 26) u87 87)⟩,⟨⟨(R u15 Z734 15),(R Z6174 u82 82),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z2001,Z7330,Z2001,Z2001⟩,(R u63 Z3268 63),(R (R (R Z4737 u26 26) u72 72) u76 76)⟩,⟨⟨(R u86 Z1059 86),Z6602,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7735,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3585,(R (R Z4991 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R (R Z5538 u26 26) u96 96) u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1457,(R Z6916 u82 82),Z1457,Z1457⟩,(R u86 Z2797 86),Z3883⟩,⟨⟨(R u15 Z531 15),Z6003,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u100 Z1848 100),Z7157,(R u100 Z1848 100),(R u100 Z1848 100)⟩,Z3124,(R Z4404 u26 26)⟩,⟨⟨(R u15 Z760 15),Z6242,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2039,Z7444,Z2039,Z2039⟩,Z3352,(R (R (R Z4823 u26 26) u72 72) u120 120)⟩,⟨⟨(R Z1257 u26 26),Z6666,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u113 Z2531 113),Z7800,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3641,(R (R Z5088 u26 26) u87 87)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17806 ok17806)
