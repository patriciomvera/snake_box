import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s22476 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008895936393117712) (lf 57349) (lf 57349)) (node (lf 15101075617) (lf 6420169582758764707864) (lf 15101075617) (lf 15101075617)) (node (lf 14295916693) (lf 123159932829786) (lf 14295916693) (lf 14295916693)) (node (lf 136905641238745) (lf 1098959680724041748) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 6198790635083801870468) (lf 107214062059566) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 131403384971431) (lf 981879287236476956) (lf 131403384971431) (lf 131403384971431)) (node (lf 16980386005) (lf 105014500835364) (lf 16980386005) (lf 16980386005)) (node (lf 17249018081) (lf 93465736675370) (lf 17249018081) (lf 17249018081))) (node (node (lf 12013707411) (lf 1116999922857476160) (lf 12013707411) (lf 12013707411)) (node (lf 67624059232307) (lf 954858790057574446) (lf 67624059232307) (lf 67624059232307)) (node (lf 6912794663) (lf 122610042732612) (lf 6912794663) (lf 6912794663)) (lf 3506487)) (node (node (lf 10537361547) (lf 9150269686876188377104) (lf 10537361547) (lf 10537361547)) (node (lf 12027736550504384708614) (lf 9150449847353957941294) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7584161873) (lf 972852292208590856) (lf 7584161873) (lf 7584161873)) (lf 3178861))) (node (node (node (lf 1597575) (lf 10939990040) (lf 1597575) (lf 1597575)) (node (lf 56628540153895) (lf 1080958478770372632) (lf 56628540153895) (lf 56628540153895)) (node (lf 9076798002144061571270) (lf 9298140915524447191126) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16846119099) (lf 1098959680724369428) (lf 16846119099) (lf 16846119099))) (node (node (lf 11611021451) (lf 131954482970736) (lf 11611021451) (lf 11611021451)) (node (lf 7583637521) (lf 119857237147676) (lf 7583637521) (lf 7583637521)) (node (lf 1843297) (lf 6375997476) (lf 1843297) (lf 1843297)) (node (lf 3326217) (lf 103361341423676) (lf 3326217) (lf 3326217))) (node (node (lf 10537312403) (lf 954876383787122766) (lf 10537312403) (lf 10537312403)) (node (lf 68723839311901) (lf 12483657786) (lf 68723839311901) (lf 68723839311901)) (node (lf 13282160193960349040680) (lf 1004421477447696454) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3227973)) (node (node (lf 1279055281669775380) (lf 927836090902626320) (lf 1279055281669775380) (lf 1279055281669775380)) (node (lf 44535523139655) (lf 9298276001523035996206) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577896691) (lf 846751503984590856) (lf 16577896691) (lf 16577896691)) (lf 3408249))) (node (node (node (lf 1220741) (lf 837759151358033948) (lf 1220741) (lf 1220741)) (node (lf 57727112241189) (lf 9150449835259330035736) (lf 57727112241189) (lf 57727112241189)) (node (lf 12691900407449987498068) (lf 122604673597448) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 1007735) (lf 108856349327396) (lf 1007735) (lf 1007735))) (node (node (lf 1140973579) (lf 878304194132918326) (lf 1140973579) (lf 1140973579)) (node (lf 2007219) (lf 1008900885806055464) (lf 2007219) (lf 2007219)) (node (lf 1876163) (lf 134155384815652) (lf 1876163) (lf 1876163)) (node (lf 3522845) (lf 972892974139195460) (lf 3522845) (lf 3522845))) (node (node (lf 12282175639) (lf 1080980469741125716) (lf 12282175639) (lf 12282175639)) (node (lf 9298023808194401632412) (lf 14228488276) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 8255266891) (lf 122610042732624) (lf 8255266891) (lf 8255266891)) (lf 3211601)) (node (node (lf 1319055) (lf 9150404794865009737744) (lf 1319055) (lf 1319055)) (node (lf 1728595) (lf 9298167921729048674362) (lf 1728595) (lf 1728595)) (node (lf 139104933028069) (lf 8560262102494514708488) (lf 139104933028069) (lf 139104933028069)) (lf 3441023))) (node (node (node (lf 13356032135) (lf 94569275613224) (lf 13356032135) (lf 13356032135)) (node (lf 10994736881380117200906) (lf 9150593950447406153752) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 67626072694859) (lf 105013292859412) (lf 67626072694859) (lf 67626072694859)) (node (lf 1958079) (lf 1099005860212703268) (lf 1958079) (lf 1958079))) (node (node (lf 7600842263877932630150) (lf 954865386523361338) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1499289) (lf 113260972589096) (lf 1499289) (lf 1499289)) (node (lf 7047258181) (lf 122607492481074) (lf 7047258181) (lf 7047258181)) (node (lf 3162411) (lf 1044953867785797712) (lf 3162411) (lf 3162411))) (node (node (lf 10268893321) (lf 1135026965952036954) (lf 10268893321) (lf 10268893321)) (node (lf 581699) (lf 1008923975818674262) (lf 581699) (lf 581699)) (node (lf 16175194347) (lf 1099000919121363032) (lf 16175194347) (lf 16175194347)) (lf 3539291)) (node (node (lf 6509830173) (lf 123154966773776) (lf 6509830173) (lf 6509830173)) (node (lf 8929206034056095482002) (lf 9150666030031676768320) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130775) (lf 747678906567671828) (lf 16712130775) (lf 16712130775)) (lf 819744752043212816)))) (node (node (node (node (lf 548869) (lf 1116982327450206224) (lf 548869) (lf 548869)) (node (lf 352291) (lf 92369177608216) (lf 352291) (lf 352291)) (node (lf 134704738771093) (lf 131956428636256) (lf 134704738771093) (lf 134704738771093)) (node (lf 16712016089) (lf 1098959680724090900) (lf 16712016089) (lf 16712016089))) (node (node (lf 756688309946753158) (lf 105564660326464) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 1071961176664260774) (lf 1135001674567352348) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1745053) (lf 105015306240036) (lf 1745053) (lf 1745053)) (node (lf 3162371) (lf 93465736773674) (lf 3162371) (lf 3162371))) (node (node (lf 14161240211) (lf 14228676692) (lf 14161240211) (lf 14161240211)) (node (lf 103916399583387) (lf 1135002775152721966) (lf 103916399583387) (lf 103916399583387)) (node (lf 15638257831) (lf 12818677828) (lf 15638257831) (lf 15638257831)) (lf 3506491)) (node (node (lf 14698111123) (lf 6715317483540607893520) (lf 14698111123) (lf 14698111123)) (node (lf 963883583311200390) (lf 131953073193006) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16175186152) (lf 747672309497905160) (lf 16175186152) (lf 16175186152)) (lf 3342701))) (node (node (node (lf 1335443) (lf 963859940656201752) (lf 1335443) (lf 1335443)) (node (lf 100617059377319) (lf 7084333434206809341976) (lf 100617059377319) (lf 100617059377319)) (node (lf 9076798001593970114710) (lf 9150666042126304673878) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727732084797) (lf 972868784883023908) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1417355) (lf 138551552737404) (lf 1417355) (lf 1417355)) (node (lf 1466419) (lf 138548935098396) (lf 1466419) (lf 1466419)) (node (lf 12987084341976450596896) (lf 122609640030244) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3277077) (lf 945864778902454340) (lf 3277077) (lf 3277077))) (node (node (lf 117108257235077) (lf 981897981551394894) (lf 117108257235077) (lf 117108257235077)) (node (lf 106115557187741) (lf 1116994973712973882) (lf 106115557187741) (lf 106115557187741)) (node (lf 132506789388457) (lf 1099000917913403462) (lf 132506789388457) (lf 132506789388457)) (lf 3162439)) (node (node (lf 1286293) (lf 1116987275252531216) (lf 1286293) (lf 1286293)) (node (lf 100949364644900102929432590) (lf 123157516910646) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16309182643) (lf 945830694041976840) (lf 16309182643) (lf 16309182643)) (lf 3539321))) (node (node (node (lf 4764803079) (lf 954852741669879836) (lf 4764803079) (lf 4764803079)) (node (lf 2751766537) (lf 119856968712216) (lf 2751766537) (lf 2751766537)) (node (lf 119311441764505) (lf 891787499385962504) (lf 119311441764505) (lf 119311441764505)) (node (lf 2105595) (lf 7248314404) (lf 2105595) (lf 2105595))) (node (node (lf 5301723147) (lf 954863187500105782) (lf 5301723147) (lf 5301723147)) (node (lf 2007229) (lf 6862972514117985091624) (lf 2007229) (lf 2007229)) (node (lf 1892547) (lf 122606687125542) (lf 1892547) (lf 1892547)) (node (lf 3490079) (lf 1098997064119550020) (lf 3490079) (lf 3490079))) (node (node (lf 12282159239) (lf 1008923975214694486) (lf 12282159239) (lf 12282159239)) (node (lf 516151) (lf 16107536496) (lf 516151) (lf 516151)) (node (lf 16846250155) (lf 134148203995216) (lf 16846250155) (lf 16846250155)) (lf 3277139)) (node (node (lf 1269903) (lf 9150422809263519252496) (lf 1269903) (lf 1269903)) (node (lf 102158438002440724053245970) (lf 119859653066816) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712114389) (lf 9003056017858387312648) (lf 16712114389) (lf 16712114389)) (lf 107214061027363))) (node (node (node (lf 13745036271621) (lf 864783498371137576) (lf 13745036271621) (lf 13745036271621)) (node (lf 102815948431499) (lf 7084306414808068325404) (lf 102815948431499) (lf 102815948431499)) (node (lf 12765696389844703002650) (lf 105013293121556) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 8658067553) (lf 846767996659007526) (lf 8658067553) (lf 8658067553))) (node (node (lf 5435957257) (lf 981891933633462330) (lf 5435957257) (lf 5435957257)) (node (lf 16711606441) (lf 131952670539816) (lf 16711606441) (lf 16711606441)) (node (lf 7315693605) (lf 122607492759602) (lf 7315693605) (lf 7315693605)) (node (lf 3178801) (lf 134148204101712) (lf 3178801) (lf 3178801))) (node (node (lf 10805780617) (lf 1135030262339436640) (lf 10805780617) (lf 10805780617)) (node (lf 1728707) (lf 1117015864433901664) (lf 1728707) (lf 1728707)) (node (lf 16040943823) (lf 6124985639985762959368) (lf 16040943823) (lf 16040943823)) (lf 3440993)) (node (node (lf 4362346513) (lf 7896134284241535614992) (lf 4362346513) (lf 4362346513)) (node (lf 48933972369429) (lf 123159127523406) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577650871) (lf 7748434233061047418900) (lf 16577650871) (lf 16577650871)) (lf 864780748316999696)))) (node (node (node (node (lf 1106053) (lf 878287699444989976) (lf 1106053) (lf 1106053)) (node (lf 1466531) (lf 837764098891923480) (lf 1466531) (lf 1466531)) (node (lf 48934106488855) (lf 138554572243056) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389615675) (lf 81371108868116) (lf 8389615675) (lf 8389615675))) (node (node (lf 5033287691) (lf 116559776604244) (lf 5033287691) (lf 5033287691)) (node (lf 4362461225) (lf 9150368772665060474908) (lf 4362461225) (lf 4362461225)) (node (lf 794719) (lf 14965833764) (lf 794719) (lf 794719)) (node (lf 3285391) (lf 97863783284786) (lf 3285391) (lf 3285391))) (node (node (lf 15944596496403) (lf 15033720928) (lf 15944596496403) (lf 15944596496403)) (node (lf 9224227824150620029098) (lf 927841590339813430) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16577781927) (lf 134148203995204) (lf 16577781927) (lf 16577781927)) (lf 3375425)) (node (node (lf 8043618171440365453450) (lf 9150287701274697891856) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 58829979639883) (lf 8855392014166615818286) (lf 58829979639883) (lf 58829979639883)) (node (lf 1990771) (lf 9002758780282980319240) (lf 1990771) (lf 1990771)) (lf 3482023))) (node (node (node (lf 1409359877) (lf 1008913529116033048) (lf 1409359877) (lf 1409359877)) (node (lf 6715398561535624495238) (lf 8855220865286147522584) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 48934106603545) (lf 12818571300) (lf 48934106603545) (lf 48934106603545)) (node (lf 14020102025499227619436) (lf 93465736462372) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 11611119761) (lf 13087653934) (lf 11611119761) (lf 11611119761)) (node (lf 12550856883) (lf 9298167905236374257692) (lf 12550856883) (lf 12550856883)) (node (lf 942181) (lf 127556167467044) (lf 942181) (lf 942181)) (node (lf 3408153) (lf 5369315396) (lf 3408153) (lf 3408153))) (node (node (lf 1237015) (lf 1080977173353726030) (lf 1237015) (lf 1237015)) (node (lf 12953559213) (lf 954868685662224448) (lf 12953559213) (lf 12953559213)) (node (lf 9150666052579048063144) (lf 118753631862858) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3162443)) (node (node (lf 221207) (lf 7822203192758487072784) (lf 221207) (lf 221207)) (node (lf 130856783569038) (lf 7822284280641524072506) (lf 130856783569038) (lf 130856783569038)) (node (lf 68727329415253) (lf 1098953083654275080) (lf 68727329415253) (lf 68727329415253)) (lf 3391869))) (node (node (node (lf 4765048839) (lf 981874339434151964) (lf 4765048839) (lf 4765048839)) (node (lf 11342766217) (lf 7822347312344609701912) (lf 11342766217) (lf 11342766217)) (node (lf 136904298930329) (lf 74773166686216) (lf 136904298930329) (lf 136904298930329)) (node (lf 2105535) (lf 118753161986084) (lf 2105535) (lf 2105535))) (node (node (lf 9731956871) (lf 1008913531129298998) (lf 9731956871) (lf 9731956871)) (node (lf 11437512784544503578646) (lf 8264961092519480180776) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1925283) (lf 122606687223846) (lf 1925283) (lf 1925283)) (node (lf 3227941) (lf 108858899562566) (lf 3227941) (lf 3227941))) (node (node (lf 1253401) (lf 1117010368419266646) (lf 1253401) (lf 1253401)) (node (lf 1564855) (lf 1008919577772163150) (lf 1564855) (lf 1564855)) (node (lf 1639378441399517284) (lf 115455969452114) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3408215)) (node (node (lf 1826967) (lf 7896071233846752313360) (lf 1826967) (lf 1826967)) (node (lf 133605361361107) (lf 138551351017536) (lf 133605361361107) (lf 133605361361107)) (node (lf 16443547861) (lf 846758097832935444) (lf 16443547861) (lf 16443547861)) (lf 878285499884830736))) (node (node (node (lf 9740061023700435124228) (lf 927848736896958504) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8633913990596238000266) (lf 783720903631814684) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 15101288661) (lf 81370236403732) (lf 15101288661) (lf 15101288661)) (node (lf 8658034753) (lf 91266713419814) (lf 8658034753) (lf 8658034753))) (node (node (lf 87970662170760) (lf 1080971125435793466) (lf 87970662170760) (lf 87970662170760)) (node (lf 1384601) (lf 8265105207707556298792) (lf 1384601) (lf 1384601)) (node (lf 16443580645) (lf 12818399300) (lf 16443580645) (lf 16443580645)) (node (lf 3162419) (lf 1098997064119713880) (lf 3162419) (lf 3162419))) (node (node (lf 1946378259) (lf 1135039060579942512) (lf 1946378259) (lf 1946378259)) (node (lf 11953940565910645915652) (lf 1135043457082949752) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040714415) (lf 7969660047360073564168) (lf 16040714415) (lf 16040714415)) (lf 3539297)) (node (node (lf 10805813393) (lf 8855391997673941401616) (lf 10805813393) (lf 10805813393)) (node (lf 64327403610181) (lf 117661971955796) (lf 64327403610181) (lf 64327403610181)) (node (lf 13872528070710259515496) (lf 9002857866071852417044) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 927831143100301328)))) (node (node (node (node (lf 1597573) (lf 878297595049787416) (lf 1597573) (lf 1597573)) (node (lf 10773348921001831055364) (lf 954857689203769368) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 103367511432038939215052822) (lf 9150593983432754987092) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16846315739) (lf 972858890620960788) (lf 16846315739) (lf 16846315739))) (node (node (lf 1269899) (lf 123156845821987) (lf 1269899) (lf 1269899)) (node (lf 7583834159) (lf 8264979100320919928860) (lf 7583834159) (lf 7583834159)) (node (lf 1843423) (lf 12818399268) (lf 1843423) (lf 1843423)) (node (lf 3178761) (lf 1044938474622844988) (lf 3178761) (lf 3178761))) (node (node (lf 10182981044251920580612) (lf 16644333688) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1548349) (lf 1080963977670688822) (lf 1548349) (lf 1548349)) (node (lf 66527500754985) (lf 108858027147334) (lf 66527500754985) (lf 66527500754985)) (lf 3522881)) (node (node (lf 1279039888305635348) (lf 819749699845537808) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12175256455500754599946) (lf 8855401021365870575662) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7986896979) (lf 801715505831755784) (lf 7986896979) (lf 7986896979)) (lf 3277173))) (node (node (node (lf 4630683653) (lf 94568940011548) (lf 4630683653) (lf 4630683653)) (node (lf 8486322024707295297670) (lf 7822257240352062128152) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 66526963769429) (lf 1004384089891045384) (lf 66526963769429) (lf 66526963769429)) (node (lf 17249050869) (lf 972880879511109668) (lf 17249050869) (lf 17249050869))) (node (node (lf 1417349) (lf 981891932828155950) (lf 1417349) (lf 1417349)) (node (lf 102816619585683) (lf 864785697729937448) (lf 102816619585683) (lf 102816619585683)) (node (lf 106994141370981130044981282) (lf 7248535588) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375389) (lf 118753162035268) (lf 3375389) (lf 3375389))) (node (node (lf 5838675991) (lf 963886881576763476) (lf 5838675991) (lf 5838675991)) (node (lf 139101174472877) (lf 1080969475228827712) (lf 139101174472877) (lf 139101174472877)) (node (lf 1117024664621449384) (lf 134155384815690) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3359055)) (node (node (lf 778263) (lf 9297942718657935556624) (lf 778263) (lf 778263)) (node (lf 62127843434513) (lf 131953878499386) (lf 62127843434513) (lf 62127843434513)) (node (lf 13724936101522781798484) (lf 74774039101448) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 3539325))) (node (node (node (lf 13355786375) (lf 1080971123422527516) (lf 13355786375) (lf 13355786375)) (node (lf 127554691580040) (lf 8265105198911463276568) (lf 127554691580040) (lf 127554691580040)) (node (lf 1117012018962530456) (lf 1044940126038065160) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 2023663) (lf 134148203872292) (lf 2023663) (lf 2023663))) (node (node (lf 13892706443) (lf 1135014320695902262) (lf 13892706443) (lf 13892706443)) (node (lf 12282290327) (lf 9297996775047603634216) (lf 12282290327) (lf 12282290327)) (node (lf 8929278100447367282850) (lf 1099000915765919782) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162407) (lf 127550328799306) (lf 3162407) (lf 3162407))) (node (node (lf 10330320810210796666888) (lf 1080983768276009050) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 17248559293) (lf 1008922876307046484) (lf 17248559293) (lf 17248559293)) (node (lf 7449960527) (lf 1099000918718709842) (lf 7449960527) (lf 7449960527)) (lf 3277145)) (node (node (lf 1318945) (lf 113259361976336) (lf 1318945) (lf 1318945)) (node (lf 8929206034056162730178) (lf 8265105220901695832128) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 8121147447) (lf 1044916484390027284) (lf 8121147447) (lf 8121147447)) (lf 94568939913232))) (node (node (node (lf 92918464454791) (lf 1008913530189774888) (lf 92918464454791) (lf 92918464454791)) (node (lf 1433647) (lf 11544002588) (lf 1433647) (lf 1433647)) (node (lf 14698586269) (lf 1004421474092253204) (lf 14698586269) (lf 14698586269)) (node (lf 17249050865) (lf 1098969576328790054) (lf 17249050865) (lf 17249050865))) (node (node (lf 5570207763) (lf 12885450816) (lf 5570207763) (lf 5570207763)) (node (lf 16711688361) (lf 837765199745728558) (lf 16711688361) (lf 16711688361)) (node (lf 7986815079) (lf 6375997508) (lf 7986815079) (lf 7986815079)) (lf 3309875)) (node (node (lf 3959644171) (lf 6420151563962208682000) (lf 3959644171) (lf 3959644171)) (node (lf 47834057990151) (lf 105564793733166) (lf 47834057990151) (lf 47834057990151)) (node (lf 62129722695761) (lf 846751500763168776) (lf 62129722695761) (lf 62129722695761)) (lf 3211625)) (node (node (lf 12953329817) (lf 8855446040869469945872) (lf 12953329817) (lf 12953329817)) (node (lf 14564368595) (lf 136353669906516) (lf 14564368595) (lf 14564368595)) (node (lf 13872528070710125199448) (lf 945837291111743508) (lf 13872528070710125199448) (lf 13872528070710125199448)) (lf 963859940119330832))))) (node (node (node (node (node (lf 90117) (lf 1008913528579162128) (lf 90117) (lf 90117)) (node (lf 8265006124671490523280) (lf 7084252369413516525592) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 134704470319253) (lf 131956025983066) (lf 134704470319253) (lf 134704470319253)) (node (lf 16712114409) (lf 7748524305053594992660) (lf 16712114409) (lf 16712114409))) (node (node (lf 684626317392527492) (lf 100067102187574) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 131403384971407) (lf 1008900885000749084) (lf 131403384971407) (lf 131403384971407)) (node (lf 2072801) (lf 122606686879780) (lf 2072801) (lf 2072801)) (node (lf 17248952545) (lf 1098971775351947306) (lf 17248952545) (lf 17248952545))) (node (node (lf 14161191059) (lf 1135012670153392192) (lf 14161191059) (lf 14161191059)) (node (lf 67623924949019) (lf 1008901985586118702) (lf 67623924949019) (lf 67623924949019)) (node (lf 16040927463) (lf 127556167467076) (lf 16040927463) (lf 16040927463)) (lf 3522871)) (node (node (lf 12550643867) (lf 9297843639466133225488) (lf 12550643867) (lf 12550643867)) (node (lf 127008023109831) (lf 116559910174766) (lf 127008023109831) (lf 127008023109831)) (node (lf 111225898279995991999184976) (lf 1044909887320260616) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3195245))) (node (node (node (lf 1204363) (lf 13087473688) (lf 1204363) (lf 1204363)) (node (lf 56628540203047) (lf 1116987275789402136) (lf 56628540203047) (lf 56628540203047)) (node (lf 8191327264458147414166) (lf 8855446079352376918102) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9298289549712696230074) (lf 846767993437601828) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1187979) (lf 136350985904248) (lf 1187979) (lf 1187979)) (node (lf 7583834129) (lf 123155772080156) (lf 7583834129) (lf 7583834129)) (node (lf 12987084341976450662480) (lf 14965932068) (lf 12987084341976450662480) (lf 12987084341976450662480)) (node (lf 3457297) (lf 9002956967253887303740) (lf 3457297) (lf 3457297))) (node (node (lf 14295408787) (lf 963883580894396494) (lf 14295408787) (lf 14295408787)) (node (lf 1423172670715281436) (lf 954865387127341114) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 13282196222757368004648) (lf 1044943972181205062) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3260741)) (node (node (lf 10537361557) (lf 954857688666898448) (lf 10537361557) (lf 10537361557)) (node (lf 61028197556295) (lf 105565330604086) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846332147) (lf 9002857859474782650376) (lf 16846332147) (lf 16846332147)) (lf 3424633))) (node (node (node (lf 1105927) (lf 878304192388087836) (lf 1105927) (lf 1105927)) (node (lf 2751782921) (lf 113259898847256) (lf 2751782921) (lf 2751782921)) (node (lf 12691792317210438565912) (lf 1004393985495842824) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 1007711) (lf 5369266212) (lf 1007711) (lf 1007711))) (node (node (lf 1140973575) (lf 13087719478) (lf 1140973575) (lf 1140973575)) (node (lf 12685041813) (lf 1080958479844114472) (lf 12685041813) (lf 12685041813)) (node (lf 1876131) (lf 1004400584578973734) (lf 1876131) (lf 1876131)) (node (lf 3359007) (lf 1098993765584617540) (lf 3359007) (lf 3359007))) (node (node (lf 14429659287) (lf 1080980471888609364) (lf 14429659287) (lf 14429659287)) (node (lf 1564735) (lf 14362706006) (lf 1564735) (lf 1564735)) (node (lf 7181262891) (lf 127550328922192) (lf 7181262891) (lf 7181262891)) (lf 3244369)) (node (node (lf 1564833) (lf 9297978747454954586128) (lf 1564833) (lf 1564833)) (node (lf 50033618231379) (lf 113262583201856) (lf 50033618231379) (lf 50033618231379)) (node (lf 16980582645) (lf 972852293551194120) (lf 16980582645) (lf 16980582645)) (lf 3506559))) (node (node (node (lf 7305658333200028598407) (lf 94569274826792) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 102816082665643) (lf 9150666008041444212760) (lf 102816082665643) (lf 102816082665643)) (node (lf 50033349713947) (lf 81370236092436) (lf 50033349713947) (lf 50033349713947)) (node (lf 9445859000902036996286) (lf 134148204101668) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1187857) (lf 954870335869190202) (lf 1187857) (lf 1187857)) (node (lf 2039991) (lf 116559507521576) (lf 2039991) (lf 2039991)) (node (lf 7047258149) (lf 122607492530226) (lf 7047258149) (lf 7047258149)) (node (lf 3244331) (lf 118754504278096) (lf 3244331) (lf 3244331))) (node (node (lf 10268876937) (lf 1080987066810892384) (lf 10268876937) (lf 10268876937)) (node (lf 614467) (lf 1117010366875762774) (lf 614467) (lf 614467)) (node (lf 16175194343) (lf 127550597431391) (lf 16175194343) (lf 16175194343)) (lf 3318163)) (node (node (lf 2214797329) (lf 131951059927056) (lf 2214797329) (lf 2214797329)) (node (lf 1744981) (lf 116562057658446) (lf 1744981) (lf 1744981)) (node (lf 16577880279) (lf 9002758786880050085908) (lf 16577880279) (lf 16577880279)) (lf 878301992559493136)))) (node (node (node (node (lf 90119) (lf 1116999919636250640) (lf 90119) (lf 90119)) (node (lf 417827) (lf 8264898033328603856920) (lf 417827) (lf 417827)) (node (lf 1098997070630109332) (lf 136354475212896) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 9445854497302812360920) (lf 945837291111841812) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 756688309946753156) (lf 107215270019136) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 1071961176664260750) (lf 6862972507520915324956) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 2072733) (lf 122607492284452) (lf 2072733) (lf 2072733)) (node (lf 3187075) (lf 1098971775352045610) (lf 3187075) (lf 3187075))) (node (node (lf 14161436819) (lf 14362894422) (lf 14161436819) (lf 14161436819)) (node (lf 138001394393259) (lf 837769597792239670) (lf 138001394393259) (lf 138001394393259)) (node (lf 16040911047) (lf 7248535620) (lf 16040911047) (lf 16040911047)) (lf 3522875)) (node (node (lf 12550627467) (lf 7084252365015470014480) (lf 12550627467) (lf 12550627467)) (node (lf 1035941177349128326) (lf 136351119769646) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 17181843694) (lf 747672310303211528) (lf 17181843694) (lf 17181843694)) (lf 3285391))) (node (node (node (lf 1597587) (lf 963877532842246168) (lf 1597587) (lf 1597587)) (node (lf 96218610196615) (lf 95667712540696) (lf 96218610196615) (lf 96218610196615)) (node (lf 1777753) (lf 9150666047623862812768) (lf 1777753) (lf 1777753)) (node (lf 70926889558125) (lf 1044926379994693668) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10537279621) (lf 878301994572759086) (lf 10537279621) (lf 10537279621)) (node (lf 32439284424723) (lf 8043744272225569259548) (lf 32439284424723) (lf 32439284424723)) (node (lf 106390194929471083827036192) (lf 118760074313764) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3293461) (lf 972886377069330500) (lf 3293461) (lf 3293461))) (node (node (lf 14295441557) (lf 1008919577168183374) (lf 14295441557) (lf 14295441557)) (node (lf 12685107373) (lf 1135009372222488634) (lf 12685107373) (lf 12685107373)) (node (lf 136904835899561) (lf 6375997514) (lf 136904835899561) (lf 136904835899561)) (lf 3211591)) (node (node (lf 270363) (lf 1135001673762045968) (lf 270363) (lf 270363)) (node (lf 131405532684431) (lf 131953610063926) (lf 131405532684431) (lf 131405532684431)) (node (lf 9224480056519836713138) (lf 972852292208853000) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3187075))) (node (node (node (lf 2617368583) (lf 954870333855924252) (lf 2617368583) (lf 2617368583)) (node (lf 7046766629) (lf 123155503644696) (lf 7046766629) (lf 7046766629)) (node (lf 136904298930391) (lf 1004411577682149384) (lf 136904298930391) (lf 136904298930391)) (node (lf 2105591) (lf 134148203773988) (lf 2105591) (lf 2105591))) (node (node (lf 5301723143) (lf 954870335600754742) (lf 5301723143) (lf 5301723143)) (node (lf 2007189) (lf 95668786282536) (lf 2007189) (lf 2007189)) (node (lf 1892515) (lf 1004411579695415334) (lf 1892515) (lf 1892515)) (node (lf 3522847) (lf 127550597431364) (lf 3522847) (lf 3522847))) (node (node (lf 14429642887) (lf 1008923977362178134) (lf 14429642887) (lf 14429642887)) (node (lf 516143) (lf 16644407416) (lf 516143) (lf 516143)) (node (lf 68727060930667) (lf 134155384815696) (lf 68727060930667) (lf 68727060930667)) (lf 3293523)) (node (node (lf 1826971) (lf 105562780467216) (lf 1826971) (lf 1826971)) (node (lf 120410953392339) (lf 123158187999296) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104664461525) (lf 1098953083654602760) (lf 139104664461525) (lf 139104664461525)) (lf 116561319460899))) (node (node (node (lf 22541666230281) (lf 11274616867) (lf 22541666230281) (lf 22541666230281)) (node (lf 129205167038635) (lf 92369446043676) (lf 129205167038635) (lf 129205167038635)) (node (lf 12765696389844702937114) (lf 122605479165972) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 8658067521) (lf 9002857875967457067046) (lf 8658067521) (lf 8658067521))) (node (node (lf 5436088337) (lf 1008908582051905594) (lf 5436088337) (lf 5436088337)) (node (lf 1581225) (lf 136350717116456) (lf 1581225) (lf 1581225)) (node (lf 7852564549) (lf 1099000916571226162) (lf 7852564549) (lf 7852564549)) (node (lf 3244337) (lf 9002984000946279481426) (lf 3244337) (lf 3244337))) (node (node (lf 14563877001) (lf 1135030264486920288) (lf 14563877001) (lf 14563877001)) (node (lf 1459221260487139394) (lf 1135030262943416416) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16040943791) (lf 6936642379230459625480) (lf 16040943791) (lf 16040943791)) (lf 3473761)) (node (node (lf 6509830161) (lf 8265069165716397735952) (lf 6509830161) (lf 6509830161)) (node (lf 64327135158341) (lf 131955220676686) (lf 64327135158341) (lf 64327135158341)) (node (lf 2039929) (lf 9002812830075578630164) (lf 2039929) (lf 2039929)) (lf 878307490117713936)))) (node (node (node (node (lf 1138821) (lf 878294296514854936) (lf 1138821) (lf 1138821)) (node (lf 1315073083908046852) (lf 864785696656195608) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 47834326425623) (lf 138555109113976) (lf 47834326425623) (lf 47834326425623)) (node (lf 8255135803) (lf 1098959680724140052) (lf 8255135803) (lf 8255135803))) (node (node (lf 5033385995) (lf 116561320181844) (lf 5033385995) (lf 5033385995)) (node (lf 3154452497) (lf 100066027552796) (lf 3154452497) (lf 3154452497)) (node (lf 778331) (lf 108864469516324) (lf 778331) (lf 778331)) (node (lf 3293443) (lf 1098976173398556722) (lf 3293443) (lf 3293443))) (node (node (lf 15944596496389) (lf 15033983072) (lf 15944596496389) (lf 15944596496389)) (node (lf 9224227824150620029082) (lf 954863188104085558) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15503777959) (lf 134155384815684) (lf 15503777959) (lf 15503777959)) (lf 3408193)) (node (node (lf 1286173) (lf 774711504548462608) (lf 1286173) (lf 1286173)) (node (lf 50033081278475) (lf 9150539919346505515054) (lf 50033081278475) (lf 50033081278475)) (node (lf 8255348851) (lf 765686708812726280) (lf 8255348851) (lf 8255348851)) (lf 3539313))) (node (node (node (lf 2483101701) (lf 1080971123154092056) (lf 2483101701) (lf 2483101701)) (node (lf 8486322024707362447522) (lf 9150368770466037219352) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 66526963769431) (lf 122609640030271) (lf 66526963769431) (lf 66526963769431)) (node (lf 14020102025499227619388) (lf 97863783039012) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 1286289) (lf 927848737299611694) (lf 1286289) (lf 1286289)) (node (lf 16308953267) (lf 783720904437121064) (lf 16308953267) (lf 16308953267)) (node (lf 876647) (lf 127550328922148) (lf 876647) (lf 876647)) (node (lf 3424537) (lf 118753161986116) (lf 3424537) (lf 3424537))) (node (node (lf 1677910035) (lf 1117005970372755534) (lf 1677910035) (lf 1677910035)) (node (lf 12953559197) (lf 963875884916981824) (lf 12953559197) (lf 12953559197)) (node (lf 1080992019110461608) (lf 122610042732618) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3195211)) (node (node (lf 221199) (lf 7895990169053459496976) (lf 221199) (lf 221199)) (node (lf 1071978770998018190) (lf 8265006138411358617658) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 68727597867109) (lf 972852292208902152) (lf 68727597867109) (lf 68727597867109)) (lf 3416479))) (node (node (node (lf 9597689991) (lf 981891931620196380) (lf 9597689991) (lf 9597689991)) (node (lf 15637749927) (lf 7896161310237346398232) (lf 15637749927) (lf 15637749927)) (node (lf 1117015867454570708) (lf 122604673957896) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 2056439) (lf 118753162035236) (lf 2056439) (lf 2056439))) (node (node (lf 11745239183) (lf 1080971125167358006) (lf 11745239183) (lf 11745239183)) (node (lf 11437512784544503480342) (lf 7084387486198430908456) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1990851) (lf 1004418176765280294) (lf 1990851) (lf 1990851)) (node (lf 3260709) (lf 1098987168514834502) (lf 3260709) (lf 3260709))) (node (node (lf 13745439023113) (lf 1135024764781297750) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564847) (lf 1080977171810222158) (lf 1564847) (lf 1564847)) (node (lf 1957999) (lf 122609640243282) (lf 1957999) (lf 1957999)) (lf 3424599)) (node (node (lf 1564815) (lf 8265006115321614434320) (lf 1564815) (lf 1564815)) (node (lf 133605361377491) (lf 8855392024062220468288) (lf 133605361377491) (lf 133605361377491)) (node (lf 9298276040563618513108) (lf 81368424153108) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 734172510832263184))) (node (node (node (lf 9740061028098481635332) (lf 963877533915988008) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 8633913991695749628042) (lf 819749700650844188) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1843419) (lf 81370236452884) (lf 1843419) (lf 1843419)) (node (lf 8657969249) (lf 7969885243834116915238) (lf 8657969249) (lf 8657969249))) (node (node (lf 1204243) (lf 1135009371618508858) (lf 1204243) (lf 1204243)) (node (lf 2039977) (lf 8855446054063609479208) (lf 2039977) (lf 2039977)) (node (lf 16376463589) (lf 6375948356) (lf 16376463589) (lf 16376463589)) (lf 3195187)) (node (node (lf 1946378251) (lf 1135043458626453624) (lf 1946378251) (lf 1946378251)) (node (lf 11953940565910645915652) (lf 100067235512366) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8855513644349823500462) (lf 8559955857719852957704) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3162467)) (node (node (lf 12953329821) (lf 9150539902853831098384) (lf 12953329821) (lf 12953329821)) (node (lf 48933972254741) (lf 119860995244116) (lf 48933972254741) (lf 48933972254741)) (node (lf 13872528070710259515480) (lf 891794094777991188) (lf 13872528070710259515480) (lf 13872528070710259515480)) (lf 927848735286345744)))) (node (node (node (node (lf 1138823) (lf 878301993096364056) (lf 1138823) (lf 1138823)) (node (lf 1315106069256880132) (lf 963864888458526744) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 119311441748167) (lf 9150666041026793046100) (lf 119311441748167) (lf 119311441748167)) (node (lf 16846315707) (lf 9002983966861419020308) (lf 16846315707) (lf 16846315707))) (node (node (lf 1400971) (lf 123156846370912) (lf 1400971) (lf 1400971)) (node (lf 7583686673) (lf 105563585773596) (lf 7583686673) (lf 7583686673)) (node (lf 1827035) (lf 6375948324) (lf 1827035) (lf 1827035)) (node (lf 3211529) (lf 103361341325372) (lf 3211529) (lf 3211529))) (node (node (lf 10182981046450943836164) (lf 16644595832) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 35738222026781) (lf 1116992774689718326) (lf 35738222026781) (lf 35738222026781)) (node (lf 66528037642341) (lf 122608834707526) (lf 66528037642341) (lf 66528037642341)) (lf 3547567)) (node (node (lf 10478020867438799962132) (lf 837764098355052560) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 12175328513094792527882) (lf 8855446057362144362542) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8255332435) (lf 846751501300236296) (lf 8255332435) (lf 8255332435)) (lf 3309941))) (node (node (node (lf 4630814725) (lf 107213927710748) (lf 4630814725) (lf 4630814725)) (node (lf 1384489) (lf 105563317338136) (lf 1384489) (lf 1384489)) (node (lf 53332287332377) (lf 74771018842120) (lf 53332287332377) (lf 53332287332377)) (node (lf 1153060609606975676) (lf 1044938474622779428) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1417373) (lf 1080971124630487086) (lf 1417373) (lf 1417373)) (node (lf 8929061901273685835922) (lf 11544100904) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1892581) (lf 14966161444) (lf 1892581) (lf 1892581)) (node (lf 3391773) (lf 127550328799300) (lf 3391773) (lf 3391773))) (node (node (lf 5838921751) (lf 981901277938794580) (lf 5838921751) (lf 5838921751)) (node (lf 139101174472861) (lf 1116998272247857216) (lf 139101174472861) (lf 139101174472861)) (node (lf 1925227) (lf 115455096930384) (lf 1925227) (lf 1925227)) (lf 3457359)) (node (node (lf 86441664369572614215221262) (lf 6863008529720864587792) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 62128917192721) (lf 138550948364346) (lf 62128917192721) (lf 62128917192721)) (node (lf 16712114419) (lf 1098953083654373384) (lf 16712114419) (lf 16712114419)) (lf 3359103))) (node (node (node (lf 11208351879) (lf 1116999920441557020) (lf 11208351879) (lf 11208351879)) (node (lf 1400875) (lf 8855401009271242670104) (lf 1400875) (lf 1400875)) (node (lf 1117015867454570648) (lf 1044909887320743944) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 2023647) (lf 1044953867785797668) (lf 2023647) (lf 2023647))) (node (node (lf 11745222791) (lf 13087752250) (lf 11745222791) (lf 11745222791)) (node (lf 9076653868811560468630) (lf 105564391079976) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1876069) (lf 105014769516586) (lf 1876069) (lf 1876069)) (node (lf 3211559) (lf 134148203872330) (lf 3211559) (lf 3211559))) (node (node (lf 10330573015638421454868) (lf 1080983770423492698) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1153027620231151776) (lf 1080980470345105492) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7449960495) (lf 1044953867785855064) (lf 7449960495) (lf 7449960495)) (lf 3359067)) (node (node (lf 2214830105) (lf 116557896908816) (lf 2214830105) (lf 2214830105)) (node (lf 8043744303020015894674) (lf 8855401031261475225664) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7986667575) (lf 81371108507668) (lf 7986667575) (lf 7986667575)) (lf 94567664214032))) (node (node (node (lf 84122371432581) (lf 1080971124227833896) (lf 84122371432581) (lf 84122371432581)) (node (lf 3154468903) (lf 927836091707932700) (lf 3154468903) (lf 3154468903)) (node (lf 2072795) (lf 81371108990996) (lf 2072795) (lf 2072795)) (node (lf 17249050849) (lf 7969840210036866383914) (lf 17249050849) (lf 17249050849))) (node (node (lf 5570453523) (lf 13087801408) (lf 5570453523) (lf 5570453523)) (node (lf 1116998272919339160) (lf 864786797510000686) (lf 1116998272919339160) (lf 1116998272919339160)) (node (lf 7047274567) (lf 14965932100) (lf 7047274567) (lf 7047274567)) (lf 3326259)) (node (node (lf 6107389979) (lf 7084234350616960499728) (lf 6107389979) (lf 6107389979)) (node (lf 12027736550504854511682) (lf 7822284274044454305838) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7584194665) (lf 74771354386440) (lf 7584194665) (lf 7584194665)) (lf 3309929)) (node (node (lf 15100813465) (lf 9150666003643397701648) (lf 15100813465) (lf 15100813465)) (node (lf 134704738771155) (lf 119861129461846) (lf 134704738771155) (lf 134704738771155)) (node (lf 16712130793) (lf 972858889278619668) (lf 16712130793) (lf 16712130793)) (lf 963877532305375248))))) (node (node (node (node (node (lf 155653) (lf 1080953530431176720) (lf 155653) (lf 155653)) (node (lf 303139) (lf 8264843990133075312664) (lf 303139) (lf 303139)) (node (lf 16443449557) (lf 136354072559706) (lf 16443449557) (lf 16443449557)) (node (lf 16712114393) (lf 9002902902068126203924) (lf 16712114393) (lf 16712114393))) (node (node (lf 756683911430455428) (lf 107214598930486) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 131403384938639) (lf 1080958479038808092) (lf 131403384938639) (lf 131403384938639)) (node (lf 1843357) (lf 105014769303588) (lf 1843357) (lf 1843357)) (node (lf 17248952513) (lf 972870983906623530) (lf 17248952513) (lf 17248952513))) (node (node (lf 12013723795) (lf 13825064995) (lf 12013723795) (lf 12013723795)) (node (lf 94905178124558541550665754) (lf 1080959579624177710) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16577798375) (lf 127550328922180) (lf 16577798375) (lf 16577798375)) (lf 3359035)) (node (node (lf 14698127515) (lf 774704907478597648) (lf 14698127515) (lf 14698127515)) (node (lf 118211393151111) (lf 117659421818926) (lf 118211393151111) (lf 118211393151111)) (node (lf 140753663541480) (lf 74774038741000) (lf 140753663541480) (lf 140753663541480)) (lf 3244397))) (node (node (node (lf 1335435) (lf 927848735823216664) (lf 1335435) (lf 1335435)) (node (lf 88858040197222780681601030) (lf 1135001674298916888) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 9076798002144061571222) (lf 9150593984532266614870) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2072701) (lf 91264028819492) (lf 2072701) (lf 2072701))) (node (node (lf 11611119755) (lf 136352529481848) (lf 11611119755) (lf 11611119755)) (node (lf 1369129474180055056) (lf 131951865233436) (lf 1369129474180055056) (lf 1369129474180055056)) (node (lf 12986944728738332016672) (lf 115461539381284) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3178773) (lf 972880880853516348) (lf 3178773) (lf 3178773))) (node (node (lf 10537345173) (lf 963883583041880142) (lf 10537345173) (lf 10537345173)) (node (lf 12953559227) (lf 1008908582655885370) (lf 12953559227) (lf 12953559227)) (node (lf 132506789404841) (lf 108858899685446) (lf 132506789404841) (lf 132506789404841)) (lf 3293509)) (node (node (lf 12684861595) (lf 1008900884195442704) (lf 12684861595) (lf 12684861595)) (node (lf 100949364644900102929465414) (lf 9150449851752004452406) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16443662547) (lf 891787497708224520) (lf 16443662547) (lf 16443662547)) (lf 3449251))) (node (node (node (lf 1006706695) (lf 13087506460) (lf 1006706695) (lf 1006706695)) (node (lf 7046766631) (lf 116558433779736) (lf 7046766631) (lf 7046766631)) (node (lf 123709622509781) (lf 105012487815176) (lf 123709622509781) (lf 123709622509781)) (node (lf 974943) (lf 118753161936932) (lf 974943) (lf 974943))) (node (node (lf 3154255887) (lf 927841589735833654) (lf 3154255887) (lf 3154255887)) (node (lf 16443138197) (lf 1116987276863143976) (lf 16443138197) (lf 16443138197)) (node (lf 1925351) (lf 1004406082137194534) (lf 1925351) (lf 1925351)) (node (lf 3408159) (lf 1044953867785797700) (lf 3408159) (lf 3408159))) (node (node (lf 12282159251) (lf 1117009268907638868) (lf 12282159251) (lf 12282159251)) (node (lf 532543) (lf 14631141466) (lf 532543) (lf 532543)) (node (lf 109412288176133265261412394) (lf 7248535632) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3293521)) (node (node (lf 1826977) (lf 7084387473004291375120) (lf 1826977) (lf 1826977)) (node (lf 102158438020456222141603906) (lf 116561118134336) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 136905641205973) (lf 9002983960264349253640) (lf 136905641205973) (lf 136905641205973)) (lf 3539327))) (node (node (node (lf 1122313) (lf 107213927809064) (lf 1122313) (lf 1122313)) (node (lf 96218878664843) (lf 774711505353768988) (lf 96218878664843) (lf 96218878664843)) (node (lf 67626072629275) (lf 122605478903828) (lf 67626072629275) (lf 67626072629275)) (node (lf 8658067577) (lf 846767994779959334) (lf 8658067577) (lf 8658067577))) (node (node (lf 1140973577) (lf 963872585778118714) (lf 1140973577) (lf 1140973577)) (node (lf 12953510057) (lf 117659019165736) (lf 12953510057) (lf 12953510057)) (node (lf 7852630117) (lf 1004418177570586674) (lf 7852630117) (lf 7852630117)) (node (lf 3309867) (lf 1098997064119550032) (lf 3309867) (lf 3309867))) (node (node (lf 119307280490633) (lf 1080987068958376032) (lf 119307280490633) (lf 119307280490633)) (node (lf 680003) (lf 1008926174841929818) (lf 680003) (lf 680003)) (node (lf 16175194319) (lf 134155384815724) (lf 16175194319) (lf 16175194319)) (lf 3375457)) (node (node (lf 4362346521) (lf 136349106503696) (lf 4362346521) (lf 4362346521)) (node (lf 48933972369477) (lf 117661569302606) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577781975) (lf 765693305077186580) (lf 16577781975) (lf 16577781975)) (lf 837759150552727568)))) (node (node (node (node (lf 155655) (lf 1134996725959720976) (lf 155655) (lf 155655)) (node (lf 1368227) (lf 783720903363379224) (lf 1368227) (lf 1368227)) (node (lf 1761367) (lf 138553498501216) (lf 1761367) (lf 1761367)) (node (lf 8389615723) (lf 972858889278717972) (lf 8389615723) (lf 8389615723))) (node (node (lf 1138699) (lf 1409187) (lf 1138699) (lf 1138699)) (node (lf 1071961176664227982) (lf 95667980976156) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1135030266031145116) (lf 105015977410596) (lf 1135030266031145116) (lf 1135030266031145116)) (node (lf 3219847) (lf 9002956957358282653738) (lf 3219847) (lf 3219847))) (node (node (lf 7748434236364146507923) (lf 14631067738) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 102816351084699) (lf 864791195556511798) (lf 102816351084699) (lf 102816351084699)) (node (lf 16040911015) (lf 14966161476) (lf 16040911015) (lf 16040911015)) (lf 3326269)) (node (node (lf 14698111115) (lf 85771570872336) (lf 14698111115) (lf 14698111115)) (node (lf 1035945575395639430) (lf 138550143057966) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 140753663541480) (lf 7969741112153366380552) (lf 140753663541480) (lf 140753663541480)) (lf 3441009))) (node (node (node (lf 7158066364012550996100) (lf 981891931351760920) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127005338443943) (lf 7822203197156533583896) (lf 127005338443943) (lf 127005338443943)) (node (lf 53332287348821) (lf 122604673818632) (lf 53332287348821) (lf 53332287348821)) (node (lf 70926889558077) (lf 91266713174052) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 11611021445) (lf 878307492130979886) (lf 11611021445) (lf 11611021445)) (node (lf 11289920813158002606098) (lf 8265105201110486532124) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1153045214564909216) (lf 118753631862820) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3326229) (lf 108858899480644) (lf 3326229) (lf 3326229))) (node (node (lf 14295474325) (lf 1008919579315667022) (lf 14295474325) (lf 14295474325)) (node (lf 12685107357) (lf 12886310976) (lf 12685107357) (lf 12685107357)) (node (lf 136905372803241) (lf 115455096930378) (lf 136905372803241) (lf 136905372803241)) (lf 3227975)) (node (node (lf 270359) (lf 7084333429808762830864) (lf 270359) (lf 270359)) (node (lf 130856783569094) (lf 138550679928886) (lf 130856783569094) (lf 130856783569094)) (node (lf 2007157) (lf 1044909887320522760) (lf 2007157) (lf 2007157)) (lf 3219847))) (node (node (node (lf 4764852231) (lf 963859940924637212) (lf 4764852231) (lf 4764852231)) (node (lf 57727112224777) (lf 131951596797976) (lf 57727112224777) (lf 57727112224777)) (node (lf 123709622509721) (lf 74773166637064) (lf 123709622509721) (lf 123709622509721)) (node (lf 2105583) (lf 972886377069330468) (lf 2105583) (lf 2105583))) (node (node (lf 5301985295) (lf 963877534855512118) (lf 5301985295) (lf 5301985295)) (node (lf 134153036513428) (lf 8264925063722461151272) (lf 134153036513428) (lf 134153036513428)) (node (lf 1990891) (lf 122606687174694) (lf 1990891) (lf 1990891)) (node (lf 3178789) (lf 134148204101700) (lf 3178789) (lf 3178789))) (node (node (lf 14429905047) (lf 1080981569252753494) (lf 14429905047) (lf 14429905047)) (node (lf 1581247) (lf 16912842876) (lf 1581247) (lf 1581247)) (node (lf 68727060930661) (lf 1004421478253002834) (lf 68727060930661) (lf 68727060930661)) (lf 3342675)) (node (node (lf 1237135) (lf 7600923328666862616592) (lf 1237135) (lf 1237135)) (node (lf 133605092925651) (lf 131954281152576) (lf 133605092925651) (lf 133605092925651)) (node (lf 16980549861) (lf 747678904554389524) (lf 16980549861) (lf 16980549861)) (lf 117658683621443))) (node (node (node (lf 79790579942186610048679940) (lf 11275624488) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 102816082649227) (lf 8264898035527627112476) (lf 102816082649227) (lf 102816082649227)) (node (lf 16846119123) (lf 891794096455729172) (lf 16846119123) (lf 16846119123)) (node (lf 8658034801) (lf 91264834371622) (lf 8658034801) (lf 8658034801))) (node (node (lf 10035389081661512728584) (lf 1008913531397734458) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 1581209) (lf 138549740404776) (lf 1581209) (lf 1581209)) (node (lf 7852564517) (lf 108864469516356) (lf 7852564517) (lf 7852564517)) (node (lf 3309873) (lf 1098993765584830546) (lf 3309873) (lf 3309873))) (node (node (lf 7969714099905612644488) (lf 1117024662070427760) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1459212463387459588) (lf 1117024660526923888) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16040911055) (lf 666607516205088776) (lf 16040911055) (lf 16040911055)) (lf 3490145)) (node (node (lf 6510092321) (lf 9150512881256066826256) (lf 6510092321) (lf 6510092321)) (node (lf 46734814781461) (lf 136353267253326) (lf 46734814781461) (lf 46734814781461)) (node (lf 66528440393817) (lf 846758098370002964) (lf 66528440393817) (lf 66528440393817)) (lf 10939924496)))) (node (node (node (node (lf 1204357) (lf 94568939978776) (lf 1204357) (lf 1204357)) (node (lf 1315106069458231330) (lf 11543969816) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 65426780905495) (lf 8265105231896812109908) (lf 65426780905495) (lf 65426780905495)) (node (lf 16980599019) (lf 7969939277134040809492) (lf 16980599019) (lf 16980599019))) (node (node (lf 5033517067) (lf 117660831809622) (lf 5033517067) (lf 5033517067)) (node (lf 7583686697) (lf 102265050841116) (lf 7583686697) (lf 7583686697)) (node (lf 778327) (lf 108858027065380) (lf 778327) (lf 778327)) (node (lf 3318163) (lf 9002956961756329164850) (lf 3318163) (lf 3318163))) (node (node (lf 46731190542357) (lf 16107462768) (lf 46731190542357) (lf 46731190542357)) (node (lf 9224227824150619963546) (lf 963870387358842934) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1908841) (lf 108858027098182) (lf 1908841) (lf 1908841)) (lf 3440961)) (node (node (lf 33537051025429) (lf 92368640737296) (lf 33537051025429) (lf 33537051025429)) (node (lf 58829174300683) (lf 9298113871936450363438) (lf 58829174300683) (lf 58829174300683)) (node (lf 7852679251) (lf 7969759126551875895304) (lf 7852679251) (lf 7852679251)) (lf 3178869))) (node (node (node (lf 4630585349) (lf 1135014318682636312) (lf 4630585349) (lf 4630585349)) (node (lf 8486285992611741450374) (lf 9297942723055982067736) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 53332287348761) (lf 122610042732607) (lf 53332287348761) (lf 53332287348761)) (node (lf 14020102025499227553852) (lf 103358656905252) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 1417361) (lf 954870335063883822) (lf 1417361) (lf 1417361)) (node (lf 12550824083) (lf 819749701456150568) (lf 12550824083) (lf 12550824083)) (node (lf 942183) (lf 127558314950692) (lf 942183) (lf 942183)) (node (lf 3490073) (lf 7248363588) (lf 3490073) (lf 3490073))) (node (node (lf 1677910023) (lf 1135020368882270286) (lf 1677910023) (lf 1677910023)) (node (lf 16980123837) (lf 981890283426496576) (lf 16980123837) (lf 16980123837)) (node (lf 1117020816129425576) (lf 127550328922186) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3244363)) (node (node (lf 778267) (lf 8264925050528321617936) (lf 778267) (lf 778267)) (node (lf 62128917192783) (lf 119859250413626) (lf 62128917192783) (lf 62128917192783)) (node (lf 68727597867093) (lf 972852292208951304) (lf 68727597867093) (lf 68727597867093)) (lf 3441021))) (node (node (node (lf 10134560903) (lf 1008895937198424092) (lf 10134560903) (lf 10134560903)) (node (lf 128104447402121) (lf 8043735262827291246616) (lf 128104447402121) (lf 128104447402121)) (node (lf 1008925627905638552) (lf 1004418174752014344) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 2056431) (lf 127550328799268) (lf 2056431) (lf 2056431))) (node (node (lf 13892722831) (lf 1116999922186387510) (lf 13892722831) (lf 13892722831)) (node (lf 12282388647) (lf 102265856147496) (lf 12282388647) (lf 12282388647)) (node (lf 1990819) (lf 1004421475300212774) (lf 1990819) (lf 1990819)) (node (lf 3309861) (lf 9002956972751445442630) (lf 3309861) (lf 3309861))) (node (node (lf 18143619751945) (lf 1135024766928781398) (lf 18143619751945) (lf 18143619751945)) (node (lf 1581121) (lf 1117005968829251662) (lf 1581121) (lf 1581121)) (node (lf 7584211023) (lf 1098993765584617535) (lf 7584211023) (lf 7584211023)) (lf 3490135)) (node (node (lf 1826959) (lf 9150449830861283524624) (lf 1826959) (lf 1826959)) (node (lf 120410953375891) (lf 9150539929242110165056) (lf 120410953375891) (lf 120410953375891)) (node (lf 2023543) (lf 81369229459476) (lf 2023543) (lf 2023543)) (lf 878287698908119056))) (node (node (node (lf 9740061028098951421956) (lf 981891932425502760) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 12684992683) (lf 837764099160358940) (lf 12684992683) (lf 12684992683)) (node (lf 16980386011) (lf 122605479264276) (lf 16980386011) (lf 16980386011)) (node (lf 8657969217) (lf 972868784883367974) (lf 8657969217) (lf 8657969217))) (node (node (lf 1812111379) (lf 1135014320964337722) (lf 1812111379) (lf 1812111379)) (node (lf 2039961) (lf 9150593959243499175976) (lf 2039961) (lf 2039961)) (node (lf 1892455) (lf 14965882948) (lf 1892455) (lf 1892455)) (lf 3227955)) (node (node (lf 3959660571) (lf 5756068777307456864272) (lf 3959660571) (lf 3959660571)) (node (lf 1630279) (lf 102266258800686) (lf 1630279) (lf 1630279)) (node (lf 1974385) (lf 747672307484622856) (lf 1974385) (lf 1974385)) (lf 3228003)) (node (node (lf 15100813469) (lf 8855401004873196158992) (lf 15100813469) (lf 15100813469)) (node (lf 64327403610133) (lf 123159530176596) (lf 64327403610133) (lf 64327403610133)) (node (lf 13872496543863466164312) (lf 81368827068436) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 954852740864573456)))) (node (node (node (node (lf 1204359) (lf 878304192119652376) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 981879286968041496) (lf 1368103) (lf 1368103)) (node (lf 135804250415303) (lf 8265123247394833252438) (lf 135804250415303) (lf 135804250415303)) (node (lf 16846250203) (lf 1044916484659019796) (lf 16846250203) (lf 16846250203))) (node (node (lf 11476885643) (lf 123156845822019) (lf 11476885643) (lf 11476885643)) (node (lf 4362412049) (lf 8265006121918684200988) (lf 4362412049) (lf 4362412049)) (node (lf 1827031) (lf 14965882916) (lf 1827031) (lf 1827031)) (node (lf 3260681) (lf 1098981670956597308) (lf 3260681) (lf 3260681))) (node (node (lf 10268876947) (lf 16913031292) (lf 10268876947) (lf 10268876947)) (node (lf 68723839311931) (lf 1135007173199233078) (lf 68723839311931) (lf 68723839311931)) (node (lf 66528037642281) (lf 945864779774967878) (lf 66528037642281) (lf 66528037642281)) (lf 3178821)) (node (node (lf 1279055281669775386) (lf 864785696119324688) (lf 1279055281669775386) (lf 1279055281669775386)) (node (lf 12175328519691862294538) (lf 9150593962542034059310) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 8255332403) (lf 846751502105542664) (lf 8255332403) (lf 8255332403)) (lf 3252619))) (node (node (node (lf 1122437) (lf 819744752848519196) (lf 1122437) (lf 1122437)) (node (lf 2751782949) (lf 8265006119719660945432) (lf 2751782949) (lf 2751782949)) (node (lf 66526426865689) (lf 105012487553032) (lf 66526426865689) (lf 66526426865689)) (node (lf 1056887) (lf 103361341259812) (lf 1056887) (lf 1056887))) (node (node (lf 774704907479498884) (lf 1116999921649516590) (lf 774704907479498884) (lf 774704907479498884)) (node (lf 1548467) (lf 927836092513239080) (lf 1548467) (lf 1548467)) (node (lf 1925349) (lf 134153237332004) (lf 1925349) (lf 1925349)) (node (lf 3440925) (lf 7248412740) (lf 3440925) (lf 3440925))) (node (node (lf 10268893331) (lf 981901280086278228) (lf 10268893331) (lf 10268893331)) (node (lf 12684992669) (lf 1135012670757371968) (lf 12684992669) (lf 12684992669)) (node (lf 7315742795) (lf 122609640030288) (lf 7315742795) (lf 7315742795)) (lf 3490127)) (node (node (lf 1319067) (lf 7084369458605781860368) (lf 1319067) (lf 1319067)) (node (lf 1513271053890756686) (lf 8043744288718243676218) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16980549875) (lf 945830695786921992) (lf 16980549875) (lf 16980549875)) (lf 3383707))) (node (node (node (lf 13355835527) (lf 1134996726765027356) (lf 13355835527) (lf 13355835527)) (node (lf 10994736881380318601250) (lf 9150548914451132366872) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1117015867454554264) (lf 74774039224328) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 2023615) (lf 118754504278052) (lf 2023615) (lf 2023615))) (node (node (lf 13892706439) (lf 927843788759089210) (lf 13892706439) (lf 13892706439)) (node (lf 1581239) (lf 8265006128515753967656) (lf 1581239) (lf 1581239)) (node (lf 7315726437) (lf 122607492431922) (lf 7315726437) (lf 7315726437)) (node (lf 3260711) (lf 1098993765584617546) (lf 3260711) (lf 3260711))) (node (node (lf 10330573015638421454856) (lf 1117012567442522202) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 1597507) (lf 1117009267364134996) (lf 1597507) (lf 1597507)) (node (lf 7449927759) (lf 118754504335448) (lf 7449927759) (lf 7449927759)) (lf 3391835)) (node (node (lf 2214830097) (lf 117657408552976) (lf 2214830097) (lf 2214830097)) (node (lf 8929188018558074372242) (lf 8855446067257749012544) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16712130803) (lf 1098959680723779604) (lf 16712130803) (lf 16712130803)) (lf 107213927612432))) (node (node (node (lf 92918464454789) (lf 1116999921246863400) (lf 92918464454789) (lf 92918464454789)) (node (lf 61026049777679) (lf 954857689472204828) (lf 61026049777679) (lf 61026049777679)) (node (lf 1794205) (lf 1098983322371915796) (lf 1794205) (lf 1794205)) (node (lf 17249050817) (lf 93463454973994) (lf 17249050817) (lf 17249050817))) (node (node (lf 10134659219) (lf 1008911880586788928) (lf 10134659219) (lf 10134659219)) (node (lf 1531963) (lf 11678351406) (lf 1531963) (lf 1531963)) (node (lf 7047274535) (lf 122609640030276) (lf 7047274535) (lf 7047274535)) (lf 3359031)) (node (node (lf 85232590957988797898440714) (lf 83572547584016) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12027664488512300269574) (lf 7896071250339426730030) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 8657969261) (lf 74771757039624) (lf 8657969261) (lf 8657969261)) (lf 3342697)) (node (node (lf 12953329809) (lf 9298275985030361579536) (lf 12953329809) (lf 12953329809)) (node (lf 119311307530389) (lf 123159664394326) (lf 119311307530389) (lf 119311307530389)) (node (lf 141303956283609) (lf 1044916484390289428) (lf 141303956283609) (lf 141303956283609)) (lf 981874338628845584))))) (node (node (node (node (node (lf 286725) (lf 1080971122617221136) (lf 286725) (lf 286725)) (node (lf 319523) (lf 774711505085333528) (lf 319523) (lf 319523)) (node (lf 14564368533) (lf 138553095848026) (lf 14564368533) (lf 14564368533)) (node (lf 17249018089) (lf 945837291111792660) (lf 17249018089) (lf 17249018089))) (node (node (lf 756688309476966532) (lf 107214867365946) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 855780147877691534) (lf 1116987276057837596) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 2072789) (lf 122606955348004) (lf 2072789) (lf 2072789)) (node (lf 17248821441) (lf 1044928579018293290) (lf 17248821441) (lf 17248821441))) (node (node (lf 14161207443) (lf 13826023502) (lf 14161207443) (lf 14161207443)) (node (lf 94905178124558541550600218) (lf 1116988376643207214) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15638257863) (lf 127558314950724) (lf 15638257863) (lf 15638257863)) (lf 3440955)) (node (node (lf 12550627475) (lf 6420169578360718196752) (lf 12550627475) (lf 12550627475)) (node (lf 1035945575865442498) (lf 123156980039726) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 140753663541480) (lf 1098953083654012936) (lf 140753663541480) (lf 140753663541480)) (lf 3309933))) (node (node (node (lf 1597579) (lf 954870333587488792) (lf 1597579) (lf 1597579)) (node (lf 88859811084653856798556166) (lf 6862972505321892069400) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 9076798002144061472918) (lf 9298167937122211463254) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68727732084845) (lf 91264834125860) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1286283) (lf 138550009159804) (lf 1286283) (lf 1286283)) (node (lf 1369155862459121680) (lf 136349911810076) (lf 1369155862459121680) (lf 1369155862459121680)) (node (lf 12987084341976450662432) (lf 115455096930340) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3195157) (lf 108857020432452) (lf 3195157) (lf 3195157))) (node (node (lf 10268876933) (lf 981897979403911246) (lf 10268876933) (lf 10268876933)) (node (lf 106115557187757) (lf 1080966176693944378) (lf 106115557187757) (lf 106115557187757)) (node (lf 136905372803301) (lf 122608834936902) (lf 136905372803301) (lf 136905372803301)) (lf 3342661)) (node (node (lf 10805813397) (lf 1080958478233501712) (lf 10805813397) (lf 10805813397)) (node (lf 100949364644900102929465358) (lf 113261912113206) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16443662515) (lf 74772159954952) (lf 16443662515) (lf 16443662515)) (lf 3506553))) (node (node (node (lf 2617319431) (lf 927848736091652124) (lf 2617319431) (lf 2617319431)) (node (lf 57727112241161) (lf 117657945423896) (lf 57727112241161) (lf 57727112241161)) (node (lf 136903762043093) (lf 122604673859592) (lf 136903762043093) (lf 136903762043093)) (node (lf 115457138689183988937637950) (lf 127550328700964) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 5301739535) (lf 927848737836482614) (lf 5301739535) (lf 5301739535)) (node (lf 1548437) (lf 1135001675372658728) (lf 1548437) (lf 1548437)) (node (lf 1990887) (lf 105014501081126) (lf 1990887) (lf 1990887)) (node (lf 3440927) (lf 118754504278084) (lf 3440927) (lf 3440927))) (node (node (lf 14429642899) (lf 981902379597906006) (lf 14429642899) (lf 14429642899)) (node (lf 516155) (lf 15033794656) (lf 516155) (lf 516155)) (node (lf 16040943787) (lf 134148203872319) (lf 16040943787) (lf 16040943787)) (lf 3162451)) (node (node (lf 1269911) (lf 102264245534736) (lf 1269911) (lf 1269911)) (node (lf 102157552558725185994768402) (lf 117660629778496) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712114405) (lf 1044909887589253128) (lf 16712114405) (lf 16712114405)) (lf 107212852977692))) (node (node (node (lf 13745036271623) (lf 878301994170105896) (lf 13745036271623) (lf 13745036271623)) (node (lf 129204361732267) (lf 6862945485923151052828) (lf 129204361732267) (lf 129204361732267)) (node (lf 12765570287405265141786) (lf 1004393986301149204) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 8658067569) (lf 7969840207837843128358) (lf 8658067569) (lf 8658067569))) (node (node (lf 5435957263) (lf 981886984287633466) (lf 5435957263) (lf 5435957263)) (node (lf 16711688375) (lf 123156577386536) (lf 16711688375) (lf 16711688375)) (node (lf 7315693637) (lf 1004421476105519154) (lf 7315693637) (lf 7315693637)) (node (lf 3326251) (lf 127550597431376) (lf 3326251) (lf 3326251))) (node (node (lf 14563877013) (lf 1117015865977405536) (lf 14563877013) (lf 14563877013)) (node (lf 1630403) (lf 1080987067414872160) (lf 1630403) (lf 1630403)) (node (lf 16175194287) (lf 666607514057605128) (lf 16175194287) (lf 16175194287)) (lf 3408225)) (node (node (lf 6509830169) (lf 138548129792016) (lf 6509830169) (lf 6509830169)) (node (lf 64327403610195) (lf 119860592590926) (lf 64327403610195) (lf 64327403610195)) (node (lf 16577781943) (lf 9002776801278559600660) (lf 16577781943) (lf 16577781943)) (lf 878304191582781456)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1135014318145765392) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400995) (lf 819749700382408728) (lf 1400995) (lf 1400995)) (node (lf 48934106587207) (lf 136355548954736) (lf 48934106587207) (lf 48934106587207)) (node (lf 8389615707) (lf 1044916484390387732) (lf 8389615707) (lf 8389615707))) (node (node (lf 2885804043) (lf 1597612) (lf 2885804043) (lf 2885804043)) (node (lf 8781505959233624260750) (lf 8043564128240474112028) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1826911) (lf 12818350116) (lf 1826911) (lf 1826911)) (node (lf 3252619) (lf 1098976173398458418) (lf 3252619) (lf 3252619))) (node (node (lf 1220629) (lf 14631329882) (lf 1220629) (lf 1220629)) (node (lf 7010609527555859234970) (lf 12215222326) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16577781959) (lf 134153237332036) (lf 16577781959) (lf 16577781959)) (lf 3350935)) (node (node (lf 14698373275) (lf 7600761199080276983824) (lf 14698373275) (lf 14698373275)) (node (lf 8486466157489704943750) (lf 8265096203806836424750) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 17181843688) (lf 8560036922513145774088) (lf 17181843688) (lf 17181843688)) (lf 3457393))) (node (node (node (lf 1089541) (lf 1008895936929988632) (lf 1089541) (lf 1089541)) (node (lf 100617059360903) (lf 8264925054926368129048) (lf 100617059360903) (lf 100617059360903)) (node (lf 66526426882133) (lf 14965792804) (lf 66526426882133) (lf 66526426882133)) (node (lf 68727329366077) (lf 1098969576328445988) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1187973) (lf 11678277678) (lf 1187973) (lf 1187973)) (node (lf 11289920815357025861650) (lf 8855419025868775440412) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 843877) (lf 122610042732580) (lf 843877) (lf 843877)) (node (lf 3375385) (lf 1098987168514752580) (lf 3375385) (lf 3375385))) (node (node (lf 7822122132367603810436) (lf 1080977171206242382) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16980091067) (lf 927847087897952320) (lf 16980091067) (lf 16980091067)) (node (lf 1117024664621465828) (lf 122609640030282) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3293511)) (node (node (lf 778273) (lf 95667175669776) (lf 778273) (lf 778273)) (node (lf 122059683840142) (lf 105565599039546) (lf 122059683840142) (lf 122059683840142)) (node (lf 68727597867123) (lf 74774039003144) (lf 68727597867123) (lf 68727597867123)) (lf 3375485))) (node (node (node (lf 4764917767) (lf 963877533110681628) (lf 4764917767) (lf 4764917767)) (node (lf 7046766601) (lf 136349643374616) (lf 7046766601) (lf 7046766601)) (node (lf 136903762043033) (lf 122604673908744) (lf 136903762043033) (lf 136903762043033)) (node (lf 2105567) (lf 5369315364) (lf 2105567) (lf 2105567))) (node (node (lf 9731956875) (lf 981891933365026870) (lf 9731956875) (lf 9731956875)) (node (lf 1499191) (lf 100066832859176) (lf 1499191) (lf 1499191)) (node (lf 1925315) (lf 91265841102886) (lf 1925315) (lf 1925315)) (node (lf 3195173) (lf 972886377069412422) (lf 3195173) (lf 3195173))) (node (node (lf 7896026202252887867526) (lf 1080981571400237142) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1564859) (lf 954876382243618894) (lf 1564859) (lf 1564859)) (node (lf 1639371844329750628) (lf 1044950569250971730) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3359063)) (node (node (lf 1564823) (lf 7822284257551779889168) (lf 1564823) (lf 1564823)) (node (lf 118211795902611) (lf 136352327729216) (lf 118211795902611) (lf 118211795902611)) (node (lf 16980549845) (lf 801722100888141844) (lf 16980549845) (lf 16980549845)) (lf 119857706909763))) (node (node (node (lf 9739988966106397196292) (lf 13087604776) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8633859947400709554314) (lf 9297915703657241051164) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1126021967331868826) (lf 1004411578487455764) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 8658034785) (lf 972868784883269670) (lf 8658034785) (lf 8658034785))) (node (node (lf 10805715081) (lf 1080966176089964602) (lf 10805715081) (lf 10805715081)) (node (lf 2040001) (lf 8265069178910537269288) (lf 2040001) (lf 2040001)) (node (lf 6778560549) (lf 122608834625604) (lf 6778560549) (lf 6778560549)) (node (lf 3326257) (lf 1044953868054364248) (lf 3326257) (lf 3326257))) (node (node (lf 1269787) (lf 1135039058432458864) (lf 1269787) (lf 1269787)) (node (lf 1459221259480481796) (lf 1135039059036438640) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040911023) (lf 666607517010395144) (lf 16040911023) (lf 16040911023)) (lf 3514795)) (node (node (lf 10805813401) (lf 9298086833846011674640) (lf 10805813401) (lf 10805813401)) (node (lf 64327135158293) (lf 138552290541646) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528306077785) (lf 8560136008302017871892) (lf 66528306077785) (lf 66528306077785)) (lf 13087408144)))) (node (node (node (node (lf 1335429) (lf 107213927677976) (lf 1335429) (lf 1335429)) (node (lf 10773348921001831055364) (lf 927836091439497240) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 103367511432038939215151126) (lf 8855446078252865290324) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980598971) (lf 9002956945263654748180) (lf 16980598971) (lf 16980598971))) (node (node (lf 1171595) (lf 119859855065178) (lf 1171595) (lf 1171595)) (node (lf 4362461201) (lf 7822257242551085383708) (lf 4362461201) (lf 4362461201)) (node (lf 778319) (lf 122608834625572) (lf 778319) (lf 778319)) (node (lf 3326211) (lf 972880879511175228) (lf 3326211) (lf 3326211))) (node (node (lf 83418980732527781374738436) (lf 16107724912) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9224227823600260169882) (lf 1008906383632629814) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 66528037642343) (lf 122608834658374) (lf 66528037642343) (lf 66528037642343)) (lf 3506497)) (node (node (lf 10478020867438799962132) (lf 783720902826508304) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 12175328519692063694914) (lf 8265105211006091182126) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7852679219) (lf 9002776794681489833992) (lf 7852679219) (lf 7852679219)) (lf 3228021))) (node (node (node (lf 2483200005) (lf 878294296783290396) (lf 2483200005) (lf 2483200005)) (node (lf 8486322021408760414342) (lf 7822239225953552613400) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 66526426882073) (lf 134155384815679) (lf 66526426882073) (lf 66526426882073)) (node (lf 16980599029) (lf 103359462211620) (lf 16980599029) (lf 16980599029))) (node (node (lf 11611119749) (lf 963877534318641198) (lf 11611119749) (lf 11611119749)) (node (lf 16308986035) (lf 837764099965665320) (lf 16308986035) (lf 16308986035)) (node (lf 942187) (lf 12818677796) (lf 942187) (lf 942187)) (node (lf 3195163) (lf 134148203823172) (lf 3195163) (lf 3195163))) (node (node (lf 3691192343) (lf 963886879429279828) (lf 3691192343) (lf 3691192343)) (node (lf 106115557073053) (lf 1008911881190768704) (lf 106115557073053) (lf 106115557073053)) (node (lf 1117024664621465768) (lf 7248535626) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3293515)) (node (node (lf 188431) (lf 9150368766067990708240) (lf 188431) (lf 188431)) (node (lf 53331750412305) (lf 123157785346106) (lf 53331750412305) (lf 53331750412305)) (node (lf 13724918087124272316500) (lf 1044909887320621064) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 3506557))) (node (node (node (lf 11208302727) (lf 1008913529384468508) (lf 11208302727) (lf 11208302727)) (node (lf 15637749897) (lf 8855392002071987912728) (lf 15637749897) (lf 15637749897)) (node (lf 9150593986187843240088) (lf 1004421473286946824) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 2056415) (lf 7248412708) (lf 2056415) (lf 2056415))) (node (node (lf 11745222795) (lf 1135007172595253302) (lf 11745222795) (lf 11745222795)) (node (lf 12282388631) (lf 8264979106917989695528) (lf 12282388631) (lf 12282388631)) (node (lf 1597603) (lf 122606687453222) (lf 1597603) (lf 1597603)) (node (lf 3326245) (lf 118753162035274) (lf 3326245) (lf 3326245))) (node (node (lf 48929945329673) (lf 1008926176385433690) (lf 48929945329673) (lf 48929945329673)) (node (lf 11806492703664705601568) (lf 1135020367338766414) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7584210991) (lf 1098993770618060882) (lf 7584210991) (lf 7584210991)) (lf 3211609)) (node (node (lf 8191210140627507527822) (lf 9298023783451228373008) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 133605092909203) (lf 8043744292016778559552) (lf 133605092909203) (lf 133605092909203)) (node (lf 8121147479) (lf 972858889278357524) (lf 8121147479) (lf 8121147479)) (lf 756694357259911184))) (node (node (node (lf 84122371432583) (lf 1008898686447255592) (lf 84122371432583) (lf 84122371432583)) (node (lf 12617883818) (lf 864785696924631068) (lf 12617883818) (lf 12617883818)) (node (lf 1794261) (lf 945860935041040404) (lf 1794261) (lf 1794261)) (node (lf 8657838145) (lf 1044926379995037734) (lf 8657838145) (lf 8657838145))) (node (node (lf 3422724115) (lf 12886237248) (lf 3422724115) (lf 3422724115)) (node (lf 12953395353) (lf 819750801236213806) (lf 12953395353) (lf 12953395353)) (node (lf 7449944167) (lf 12818448452) (lf 7449944167) (lf 7449944167)) (lf 3277107)) (node (node (lf 6107144219) (lf 774702708455309328) (lf 6107144219) (lf 6107144219)) (node (lf 56630687948871) (lf 7822257252446690033710) (lf 56630687948871) (lf 56630687948871)) (node (lf 7584211049) (lf 801715503818375176) (lf 7584211049) (lf 7584211049)) (lf 3342691)) (node (node (lf 10805780625) (lf 9150566924451595370512) (lf 10805780625) (lf 10805780625)) (node (lf 64327135043605) (lf 131955623329876) (lf 64327135043605) (lf 64327135043605)) (node (lf 13872528070710259417176) (lf 81369229721620) (lf 13872528070710259417176) (lf 13872528070710259417176)) (lf 954870333050617872)))) (node (node (node (node (lf 1335431) (lf 10200834072) (lf 1335431) (lf 1335431)) (node (lf 30239724216359) (lf 1008900884732313624) (lf 30239724216359) (lf 30239724216359)) (node (lf 135804116164807) (lf 9150566962934502342742) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846250171) (lf 9003056024455457079316) (lf 16846250171) (lf 16846250171))) (node (node (lf 10537279627) (lf 123158389948512) (lf 10537279627) (lf 10537279627)) (node (lf 7583834153) (lf 9150449837458353291292) (lf 7583834153) (lf 7583834153)) (node (lf 1827023) (lf 12818448420) (lf 1827023) (lf 1827023)) (node (lf 3293449) (lf 972880879511273532) (lf 3293449) (lf 3293449))) (node (node (lf 117108257235091) (lf 954876381639639118) (lf 117108257235091) (lf 117108257235091)) (node (lf 68723570860061) (lf 864793394579767354) (lf 68723570860061) (lf 68723570860061)) (node (lf 13282196226605860044900) (lf 1004418178912763974) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3195205)) (node (node (lf 1279055281468424212) (lf 11543904272) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 1695823) (lf 9150666020136072118318) (lf 1695823) (lf 1695823)) (node (lf 7718199347) (lf 7969840191345168711688) (lf 7718199347) (lf 7718199347)) (lf 3375481))) (node (node (node (lf 10000343173) (lf 878301993364799516) (lf 10000343173) (lf 10000343173)) (node (lf 22542605918217) (lf 8855301930079440338968) (lf 22542605918217) (lf 22542605918217)) (node (lf 66526963769369) (lf 74773166325768) (lf 66526963769369) (lf 66526963769369)) (node (lf 1056863) (lf 1098981670956531748) (lf 1056863) (lf 1056863))) (node (node (lf 1171471) (lf 837769597188259894) (lf 1171471) (lf 1171471)) (node (lf 1466517) (lf 954857690277511208) (lf 1466517) (lf 1466517)) (node (lf 1990885) (lf 134148203995172) (lf 1990885) (lf 1990885)) (node (lf 3490077) (lf 134148203872324) (lf 3490077) (lf 3490077))) (node (node (lf 10268893319) (lf 1008922877850550356) (lf 10268893319) (lf 10268893319)) (node (lf 16980091053) (lf 13825835086) (lf 16980091053) (lf 16980091053)) (node (lf 7315742763) (lf 118753631862864) (lf 7315742763) (lf 7315742763)) (lf 3178833)) (node (node (lf 1319063) (lf 100065222246416) (lf 1319063) (lf 1319063)) (node (lf 1513262256791076880) (lf 8265105217603160948794) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16443662549) (lf 9002956938666584981512) (lf 16443662549) (lf 16443662549)) (lf 3408255))) (node (node (node (lf 11208417415) (lf 1135014318951071772) (lf 11208417415) (lf 11208417415)) (node (lf 10994736874783047434250) (lf 8855446045267516456984) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1794139) (lf 1099000913752653832) (lf 1794139) (lf 1794139)) (node (lf 1958111) (lf 127550597431332) (lf 1958111) (lf 1958111))) (node (node (lf 13892968591) (lf 927848738104918074) (lf 13892968591) (lf 13892968591)) (node (lf 1499305) (lf 9298023796645367906344) (lf 1499305) (lf 1499305)) (node (lf 7852597349) (lf 1004411580500721714) (lf 7852597349) (lf 7852597349)) (node (lf 3309863) (lf 1098993765584617552) (lf 3309863) (lf 3309863))) (node (node (lf 10330573015638421438472) (lf 1135026963804553306) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 565315) (lf 1135023665873649748) (lf 565315) (lf 565315)) (node (lf 7449731119) (lf 122610042896472) (lf 7449731119) (lf 7449731119)) (lf 3440987)) (node (node (lf 4362346525) (lf 119856431841296) (lf 4362346525) (lf 4362346525)) (node (lf 8929206032956583854226) (lf 9298167925027583557696) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16712130791) (lf 6936723450620822208532) (lf 16712130791) (lf 16712130791)) (lf 878297594512916496))) (node (node (node (lf 92919001391241) (lf 95669055676462) (lf 92919001391241) (lf 92919001391241)) (node (lf 96218744414351) (lf 963864888726962204) (lf 96218744414351) (lf 96218744414351)) (node (lf 1843413) (lf 1099000914557960212) (lf 1843413) (lf 1843413)) (node (lf 17249018097) (lf 93463857627178) (lf 17249018097) (lf 17249018097))) (node (node (lf 10403094675) (lf 1080971125838446656) (lf 10403094675) (lf 10403094675)) (node (lf 33539064487979) (lf 927837192293302318) (lf 33539064487979) (lf 33539064487979)) (node (lf 7986798663) (lf 118753631862852) (lf 7986798663) (lf 7986798663)) (lf 3424567)) (node (node (lf 10537361555) (lf 8855121781696298680336) (lf 10537361555) (lf 10537361555)) (node (lf 12027736546106338197510) (lf 8265006131814288850990) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7584194641) (lf 74772159692808) (lf 7584194641) (lf 7584194641)) (lf 3441003)) (node (node (lf 15100813457) (lf 774704908015468568) (lf 15100813457) (lf 15100813457)) (node (lf 16443416787) (lf 136353804124246) (lf 16443416787) (lf 16443416787)) (node (lf 17249018101) (lf 81371108769812) (lf 17249018101) (lf 17249018101)) (lf 981891930814890000))))))
set_option maxRecDepth 524288 in
private def p22476 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6ea35bc6c703751a5e36181ba82fb1adc0be400f8d2e003a349c693001d1a26344800e860b0d1c1824307868e0c1a234c49308d1105e24a84168833125420c43a5892e0e921d4c49707510e661b18398873b0d8c1ce439786c60e5a253c491094d128e24884a2894b12442524e1583da38527c8c20d1f213dd624e8f748c2f0d3c30b4f9986d23e627b1c1eb1ec509862a182609ea716a47a94f1786be3c5a79dc3611e753c0e1a98f0285130d4c144428f86a60a3a137c20f04dd0ebe24f83ae875b127c1d643b3893e0eca16dc35105b50f661b483d8862f0d3c18b4311869e0c42187c34f061d08de1068236846708341194239841a08e2138c20f04e10f861b483e087b70da41ed4231841a08c21c6c367071910a624e8428884f12742134425893a109203ec34f00f90aee10882ba84e7083c139438b86ce0e2a1c3c367070d0e261b3838887bf0da41ef4421893a1082211c49d08450ca62b2832888df126c237438f86ce0e3a7c7c3691f1d135e26b8f9a867707cc19d4f11893a3c422c4c20d0b113f2e078805b04693f260ad8fc78ed21ace3d286b28d8b1b140dd4fc580720dc27b6c11b1eda0dc23aac76f0ea91bfe3d286fe9f87159c2c34fc183ee03c27dfc5b71f7b0dc4392879a9f7703dc7ce4fb983e60d6a7dbc1f906b53ed6331828503ad0e3e0308513071d3ece06d80d700590dc61af83709d83132401082349c2b124433b84a69bf719dc21d81151f3e3d2c7d64df99bf60f9c1fa83f11bf137ee70a83ef07d637ea70ace1507ee3b021eec36907b93ec61fa83f11bc13ebe1a980d31e053eb60ef831b02ea066a0d6c66f092a3ea41e1875b0eba1ef43d987650ea23da40d684168d831c6c3604fab93260a8c5614fa982f6184c1e18468895712442554fa7893a12642294fa58a1214d252cc43d087210bc52c4fa38ac6158426c4fa18ed21e8e3d287a29f3f12440f084a69d93380476483e91d853e761af803902323db41b843dd8b520f72751c6790c753a7663f8d5907da344a6f8cdf11d460fb474e43dd82160f727cdc4c9004208da189c34f06251b9e38786e69f33040c1ef4f978a223e427cac49d0932115a7c9c2bb005a09b40c583149f23015c11b4f8f893612741ec45118a2214343314f8d84c60c42156c20b05592e0614d8b809f170da408183dc8c2f185c1894f418cf23d027c4c36907b91a7e3b1869e9f0f0d9c283838a9f0b3abc75b83a11d7d3e0e106850904650c561a78314851b0d4c1464f8189c2148a75ac53f0a863ad27bfc2891efb15bc2b584d886db0d7c1b64f7b886e10d46054f7997162f3c14b89e49eef199c3194f758286109277ec3630a863bf41304f73837a071c0b64f71869e168c2d3831084c3082404a826086e7139c1b947258ec61c927b7c0f9006e0fbc7898f0d02311aae3b186aa9edb1c9c356c70f0d593dae26284c70c4522b628988ac9ed310e425342018d0e08041ad433b86763d9e33e835a9ecb19ac1ab4f63892219cc1dd84a89ec307f41ad4f5f86be139c1b74eff89ca3bfa7aec6e10d993d6e1b3849f093a0e3a7a2c1ff1e8912b634384ac8c0f17ec30386629eb3025412f46f18f561bc2256c499040212b27abcf5709da13a47664f579c9213947254e258492090c7124f5589ca139c75f4f5382160f82168c34905a101be01a836f00de3d4634d871e9e9f00d41b74f4d892212a40cc8f4b8ece1aee3d986ba9e9310fc3794f4783fa3d1606980f0846b083411a48ad841a22b2235c17708d50ec624f80df07613d0e38b876d8ede1db27a0c5610cc53cfe24d834f0c42198a79ec3f701ee046a10cc4e304313cee280805107013ce611f8f37842e3cd60388f338d9e1a6e3d6869a9e63159c2c54f2f80923cb60a880729e573c8c3684785849a085a347c68f0f0a153a794c68b0e391aa629e854e8437081410d46918e461a44354811a9e4f0dbc2a88f258e423c8e3ce87849e4318bc2dc4f1f8af6148278ec24b042d3c6e34887990b713c662bd854e8e631cc43d586cc9e2f13ac01c83f706e53c561f780f902353c4e276821a9e2317a40a684249e1f07840dd84a70d861ef43b24f0d8da63c2e3c586a89e1306ec3ae87b30d893c1e09c85d702ba17dc782c6b50ede1e9a781c56705191bce1a481370bb20b4c045c5f70dfa1ef43cf408981160044044458f893212b20a7c4c30982068c0d3814e8b13142412982d900be08da07fc5890c9a163a07ec0ff01fa075a1d8c57107610a2e1a9828a829f075c09f805f01fa23fc52e814e8013002400186f29e03127c1d8472f8ec61cba394c7ab0e611a2e34587288dc31eac3704007800e000c29f825e9dff18bc2a84e7d8286075a3bcc53f0a7a39f23a4c6910e911a3634687788def1a4437b472b8d1a1caa379c53d07351b6e36d87ad0de53bf61cd86958d2a1b9277dc7310f561e0239bc4f11c950a1e1a982868d2b1a5439b4ef99ba60b1c71a46d98f561b62371c79d0dc51a8e3b587910d4529760a3814b005923fe0a48145005904fe09f813d00590d6e1a6835a915b018411b432989360ec203ec32903e60d6a03cc07900fa00b2403c43b087210b452e4217840a085a328c6510c92060c18947eb900e23fc3f5829b1159201e77c88bb052e201a77cc29905461f7a77bc299054626da77ac35f07e60db2779c1ed06ad) (q (ReplayFast.packedGroup 6 0xeec1da89d897d7278c5f583b71811428601d80371bc90f5e263838b07ad427e107820d05110f5e1eb84288c6b184431a5013805a3ecc809509d83ba0672116c28b051a099c11684d8a13707fc341858ea1333e842fc5097838e11ba84ac14302d9424e32586590b0d1cee0f580c70e7612aa799cf33042d3dfe3348f7e819f033c068802c830306040bf807b00ee00b2848c1750c220c122f3c5e705b50cde19b835aa10b176c09d82d2a0cf0c7c5934f4781a642148338f46a11f04e42eb84168e0f1bfc383508d855216b41664dc79b8e092472f508b89de0dc229cc175063e14e27f4c31f1fd114e629c900ea113041c016508789564204381c7030ee1421616e82eb0136083c06981fd210a0d6c324864d051a135c7a3803d00ae3e4401684c5016a09c40c382b506254216175809b01a60c94198900304e213147c88f46a10710ac21f84330842291a7ebcfd7094d420609b85d905a541fe5258f7b9ef62ff2836d06d149d41f683a8ae4a0f70534214500983ce402283cc1e702b941de83a8bff087e291a83ac433086a293a839c5d70be541c609b81391629042609b9068820f042408381d6a0df10ec5fc506d88722912835c0130036021a834c66f03ce10fc804506785160a1c2b782eb05ba3e42832c3352055413e0c18314a093037c1d94f658276413a5f6c09b04dd1af660589e5076e2fb229cd049033914de29b84bb0a7104a606d822f0519047e08f81290059065e248843502723d94255415982ea0d1c0ee81970d7a1ae4359869701ca0562828c57120a1418e14381cd05b515262a482709fd73fac0d05061a092066a82fc03f01051cee1d3873b0ed5415e0f39056a0bb0534213505b8286109a82cc2a11589415e21d8f7f894e3dfc31950558e06191a829cfb305193f662a98fd8a0a3037c146504f8bb60b42826c76507353c4e78986bca09704ec2ed8f4e9fcf3f9c0ce50498d7e1c227f4c1750c223fa40ce50478d661ada822c4e106dd410e7f38632a0270994145438d8a2601841c64327864e404a7cbc0df1f2d41067ac802ca07f3dfc2534e69839203c26d0cda11cd208fc71e415f83c210ec08a815f1f3d40f60c78312a07704540cc50398eba1d9a81bc6bf0e2d40d67fd8370a0671a0c79850318cf23cc2809d01504c60d6c0de81c120253fb632a8fec8e9f1d3c3b284aaa05f08bc15c802ca05b1a147b0500d82ea0c7c806502b83fa3d9a0afcfc702bd40a62f18662a04f07cc812c68506b5148e29190238d1a1b3a810c64d0519407e38b901d8eda12aa80dc1750636067280cc31f1fe1405e334839a9f6f19f47db501584c61924326831503923fb2809cfed2023195418a500f82ea403630883069cfb127473e500b8d0a16327ecc0bf03663f62804c4ab1f8e05723c1c68d0f05401e0329005843a0962801c287051a15ac138500189de00ec7ffc36b1ffb085c7fdc6d70e4d3f3e1ab8fcf02b93fe606683a89fef18842374ff5822a056a050c0ad014200b27f9c13b08313fc60ba81e11fad3fbe0698fed84c60a2a7f5c6bd0d66056a362c6bb0d893fa631a8fe78d821ee27f2c17b0c260c1a7f1c1c1039a05b27f0c05704693f7e28482349fbb15541d34fdb822a066a7ecc30704b60a2a7ebcf4b03393f560698f9a9fa73d0c1cd4fd189e214d23c9c7190f251ac635d86b09f9f1ad438b4fcd9eb202127dac1770c1e0f0c2344fa981a6098c7cdc56705153e5e2b8828a9f2714247c847498e921c8a7c6c60f08d13dfe3c587669edf1b9c3634f698d961d927b2c6970ec93d66029805503ad3d3e0dd87749e9b13ac7df4f418aca1612235c60f08d53cf633484a69e73159c1444f2784b60c1a789c6b302b93c3e31984e50c693c1e1088f929dfb0d4c7da4ef589223c3a779c35f1e4d053e020814e835b175c0d64ec986a63dfa3e2c20d1f2d1f0e0f08f4c80df0d7c03747c180663ce23dfc4371e0d1ef66fc8ec88f7719bc7b447b389263ea230ac6151e811ec604a8efc8f5b0d4c7c647ab868a3d923d2c2051edd0dce1af83728f3b0d7c7a747998a863d623c8c6850b1511ae249846a8edf00dc7894219840a08623b1c0391e7912a62718f1c84270814109425d8412097212fc20904bd0e6e24884a886f70d841bd438186c20e02169c34905a5089e1038226844b081c112436386c60e6a10ac20504290abe10582ae8e7b0d147794357868a0d5a1b7c35f06dd1c6e01c8ef486d70d7c1b543c986ca0f221bec36106f90dfe1b0837e878b0d941e243c786ca0f1a233c49308cd0e9e24b83a68d871c6c36147198e361c62385c71b0e151c0e38d870283771dbc0dd46bf8ede1afa387c76f0e791ad63b786b4801f1c3c007470d8e1e1c32377c70f0ddd1b5e38786d68d431c3c35046fb8e1e1bea349c7630d251d163b187448e971d8c3a5478f8f221e3a39dc7910e751d4e3d287528f171ecc3d8475d8f661d72365c7bd0d951a5e3de86968eb71ef43ad474f8f7a1d3a39cc7bd0e711c163de87048dfb1ef437e477f8f161e623acc78b0eb11d0e3ce87428e6b1e7439a46eb8f3a1baa3abc7ad0ead1d063d687408d931eac36446898f561a223a3c7ab0e8d191e3e286468eef1efc32347758f86191a3b9c7c10c8d1b2e3dd86468a8b1dfc2a244b98eea12e2364c77309711b1e3bb84b883771b240dd46c38d96) (ReplayFast.packedGroup 6 0x116a790c0f31f393c7e02386889e33127424f83889e1710046424d039e161c8c1b640cb8932127422a40c98192032c3444ced8f4617da65ec49d093631f265bc4430eaf1d5c38f4ca58bf23e8425140759e6601d264cc12b02d9324e2f58499093a10fc7bd4c8d80ae021a642c49d09363212644c5a51f1d321608183da98fb0da47a94c77859e0ab21c4c05907113186310818f062930f629e84e718f916762ce8611055d30c624885b50f763e842f94617865e185a5d8c24f1e3d2dde26f90be9593014411346078a6614d42b28606952f14243cd4a8b87920e060068380830b06142374a2789fa011c11347b189f601241bf479b85aa08da3cbc5cd0c751bee2f4907a8deb00ec84546e5863e16e2371c357011e17ca2a8c4ed0b2e085c15686f10d9912c634b8710873f13bc01d821a868713bc01d90348587432c3ba407382ae01ca130c2f108b90976277803b06dd023e38c87a8800b0b0c647825d191a32241308c61059632f42758597073e00146428d03196e14ec3cb4005859632f41cf859709d6323417f8343000a03ec652808f069e0d340d48401152e0c845d8434385fe165c15786f10f2a0d0a1cfc04107c60fac1f88ca51956040c0b390de868716e43178cb684c33234644810f059a15440c9803901ee098465583f302361a9478586f10e460d0c64282ff055e12c41b842618c0a1014371862518ee00e407b835f0952081c17f86f50ba612ec64c809504c21ec4372839f0d26010c028838b19251b1e15786fb0d8d1bd601c80f70b2216941578ca50df20fb486846e3996e43cc27380391de5154601c8c8d0aa20f8c1f683f3194a32ac2d286050dc632146818cb70a7612f427385d30c4a3bca371c4a9069e0d4c17f86e304f62a2a371c2ff195612a41a78353022a1b8c51382f102d62b24373c24318791b8e13d84a88aa303dc64684a9069e0d4c1a18c8505fe15442cf8ca504f60ffc5bb4551991a03dc1a18c8505fe0abc37a86e304c232621a1cd03196e14ec273855084bb0b0c6478c8919da0d3c1a682c70592318465e80f70072165c12e83430f361aac08d81931e320d021a1c4eb00720d3c1a685b90c4a0d040c98f6c84bb165c275803906320d7c61884a904ea32dc642853f04f60974393837084bb03dc25483430d5a1b9c37d804b0236046412e82ad02ea076c09b86970d72067278cccbd0b2e13ac01c8625011f3ef42dc404b840e023c025800e99db0b1c1648c6107ee32f263bcc851a0631a625e84cd0ba50b0e63482c318ed154601c834f069a0dc439387210d5a3c8c08d8551064242da161cc69191e33b416190e518c242cc6528f2b196e3c847ff42c3858632da12fc27b04bd0b0e2668d03190a14fc8598ca507d6165478c8c61058632343cbc62f0b721e5c7918efe9e3342cc65283eb0b2a3c643cd85b90c5e3ffe15e8c8c9e573c643cd4d578db2089a676cc6919da13ac6474ced98d231de1608cbc98d331a427784ed19d931a663482bf18ee42cc79583ed07ee0b046ab4c7d86e23c942a74c77a16631dc1608c7d07d63cae01d84a9047a3ffa78cc7251e2d336e11e84a898d30afc6348f1919b6340c684853b095208f46408cf78afe33da790c3ef0b2a3c8278cc4a9047a00dc10b86cd0dc2081c13d879919e1343e11e82169a070d3c1a990d699db0b046874c9f89f60124290807107720dfa640c21518b33cac2a74c4589f642ea254cf19193e31642718c81095233b462290a50476340c10b50bb8b021482676cc591902431467684fb193e138c1268049042e1b3436a86cf0d161a7c346837f00e214841dc8cf689533c6464f8c5909c642ec64f84a918b1086612682189e33320462c8c9f09c64364852823b1e32085286ccc9f006600ec6224f19993e00ec681c6d11e46327c62c84e31a123c6429e8cf098b3320486c90f718b243a468190fd0e4e1b5c64f803321f543a687b90e8a1fb327c019836ea1f7092410b50f38a7a326264fd0fb193e43cc64750fba1b232023c1c5210f06153a64fcc8f1902436464f50f985360a8c5bc4a2985360a8c5144cb195b60a5c5654c9fa1ee320486290e91962324c61e8049049e1e7439386a100e203a464f50f799020d441a982531f0543d607c8118a1e700ec01a8c3ca1e3180429750ef806a0dc47a88070a1db42ec10b50eb85fe2c7a874d0e909c6138464750e99a0613bc65850e795660a5c55c50e5869e0d4408082baa1c704e483990e19e0a056a5bdc2a305362dea86fc1a9025d3eee1fb8fbaa1b700ec86d8216a1bb012403950db8d9e1a3485550d984a2429286bc09b04e5435636a87250f39434e0198218a047408c29050d18d56046a867c54306c5407680e8700a19b10fc60e50c789be431a291c4e30a460862865c497019a06ea864c5c90c15431e2cb90be8e971d2c36a50c586a20d4c663c51300c208e2640ccc7190242f6277803b2179430e271803b07ca40d681a821aa18313ec1bd50bf8bde0fd42db50bd843642ee36a90b98e4a0dba85bc31f175d42d62d285d2a1670d3c1a890b1821616a415d44dd89ba3c62857c4fb00920e02856c0371e1b04647868216a15713ec7c04f8b88363e2a854c59f01f60f22853c21b0b6e1dfc36950a586a20d4c02b8230a11f10dc84750a3868e18443654beb8dfa1c424eccbeb13b22fa41dc89e093b3))) (q (ReplayFast.packedGroup 6 0x104462b824f21b910462478411081e30cc78484668813126c24e85a51e420f82201c2c5071e074424e81c51a0212bc0878403188e05b40ab8a47081e0ffc67e4403895e127424d840919fa16941f08c9101e600541ca84e3006e100c0e5805702a209440434409895e03e4648803709c60e3c1628d01081e0e5424e8bf10b922ffc649840384963c32162c2c51a1a0b142a28c9109c610241ca8037080633f407c8499093a3c340a891028813054c28a90fb0812341c28c8c468a8b0b141258c908723092c65442c5858a0e4401c8395080618142a290b718a9151627083710e3e1a340a98bb11aa50e4628a8390895f145487f42c58a2a43b487d80f90a2a43b487d803909c20e541b887270d5a181424c849d023205442028456839714541628cd50df243ec7bd8cd3039643b466c83eb1991072e1628cd50a2a1be487d8c831ef6334c27184af19b2072c2ca815119921df47df85eb1e6512be1628cd50a2a1be41c8d0ed21f5072e1628cd50a2a1be487d8c8309c608141c7836102a63dec6698cd90b2a195c24e81cb0936127c0b3840714a63e5452a8a510bd60b1c15f82e30b6e33146618313146e1e5451c90850d92184c17f86ff072212bc2ac85448df31be466c8755072a33243be84e106e21c9c3568785058a335424c849b1f3a046c0a8819322163e5237cc755072a33243be84e106e21c8c3bf86f919a61e141628cd50b2a3e742db81510e011d5666b86f919a60e541c78cc90efa13841b8871d058a33542028cd90b2a33341b081530a7a1b241028c828df30e541628cd5199213843be8cc9093a126c1b48f5319861e1424c86f907f633642cb87551f391be6664849d0932114c6448f8f0bd633642c88fbe858b33241c781530a2a13843be86f921f6320c10282c51e16334a162c361081e0f941b8871d0d161d1c54586c90b2a167c66c82c519851be63be84e1071e10ac24e810f072a0dc438e87230e8e1dfc3c286f919a6103c1e48bf10b3e330c160840a8df3127424d83691ea60ffc37c4785893a126c07c80f719a631f4661477d8076320a37cccc3218e33622a8c2050ede3d743cc439587c60e54644877d006e138c1c78499093a15443d88cfd188e0fa412687850df234023d8c3e3191200dc2718499093a0fcc1f68d4d18aa09343c286f98c0a1b5422b869f1e5d15461f1839519121be41f983ed0aa2353237cc3e3072a322467e83e91a02154624c849d0c0a05ac22b43958efa00dc1f1838f02a6127424d86f91992344c1f78cfd06d23d4c1ed8f8f19ba03cc263859119ea0e546239101059e092c2a846f98efa00dc27183e3021e0e3c24c849d09360fdc1f98e9d19b235841b48f5307b63e3c67580f3003a131c2c886f9055a0b3c11b823b21b617ac229439589c608141b080490f0a1b3434586890d920e543d846f9a1721be23bec77d19220fdc660477d8efa0f8c6448ca88efb0fb4648438f871e13ea3aac1511e563efa27dc49d093e42fa1c7c38f1886054c28c84fa8e0317ac7ca45198066138c5d8877d0dae086227dc49d093e349a27cc5eb02a2116a257c53d1999100e1fd8c88871f3c6468d8f19192e16040a984e30496408c10a42d385c2021a0a9d0b309f613f4625815307c60fdc1f6907b191244120a9cc4b09f613f42018d2109f212bc25a849d093e146483d860505a60e3c78c8c4302a60b0466142d3989600e425784fb09fa100c690851920f618141b8871d0de213e425a84f51996319c8808c4302a60b0466f415380720dc438e87470de2348424c849d01ee3e74156815102a60b4c22b870107f61d5488284190791319e16782d519be03dc1564519989600e486284af096a1462625c4fb09fa100c69084af096a145487d90c51ef643b401d910520f60fac28ccfbf06e214647fe440389f613f4884840320f642cc86285ef095e12d48834403a21213ec27e84af096a13d424e849b218644141b48f530806169463390b307c200e4079801d06e23e747ad871d02ae332c6258cdf0de231dc88050c3a166430c862510b8b861232884c4fb09fa0f8c884907b191244141f290b2a21313ec27e851507ce0fd48828f0b21f5441e01d8fbea20b127424f8cd3071e347a881c45b0b921152621c49d093e312c1c78c42a1a70934869510184a23e42120c241049a310a862c49d093e4312876c60521d90e063458380a1ff0b2c87d50ed82ce10247ca4c85807643b2201c403190943f6271824b217543ee6328cb518d643de271803b06de1c9c36b8f1ca1e707540e280f0a1d3059479950e581f6167c36343ff87fe322286fc6c10c8d1f0602387c09f7b0e847de50d99e32325a868c1930c4a1232866c4fd008e091c1134d279a4e0e3c66b50c589fa13ec85fcc83071e325a85bc499093a05ac22d4c67893a127c27e84fb18ce0e3c6374a8b896e12cc54550b3893a127c27e84fb19920e3c6774d21893a127c66a838f1a41422e01f816304a2323283dc49d093e33641c78d28a06b126424e900f82ce116a683c499093a059422a4cb5996a341a348c69106d93ffe3d18772996b42f465a4fbd80a214041bf475f809a1a22025c5970d5a13ac1af876301ee16e42db81db02ee167415782ad08d20c7c09b875f0ec21bfc38586c32102012c8074f7b87fa32127b6c499093a126c21b90cc9e67101c7ca4f2b8bd6) (q (ReplayFast.packedGroup 6 0x15fc72a40ab96921954326863b1cbe02ac2bf857d020a0be417b820106b60b940ec8e5916e228945b58b1d087e33b425541058caa193431d8e5f020a18bc39b4e2f8bb217da676c76915f3176467647378caa193416bc63b169904160558e6104ae361c1298e2f008e1cdc11d84db165a0a8c57c40ab8c9a38c45b78ac3029e18bc0558b3906b607e40fe8a21134e01ac0448d8681572b0c26084bf0cc2195432f8321053a0a4454289a7160a413c0c181f101a633240eb83131c5e0b5c08282431b0e02ac7ac8f069c6319342bf8e311cb318bc72c4af9806a2be2744c0591f0d397e5a4857f1c6d38c6563862d053e3d8459e4d279a4e267414f89929b332cb414f8aba9a4f0a841518ab895f301c47a8879c8f2f3e84255478383060c4a316cac7054226aa141c081050613c472f42839c7a18b473186550c9a18ec1758b2d05062dbc693832116b612245424283810238f432a864d0c7618b472f82eb165a094c14c82a30f061e5c72f825705051e5e25e8bec85070a0c4cf879716991e362ec85830bee1e8c3c647979c7a0c8453c81f101e11e0e3cb904f0f0629c41908b088f2f1e5c6628b09063a2be2662c0d3050d1e5e4d5831d13351e0e18a81c9050d18b632a864d0c76020471e84c10cc2197c731862d16de2b0c0a7878316720a741488321134e2c1454280d3209e07c40c18cc904da075c1898e2d020a090c6c280ab20811e0e561835b03f207f451089a700d602246c2462d9c7a19343168355053e33143c1462d9cbe38f432685530f2e38b4596820106b607e40fe862d04861ec46c2462d958e2b044c9862d1ec60eec3b5878f0b051e5e32a864d199238c4596835b037a0c543cb8d989b3b0a5c58247c58036020a3cdc79b0f89366609e8ab705fe38ca6c9c0590715349e2da82f316d9020604085811691348637882ae9a0f184482a4cdd8306335e1608312999312f425d8cc8999703dc1c84783958e29941908ab889bb0a7459c4081810208ec26d84dd1cae15ec71384fd1c9e14f43c1414f96de2c9c0a7831d1f722ce226ec2511cae35fc7218e4f14a614f43908f2309b933261408235003609ba3e2c65506220c4c140809d04dd1e6e16a87c48f2f0d6c7dc814f054207f44c2899b063e26aa040c17f01020a14561857b1cad0a161228e2682ff19543268796810312f425d86550c9a0204119823505aa006c137831119922bf4053c2951691020625d86550cbe1934140828501020c4418a904f05aa1e6c0de80990f8a004407880bc81031934664824f010200f46bf4081827a19341408cc9049e195432f80811c6e053c2bd8e891b72029c16e87c4829f2a148338b6e814f15ec14f90eb1d21020609e8281050a1304330865f0166029c665814f010104f625f84bb05aa1e6c00e82ba8103020466b8d928103198432f8057010200b40b4813d020e05fc0864cd79b7236642bd82ff164d332e32a865f0c9a367402b808105c21f12664ccc514ca2b0c5638ab70af60c7c7504cc581663eac7dc8ab886cb0d948724c8189d23202661c43721c5327e84f9012845b3df4116419783ce065a649c211205d32262738ef2905719944154c7789ce435239dc3b70e75319e3349056835b10cc0d647c5a14a1f1252cca610fb11a8652c86a086c310cc1b04c4b806e085a621c4e11f8930ce1a590ca986310fc83747bb89221eea616c66f1e910fa61f183e897630c7c84843fd87fa3e2a545c1e1202d1e6610487988edf08143b7473d8cee1cf2530c29310c12956444829110c1294e270879c94a313ac1b84a398bd2417251bc5030a0a198a344c2050d121b34109433783e60cda415c439186120a62ec82d0903f30044ef83b717cd201e32c86550b563e8a1ebc01d028e0f5a3d8c2570111142e285838a8f2b0a8c596478589fa089a3bec1e502b51d56414882b09b11d3e0ef81e903ca25d2380c5eb20fd0e4e21983928df3124424a8c248d43201c53088070862309232bc3392055166e2b484d88a8b19547804519818e0ee42aa83a8895f026c13843e987d20fd41f98d13191233f2233c1770805104621687b320721292204c1e10335100e0f0819c87c3077c80d43938cde41ca1c8c59705590d8633781e70e9e423a162c53d1a65032628a80c921fd072e20790a881930b040648403072a13847ce80f3039603e407b8ce48397127424d85a507c103260e580c900ae100c1ca82c5071e138401c83710e3e1a3424e849b06c216941f08015072205446498087047642aa1c8c4e100720dc438f868d072216046a0436188060e5416284e100720dc439386d706c23c74657439182a614841258cae86c3100c1ca838f09c200e41b8871f0d1a0d8421b840f072242aa1b0c395093212745fe8361093a10fc2e48bfe86c3126424e811797e210d45fa40c987fe032408782c5038a07440b6838f08060e54270803906e21c7c34687270d421c743a3868b093212741b0815718aa103c07c811717f90d86345803909c20b141c78c57049e327c6a0411783ce0dd40a9848f0cb6420c0ab84350a3e3154616837b079215541da86730b32166c365904c8193043c16281c503a205b41c78403072a138401c83710e4e1a84356871d0932127424d849f148e29145248a431496207c20480c901f235342e4907481930de41b0811701921a240f081770726) (ReplayFast.packedGroup 6 0x1e29f854f0f021e2437086d7000e085a076c6a301d90e762808ac8865f17b45a4408b8116421217bcb0d054626620f8cc3b17d506ae0ef83210f5506966cc8b4883431d74389417395722b0a04fc6091bb5019e033809f034219340fe835b095a0b240b984f28343027c03681a5047a092c0d08b6705da0bbc16e8a2116da30b458c41a1834a0a5457e80671e8e027a0cfc48316dd027e04f848300ce366459c809f16de068454281df06421eac38b86bf03fe193434d858f08fe05ac0cf8b5b022a28820d0c0b300cd05ce3048536813f01b40d282490496019c0b981a116722d9c14881ed0cee2c140d58319013e0d5c54287170d7e0f841978b2683571954326863b0b5a172c2e08b5b16da10e484c87ba83430a7c55c8b3703420c6404f8a7703c22ae42b88b2f076a19cc06984c10cc2197c05180af090e2cc40af839b1d421d9c0fb813f0d76075c0b7840283432ae42b88b2f076a19cc32a864d0c7616b42e585c116621cdc21c8ca482e701b40d2806702e62d2204fc4bb013d05ce124823d0496136c2a9829f15722cdc59e85710ce62cbc1da80b314ee2a2c0f087650ece1dac39c86bb0f1e160c2a581a106323ccc2018467006e06cc0b9821b074e1cc41ce41a18aa62ae42b88b2f076a19cc545876b0f1e160c06984bd0caa068418f862f163e06ac07881f11cee13c473c41f18caa197c326879a835706f40778313058236ea0d0ca8b0ece1aec201846702ea2cd458f8c61199239920cfc19f035606820d2c06705ee02cc532864d03fa0d6c18c8ac30aa6419417682ef05ba0c945638a07158a2ad455b866703b604dc2ec834902ea18440d28ac10d360194256842b1e2606720d2c49121be100a04fc0d303e2027c0d2832d0f26400a26ec60f0ee50bde6cc8ac280cf01b431689a70f1a15c45a980c7092e019c11e824b09ba154c17b8a8503ba0bb417782dd14422db458c8e33185a08045b3462d80ce1e342b884dd0542268424b823d0496154c17682ef05ba3bcc72c89990cda0d242ec8c2d2102269437f82010ee60c9419a899b0c2218b20cdc1b103350bde26e864d00d30ccc7dc406789b6019c03484dd05da0bbc16e8325066a2b0c3c685710aa60bdc4c98abd0c5a2adc5038ac5156a077424b80c70cce0d1c102c1750c2238b2034c4db00ce0ccc26e40678f1a15c426e864d04020d6c7dc81f91586299417782dd040a264c55e88631e5e2b045038215158a2ad406386730daa10fc1a4813702123bd4034806702e205cc34947938caa197c32686590f263bf2799ca8b1e960682797c99307722af2693c3f706850bde17b8a648f1b1e3456189a705262c1226ecd27158613744d3472f80020dba028c50100a21cbc1134f2b88ba116c1fc84289e431b643c24f0d8ce230aa784c05f046d30ae0f28fce983701443c24a63981e2934604843f1e11295e52b8a63183610ec6154f09981233b45e64d8380c208d26bacd75048a360a3c9c05f0f2538a66c082431c51305e607843f181104ce33881e50265297e1ab808f0bed295e60b8a5f0872295a60bc43f087a305a783c5d91055397e618906c9c2315ec75e4e0f9c22383a60cc70118313876770857b1dc538462c0857f1c39383e708857b1c1d3926835826e9c670c9419a833305ba2c9c5b78a8516320d1c0ba86111c631994716c5d9026e3d3a6edc60509e5373e2c481d69aef19bc0f3843f095501b60368b4899bb287c2198a1a987710fc21b8b6097d7288c5b4843516c52ace15089a28f1b1e3414a82a1132d1f165068295140d1e56239847f07bd1e4e16c82368f1b264c14d8ab28db705ac0b084268d4f07b466e46278e2a1bfc84245ed8f2a267a112c0130f89055655d81358542267a099d08117d60d5a040c795142a01fc4cf406d81020b2403682eb05de14dc279406d81023c34790823b04ae094c16f82f1142a154c26d831905920b1c15e8f071e1201b42be81551df237746e78d671b9a165c0238b2d05320a8c0f283570e2a1acc5a581330efa10f48774133826604d20aac55309b60c6416482c7057a3c1c784806d0afa15fc0aa8c3f1876361c6bd8d771aea0fdc07b8597165a0a640f283570e2a1c443598b4b1c7604d40ae85ed168e2d04365862709022d3209ac137026a0ab436d822482ab15f42bf83191e123c1c0ab8155165a0a64151835719ba1c543d186a70bee176457b89991e8a2c5a353c2f9160e3d145b4469b83fe12f425d8f451c6101b67248e631bb638cc6c28e2d00720fdc07b80470f261e3472f811901c61a9c34d806c8f1b055c0aa878c8f2703a4877478d8f1a19d43c9478d96762c34336878c9e4302047868f090a6d3c760188d7a9e1b0b24279472f8dbe1cbc79d4f0985e63662783c57b0b02395a71dc1e51c753bce4bb82a1140d3a86503829f14253a467e484aa9cbf284c15189769cb341644d44ab995720a6414f8ab295732ae414a8afa9c7710fc66e47938b061e4c1ab4e3181e203542b94ced9c2a3d0c39e4cdd8cee407c39e4cd7965a0a6457e473796760a7c56242f996760a8c4d442838c263da2082c023017902ae0ed8fea8103020414186550c9a02ac2788e3b020a0be459c835b1f7206f4542873719ae419a17cc4f11c760be439bc5cd16dd0be632a864d0c4a0c840a78cdd1509041608280aa85ef0a844c2410589e2)))) (q (q (ReplayFast.packedGroup 6 0x1e9c3b68e14813f054417c81f11e9241c479981e70ce612440aa823b0ad615bc2b880670aa61c4c74887690eca1bfc1528b3b16c62c6c78d834505461a9c2ed8f650b22027c36580f70602348434c42a582a20be40f881e70e261da43d18f4920e219cc799900902aa08ec2b5856f0ae209e4033855305ae038c662809f054a1a641a286a70db20bdc34d90cd1c5d0bde0f3888516222c541bc84d885af079c38987690f461bfc3a987650ce63a4424882f705ae0d2434d85d91c5e20a41b090731e261064365851b183603dc2ca86dd0efe1bdc2ce85b885f310347a481e70ce63ccc0aa823b0ae209e42a982d701c62c3c3c98b4b026e1a6c08485d9087e376474880470ed200c43d180710bee3c8434c42a582a219cc1528b0d0d461ba435a8e2f0db2289a16bc1e70ce6124417c846705ee176416b843f076a0d2409b87130d363a443b48765040e014402380310f461ce43658519074a01c471785f30b2615043ed86990a36145c3644f4985be05521bcc5911e260de204fc1f103ce41c48048e91006201c40228049008e027a7a1c4910caa154c50b8a0f12ee286c1a4813b0bb207ac063843309561cec3b487650ea61b2c34b841708ca05bc1e0846f14393cce17581549e5f18f41748a189e37228c45284d89dcf226c44f84d89123224444984d88d3b00f404346298bb604ec32a86590ea61bfc77343799bb21da43d18765087e12442eb837920e617dc365869d09be18a478d4d998876079c08a8fc91f3d05562b38b4902aa3662789c43b02720d8483983ef1d213bf61e6845c9cb7092472d41559e8e0552662c20f041a33121bcc1e71bb21da43a986b3087e175c09c841920d2056c1bc803100e13bce52e84269dcf105c7b283c1055216aa31ec43d0872287a0aac56702a917e61e68f748beb17e431e85f482ab05545a44e599cb22db2768c2911601387e7688ac0935326a414b8b06934b387c4d245279dce2bf2033c52700ce159c72a80671d422aea773c297133d149e1768526994b32945604985930a29926dcc9a305262afa593cb27158d149e0338ea10a4d1e6e213879b0841149e03385670a4e3a2a615cb09158e0a4459e45279b7241942934aef9cea09ec74245278a4e2d3256bc46f038e10a2568c1e7026e2bea536c139185508161a58aef15ea125c3328d9d05ba0c945368ad1040a2b5a76cd03f0c6939de3088772968b116c73b845c8a4f019c5a28b4b0a4e03fa768cb0305222cda6c7c24b047a363a5a2cb4500ce3a8629480fe968b019c2b38b451d172aec72acb2d1b770a4457e4b4580ce03fc28a8db90c9a0d5481681fd1b760c642c7842b0cca11fc2398e550bf21e843c586330c1e2d1272ac5b516810a161428e54957b087c3088abc9d0f0a445814dbb965a285403380ff0a2a19942b38b47087e2aec16e8afd1b762c3a55ac2dd156939de1e586fa9cab395411e8e769ccb3f847e54205819a076c102428584960a12723cac118ce2afa715c24f048609247154db99b72267a633c1e7105616d43208c669b73019c2b38db915fa0a5c5964aff965e0a5c57f4e3b96120a5c59e4e33941a0a5c5094e1f966e0a5c5814ddba1c217ca6dcc2eb1b71376621f866f09552bee7e484a4933b2bec6ec899d0522265a6ecc99315f7439c14e829315f536ee10f86f29b732aec4cf80670ace0a4c57e4db7849237626d6c15d02ea1ada6cec333204d355e745827b1cf1332670f824b1bb932964d28293160530ee4bb829314192cd656289a905262c1a4c2c985052629c2593c9ab05262c2258fc13b082d057609b86b30f4605741278e2e960b01ac0844ac995760a5457e46b5826e19b408490790b021ad43d38e2e957b0d242ed905521092ae6607843d17ed269e5b78a8510c70c84676479b828e0f7a3c9c3b519ae15c459f478f826e40223c4ce47049236b23b5c13710511cf633b8fd30e791cde337869a8e631c4439e469b83ce1a6a389c67309551a8e59b8a1303ce284c59b8b0d165e2cec33983b5210d1a6e840843f2039172e6ce8b3882e705cc55c8b3905222c122e2ccd71691100e05788fe85d310ec21f8b5c813f12ac3b487650dfe1ce41d485cb16a901d6019807480db05d4823815a80cf2d2403684c30806019c35182990cea2bf42b88b3f013e2d1c1da82e8813f027c2b88b3f092e01fc50a825700ca2d2c16f8b0f0bb204dc2e2843d0d362d022e2c1e5068a154c615815d06321abc35a817f0d961e9c5a686290be50ba603f8a1504ae019432686590e262d2c1748b0f026e4024215843b0c1617145a0471380fe2854032810905be2c3a351c4c30e62019a04fc1ff0c9a027c2c7469b8ba213ca16bc3b5021101b65a484c30806019c036869b05ae2d1c1da8b3f0ae2035457e80f105321a8a295c27b0f310e9e0c7818707bd0b5e1d3852b09e21a6c32a864d168e1cc45a5829915fa034c0598fc114f2285471d831906420b5a1d3c4bd09760e9c13c82990e2615ca398c2eb16591c4e06a80f10d4707f459643a781c62bf412c823b09b615c4115850b0d4615ec1d346a39dce36e4768803321a6012479a4693887e19bc0ae8f050be518b629e8c808b97420458845c1859208022c1cd570d99152e00e808288cf2cbc15189a08807019c175832e874f09e411d82591b6e0a040198e87042e1b3437087991db1) (q (ReplayFast.packedGroup 6 0x37ec4434205887e33b20b9c07905be05ca0c1c43f0cde2ce44458fa30b7a121c53b86550c9a2cc408a856b02e30c6431d407d80a2108403c80670aa601f45b38b371136227c70f8b6b0aca19c40f28fa316a2125c0b88183164a0c741ab87112146176416f8b1682e3125c2c88b3703ca19c41a28b6b1606226444e86550aa62a0c19083570e2a1c5c38886ff0f460b7c58b81370bb204cc4148c3321461b2c111816f02ee05c43068b650d8e16cc23785f307a20ba203ec07d09120c0403e843f00a210840338205169a10fc33784910aa60c0c1a2886314e620ec41c81370bb23e8c23282a9056e20a46838a7488cb20e441d8fa30b7e154c17c880714fe0f4431484dd15010c0e21f866f03ce1ad4181430180fa1224180432d90fe0b7c52a430180fa10fc028842100f2081418082df18550c0621f80670602218c53c4301887e19bc0f386550cb222244458fa3056616fc25382f90b561da459983c10ea6423a102c9a7167101f6028842100f2019c2a9807d08ca08140c18b4d03ce0c04351882b0bb22c3418e8b0a860319bc24885ed18ce17645988b2321461cc20c1c183065a0c02102c43f0cde079c2e5820510561764586886314e51a8e598831d1645166e7688b3088cb014403c82df1d150816598886314f905762b086550562053e1808311031609ba03ec43f03ce19543268b3916de2d6c4318c6710562a1418c814f0bb2166c58c405180a241940ae8a23143e19bc2488067102e108451088151f4601e4506864d00a207f41ad8553144a0b7450785d900fa0bac3c982bd05f2281c5088abd143501f65118a1f0cde12441748a19105601fc0f0879f00fa27fa0aec05102ba08148328b70840b057416e8b1b026e2da42488067114a10845b688a31f4601e4583864d00a207f41ad85530cd208145ae82eb0f260af417c8ac516522af45b142058cd236646ce8a8682bb0144210807900ce05745b382dd20ca2c5c2b28b51092e227c44d8fa3160619340fe835b0aa62dac332846505d61e4c15e82f9040a2c9455e8b608d37073407844658cca2c5c2ec855305d22d6403f879f21460c9459243799bba08f46f1415d8c9a01440fe835b0632108403c80670aa612440f3866f087e0b741bc85651b3a41941758793057a11940ae8b1d15122c245ab8ac716560d242cec137019a36b20aec43f0cde079c248807900ce154c34d84a70bb21da43b2815d0b391a6e2b28a7315ee2c4458583a9069603340ba82f920e23bd2232c66f0bda11942e5c6dd151111962ec8349087e19bc0f384911c8e319c0ae8e7716450ea644288831f450de621f866f03ce2c641758ac302ba0c0e3b484a685cb229c45484d882fb3bf4213405180f20b940be80511c6625da0bec9a916750146028899e812716f431d405180f20b944d2843f0cde079c248899d0476108403385530b96159457f80c7076e1cec6ec87690eca1acc37f87a30e720ea4351805106960a5c444888b161a1ad47d181370bb204241bc88291c5e1a9c0ad86970d9642bc07b809306061194395817c80a3079c6ec8769087e19bc440887f15ee3e8c34d837900a11ad637f888911162c347d1813706f220a459982a905f11a9e59886b516191a8e03c82df13390b9603c82e505d62cd2172c07905ca0bac652463d879a1092172c64d00d218f403c82e505d6261421f81e70cde124403c80670f1a159416e87930d46265c4cc899b13421c4c1a5813702ea033435b46a380ce01e43c687930caa193435186a70dee3e8c59385bf066a18ea3c9c64d064a0c040de835a8e27264c0ae89988def10fc33781e7094e1da43898ab7063e1bda389c29302ba2bda37bcff1156d1a9e440829310c91a8e530887e8603158432a8313062a084415b826f004e3e8a172c66f0922108403c8067144225dc5068815102e27fc351856503d603147d182e5142e0edc7a183cd209a0d2c2a986590e723fe418083750d2e04c4214463d8c9a01a417586a685d318f451182e916d118f631e8f2f16b11ba65ad86b516311b7658e8b5f0d6b04dc6cc46a780f22cd44c28ca50cde3cbc0f086a30d4e3e7c08a8d9903631d9c0d886bb03311a9e6dc8b008d4730ec50346999f8e129a2fcc1e7105517b658b8b1318ce2c72210c42100f20bac564459da1462ada2cdc183065a0ac418945938a8e2fb22b5c1db094e1da43b386b30d76066e0cd815a8a831ebc3194531892a3ed4307875d0eed146e28185308a2f2ec418f817520c1119e281852e884301e466b43a58ada166a16bc4490bf1055622282d681030adc189407f8cca16d42f9407980f2159c5a4407982aa0bcc040847f00ce055404083a5084207fc662864d0b1e3d14051807f102e01e422c442182a2159c2b7806702aa02041d2852f03fe331432684850b1e3d1405180af08b201e4015883b112604bc08a8e0e80f315c432c8f7d07ae01e220ccb4b142a0cee21e8b4080fb19342a9807d067628448518a24874b055417585ec86f31e8c31485ad20e50c0632a816f02ee28741e9846e85f3195432c83cd0b7e16aa17bc36906ce225437d8884810302045a3409f808204ba040cf33013e17b40698155142a02047e042d7879a052e212842102960e2a04fc15505e6027a152c36906ce108204fc1510ce63ccc2b88f4905f207c404f8581076a2cbc5aa8b111c5e) (ReplayFast.packedGroup 6 0xe161c28a2912f60a644bc43cd85362dfa1c2ca3f12fe0a5c51843018d6e095c04c823b05e218a44be40998a0619640a88099054a146c1c285290aca052c18083d1079a24647d14661936a0a644e9456b9dee27521e8c1511cbe0f4421e8bf48a371adc1c282eb0476095c29480510c5215aa1c2c2eb0132054435b8051040602a405c8659054a140c330865f0a3614bc2618a5d0bda10941c283ab2111026612b80510132054430b845b0d6e1a6c13a833101fe01442ba823b0a5215ac38080e91b86360436d8d948e033b8c7298e850db714fc640456b8fda15aa34dc09902a2185c22d86b70d3603fa363cb87052e278234dc2eb00a209dc107823b0a5215ac314c62901d21a6a2b5c655139626344f087ef10c63e8c30689e68a4f394c5778e851dae38342a88ee488cf1604616409982a2185c22d86b704760264363852713c603a4314409980a2119c198851508ce054430b8051067e0262233c1510c2e116c2b584668d472e2414b8bcc88cf1b1c028846705d61b6a2b5c6550c9a1a8c31d851502a2185c1758151013315ac0ed80990db61c0433982df0f2638bc3d3876d094d1f6e32a865915ad0de6548837917411e7e0ef86ec84470cac111479395262e8c4318bac8db71b6c2b5478d8d3241e23c1c67506ad1df621f89108d27079c349473b8d7e0f82398c67106ad1cae54e8bb3063e2f7a389c103025d1c066098aa710c62f3a37ec31d15291bde06a83ae8ddb19c452f40d181a2018a2a3c65504ea0c4c2a346e980663cda109c0331e6a084a314cd811b8618a46d546dd8092011c73946db94c630441908bcc8d8f38742c0857f1ddd1ade05a80508d6b07b40f081e714051abe21e843717e11a9e5228a47085e293a2a3c54704e5149e6da8eb91dc23b8c7298c7721a512c60ff858e88cf1954326833f0a4e09dc0bf863b041e119c2de84b100420e92351c4f108cd12c612c82df0961149e19f85270a8e09da2b5c56b15351a6e7298ee31d7218a62748c848c2f41dc83f460d867e16f475145ed854a3bca0bec17d08b5172e0df869a82fb1964214817d06d23e8a2dfc03b187916ce34f86ec8b3b28f40ed8a9c8ae71a8472f8c188a4f15cc28d8526813302645e5459b9236244c219890a8133026460445918ce219d4607456b954a0a64546456388662e122a0c433178d149e28682588a37198432a865f0c9a28dc23384bd0ae512c633086550cbe1934258409985322e1a04bc099012e075a02ec05d071514462a3826e89bb364c36d44b18a2208e2232c1bd1cd1108615b82f887a330c460543a9804604ba180c43f06010de60b88b92867710f40b8432d8ac6159432c843d086e1fbc3f689db02aa2772181c15517090c062b185650cb210ac21e87010296244c5fa891105d30f347d1428389220a0c7cf42e582ee3bd2159c66503b610f408a85b5012505f60be8428840b0adc3c14079841e0834108906280a301441798078833f223c44684d880f301e474582ef00a1066e6c582491c4d05ce2818532829f158c2b2865905ae050c22482a5084e3e8c00f838a80a301440a782f102e5060e2938b2c82e701e4745415d863633b20a7c2ed00a1023e1248d8c80a3014450a406d83be0c843d5808f00fd01465a58051090a014423f806d09060142036c65500f201b402881730ac215942a9814f14ee29c453d8a8914fa0d1433881e50522033424b843d0b6a29945f682df14e604dc2ec85f30f4e1e7c0dd86fd214605bc4148a7505520c5a0a7c65500ce01e4036805102e615840c181ff06762fb40cd82fb029e0d0415e8317039203c412b80fe829f158c2b2856102ba0454598889116be0c840a7820482bb158c2b0815d167a0b9458e814f026e2cac3be86b11f5905760ed856502ba053c0cf86a30409067e33281db033d08160ed8b3116022d3c5898b23068a1eac0668497026e05d4258419b80f2060c0ed856300ce196419682df18563994332819b0b6a05c44458fa305660b6c08a8cc3029a2cca0cdc59b157d060e0ed899d05be060c332819b087a04540cfc5b502e2024c586419b96622c0414b89a2830738ec4d5414f8ac2195415b814e82e7108459c8a8516b610f40cf8171822a079419087ab0e2a1c5c35986bf033501b6036847f00a105560aa8fa280fb142c214406d80a2120c028807d0676158c2b28201063201e4033855305d60b743c982c9058e08cc0368a7b151229f45398a75092e19942da85d90c22428c2a0406d83b605c45848b5716be2c74595834b092e033408a813700d905c60ed866502e216d408a809306f22ad20b8c1db16022d3c5898b23157e0d2c24b859c82bb158c2b088910b6a158c2b082e507521994049c1370bb2376a03ec05109061084028820116b60bac56180670a362a1408a8b6f0b6a0b241638cc880a328545a58051084201e403e809316ce387c59b8b0302ba122c541415d8aca2d4406681e5068a121c2b28b51092e0ba45ac811505be2c5c09b815b0d5e1bf434b882902de05d415486171649024e03e848b00fa0144033809302ba05cc243866f0caa19340c185bd02e20812111c2b72079060e2b1856111220ea409b8d99107620e47d141738cde108454284870dd105763378a77090e1a9a049c42100f2019c196818302e6121c32a864d040a0c640ae80930ac615844488fa31076))) (q (ReplayFast.packedGroup 6 0x1954324858a8193032465a445183f6114444dc6810b1d226628190f090570c74533480386620802395ca6915be0c7c56945618ac21caa3eac8030fa909a6134882a880306a4200463d8bc618f2102c61b04090b5e2f182d6910f144c6c14607893e181a3cbc8870f2e302c2168bfe912b00e461e48918852116a0f8cbeb03e23372445cf2506d5021e00a801d010d1e5e44384390f2d221e5fa8bf908662fc2441c94f12b60f0c4a1487f802e007c043486580b2142a41dcaf515e210dc50548398f7a37e41f983e51c2d1e4e3c9883917120a445e64839852a0a7c5bc482b83160c0a286c335205908ce28682329007200c148829f1735150e2a18f6f0f311f563ea8adc90530b0416d4095812a433a410cffb073d205e1078276902b38ac6c78d7484270924109480d81f20fb47ce42358a1a08d2200c04108021c4a404c5950b71201e1e181151c1515062a08bce90072f7414a8b7e8fab2bcc14c8acc8f2f10bc5fe479395962b6c14c8ae88efb1174229814308511d3e5fe843114951a6e5758ae708662b920a7c69b029d1c065758ae7087e2822376caeb15c610e457345a980720fdc7a6417f8b5205fa36dc0371ad91ad627482168d5f139c7ab4219806a294c7fd82188b3b1abc596456b8ad61672357ca7906362c822cec6b50b391a9e35386af17f210c45ff440982ee102234dc9190efa20821e8ce5f07a2292a330c3d11cbe28f2314c1db2075100e05184028c1b2d1c21f8a148beb285408a8b408ad71ad40f281df140915862b0831d06422a622b0cbc106362ac22a8c45d079e116a293c263065609da0a7c42b029d0e4e33784330f2e0e4a252c5b508723dfa210c3b717850f5e332843f094d0f362ec86ed0a2a04dc78690070265053e2f68616813302640a7437996f62f4c14b8b90865b273c4f8829913610c0e19583148133026407f42f98f1618c20d8c1e7094a06c457d40ed81da0e6a0b8c6550c1a05c47d1417f82160f7a0bec5d90dd905c619f817e82ab13bc64240ab807a020a04cc2eb00a202ec17880990856094c12b85150d6e01440aa82f9088a05f418c827505be0cfc164817101560cb451d81e906050cb60f18303178a2f442da8b791aae03a46cb827b1b210c0e14b870081571b6c1818a9f174a2f5408a8137015505c618c82df06560cfc0b8832d12f61d3c34d432d879a079437685d9137d05c64ea8981132227f40b889f282fb055404c82f9088a053c294842b0a2a1adc0288277041e05f41bc832d0ac2435c04d85650caa196430683d7056e151c0b780b9025e0b342d685f50f4e1ea435f8719084228ec14b81e90e6228041908a348843078c2108bc520762a6a210c1e3052e1cc45468321033204545ca4379841e1b6c1bc8fa312020a5c45e437980a219543068bcf06070a5c1bc417d841e0b7c0be8fa30fee1f8c40587d50fa2120c159880e82fb0b7c2b090d70136159432a86590c1a0f5c15b854702de02e409782cd0b5a05f42fa87a70f521c64181897b12ea260c3a783210e610c0e18183cd937a275c4e782b313150c0e0f2873106060f34619813713120c844e143cd931e0c844f74303930e0c844dc417d93aa26040f2817c85f3055404c822388fe11620bec9d5132226dc11189ec82ab053c294809908561adc028845d08b6055415e817d05f20c0c196c3011f450c0e47b8297115d05f615e833f05f20c0c0be856a860720044018fa282fb20343e988630fd105560a7809908b6117435b805104ee05f41b38155060322c414b88fa82fb158486b820f0a5210847d141558ac2435c04d820f0a5205f40e38628829f0bac0a7409980a202ec32680990b1e12b40fd832d02aa28ac0ecc297147505561968099060212b42b285290a0619641e681d9087a10dc181829711f623dc5e28155178d0c0e2b28659116222bc1818b8283b30264180832d0c9a163c0de84ad00a2076412982570cc209d416382c90a4e03a46c68d811b6637146b88d9504f61542330c5610a5209dc107809b21ae151c15b88fb1f45076604c8301065a0f34326858f037a076402882970a52145416f866106321c0637685d916e519862b08277041e026c86b8547056e22c47d143cd895a1c02196c0990c9a163c0fd86b712fa193404c83010b1e06f40ec84ad0a521adc02883cd065a159428a855305be198418c832b0d360cfc4e2898b135a27344de89d7068e05d43088497019a38c234dc6ed0e62176438b89bb0e762622330c5610a5209dc107809b21ae18a62a382b70ad71fbc7d143cd8c9a0264180858f03b212b42b285290d6e014432a89d5101226444db880b13da3e8c111c2df0c1a27044fe813706421eac38b86bf18660f840bb89c9044627da180c099095a053e34d86b70ad5052e0a5814f13650ba61e682e88297198414d829717b5026604c830105d6052a1e6c62905460f32330cb7d05462e62174c66113f1053e4e8829913e9052e28186b70d4614a47bc87930296053c5e58297170d053e21c82e9052e15040a78bc485d310e42b1814f1705052e2b286590c2e0a940a582e9147a0a5c51742e99cbe2084174479392fa2784219843913ba053c4ed4701979e0a5c5c546db94820a5c51946a38ad61a6e87c86a28c532f7414b8b9a8ad7278c4e58299135d146e28d856b17c20a5c5cf456b9dee2e0228dc56b13f5) (q (ReplayFast.packedGroup 6 0x2a8c1e98bb6883f130c26a85d2883b11cc1cb43d3863e410c7ed439782ca0ff4225844d085606262498189149106e627885d28313124c60280010b5a19140d781b90c7e06221bcc5c709b106266ed8115090a2a820b2c001092612440b28f010cb206242d28425037e163c60041898cb20a942b2800109260de41d284f102e6038c0c48c0286f3124c486417387c6342c6ae83f307ca31ec7cc8d5082cb3c040b28172831315e46824173800206242d28659054a15a42b6817309b1059600084f102ca038c67983971a09038e07189971a6a326c2bc897881c71ca438e87330e82038c12e8cb282cb00042788d3702ca358a0c4c6590a8a10920b9c49108e62442000c37908e6000201fc1890059000624b849117d20de40008987091e124401f83690e6a0f2c1e9891117ea0e940b9841f0706110426c83b11e022e1c0e980d50cc6278420e829b1811107624784910c2a19fc60685b5181505ce1d283ac807f1254248841d06f200fc00089870966186423781c91e0215942f78c150b6a16ac37c82f302e518661bc8495092210744a4894b007e00044c3865508820eb428385ab08ee30522a2c1c7039a1514237441d86f2107430c86590caa425c21246198c3207347804619883a0de421286530c0f3c040e4846e8bc7159478043dba06e0d5a1bcc3fd08fe0f6c1fe841d0c32178c000858f038606fc24b8493092a2fec5f385e106f23c0430583830caa0bcc30343db87fa120c4c3849307b518661fe8483130e124c34083da8bc710744c384930382226c2c7867b08fe0f6a20ec5e30926124420e8c008b57353c1f58d048a2f0eb41d7865909b70734214441d8bc61074248847b181912ce24a849108f6309a20ec5e3092a12445fe873f0002178c396849109660d9c20e891109b51076396873f096610741b38721130e18642da85e3000206bc2488655030a24446058aa3176e0e9422785ab14960aa408a85168e7f00042f1872d09220da439a841b07a60eb448883a48e6b12542488bfc8e5b125c24885e317d11c860c78ff68c33178c2498491180211dc2f1849117e917be24a8491092611dc60e45e388e602344c384450896120c249847307b5136e1d68f0108360e0c0e4844108dd12ce3ed83ac8883186430e84d887fb124c2488c0087b72fcc60385b518090f1600b8029025d0ea600983a8877f14142f184d8820719e42c5403f930e040c01f8cf3072f15e41cb403f8af2137c0718397007e1d0438f8f1706d61e741f583be8207261c26f8d0b007e35741e283f707d631ec6a88103083634944c980431a6d040e08183e3092a12441ed847317f90f1626f8d0b007e357424a849106d61c74345874713260f146928d510836023423983f91829010e24b8493008505960b28cb8877f34b46268d31133631c21cbc4970922265c1de87410e650dce00e812e8003000424b84911a160dcc39f899886e71ca44cb8cf282cb125c24984910b020ef439f87450e521dec1cb84b321f9038e24b849113210236249849517f5010e396868b0e6a1c741cc800306dd00fe24a849107e217bc1b587570881000600080430e3a1ca401f8c5d132e313201fc71d0e5200fc4cb88211935010e26d879d18ba30fc01d8f5e807f32e4074898a800300044c3402f89262fca000c08d09b6125c24a800100860164017836b0e3a1a2c394837d134100be00080590086023424b849507e20fdc1f5802f0e3a1a2c394837d132e0ff464a83731a3900be12e8cad18c6266c6534001811a000426d803f0e3a09747af836b1e2e00bc1f88c6301060594656403f811a1ca44cb800109b6038c01f808302a205941fe836b077e1c8a1fec3f11a610efe3ac84950922110c69840e3811a125c24880e318c63c5c38f87411331038e046857f12f1023626d8cb90076038c12e871d0e4e1ca436b868b1aa20efc046876f18f5023626184c1092e124c01f8103005a02341cc8d36877f125c24a804300b20df469240e387d61d22000c0e3097e125c24a84910e420fc41fb83eb1312262c1df873f0e821a2c38f8f5f00020df464a8c63194e0ff4656498981c6136c24b8491134626241b7472181c6136c390474986e21d241e2c493092a16541e249a3807632e2390c49709220efc390836a933b026c0164373807626741b9871d0e5226864cb8d14933b0fdc636899b82ca10024ccc57f0779261e4c38d10932f125c249853d072d264e24b849521810f1e249849501f20f1a4c8c5790779263e248849717d1262e24b849104ba262639083be930f32fc2778497092209744bc871f0e820efc1508c8492f3125c24889788b3f167c156473d89de343a2a1c2090a85144e0f6873c80c30184289406780ce162a289c513071515262f2842686170c2c2a44985898a12f429a498389da429a4c0c5670f2125fe0f1806b0f7d25ee6e78f0292f3097439083bc8f6305ac3d8405d9f0e141c02e80611e051d0e28482368e431d0c39049778b461684331497584a63e924adc67f1e61177e613831d177d102619084088bbb177c2ee84d8929f0bd4178853692331a0c2c644ab8ce607ac1dd84aa86f31784213432d86f20cb219bc687066d240684f802d1f66015c14648a9841a0a3a1ecc5a507b1229e263852e911b2234447802c914b276c5fb82a31789228e02c8084913f19543248586913b) (ReplayFast.packedGroup 6 0x40347ee851909fe150a2efc31f0c6917762b883672091171e2b283ac8b4f10fc21a85a7128a178449c45ab86ce0da409b81390b05169e2158435054a24e22c1c8cb0df624e22c0c5b5087a024a1c4c1e707ae1c0c3b54173933e0a74596406180b21a7402c83671e32160c03085810b5605cc1c488ad1f36177c2d344a5863a12922d5c0610b063ebc2d5450b853a2f2a1c4c38d20a20e22030c58300c23a248288f9305c614da030c0590d3a160c03085dd20a101862c185c700b2018428580d305da178e5748adb054626522efc14d0bbe05ac788450ba0a2142c14645c780b2171c34e45d18ba2278c14e8bcc8bbf0d4c0fb807b03ae041c04e89008b8f171c2eec2e11159171e2c183531e32016482883890716142c263850f051a07240e080d31f9a022400a816b0b8e3dd22e8c29f0542272a2e3c2850f2a27622ddc295135d16ae02c85a68b0701642c185a7807a02122d1c86314d5167e15882da8b0701642c1869c8b0b3ae477283f71c19160e2c182ed0f25160e07f85830a6e0ecc74445838b060bbc3c945838cfe162c2c0c56510c915e621f813720f115be0df81cd20420d6a1acc3f31c1d0c2e18583590cc50486090833d867a0b321c2c3850b0238421c2cebb0afe3b2a196c51b070a10f4196456d879e102a2b4d07d107515162a28e1907e238822a2c3f307ee3bc2295c20f00b20d9c01e899c89b714ac73f44cd86723eda133c4cd04cd12ce0e0828c891f07ec2c7446d80720dba230c597055d02662b38098889f026c13b444b812a1a543cc441781a60a321d9c0d50bc50dd62ed8ff3082e0dd423083b30aa61b2a0a0c1411e11099e1338ec8888b131c25f852e845308a4146427b82ea0c7c0ce400789d208f413d857f000d11060e990bd1955107e1f68342883b127481443fd8a6a3f0a1e9c4c7097e14d21d5c33920490e5e341858a870f0d2409b86c2839f1b9c25441c38386073c0b643058c820c121bcc3b71515020630d8080846708cc7c1858c81f703ec2cf43298a5a03fa17cc4c5097a14ba102c20f1151074e2548c8f047a3424678853d19ee32020dac67f0b1506be3008fd08333127424f802e831b06346f583eb1bd106361fb83ed1d2906262c1821682e7221c06f806081c707847bf40d98eba1d42046c3530ade198a017c507070d0006000849709262f9c239802e807f063401f406d9fce18ca017c98f0003000401784f101fe01b4017817301b212446048001011a16b432181b5035e18fc31c81d301c6303423e8d5d0c62342c55187b707e61afc0cc402f81b2023401780010c7211dc2ff85d280db05cc04680d90c9a19240008645092a124421585fd08fa18e420283ad0c0e106c60a8aad08ae309461382ed00da2f620b9c473011b124c2488c01092612545fd80d90d06124c60180d90cf602342f5802f000205cc22285d309e215fc2c08d6282e700bc0008493031215fc0b985d117e5062606c867b011a17ac017800108fe174a046c3fd01b21a042498c04805f0364249818906521a0460280d9065219ec3408001011a16b42d381890d0e10ac17c8445005e1a0c2498bc90926301c322863f0b5a17cc3d48719035e1cc418c849300da0c741bc82051ee22abc540826305322a3a1bcc49317690be63228493035e18fc24a8c2117ae307c1bc86e2811b062417c808c86f3124c24a831906420c74555865117790be606c83290cf61a0c34081890002169425f84c70c963dd4297847f000216b43228643092618fc5f98c051806301c524843d0be6356c3d0857905f10ca61fe81898002169406c864d0c92181a0b2c4db076503660c4816501b212440e9c47717e906261fe816588fe0364249847317e503660b280d9092a12441cb8c27092630741f180010b5a190c0da81af031213c47a08c2308fa2ab40e98319063e2efc0c7872107ba0de20e9cfe71eed06260c485eb07c600041cb80d9092a12446138493183a16b432185d30b4616941d8847d08de1c845cb8aad03922efc194831f18463ddc3dc8719052a074c57882eb17b10e5e2498491092a036423d8c1c8707063c1bcc6210625074e0d7863f06ad062606c81650df2000424a84911292252c2d68643035e18fc2e385c30b760bbc61383a517b2062431987b90e321eaa0c4c495092225244a58493183a0c642ef8b6118c209ac2ee8f3e82cb11cc04680d9892605940e080d903120ff42c7844b1809062606c8493092230040b281c10b1e10ac22685eb031203660b281d3091e000406c8977039a11cc23d8379072e113c2f083830cc50e5e1f180010ba613c42c2800109e212446058c0901c6342c6b18cb90a3a0552071c00109e215e40718d0486f303640b2847b08e6074c247800112ee0f8c1bc83d10ba611742788cff01c635721bcc0d9075a059423d81d3091e00044bb8643036a06bc31f84910bc23cfc331861d06f10e0e236842486f30e0c1b384730b5a11f41e9837881b305940e68001092219642b685690756109c21483690b4a0364225891106f1036632c8165039a0eac21483d500020da406e80d907c61244239847b083e00b405c8b4682cb3c040b2841d072e15941f1845d0ae2124417682f10fa90e5e1cb865502ca10741d7841b0e42061423d844087a725a4417885507a623aa220c4910c7e06bc0da8643000216b42278c0d1496))))) (q (q (q (ReplayFast.packedGroup 6 0x129c3b386bb08120a2208dc8810696155c3ba85d70bb20bda022c04509122042022c0450912216a022c1e7123a19a41528699123a0d9c1b480450df6122425082a5109e04e483c806508b602c2022c1e70cd20a9425387690f4601142bc8178808b079c3348491054a0d7437f8045023605e409b85d90ed638bc840815b0be6082c07b84df048e13f402380311e2a1a9436c86f10d92129c3c282270eca156c8514179891220fa08dc5990b5e17ca022c6ff054a079c02280f582b604dc4614045854a079c334849107c600c425387650ee2011407a811b0d4a1bc40bc890f02f6230c113c5d90ed611842f9417986ba0da4390847910861f1c41f81791e3e4202022c75b00620f8c15283691f1a243c39084791086150c41f90a30bee1dac1c3908104fa13dc07b8045048e089c08d86ab0dbd12ce1b38369027204dc2594635854a218a2cdc36706d222ac37d88b68a870d9c1b485d70bb2150a161c55f058512b6152800888a3251c37d88ce873b0a940718f7f03ce2042152c2a512160e7431a84ac873b0a94228859b121610ac256842d073a242231ac435104512b64898451895a18d423f8909085e114448d463588fe208c2188908895b242c152c42b095a0a9431a8823122610fc48d463588fe18d4484463b818e1fda31ac42b054a18d421e891a8c6b10ac25688228c3b0a8c14d861c873b0da42e4839c8c630bb447d461d830a22da2a6c2ef11f514862ee88b489ff121440844e38aae24c2256c36706d213fa1fec24b20010e76095840a85a702443af42178cd20b92004c217217a0ff405a83671c9a394472983a1042e0ff416987f3073a15d472e84e70a7a153c3c087870e521c94004836e873b0d9c7268e511ca60e84498854d125a12b415188fa85a70d9c2ee8361075a0ebc32681c10fd60cc41ad42179c8a085c058802109920064437823d1cde0b4c88042179c8a0d9c75580b10476094412b82eb1cde3b1447d850109c6085436686cf0db21a341ce82990a4105f601984e918b2085a058c61d0c6a1454058891b0c620bc417582df123a208c47d88c303ca18ec0be46358c3a02c448d82f105d60b7c41188fb118618c448e86350c770c8444780bb108918d680281328c6302c4178882305be230c09b861d12360bac47d8671090e122c2418909108a3664489461d85e602c60588dab10de092472246198a020622058c02b0042009c00c888d0c0e02c447d85c705d621ba058c0b1047605546c0861901d2394a30cc88f0c0f02d43f740b190de023c14e829f1d821fbc48b888f1faa3ea405888db108a0c6c13a85ff9c7209246cf45c7853a0a4c0c288b0811f38a411e808e8b63386c1f68eea8adf194c31d44d78df62542180c4d706aa0c0226bd031123912ce46c86fb12a9118e1a4834b1155111e215883886c30d9c2e343338286135a0d8c6b71fdd06160c28f4711f5061647d81b1088e06146ce8844830b1fbc259818510b20bac1508836830b1fbc19982ef026e078c0a88349059e177401084c906ce0da41008fb90bc20bac32586490c9a08dc0c2856f051a10a405f85b1092215341cd87650e721a5c1b0887b160a25b21b0c2a110e221cc43a887d1fba118c1b044b38fde0bb441982eb0542204a223c1b111f61fbc16e883f03e60ccc175886705424094469428985ba23ea0d8c8fb0fde06c44478289088e0b7446c44478bba111c16e88c6888f111c40184b305ba2342259c1dd076e2a2c3b386bb04f5111e19382dd11810a26144888f064e1fbc0ee85dd004213241b482cf069204dc19888030bfe111c46f88ed092e031c1db8a8b0eca1a5c0b7817711d211bc324865505d60d6c11b84b2888f07742ee8175063e181c49686691fae10fc21d84351266248422389248c0f05d409b834903ba125c06386970d7209ea2ffc1dd126a23d44b58497018e05d41db83870ee235dc177897285131fbc2ee8289018e169e17688248513223c3f7828905da0b7440d42898bba0de4193828902ea0bb440e437986ce0da42488495092e24b44128925089a13fa144c5dd05121dc41768825106a200c1bc883085130d24167832703ba134c01084c1099e13241b383690e161b0c098813b05d608dc2d382ed103a1d54806842904b6196414445a785da20d226bc36706d2113421143fd80560084013801911190b9e1b488db0e42243a0d8c8fb03620bac33e802109920cd416e835b046e0704028828c836323ec33e833906b607040d88f031f86094c26b82e707f906c647d867d06720d6c0df84cd064e120c3f781dd0bba134c26084cf09920d9c1b4847b090e1864248854d0bfe031c0d8882d1066291440e84110c2619cc2aa8f63068e181a0d8c1b1127a250c47185ab0b4e05dc33983471de906c608a843b036118660ee892d11da20c449f8497018e0d1c0ba86190d8a40ea30cc36706d204dc09c861591a21bec4a546078eaa1d9421485d50d9517fe1b3836911be24b449488251242104408a843b124a2b4437d88c68bfb0ce410045ef8fc61bec3fd45e18bc2259c339896c8bc319b433789648b6321e44b389651062252c28e897e888f111c15243fd8982132434283fc8a9b0edc1dd89308a8720fc37d884e89ff050c21142a58bc20a92036c31f02ea18441a386670aaa0ee4063849704f63fa403686b90a9a1c1439c86cb0b62) (q (ReplayFast.packedGroup 6 0x3c2e9800906ce0da41058f850566123439088df11da02441b082c38fce0eec47842b389a6130400785d304160d9c7c2800912360a0e098822986ce0da420685170666089c49a884705662092105c0f509a6130400785d30012246c015801906ce0da42da83ef11ea1c844b0848d0786255428b8333126a04bc17b40f589a6130400785d3123603d40cb8eb681eb134c260800f0ba606b407a83691dba0fb40d48e0883e717642fc41ad832e246a07ac91b01ea065e2da891c81eb03d426984c1001e174c004802b00320da476e83ed1c1212340c6c12f066604c648583c305cd03d600480e388be0b9a058c66f0945009e35b858a8013002424280e31089002609880e3123603d442b800f109606740c2802705fa133c13988fb0b6a134c26080b10ba600ac00c836900123a3474183ed1bce0bb4097400981c6246c07a8857001e212c0ce88fb0b6a184426984c10162174c17e82a5005600641b3836900120bb40978457073a1bec17f82bb031a3a3a098c00f121211f40c98197123603d43328347054a0d9c1b48913092206740c281ad0baa17641c48429115605ec09881430452079c25388850eca1a5c0628606835b07cc24886650c220d1c15281ad0ee507ce0ce818506ce0da40f985170812138c45941f3833a23ec0f9861104160c64812420b8b6a199415281f98c661ed40d6c7a300fd067630881ed0949036623480d90f65065e1b383690df6064e00782a502bb114c00440f581622472071c0b1123a038c00780f5104e05740ef863082bb03d40c9837901c6003c490815d123619940ce88b5030a06b42aa85590aba065c00780e30f960c7c48d86650c220d743dc86331e1e177c2d7868f0971065e18f8175032d06b63328611068e191c38c81aa833b0c7c3088175068e157c32381978d8206720c9c0e3001e17740488361116a1fdc14d894281eb038c0ae891b0cca18440ba8347001e076c2d58193032e22d40d6892101ea024406287f681eb0a941b383691dea24fc2398517075a03d42a98f4e835b125c1614197801e16ac0ed85dd030a24840d584970e2e06ec05a863a8327038c007889281c70c7c48d86650c22064c26984c1001e02c42e982fd054a00ac267801906d216d431980e30f6a1ee43d1871903f204bc74e8df1035a0d041a6819708e61a1c31185f30baa014433141ad866206b20fcc91b0cca0c7c30885b50c661ee438c82ed035b06ac47d419789a6130426784c91dcd02c623d84830161057648d800f06ce0da423540b1854a065c0588009112e02d4312800f06ce0da40ae88fb075607e43c881bf08ae1964214415d86021ffa058c1970162244a066c00f121102c600789090916211415280b102ba0612058c2a5123606b41b084ad0162057447d40b183c2246c337817b0c26124c1a380b10a1a0332058c2a5123602c43b881e102f6124c10588b30b36031c1c384608417246c3378347001e0a941b38369018a0b94098820b044e157c14185d508520bb422b420b854a02c43b881e10cde05ec24983470bb20e1c141855f0b4d03363f987df04160bb4066855f1c5a1f420cbc9170bc210444ab81971252177404888b905361ffa0cbc491068e0a941b38369076a122c42981e102ea3e7c3b387710d760f840c288fb11720bb4066882d032e0e1c22844118822244a234c3c3163d10462f0891b001e0a9420887ef012211a42aa8557124222cc0d68185044e38543b4857715f111a60078469121111ae2eb85d90b0511a62f084110fde11a41da861309260d1c48d82a506ce0da40d684a30eca1b2c2ec88c30df6242a234c091068e246c00782a5124206b411385d90506122c423441182f6184c24983471236003c15281eb077612ac3b284690bae1044235446988d2246a235c6cb0aaa155c290892088d3124c30e82a509561dc43b281eb06ce0da423484790d96175421481310d860314063846a88f315542ab846b844e17742cd4469854a12ac3b285d90d96155c45882a3030911861768818881315542af88ba87130d9c1b485d70bb2114217bc3a105ed0dd62ea877c8697384c1f58df685ef0d9c70283eb1be50a261b383691c0e382c1d08e0284fb079c74841f983f20eaa058c66f1f3d020e04180b0801f121c007422989a6130426784c906ce0da42eb85d90eaa1bec40d41b781a608a2007c47f001d05e60698fc0801f2474244800e82371764466400f908a003c48982a510c618c2088c36706d2175c2ec861481eb12542498946801f003c23f891281230d9c37b404585461fba007c823123a0114007863511f611dc4ae82a50cd2078425387690f461bfc35982dd119e42042bc8e2f048e0bac43a400f854a003c43188fa801f003c18c8669054a07840bb8fd6801f0d540c280f50226044430782a50cd2078425387650eb605dc234846b0ed21d4c24883e306ba05e408d82dd08c609f405f81b70122031406380c30f9222ac459800f07120dd43a690a884fb07841528669094e1dc424883871185046e152866903c2129c3b684910c0e046a113c36706d2231c37d892484170d9c1b485ee82370d540c287dd023640b4450417986aa061426984c1099e132445e8f1b069605e406280b5101505e615281e1094e1dc4248836706d23bd41c3813909ae235207ac2a50cd2078425387690d6603d433482a503c2) (ReplayFast.packedGroup 6 0x3b6203ec5470b2501e60ed83d6808b10fc6bb80450ed101b61758888803f205c00f402994b2005a012c1390cd21e3200bc8af002e01b46628029004a0edc03e880480db005c03c88af01b20844106820f198a427c14387d70caa072418b82eb0fb21fa428980bb00d9036606c8079115e0834107909f050e19340e080e310d20d6c198886081c7036417588f681b322bc151807d12290096012820d041e3ce44974017802e22bc03c887700fa258c662880105460bac47e407d841a083c79c4079915e08341078f39115e0094662807900fa00a440283b7125d01f626184cb04760834299828480f322bc662801712c60a844004029802e22bc01280790052200203cc017115e00941dd83b9125501b63f487e506361f4a014c3b50fe1009606f85710409005e2428016803f135426184d10996067a00bc8af198a427c1069051041e3ce414381c10cb201e423f82110392195418b81cd0c9a1354014801f004a005c2c7842b090611cc1ef807d0222046c05e82770632036449b895311ca1f34426806d12990366457909f041a083c79c82870cb201e423f82110392195418b855301b2239c07a884081b3125c457909f041a083c79c8287017e196403c847f0aa60d1c06c885d12de235c4af81dd02ea038c2ed813b0c2615f47a740d9868e125c457909f0cb201e4107820d050e02fc2a98f390c22036449d8941109223240bd866703ba412a06cc8af213e196403c820d041e3ce406c87cf10a22564036c1dd00d903663d980d902f61d8441e86c12139046e3f087e50ffa1fd406c87f88223231448f892311ba036449340f5917e238447788f30692176c333853081c70a8c07188031205038e0ba834703ba125c30886670bbe1edc3d7870f03761b2c20a851881b3176c06c407d8cb201f2066c329013102c63b587071761024618282d080ff39ac71f823f1b4501162ec81370d661bfc3d1815b0ed617cc087908c8057142412a8f90804337e43de84470b6100660a685e91e5628e2004c88f0012153405a804500320bcc0044019803200ac43789170fde008426482371f5e024403f88fa81230bbc004407f852222c2015c2e3001100662e3886e801f11cc311400980320024015800f122d00ae015888f0cae06c447d82991161003e03f800f06ce0da404886590efa12b2048c1030055006603f800f054a057404880190fde245c150886e80330bc400c409186ce0da400c81430852020e32c864b0b15002600488da803301fc00782a50042006422e808280ff120c015c91d1236134c260800f0ba6024406685b51dd2038c09780f509a6130400785d30122033448d85b50162351c76d807f02220e8c332849706ce0da431987af0d96176401586fb118503d626984c1001e174c04880cd123616d40588d471db601fc08883a30cca125c19980f50c1e18cc17087af0d96175c08d411186ce3b4a058c0cd123616d433280b100120a941b488ed02221c844ab860f03f1038e0588913019a246c2da81310042132407181850472134c260800f0ba6024476d853d019a00241b383691d7e3b4c76f8f551cf20fb410385011c260afc1b28e9281c704c419080e30666246c06685b50cca024426984c1001e174c15283691d7e3b7c27f83ed03ca024c242883e82630d9c1b486fb01c504be30780f580120b9a058c36706d202c437d84a1032502c6152891b0122033448e80b10ed21e8c00480f5025e230207ac2a512360244066891d01621da43d1812f06d21c84152891b0122247405887670f1603d433788cf0c1e18cc0988185064220fc05d88848263003c48d866f123a0a9404880b10c1e12b43b684a100fe125c1b3836908c622ac2af83750ee903d648d8197019901fe07a8913123a0a9448d809101621da43d180f5095a033448d800f054a0d9c1b4877d0baa01fa097c5d900fd03d6066891b01c6121411440e3819a024426984c1001e174c004891b06d2247409885b51dbd00ae06680910012246c007802b00320da407185b511ea255441a8721090a2584097880710bd038e066809109a6130400785d3005600641b48ebf1dbe0fb41a58485025d0246007890909a6130400785d30012246c07a820b012206b40f980e3031a0e84141418d87da0024007802b00320d9c0c68e0481c70244007800901c612320f9c1ad012203d426984c1001e174c004836706d23b541d081f3091a1c8447688df06c21bdc16141f3923624743328367035a134c260800f0ba60da476a80f507423554048800904520b9c483884512160eb42eb85530a610246105891b090a02442da83eb07ee25ac0f98835024a0a2449a80b305ed07ce15281e709663f243dd4091890a082c07a84d30982003c2e9891b054a0d9c1b480911dd63b541d082b308ae103428b8227126a24b40f9882485670da41528eeb02a20acc0b58dbe85670d9c1b48ed500923bb427380e900dd024623e8485041603d426984c1001e174c1f682b305ca0f0c04842b386ce0e840d48e048417082c23e891b032e0aca17bc361101e0eec4b842b389a6130400785d306d23b0c10583671f0a0b941e18485012302441b089068123003c483836706d2024428b87fb0566252a172c00f06ce0da4494848501220d8428b89570ffe0ace1dd88828417134c260800f0ba6246c1b4820b032e3b0a105c4d30982))) (q (ReplayFast.packedGroup 6 0x1dfc38e87290d1613840a9806f071e03241ca83a119820dfc17f800b001a013c0268b770b5216e41cc83330a3a085c1de41d5993a066665a8109048200e4822871f0d1a054c87e406f848200e40378199208a32d20ccc06f0332090401c836d0e363c5c1f183ed03aa0a2466041d59ac20ffc6a6406f80de07542f582070e3e1a340848241196a054c27090ba83ab1c7c346824103aa32d40a98f8083ab01bc0ea82078e4e1ab438e868b0332090401c810f19820ffc65483ed06ce05441038375195d081e24f806d1d12325c24c849d0ad20ca412a8c8283ab01bc0cc8603198101be152819903aa093412084eb0e3a0d7c03682ff19760bdc18282551906081c037430583320bfc12084eb0e3a0d7c24e849f15c22b9443583770d910a9638f868d03aa093412084eb0212311465a424d8332325a109c23b200106660aa82408213084c0cc824100da09340848c79211632bc66a829f847a0552126d0b700d9042612080390426066403680650932126c85b8c35053e0a946b083f714a21c7439387230de21ab43bf83011a9a32f41268ce70b2e012c66585a902123002180c24107ee00e4087849909360f0478a880908164342152c24107fe353420f8cae853f09042778cae849b09041ff8cbd1ac20e8c673421385ea084c2f582410932127422a860907c6101c65a90fb02a6138401c83710e3e1a347c0851f05de0b8c126829f179509360cc806d00ca0a7c3398a3b0f1e2e8a109cd410333084c0cc840f1a7a084c0cc824107fe3c2c65e8d4b19c631d42cb83a3086e16a2109cd1b03ab3c640364199893a12641268617054a01b412b865f03aa12741098ae505da00ac5e3829103310a960a8806d196a0a940b190fa854b0904270815307d2310c7ce83810e390a1602b82551fbd0936215849d049a0da45f8424d87c601b4327865b0b92182c171802b0482352c66884eb1e763ca41b542418cbe193c2c58cfb1a1a15fc67d849f00da3c646778cf5093227641d080b516a5084e24c849d05c60b8430b4199851a2e12037c5010d9101b60378c5300da01bc0cc8cb502a60a1467d8ca30076093486990010a461b541f185eb0d3e3cb47ca4199994633ec2778609206a06641098c7504820544035834b1f2909064068d3d07fe32f46a583a319c506663048199093212740068049060a0c04229815118de0f8c7ce421389de0924374406f80de313c64e835b19e901be32f864f0932127c879806f0b1a2762037c19900de311c6488cef009203a4109406f80de42f4620406f80da43cc0748609033214542158499093a127c1ad8c9700920e844f489eb13da175c33785f719761e9c037876d03ce129a036c06d195e315c12481551a0101b603682a518be0ed424c849d0f2e31042f58603196a09040a985230076311a152c3b5054a30e41fa83aa854b16b41da8f0b18aa16541f382a51882311c01d839c854b17ac15243b587c6311c1a18c40874b32a47858c64838b0fa40e28d1318fe0f947858d58838b0fa41f883e718d63c2c67e406d8c9e196c1b483ab00da43240e24369893212741f1879705ea07463a7842d0876291a036c3ab038a01b41d281d119f60e8467a406d8932127424f8be905ea01b20e8c3ab038a180c2f5803506d2330417f8f4c838b074424c849d038a326430b43ab893212743cb8bf517e20bd421a8a44874b066464b8cef06d2066424c849d07c60fc43cb86031a510e8e2758fba873b311c7a68c5e8713015c1298a96870f32f467543799952103c27d4375880a0a221b4c24920010466681811886cf32a487a8c6486cb09240be436198fa347a1aec5090a650d6e124815486970f8c800433380721a42194c40f1e750c96304816705f50c1624c849d0c12116a180c499093a182480742ff8b2a165c161c2c319510bde29e8c9c85cf127424d8ce118fa34ba172c49d093633a463e8d5285a3085436986d10efe3c8c2dc84b71dfd0b0e65e8c8a85070a0c55442478c0614da120ccb501920874120824718810ace6708ce30742337a152c499093a1e5a144c6011f4d01ce34f8072850b011c024838e83cb07941e642838dfa2a6a0b8c67902e2162a0cfc19f145a10fc5c9419f887210ec519406d97ca10d4521402981f20fb41e4401780da005c149806d047600a2036c86d002e1fb414b806d002e1fb414b801f066223da0b6c43714d900a63eb801700520a440cf40cd819a0e5a09fc13f02d90686192902c82ef05dc7c681a10355099e26584c30a6908fe7228d81006a397461e8e5080e700c403940098012414a11cc00904cd08b600483be807f002401f422980122402113c009080505c60048170841f00241d2418180120602106c009193d033e00480ce84170024116411f8012047a102c0091ef907e60048c928143002405041f3801223fa09fc009027d073e0048a5c805b002401641b180121362048c7150e221bfc3828090835b357c6a08d011a6615fc2df419f803e0cc43f4406f89ce01ba06cc1e101b1065e01d873c832713c444c407d813601f20c6ccdb039d00060008c72830b000467c415d800231420adc0011a8505360008cce82870004650413b8002351209cc0011a5504c60008d3a825f00046a4411b80023462088c0011a7d03d60048279002e3eca025c493009503b61a48e2c81c707ac07640d98cd2) (q (ReplayFast.packedGroup 6 0x2cc53c40258ac20a445098b3d004a2cca0d0cced1d0d054e1368ced059d019e171800b80a20e5c184823b060a0aec1198b2d205a002c19a8f830616023c22e81a10d0a019c29a815308ee3daa185c305168e0c2428a8065142a2d2c0658b0e861308cc028900b16590c1611982ef165908ce11d835504660bea148c29106aa08ec615886314e108ce11d82331f5e36ea119c67f12b608ca180cb41168e10e45a540f783b603da17fcb4d064229e217bcd79217a366a172cb4b05ca175c5a1408b96962cb457e8b0f01162d0a15dc42b21360b9a0c5c2cd03160aea10bc42b042d0b9e3068b4a85cb2cb45a5879f14f1070e32e81c308823a2410b42cf96d6287c5b48b5906762a0a136cb371676284c59e8c67166107e6189826d03f100861ee80208447088c22d4147828e0b3a084c07b1cfa0bb408442b180da0254205427186820ac418b40198032116a0c0cc8d04e1042603b818102120d0216ac4bb098e174a169cdaf1b960fac6de428b82023992138d06b03e60a2a045c671011509be4c28e48813b0274138826f030e159c11440278cf2009a0e6c1cd0b120a32167c3cf08450b167d285e6836b2fb425e81b4858713ac27786af1cc5067e0cf8b8f145e10f45ce42b3857a0b1c08642af8a0e1522156c55102190a9633c85868443016c118401b80360882145c2bd05b50a2634d8adb15da168c573422180220882142c41d0bca06c212ec5451d8d0936336866f181109162338736848315444484221803a08a210fc4e71116153a04bc34f056a025c0164217a0b6049a0fec99f03fa2cfa104c0510b15081e301853505f6141441441fd876e2d1a0ebc57f0c5907560e784228117176404541b584de26141378511098a06d429941cb935e272c1488994838b26541db8ae0835b26fc1db8ba6834710844e5419993ce2fbc1db8c0c82a70d34342809a824f2d2c5a18433168d047673d8e9f1c72399c0038ea48213062c0c3802c8117087c0454107823a049c07a410183ee034c02540fd845a17b207dc26d03164044145405f8492092c6e4405b80be016c02540298b2a00a207cc1a3009503de21e8ff4819710fc3378e2f1e0a15e2005c5670d0a0d340fe80d30016032c2c6400b9faa40b42b38685069a0c2404e800b04e23f0c2fd898481b3229c2e9400b80160c2a046c00b0119032e005897a812f002c04b40c9801625da04dc00b146d0256005810680df002c7ac406d801603f2027c00b0cc5012e00581d68057077c18d83db1f59002e0058241005642f40258c64805701b40b1849b09320f8c0d4848d0c4a0904065802b0076013c6af82c51911013e24c849d0d42170c0e2402b809609041d283e5195d002e02782410016139c65d400b80960424120806d005632d487d81531e1632741b5871d0e461a2c394877f00de0e3c06483a119820dec00585b706f217ac8748cae80df0904084836b0e3a1a2c64e806d1f7a4362015c49f00da3a2401e804b0212090432f806f00560a141678c97193a31941d2836b07421c74378872901f602546458c870202026c114406f893e01b47448c83192e04241208c9d06d63ca47de404f86860902026c2790509012e02780f904820fb4025849f00da0134744803902120d7c24c849d093601bc69c8c371a520e8407b836d06661c745f38be517c62fa44828413090e0b4c10b8bee80df01bc120804f07da127c036804d1d1200e41b6871d0d161d1c06c8d331a2e0ca40e58ccd0712338206cc2410072013c1f6836d0e4e1b5c24f806d009a3a2406c80f7073e325a07bc241009e0fb401c836d0e3a1d1c394868b0212103c1d0800b00510366120804f07da01bc0d68cae80df0dd4026404f893e01b40268e89048200e4084804f1ebe1c74345872900de0ffc68f8d2f07423ef40058cd3033200ac16a8ce480df090401c804f1ebe1c740258d391ab203641c3404f8096013c025824100de356465e8ceb01b21c7412e8cc081b303dc084804b093e01b40268e891a520e8434586f10e523ef40058cd901b20ab2037c49f00da0134744810907fe347c1d081d50e3a1a2c394800b00de0664672400b896e12d400541d587fe090412e8ca8833303dc24f806d009a3a2468f81090d161bc47de82ad19a60366167802a809f35941ff8d2e8097012c12084eb00720fdc1b887230efe1c9c35685ad093212741808595101a13e42d4404b809e0904275803907ee0dc439386d700de012c1cf8c8a80970904275803907ee0dc4391877f0e4e1ab438e86f1009a145403680650932127424d8597074603dc1c88763055e16a42dc83490dca076c332804b0f7e3db406c8c1c80df0aa4172404f848213ac01c83f706e21c74394849f00da0134744804f0332082429f806f0212127424d82e7012a0acc1d0836080df0904275803907ee0dc4391877f0e3a1bc4393804d0a2a01bc1af8597074603dc1c885a90b721b241a486650442012c7b686f283330904275803907ee0dc4391877f0e4e1ab438e86f10332165c1d180f70ec60abc2dc81db0a71002e1b1800b06fd0666027824109d600e41fb83710e4e1b5c120839f0585013e12084eb00720fdc1b887230efe1c9c356871d0e8e013428a806d00ca165478a8809101a00a42d481db0c561efa026c1d5033232d40378245185e04241208039196a411438f87410e46) (ReplayFast.packedGroup 6 0x2e3402280cd0d8e3de4067901900f20192065c0cf0d46031604c858a808b011421583331ef21a8c067809903060e5c1888397179603140818bd0818b02ec54d80fb0ed21e8c07f851505be38bc5d14081867603ea022c9cb0d46033c19980990b161a0c5e580ff008a03a428a8f7905be2e8c065806585e20762022c9cb0d46033c19980990b161a0c5e581eb1ef2060c0818bd10cca2de4062801707360ca454d9019175e0cac0f983210102038c16f816f00ca2e8c3e18045021e3dcc0ec433ba0322eba199c2f3019d033606780cd0d450ca605d8182864303fc750852503610c0e7ff85f081a7034c181828c862f1094211850f07150c5601980371add0c46188866f0ce22f2a188cc0b0cee2f3a055cbcb07762f32042c0ab007a0bc4042429393c62e241498ae881c309e4070401b80360212135c26b1bb90c2e06781d1046109ae85e8e0083a70bc422d418d839e09aa0b1cbd115da0a744f34005800a074c0aa823b02c6063201fc03f07bd076e0ed81df14250c267f687ac860b27944ee843313c104063cb81010d4d003e26384c50906003a181c251010d0c0628382ff89e243c2172c22122010b8e16788a285b703a437442d98aea14da102c25500af015c01e80848373139c102409b89e21804202809b03710326325856e813718e431b80c90135047e3cb8617023e3f8a168c75d1f190b3e14c82c584ae021a06cc4f101b10216043829901090b0e00a801d01090aee17682eb01110ae614e89da83b328ac0ec897c856f277c4c689cb02ee279a159c349068a2e8a157caa5131a0a8c54d42ad95ce28245758acf01e319bc02240d583fe035407840d781ae00b2133c29900162c3c5a58b47142a09145a441c3885615240e1419b84ce066a14cc0b505da002c17881a484db0b0c7ab426b804a10a2059c26d016507ce135827680b7005c0f9805b05b50a467128d7b047a362211ac2350f110a2e01183cf009d058e0b18086850f2acc5ad42858496093c6b341818c5e0a1208ec11d0301082e30f820a828304740a0422185be0882103c4f1040d025e1088096850b139416840258c960092141c2f3046103761d8888701b908e61158238850308ac1064271802a152a113c2f3044d099613280f484df0ea4389804e84a7094c1ae40a7887a029a133c243047a35fa083c28d020e3f8a07ac0f5050d08e6140820c846f19bc2f94235849e092c6bd4233816a08c62e885e2833f029405b802c81c3067c44340dd875e0eb406e823480b7016c16c80e0833f0b7c66341918cc2295c14c819e80bf017c6c3824f1cc1009e141802703220bf418f8282845f265457483bb15cd062613c8188804f009c5e8406798c205fc033422d80220dca113c2f5010d009632986590cba0092110c2e1010d00660bf801907bd0816102854e843f42c4310817e820b005408241e78a7e085a022c1e70089068e0d18bca840b3c941b740cf819e081210bc4e918b2086a107c56702f1082e1358302840b32c44ca41d18ace002208bc1d1022d07e6504843d15d507160e28ae683ef406407d409b813606c20f8c20f075907865e68c11154a05dc60140a7886230a2043c089016a0224005808720d600f402880a6839700fc2374117822e29120e1cb43142a10dc5a541b5885e296a053c229014d06862ec81370d25019e03383a7061d06461908bae83170bfc59640a795fa029c55d4181840a0a320bcc129041905b6338816c82c314f410f402187c600820a9c33105f5051e33285808013427c0044141897a08e2093c11d0415019e30d806681f7078479e40d781ae03ea08eccc5002d04661fd90b481c30384025410980720462080c683091d033e0e58293053a2de2059ce5b1b8102761628534811729ac576832115b501ee03d872b06420c6c56c407b94de20ac5344077856a0c3a033c2b70621013e0e78424804f0c6c5dd400b816a002a012c285009d002e012800b05e22aea012c02700ce009417982bb05d602cc50a8b4b161e2cb417f81e480cf0b7c012cabb001708ec005802500ce01dc2848141043a12a40fb8465051501de7d7800b05da3952033c06705c2002a033c00b004a05e4033823b043a12a400581f7004a11941104067902a009635b8103001600940b082e104764294005807b00ee08dc11884c51faa02740804025801600940b5909a804b002c176800b004a03fc03380cf05c2022a067c00b02d60ecc0b082af01061372045c5151f5e022a033c00b02d6009407f8163047607dc03b83b303863e1c0b0898504ce0f4c03d8301024e085c0a38a39045a033c01684f1009604240c5402585ea002e0138051001500662d282cc8017019c005823b0466145401284650b9602cc05180af072e0b7415d898504ce227400c8fd51f5e08bc257802d057207e418c82c705660ab408e8a3905c9047615d838d079e054a00cc00b00ce08cc012823b072e0b7415d889d014602cc2328515036a04744438271062a006451c859d05c9047601283970016019c16e85cb0576020c059859f0b3a06845964025804a015c11d869c81df38e41a18e96804b3ebc119806500ce002c1a8823b057641ac043887f04de020c3c88397007a03bc34e80b3044e060402c806f0b3e06445a28a39023a07c42b5802484db093c1258d808467019c15d891920162d345a38b2d10c6)))) (q (q (ReplayFast.packedGroup 6 0x29609280b70149004600880f4806300ec018409981320aea06fc42b023d034e2158100819b092409f40c584020cc401a409789da13a4774406d840601b2028c09700a20112054c25d0a8a37fc1fa8ecc80a302a401a8051082e08740db82671e8a0a6402880d281530bcc01a409f8ce219b459c4099816a025e175803480eb279460782a3179d00e601c80371e3901ce26284bd00d101c64f389e11396218c4c640698a6a00142974065800a159c00dc03d0035017e0ba80cb0e120c1a006d0ad0daa00340394053800a00d2024c2ff000a06ba021c24901d201d201ac03505de2aec02981350532012402980351e8e1f1402f821d00ca0a545818b07048a010a032c0351e8e017c10e829900a61f140248ac51582091455a405f9576014c2ba8537030d0126024847f00be014c55d82a1006a08042ba80651cb20a1c2da8335135501960a88abb024e01940348087006a0804163801280d30b64029405f80d2014c55d85750a6e0544043805e80d3170401a4065806a1a1c08a806914f1014e5a480350d0a0822024c03505da2852021c2dd15ed00d6066800b034900560978d67047a35a2009c285012d0016002801505e2004c2968041006a11fc242808300ca1a9a01ac2f10a5a00140098525002a04ec294800b002e0f4430b804105ce02a40e7863d01c606c2002c2eb0a5a0264081852d000a026400a813b006a01040918009008900d61788015008202ec389822d0a5a04140058017113a072a002c01500160bc4009823b000a00d40d4809e806b15d41f18070800b0894021905f00a6001200ac52d018a1a140418035020a026417880130016005c11d80df0c2e0b9c00a80b90091037e1f185750272037c0a08eb903ae3aca0a0c0df1c89038e0a080e2827339748008ec6806b14b4062868505e204141e880990026002c2ba823b006a0894138803d0452011206fd0011ca2397444a8dd680e308fc800813880930764022403180661b6a009c52d018a1a1402280130a5a026402e80df1e01004e29680c50d0a0554202826d07f2101c1f182570a5208ec2ba8159008a09e4009836b20021c9c37782a70062395c0b08e4e806303a46c281611af9004e0628685047609b402282790aea00c40098ebf1d5e04fc6d840319af6374c7208e4301d200c402482a70b6601c2009c0c50d061a1411d80450132002c2ba80130286369c75e817d0a7a3ac20a1c04504da08ec0fe81a301720764079813f1ada36a40a18037189642b42ca81810d9a260c3a3816d0791004e11d800b002e15d47568ea71d5236946f981fd0f4a05f405c801302a214ec0c6822282b303143418099010605940e941558a5a0414130414d876201120a1cdaf05a64002082c6830189027e082809e827714b42948974806b00d40aa81399b563b1c1b2853d1d6500d66c08e451cba00d40dc853d1ca104c6300819305f2111404d412f8492090c6e6400180020c0a076c00101d9046e00090a2822300040ac40cb800206ea02cc0010d2d015600087768087015482f4001830a07bc0888001008604bc27885070c0214bc2ba813b019604e2000c1850002050c10c815a800306140ae81ef025e00040218111026218140b583fb08361162021c04302350006021811b03de04bc02c8111028605ac34e82cb04a200040a6826f0e96065a0f7c143051607bc149828118b6141c09784f104ca06141f98603042614d2140c265030a0fcc0ab828083df0a4c132818507e607bc0ab83fd187d0a4e149814283df09940c283f3007212542488cb703dd0a4e1498265030a0fcc1fe815a852700f4145825705c50a2e021828b189209940c283f3192a0a040a882c507fa348a145c04304ca06141f98039092a12440ab84430eb21c8c1b884e71a4909961328000850312542488cb70de9010e0c2813b0272125c24a84e7132e010c394837d0e3a1cba137c3ed078d0996165812e83df13841b8412f825e07bc1328131030a0fc41fb81110002059c200426587d606120f7c185025e04ec272814300760dc438e8729132e04e2065c9971df6032a09fc04905b502960f78299002e029409f4127816a2d0207dc5cd0b7a049a04dc0fb0135016e07d805a840b03ec158409581f60252036c0fb00d9012e07d804a8397072c246406f81f601ba0f9cda11c7a400474d40138026008c0ec41eb8026008c13241d98502002204bcdb71ae501be186806f012d069e1f883f304d5060e11d8182830f205411d808705da205411d803d02ed060e14982a10b7505de043829905860c2a0b9cded02e637bc87b8dd082e705dc0b982051ad505de6ef829f1ba105ce1ad8dd082df098c18781c9061103d611580f481f70d4c1a68044811b041c17d400f801e023207ccbc505722b8a071c2eb0089033e18a8dd5006235fa066c1731575032e27386a8802b005414540bd86aa011203bc18700ed01e616787b0800b010405e81a7000a03e2032c3c504dd0116022800b016a1712022c0cf05e6033c16f804500ca0a5c194898d0d46032c33c89e70c96033436381ed1ef226fc4318f0708560c1421f89db03b23dd41e083cb02ee277a032c18300ca02ec5464065819e019416f8b7280cb060c02280cd0d8e01945ba832b019e07cc35180cb0cf22e340f68f79002e3c1c4318b83087e158c0ec82d70641019635180cb0cf2) (q (ReplayFast.packedGroup 6 0xaa405f80fb0599009e0f681df13c212144c640118b220d5403a8041021e0cbc11880bd002e0044013801d03d20a8c5d5803100560aba018c10f091604940968c110026051c4524027802e02f41aa8231065e01040088075137e271c013898d0916049409689e70026229418e843d03c9009e00b80bd06aa08c419780410022271c2c8810f00550046131832b00ee004406b402586aa0bc4118402186aa0cbc1958355017a0cbc1318276803f0d5405d832e803b2ebc1518bb8800b001407f401997962e8c5e780f11475004e51d8a4d054625f2007c0b500a1003607a8dc680170cc413b40038062000c16082c9001209dc006800f0032004c17582f304b2011413f816f01f608ac13b827f089e007c1f1842b07a2041400e800b016e009c0b9807507e610f474c8e9b0af62932005c42b003e113c13b827f04560f8c1e8801d020a073c11c800b097e00841f1806507a100861f183d108560c5c1e0803f07aa01d40fa82b703c210f41518a3a803b02b406a81ff0142073c04a8316802700640018009001a004c01881f901fe0bbc1194019801e000c004800d00260f8c17a82f100da1bb2009c23507e6004a007c00d000600241f1800f0d4e045c17980ff05de01147a28230801f0a6417a82f105da1e5c02282310ace2462006c03100060b2413b844f003e002416083e3007a0034007801905e20bb402b81768033089c353400f844e10ac02781cf03aa196428790930a560184172810d05d60bc40e480b5051a0cb2006c03100060b2401e8277089e007c1f1842b0b4a003400c800f004200741ea85ed0cb208a200ec2271f12007404282990d4d0086113827308f631a2007c01907c600c40018227059209dc004852b00c20f541788573020a003c02440198062000c16483e30032007405a8084801f0d641c2400d8b4a089c164827700120b0421583a70706098c18983d90ca6192444f879b00c20bac178832d09620642001c03107c610ac223800d0442000c10f90b1057a042c010817f031e09a4033820b00490036215800f006e069c01c8d6d049209ac136800d0da21bac21580a90afe03340748df30f820a9c0708fb0807300dc0d3826d08560fd46d8800f02ae010a01bc1a71ba60fd4725400380620b3413a82cd063200c421580a9034e00dc77c8de50a7e003c2bf809d042e092c0018dfc806f0fd47258e83006e079c2bf8ebe804b084401e852b039e17b4037802502d20b14279403187c600d417982f10831003e2c2807b1d7e0fd46fb400d8062086a005d0b50ba6168421240098016253c004400b80120b24176808d008900260048603012e16b4029824705be0bac00585cf14f2076c20c8a1516962c3c041809f0125002e00482c900a6091c175860309e201a404b803b05aa0f8c00585030a0e070c0e680448017062c07740098c0613c44ba803b0146002c00480050d06081c0df858e8013002c05182cb0582180c27880690a06141426382c512ea0b2404b803b048e08ec05c80470a4e04740e68009001e0724079810d0cf642d41f1802702e607cc07782f70072055c00681091c69011e05180448017002c04d82c90c06091c11d844f012e028c2b582cb09e201a4283850509ea0b144ba8073003e00ec2d680b50172276407e814f019e39d47718e531b6a013402384e90311002e0518603000a0bec2788975040e071c04b800b0406026c16080690a0a0b24046844f0172016a051c60309e201a428182eb0f2214da04dc6030592007c27880690a0e131c0f840978c0613c4164801f12ea025c0028d9d05f6081c0a48145033e014a04bc6030916122406c404d85d2146c1c9814a80932fdc05381b5149d00ee02480050076005c09840498076005c300804900e60f4c281809a80770b2400f82cb0582002c18082cf05321804278804904a614142e58465015e028c068802d048204342418118800f189c0d5400384da09d401d8037058e42840188dff000601846f98df51bee0e84003844b009a3782001c23b04aa085436686e10076000c04b809d1d0239c475a825e813b1de42bf8c80812f3ac426d8e6c810717d453c407b834e161203cc1ad175101b60fd844d2129019603282751f2e200c022406584020532006c4e902ae003435a405d887e17643b58237055216b419e40338066414400280dc8067014c041895b000a02342b381cd04f2002c00b805d00f20194213806d03d63c0c06d80df011e07147728e531b6a39d47678ee309ca00cc36e861880db014c7989015130202344ad8005001625d409e827704fe01ec00e8743059a0484170806c80f701e4032805d12b625d40298f31202a001409e80830ace07342138981011a012c16681a900820a24013820f0bfe0bec09580d280f301740298f31202a020c4c0808d0ace07344ad800500f225d409e807b059a0104107832480f7001400e824105c21d0a03cc07900ba014c79890150106256c0028981011a159c0e6804b00163c0c06d80bb01720834079824102a2059c166826d02161df41f1809d033601ec04b409d804e07140b98f9d0521025e0b98e370336025c856408d80960b042788567039a256c029800b000a25d404e8f03059607240e080db204a02140468119021a02e40e8404b80a6002c00b8170807f012c04a803e81eb093c1258d8481c702fc0d98f27051d) (ReplayFast.packedGroup 5 0x256c0028035014a041c10e82e112320044012800700560a22018c045001a006c0028035058e3f8c13a8f9a805715040594027804a007400680050043004c01089948007000c00c401b801a01142b3800500350096006800513c2142c5734021801a0014010829d14d607dc56a402181022a6a00fc00d2066011200ec00d000a058a00cc00d000a004c56d8aeb15da2b9c0ce8ad4802701c414e8bcb15362ebc0fb8bd0800f003400280130032279c4c6800713b9006614e81e915d6022c57286270e6100464568010802700340028acf053a26fa008d09320b50036008801d065e003405d8a9a801b004400e801f174608c41788013026e01141978527175e008403a82b3139600340ba802517a20cfc00c8481114a03dc3588628803302ac00c4025826e078c11d88f9008a0c7c05881110556044c01280e501ce030406380c317861a2482882511afd009618f861102ea04dc336805f01da096c2aa8f971785008600e8282803f007416f8230803b0b7417782ed001a0bac00e8aeb0cda2b3c01a899505362b2c1938ad5068e282406281e3026e1c04573822f20d209f425580e5021e1da43b286ff0f46016402e817514d500761758035001a0bbc150853713ca061c28e821d05ba26fc176897d02a630b410089e0801b00445a48bcd001600445e68b4905d62ba41778537181e278c0068c11091617f42668339154a09346048a4d00d6305c0af8bf71ece06fc043818705ba173c45680b301923caa006c9e300222f341758ae905de14dc607801d0632080460482ed01320b745268bab001a01ac31781a0803b00445e68b4905d62ba40c183271772096c00f801d0e11007e8068fe5154a11f4601401d93c600445e68b4905d62ba40c1832717720bbc607876d0d7e007400f8aa503ba09ea00fc33705da30246bb8a4c803b00445e68b4905d62ba40c183271772278c075827b01762a92008c3550022008400e82a3004a3044308866b003e07a411880bd068a0bc416f82f306ae004c5d580750e2e1c4409b85d902660794382811b043a2ae460b855301c611c4065817b180500961aa80110546008400e801f0462009c60182f300ea009400982df08ea2eac60b81e4804f0d540088021003a184c24582af02ea0cbc19f82a3003e09dc12d83070e761c2200fc31d063630442458aa480230d5419780bd0022149c4e340118022279c3088355003e0abc0ba831b004a004c4f18675004e08c405e834505be0bcc3c189bf00ea1c5c38881370bb21c140658fd9023500461aa801f055e05d418d80250026009c4f1832f046202f41a2833f05be0bcc3c189bf00221c5c09b80910196))) (q (ReplayFast.packedGroup 3 0x1c3419181950002207c23b83d108ba023a000c6650c1e000402a802905a1004e00687910005004603f8d271c46090c6bc400b801a001401a800b0005001e0068981000700340028035008a256c2b380170036001c29382fb0252006400f8013040600440048033067e0b1c00180f9017205e401182050ada037c0134019801a01148198013001a00140229031003a10ac01a852700420092009c00d000a02ec01a4007801a01140028035206202ec003800d008a256c00280350a4e40cc215800d000a006400980f908920a22008c0ff0019001e00680450ace00c400882a5000d00468198032800f003402285670036) (q (ReplayFast.packedGroup 2 0x2c003800d000a00d400182ed0112005c28a800905ba0bbc40183311f0601cc812844f009609b486b81bd037e070400985530aca01f415f82b5017200b4031802f000207141564001881a0bf4001800d000a00d4198880305ba0bb404483550522066c00a846d00f2066435e80110e3a1c9c1a485d90e8e) (ReplayFast.packedGroup 0 0x7800d01fe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22476 : (runProg 6 (evenMask 217) (s22476,get4 s22476 0) p22476).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 17] [30] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h22 h24 h36 h70 h82 h88 h90 h92 h100 h102 h110
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u38 := (R u102 Z1924 102)
  have u101 := (R u110 (R u102 (R u70 Z1959 70) 102) 110)
  have u104 := (R u110 (R u102 (R u70 Z1965 70) 102) 110)
  have u98 := (R u110 (R u102 (R u70 Z1968 70) 102) 110)
  have u118 := (R u110 (R u102 (R u70 Z1970 70) 102) 110)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s22476 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4034,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z794 79),Z4906,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u110 Z2169 110),(R (R Z5779 u36 36) u100 100),(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨Z3111,(R Z7136 u98 98),Z3111,Z3111⟩⟩,⟨⟨Z188,(R Z4256 u22 22),Z188,Z188⟩,⟨Z1168,(R Z5083 u22 22),Z1168,Z1168⟩,⟨(R u110 Z2386 110),(R Z6170 u82 82),(R u110 Z2386 110),(R u110 Z2386 110)⟩,⟨(R u127 Z3296 127),(R (R Z7451 u98 98) u118 118),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4548,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1454,(R Z5320 u22 22),Z1454,Z1454⟩,⟨(R u49 Z2610 49),(R Z6552 u98 98),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3578⟩,⟨⟨(R u79 Z646 79),Z4749,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1789 u36 36),Z5462,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u24 Z2878 24),(R Z6759 u82 82),(R u24 Z2878 24),(R u24 Z2878 24)⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4082 u36 36) u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z926,(R Z4949 u22 22),Z926,Z926⟩,⟨Z2236,Z5856,Z2236,Z2236⟩,⟨(R u127 Z3166 127),(R Z7172 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u70 Z276 70),(R Z4304 u22 22),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u24 Z1201 24),(R (R Z5152 u36 36) u100 100),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2454,(R (R Z6207 u82 82) u104 104),Z2454,Z2454⟩,⟨Z3359,(R (R Z7716 u104 104) u118 118),Z3359,Z3359⟩⟩,⟨⟨(R u90 Z491 90),Z4624,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1516,(R (R (R Z5353 u22 22) u36 36) u100 100),Z1516,Z1516⟩,⟨(R Z2670 u36 36),Z6584,(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3635⟩,⟨⟨(R (R Z697 u6 6) u46 46),(R Z4791 u22 22),(R (R Z697 u6 6) u46 46),(R (R Z697 u6 6) u46 46)⟩,⟨Z1978,Z5508,Z1978,Z1978⟩,⟨(R u113 Z2940 113),(R Z6837 u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3859⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4142,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z974,Z5010,Z974,Z974⟩,⟨(R Z2263 u36 36),(R Z5964 u82 82),(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨(R u63 Z3237 63),(R (R Z7248 u82 82) u98 98),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z302 15),Z4424,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u92 (R u90 Z1318 90) 92),(R Z5204 u22 22),(R u92 (R u90 Z1318 90) 92),(R u92 (R u90 Z1318 90) 92)⟩,⟨(R u113 Z2528 113),(R Z6232 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3458,(R Z7754 u98 98),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z544 79),Z4662,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1550,(R (R (R Z5375 u22 22) u36 36) u100 100),Z1550,Z1550⟩,⟨(R u49 Z2717 49),(R Z6636 u104 104),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3690⟩,⟨⟨(R u79 Z744 79),Z4836,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2083,Z5704,Z2083,Z2083⟩,⟨Z3002,Z6875,Z3002,Z3002⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4190 u22 22),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1048 u22 22),Z5052,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2312,(R Z6102 u82 82),Z2312,Z2312⟩,⟨(R u127 Z3261 127),(R Z7291 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z349,Z4486,Z349,Z349⟩,⟨(R u92 (R u90 Z1423 90) 92),(R (R Z5269 u36 36) u100 100),(R u92 (R u90 Z1423 90) 92),(R u92 (R u90 Z1423 90) 92)⟩,⟨(R u49 Z2544 49),(R Z6420 u101 101),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3517,(R Z7824 u104 104),Z3517,Z3517⟩⟩,⟨⟨(R u92 Z599 92),Z4708,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5404 u22 22),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 Z2834 127),Z6688,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3741⟩,⟨⟨(R u15 Z762 15),(R (R Z4864 u36 36) u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2135,Z5750,Z2135,Z2135⟩,⟨(R u127 Z3050 127),(R Z7058 u98 98),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4042,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4927 u36 36) u100 100),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2178,(R (R Z5783 u36 36) u100 100),Z2178,Z2178⟩,⟨(R u92 Z3117 92),(R Z7151 u101 101),(R u92 Z3117 92),(R u92 Z3117 92)⟩⟩,⟨⟨(R Z192 u100 100),(R Z4270 u22 22),(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R Z1177 u88 88),(R Z5087 u22 22),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u110 (R u102 Z2392 102) 110),(R Z6182 u82 82),(R u110 (R u102 Z2392 102) 110),(R u110 (R u102 Z2392 102) 110)⟩,⟨Z3317,(R (R Z7472 u104 104) u118 118),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4564 u36 36) u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1481,(R Z5326 u22 22),Z1481,Z1481⟩,⟨(R u113 Z2624 113),(R (R Z6562 u98 98) u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3595⟩,⟨⟨(R u79 Z657 79),Z4755,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1813 u100 100),(R (R Z5470 u36 36) u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u118 118),(R Z6769 u98 98),(R (R (R Z2908 u88 88) u104 104) u118 118),(R (R (R Z2908 u88 88) u104 104) u118 118)⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4098,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z948,Z4955,Z948,Z948⟩,⟨Z2241,Z5860,Z2241,Z2241⟩,⟨Z3184,(R Z7183 u82 82),Z3184,Z3184⟩⟩,⟨⟨(R u102 (R u70 Z283 70) 102),(R Z4312 u22 22),(R u102 (R u70 Z283 70) 102),(R u102 (R u70 Z283 70) 102)⟩,⟨Z1235,(R (R Z5156 u36 36) u100 100),Z1235,Z1235⟩,⟨(R Z2478 u46 46),(R Z6212 u82 82),(R Z2478 u46 46),(R Z2478 u46 46)⟩,⟨Z3417,(R Z7735 u98 98),Z3417,Z3417⟩⟩,⟨⟨Z500,Z4632,Z500,Z500⟩,⟨Z1529,(R Z5361 u22 22),Z1529,Z1529⟩,⟨Z2686,Z6600,Z2686,Z2686⟩,Z3642⟩,⟨⟨(R u110 (R u70 Z715 70) 110),(R Z4797 u22 22),(R u110 (R u70 Z715 70) 110),(R u110 (R u70 Z715 70) 110)⟩,⟨Z2002,(R (R Z5613 u36 36) u100 100),Z2002,Z2002⟩,⟨(R u113 Z2958 113),(R Z6842 u98 98),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4162,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z982 24),(R (R Z5016 u36 36) u100 100),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2272,Z5995,Z2272,Z2272⟩,⟨(R u127 Z3248 127),(R (R (R Z7255 u82 82) u98 98) u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z315 15),Z4442,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u92 (R u90 Z1327 90) 92),Z5210,(R u92 (R u90 Z1327 90) 92),(R u92 (R u90 Z1327 90) 92)⟩,⟨(R u113 Z2532 113),(R Z6256 u98 98),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3465,(R Z7762 u98 98),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z555 79),Z4678,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5379 u22 22) u36 36) u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2744 113),(R Z6651 u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3703⟩,⟨⟨(R u79 Z748 79),Z4847,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2107,(R (R Z5712 u36 36) u100 100),Z2107,Z2107⟩,⟨(R u90 Z3007 90),Z6882,(R u90 Z3007 90),(R u90 Z3007 90)⟩,Z3914⟩⟩,⟨⟨⟨Z152,Z4210,Z152,Z152⟩,⟨Z1057,Z5062,Z1057,Z1057⟩,⟨(R Z2318 u46 46),(R Z6130 u98 98),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u63 Z3267 63),(R Z7351 u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u24 Z372 24),Z4496,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u92 Z1429 92),(R (R Z5274 u36 36) u100 100),(R u92 Z1429 92),(R u92 Z1429 92)⟩,⟨(R u49 Z2548 49),(R Z6444 u118 118),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3545,(R (R Z7832 u104 104) u118 118),Z3545,Z3545⟩⟩,⟨⟨(R u92 Z608 92),Z4718,(R u92 Z608 92),(R u92 Z608 92)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5413 u22 22),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 Z2846 127),Z6732,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3760⟩,⟨⟨(R u15 Z766 15),Z4877,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2140,(R (R Z5764 u36 36) u100 100),Z2140,Z2140⟩,⟨(R u127 Z3063 127),Z7101,(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4052,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4940 u22 22),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2198,(R (R Z5787 u36 36) u100 100),Z2198,Z2198⟩,⟨(R u63 Z3128 63),(R (R Z7156 u104 104) u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4286 u22 22),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u24 Z1187 24),Z5100,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6196 u82 82) u98 98),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3324,(R (R Z7616 u104 104) u118 118),Z3324,Z3324⟩⟩,⟨⟨Z460,(R (R Z4574 u36 36) u100 100),Z460,Z460⟩,⟨Z1495,(R Z5344 u22 22),Z1495,Z1495⟩,⟨(R u113 Z2635 113),(R Z6567 u98 98),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3614⟩,⟨⟨Z669,Z4766,Z669,Z669⟩,⟨Z1885,Z5491,Z1885,Z1885⟩,⟨Z2912,Z6778,Z2912,Z2912⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4108,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z964,Z4963,Z964,Z964⟩,⟨Z2246,(R Z5887 u82 82),Z2246,Z2246⟩,⟨(R Z3198 u46 46),(R (R Z7200 u82 82) u118 118),(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R u70 Z287 70),(R (R Z4332 u36 36) u100 100),(R u70 Z287 70),(R u70 Z287 70)⟩,⟨(R u90 Z1262 90),Z5189,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u49 Z2511 49),(R Z6222 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3433,(R (R (R Z7741 u98 98) u101 101) u104 104),Z3433,Z3433⟩⟩,⟨⟨Z512,Z4640,Z512,Z512⟩,⟨(R u90 Z1537 90),(R Z5366 u22 22),(R u90 Z1537 90),(R u90 Z1537 90)⟩,⟨Z2695,(R Z6611 u101 101),Z2695,Z2695⟩,Z3661⟩,⟨⟨(R u15 Z731 15),Z4806,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z2027 u101 101) u104 104),Z5656,(R (R Z2027 u101 101) u104 104),(R (R Z2027 u101 101) u104 104)⟩,⟨Z2971,(R Z6847 u98 98),Z2971,Z2971⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4170,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u92 Z1004 92),Z5029,(R u92 Z1004 92),(R u92 Z1004 92)⟩,⟨Z2287,(R Z6003 u104 104),Z2287,Z2287⟩,⟨(R u127 Z3252 127),(R (R Z7267 u82 82) u101 101),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4456,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1364 u28 28),Z5243,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u113 Z2536 113),(R Z6268 u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3491,(R (R Z7780 u104 104) u118 118),Z3491,Z3491⟩⟩,⟨⟨Z565,Z4688,Z565,Z565⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5393 u22 22),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6667 u118 118),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3718⟩,⟨⟨(R u79 Z753 79),Z4853,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2115,(R (R Z5716 u36 36) u100 100),Z2115,Z2115⟩,⟨(R u90 Z3011 90),(R Z7042 u82 82),(R u90 Z3011 90),(R u90 Z3011 90)⟩,Z3976⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4224,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1074,(R Z5073 u22 22),Z1074,Z1074⟩,⟨(R u110 Z2375 110),(R Z6139 u101 101),(R u110 Z2375 110),(R u110 Z2375 110)⟩,⟨(R u63 Z3271 63),(R (R Z7360 u98 98) u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4504,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u92 (R u90 Z1434 90) 92),Z5299,(R u92 (R u90 Z1434 90) 92),(R u92 (R u90 Z1434 90) 92)⟩,⟨(R u113 Z2569 113),(R (R Z6538 u98 98) u101 101),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3553,(R Z7848 u118 118),Z3553,Z3553⟩⟩,⟨⟨(R u15 Z619 15),Z4728,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1736 u36 36),(R Z5417 u22 22),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u127 Z2852 127),Z6743,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3764⟩,⟨⟨(R u79 Z786 79),Z4886,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2150,(R (R Z5768 u36 36) u100 100),Z2150,Z2150⟩,⟨(R Z3093 u28 28),Z7127,(R Z3093 u28 28),(R Z3093 u28 28)⟩,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4064,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z888 u26 26),(R Z4945 u22 22),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2214,Z5848,Z2214,Z2214⟩,⟨(R u127 Z3162 127),(R Z7165 u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),(R Z4297 u22 22),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u24 Z1191 24),Z5134,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6202 u82 82) u101 101),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3351,(R Z7694 u98 98),Z3351,Z3351⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z4582 u36 36) u100 100),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1500,(R Z5349 u22 22),Z1500,Z1500⟩,⟨Z2656,(R Z6575 u104 104),Z2656,Z2656⟩,Z3619⟩,⟨⟨(R (R Z693 u6 6) u46 46),(R Z4786 u22 22),(R (R Z693 u6 6) u46 46),(R (R Z693 u6 6) u46 46)⟩,⟨(R Z1893 u38 38),Z5496,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2926 49),(R Z6811 u104 104),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4126 u22 22),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z969,Z4995,Z969,Z969⟩,⟨Z2254,Z5960,Z2254,Z2254⟩,⟨(R u110 Z3215 110),(R Z7243 u82 82),(R u110 Z3215 110),(R u110 Z3215 110)⟩⟩,⟨⟨(R u102 (R u70 Z292 70) 102),Z4352,(R u102 (R u70 Z292 70) 102),(R u102 (R u70 Z292 70) 102)⟩,⟨Z1273,(R Z5197 u22 22),Z1273,Z1273⟩,⟨(R u49 Z2524 49),(R (R Z6227 u82 82) u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3451,(R (R Z7749 u98 98) u104 104),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z519 15),Z4652,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1541,(R Z5370 u22 22),Z1541,Z1541⟩,⟨(R Z2699 u100 100),(R Z6628 u101 101),(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3680⟩,⟨⟨(R u15 Z737 15),Z4812,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z2040,(R (R Z5669 u36 36) u100 100),Z2040,Z2040⟩,⟨(R Z2990 u26 26),(R (R Z6867 u104 104) u118 118),(R Z2990 u26 26),(R Z2990 u26 26)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4180,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1019 u82 82) u88 88),Z5043,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R Z2292 u100 100),Z6018,(R Z2292 u100 100),(R Z2292 u100 100)⟩,⟨(R u127 Z3257 127),(R (R Z7277 u82 82) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4468,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u92 Z1375 92),Z5257,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R u113 Z2540 113),Z6292,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3498,(R (R Z7800 u101 101) u104 104),Z3498,Z3498⟩⟩,⟨⟨(R Z586 u28 28),Z4698,(R Z586 u28 28),(R Z586 u28 28)⟩,⟨(R u92 Z1645 92),(R Z5399 u22 22),(R u92 Z1645 92),(R u92 Z1645 92)⟩,⟨(R u63 Z2820 63),Z6672,(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3729⟩,⟨⟨Z758,(R (R Z4860 u36 36) u100 100),Z758,Z758⟩,⟨Z2130,Z5739,Z2130,Z2130⟩,⟨(R u63 Z3025 63),(R Z7050 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z3986 u22 22)⟩⟩,⟨⟨⟨Z173,Z4240,Z173,Z173⟩,⟨Z1129,(R (R (R Z5078 u22 22) u36 36) u100 100),Z1129,Z1129⟩,⟨(R u110 Z2381 110),Z6152,(R u110 Z2381 110),(R u110 Z2381 110)⟩,⟨(R u127 Z3292 127),(R Z7382 u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4515 u36 36) u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u92 Z1438 92),(R Z5315 u22 22),(R u92 Z1438 92),(R u92 Z1438 92)⟩,⟨(R u49 Z2596 49),(R (R Z6543 u98 98) u104 104),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3560⟩,⟨⟨(R u15 Z632 15),Z4736,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1783,(R (R Z5454 u36 36) u100 100),Z1783,Z1783⟩,⟨Z2871,(R Z6753 u82 82),Z2871,Z2871⟩,Z3794⟩,⟨⟨(R u79 Z790 79),Z4898,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u110 Z2163 110),(R (R Z5772 u36 36) u100 100),(R u110 Z2163 110),(R u110 Z2163 110)⟩,⟨(R Z3097 u28 28),(R Z7131 u98 98),(R Z3097 u28 28),(R Z3097 u28 28)⟩,Z4026⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4036,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z810,Z4910,Z810,Z810⟩,⟨Z2172,(R (R Z5780 u36 36) u100 100),Z2172,Z2172⟩,⟨(R u92 Z3112 92),Z7139,(R u92 Z3112 92),(R u92 Z3112 92)⟩⟩,⟨⟨(R Z189 u100 100),(R Z4262 u22 22),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1171,(R Z5084 u22 22),Z1171,Z1171⟩,⟨(R u110 (R u102 Z2388 102) 110),(R Z6172 u82 82),(R u110 (R u102 Z2388 102) 110),(R u110 (R u102 Z2388 102) 110)⟩,⟨(R u127 Z3298 127),(R Z7452 u98 98),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4550,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1466,(R Z5323 u22 22),Z1466,Z1466⟩,⟨(R u113 Z2621 113),(R Z6558 u98 98),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3579⟩,⟨⟨(R u79 Z647 79),Z4750,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1808,(R (R Z5466 u36 36) u100 100),Z1808,Z1808⟩,⟨Z2880,(R Z6761 u82 82),Z2880,Z2880⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4084 u36 36) u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z935,(R Z4950 u22 22),Z935,Z935⟩,⟨Z2237,Z5857,Z2237,Z2237⟩,⟨Z3175,(R Z7177 u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u102 (R u70 Z277 70) 102),(R Z4306 u22 22),(R u102 (R u70 Z277 70) 102),(R u102 (R u70 Z277 70) 102)⟩,⟨(R u24 Z1202 24),(R (R Z5153 u36 36) u100 100),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R Z2475 u46 46),(R (R Z6208 u82 82) u104 104),(R Z2475 u46 46),(R Z2475 u46 46)⟩,⟨Z3395,Z7722,Z3395,Z3395⟩⟩,⟨⟨(R u90 Z495 90),Z4626,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R (R Z1521 u22 22) u26 26),(R Z5356 u22 22),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R Z2671 u36 36),Z6591,(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3637⟩,⟨⟨(R u70 Z702 70),(R Z4792 u22 22),(R u70 Z702 70),(R u70 Z702 70)⟩,⟨Z1989,(R (R Z5598 u36 36) u100 100),Z1989,Z1989⟩,⟨(R u113 Z2943 113),Z6838,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3860⟩⟩,⟨⟨⟨Z88,Z4144,Z88,Z88⟩,⟨(R u24 Z976 24),(R (R Z5013 u36 36) u100 100),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R Z2264 u36 36),Z5968,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R u63 Z3239 63),(R (R (R Z7250 u82 82) u98 98) u104 104),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4432 u36 36) u100 100),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u90 Z1320 90),(R Z5205 u22 22),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u113 Z2529 113),Z6244,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3460,(R Z7758 u98 98),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z545 79),Z4664,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1553,(R (R (R Z5376 u22 22) u36 36) u100 100),Z1553,Z1553⟩,⟨(R u49 Z2719 49),(R Z6643 u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3691⟩,⟨⟨(R u79 Z745 79),Z4837,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2084,(R (R Z5709 u36 36) u100 100),Z2084,Z2084⟩,⟨(R u90 Z3004 90),(R Z6876 u118 118),(R u90 Z3004 90),(R u90 Z3004 90)⟩,Z3885⟩⟩,⟨⟨⟨Z139,(R Z4191 u22 22),Z139,Z139⟩,⟨Z1051,Z5054,Z1051,Z1051⟩,⟨Z2313,(R Z6103 u82 82),Z2313,Z2313⟩,⟨(R u127 Z3263 127),(R (R Z7292 u82 82) u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z353,Z4488,Z353,Z353⟩,⟨(R u92 (R u90 Z1424 90) 92),(R (R Z5270 u36 36) u100 100),(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,⟨(R u49 Z2545 49),(R Z6424 u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3521,(R (R Z7825 u104 104) u118 118),Z3521,Z3521⟩⟩,⟨⟨(R u92 Z605 92),Z4710,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5406 u22 22),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 Z2837 127),(R Z6703 u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3756⟩,⟨⟨(R u15 Z763 15),(R (R Z4865 u36 36) u100 100),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2136,(R (R Z5761 u36 36) u100 100),Z2136,Z2136⟩,⟨(R u127 Z3056 127),Z7067,(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4000⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4044,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4933,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2186 u98 98),(R (R Z5784 u36 36) u100 100),(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z3118,(R Z7152 u104 104),Z3118,Z3118⟩⟩,⟨⟨(R Z193 u100 100),(R Z4272 u22 22),(R Z193 u100 100),(R Z193 u100 100)⟩,⟨(R Z1179 u88 88),Z5090,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u110 (R u102 Z2394 102) 110),(R Z6184 u82 82),(R u110 (R u102 Z2394 102) 110),(R u110 (R u102 Z2394 102) 110)⟩,⟨Z3318,(R Z7473 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4568 u36 36) u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1482,(R Z5340 u22 22),Z1482,Z1482⟩,⟨(R u113 Z2632 113),(R (R Z6563 u98 98) u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3596⟩,⟨⟨(R u79 Z658 79),Z4757,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1814 u100 100),(R (R Z5471 u36 36) u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R (R Z2909 u88 88) u104 104) u118 118),(R Z6772 u104 104),(R (R (R Z2909 u88 88) u104 104) u118 118),(R (R (R Z2909 u88 88) u104 104) u118 118)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4100,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z949,(R (R Z4956 u36 36) u100 100),Z949,Z949⟩,⟨Z2242,Z5869,Z2242,Z2242⟩,⟨Z3188,(R Z7185 u82 82),Z3188,Z3188⟩⟩,⟨⟨(R u70 Z284 70),Z4320,(R u70 Z284 70),(R u70 Z284 70)⟩,⟨Z1247,Z5178,Z1247,Z1247⟩,⟨Z2479,(R Z6214 u82 82),Z2479,Z2479⟩,⟨Z3418,(R Z7736 u98 98),Z3418,Z3418⟩⟩,⟨⟨(R u90 Z501 90),Z4634,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u90 Z1531 90),(R Z5362 u22 22),(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨Z2688,(R (R Z6603 u101 101) u104 104),Z2688,Z2688⟩,Z3644⟩,⟨⟨(R u15 Z726 15),(R Z4798 u22 22),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2022,(R (R Z5614 u36 36) u100 100),Z2022,Z2022⟩,⟨Z2961,(R Z6843 u98 98),Z2961,Z2961⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4164,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z983 24),(R (R Z5017 u36 36) u100 100),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2274,Z5996,Z2274,Z2274⟩,⟨(R u127 Z3249 127),(R (R Z7256 u82 82) u98 98),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z318 15),Z4444,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u92 (R u90 Z1330 90) 92),(R (R Z5212 u36 36) u100 100),(R u92 (R u90 Z1330 90) 92),(R u92 (R u90 Z1330 90) 92)⟩,⟨(R u113 Z2533 113),Z6260,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3467,(R (R Z7766 u98 98) u118 118),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z556 79),Z4680,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5380 u22 22) u36 36) u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2755,(R Z6652 u104 104),Z2755,Z2755⟩,Z3704⟩,⟨⟨(R u79 Z750 79),(R (R Z4849 u36 36) u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2110,(R (R Z5713 u36 36) u100 100),Z2110,Z2110⟩,⟨Z3008,(R Z6883 u118 118),Z3008,Z3008⟩,Z3946⟩⟩,⟨⟨⟨Z158,(R (R Z4213 u36 36) u100 100),Z158,Z158⟩,⟨Z1058,(R (R Z5063 u36 36) u100 100),Z1058,Z1058⟩,⟨(R Z2319 u46 46),(R Z6132 u98 98),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u63 Z3268 63),Z7352,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u24 Z373 24),Z4498,(R u24 Z373 24),(R u24 Z373 24)⟩,⟨(R u92 (R u90 Z1431 90) 92),(R (R Z5275 u36 36) u100 100),(R u92 (R u90 Z1431 90) 92),(R u92 (R u90 Z1431 90) 92)⟩,⟨(R u49 Z2549 49),Z6448,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3547,Z7836,Z3547,Z3547⟩⟩,⟨⟨(R u92 Z611 92),Z4720,(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5414 u22 22),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u127 Z2847 127),Z6737,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3761⟩,⟨⟨(R u15 Z767 15),Z4879,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2144,(R (R Z5765 u36 36) u100 100),Z2144,Z2144⟩,⟨Z3071,Z7106,Z3071,Z3071⟩,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4056,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z885 u22 22) u26 26),(R Z4941 u22 22),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z2204,(R (R Z5788 u36 36) u100 100),Z2204,Z2204⟩,⟨(R u63 Z3140 63),(R Z7157 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u1 Z212 1),(R Z4288 u22 22),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u24 Z1188 24),(R (R Z5117 u36 36) u100 100),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6198 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3325,(R Z7617 u104 104),Z3325,Z3325⟩⟩,⟨⟨Z470,(R (R Z4576 u36 36) u100 100),Z470,Z470⟩,⟨Z1496,(R Z5345 u22 22),Z1496,Z1496⟩,⟨(R u113 Z2636 113),(R Z6568 u98 98),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3615⟩,⟨⟨Z671,(R Z4768 u22 22),Z671,Z671⟩,⟨Z1886,Z5492,Z1886,Z1886⟩,⟨(R u49 Z2917 49),(R Z6786 u104 104),(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3832⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4112,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z965,Z4964,Z965,Z965⟩,⟨Z2248,Z5930,Z2248,Z2248⟩,⟨(R Z3200 u46 46),(R (R Z7225 u82 82) u118 118),(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R u102 (R u70 Z288 70) 102),Z4340,(R u102 (R u70 Z288 70) 102),(R u102 (R u70 Z288 70) 102)⟩,⟨(R u90 Z1265 90),(R Z5193 u22 22),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u49 Z2514 49),(R Z6223 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3434,(R (R Z7743 u98 98) u101 101),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z513 15),Z4644,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u90 Z1538 90),(R Z5367 u22 22),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R Z2696 u100 100),(R Z6612 u101 101),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3663⟩,⟨⟨(R u15 Z732 15),Z4807,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z2028 u104 104),Z5659,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2976,(R Z6858 u101 101),Z2976,Z2976⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4172,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u92 Z1005 92),Z5036,(R u92 Z1005 92),(R u92 Z1005 92)⟩,⟨(R Z2289 u100 100),(R Z6004 u104 104),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R u127 Z3253 127),(R (R Z7273 u82 82) u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z334 79),Z4460,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1366 u28 28),Z5247,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u113 Z2537 113),Z6272,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3493,(R Z7781 u104 104),Z3493,Z3493⟩⟩,⟨⟨Z567,Z4690,Z567,Z567⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5394 u22 22),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2806,(R Z6668 u118 118),Z2806,Z2806⟩,Z3719⟩,⟨⟨(R u79 Z754 79),Z4855,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2121,Z5735,Z2121,Z2121⟩,⟨Z3012,(R (R Z7043 u82 82) u98 98),Z3012,Z3012⟩,Z3978⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4232,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1075,(R Z5075 u22 22),Z1075,Z1075⟩,⟨(R u110 (R u102 Z2376 102) 110),(R Z6143 u104 104),(R u110 (R u102 Z2376 102) 110),(R u110 (R u102 Z2376 102) 110)⟩,⟨(R u63 Z3272 63),Z7365,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z406,Z4510,Z406,Z406⟩,⟨(R u92 (R u90 Z1435 90) 92),Z5307,(R u92 (R u90 Z1435 90) 92),(R u92 (R u90 Z1435 90) 92)⟩,⟨(R (R (R Z2593 u82 82) u98 98) u118 118),(R (R Z6539 u98 98) u101 101),(R (R (R Z2593 u82 82) u98 98) u118 118),(R (R (R Z2593 u82 82) u98 98) u118 118)⟩,Z3555⟩,⟨⟨(R u15 Z620 15),Z4732,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R Z1737 u38 38),(R (R Z5433 u36 36) u100 100),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2855,Z6745,Z2855,Z2855⟩,Z3765⟩,⟨⟨(R u79 Z787 79),Z4887,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2151,(R (R Z5769 u36 36) u100 100),Z2151,Z2151⟩,⟨(R Z3094 u28 28),(R Z7128 u98 98),(R Z3094 u28 28),(R Z3094 u28 28)⟩,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4072,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z4946 u22 22),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2217,Z5850,Z2217,Z2217⟩,⟨(R u127 Z3163 127),Z7166,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R Z4298 u22 22),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u24 Z1192 24),(R (R Z5138 u36 36) u100 100),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6203 u82 82) u101 101),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3352,(R (R Z7695 u98 98) u118 118),Z3352,Z3352⟩⟩,⟨⟨(R Z484 u26 26),(R (R Z4584 u36 36) u100 100),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1503,(R Z5350 u22 22),Z1503,Z1503⟩,⟨Z2658,(R Z6576 u104 104),Z2658,Z2658⟩,Z3620⟩,⟨⟨(R Z694 u46 46),(R Z4787 u22 22),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R Z1894 u38 38),Z5503,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2929 49),(R Z6829 u98 98),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3848⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4128 u22 22),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z970,(R (R Z5002 u36 36) u100 100),Z970,Z970⟩,⟨Z2255,(R Z5961 u82 82),Z2255,Z2255⟩,⟨(R Z3225 u118 118),(R Z7245 u82 82),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u102 (R u70 Z293 70) 102),Z4360,(R u102 (R u70 Z293 70) 102),(R u102 (R u70 Z293 70) 102)⟩,⟨Z1287,(R (R (R Z5198 u22 22) u36 36) u100 100),Z1287,Z1287⟩,⟨(R u113 Z2525 113),(R (R Z6228 u82 82) u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3452,(R (R Z7751 u98 98) u104 104),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z531 15),Z4654,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1542,(R Z5371 u22 22),Z1542,Z1542⟩,⟨Z2700,(R Z6631 u104 104),Z2700,Z2700⟩,Z3684⟩,⟨⟨(R u15 Z741 15),Z4826,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2050,(R (R Z5671 u36 36) u100 100),Z2050,Z2050⟩,⟨(R u90 Z2995 90),(R Z6868 u104 104),(R u90 Z2995 90),(R u90 Z2995 90)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4184,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1023,Z5044,Z1023,Z1023⟩,⟨(R Z2293 u100 100),Z6019,(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨(R u127 Z3258 127),(R Z7284 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4476 u36 36) u100 100),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1393,(R (R Z5258 u36 36) u100 100),Z1393,Z1393⟩,⟨Z2541,(R Z6310 u98 98),Z2541,Z2541⟩,⟨Z3500,(R (R Z7802 u101 101) u104 104),Z3500,Z3500⟩⟩,⟨⟨(R Z588 u28 28),Z4700,(R Z588 u28 28),(R Z588 u28 28)⟩,⟨(R Z1656 u88 88),(R Z5400 u22 22),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u63 Z2821 63),Z6679,(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3733⟩,⟨⟨(R u15 Z759 15),(R (R Z4861 u36 36) u100 100),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2131,Z5740,Z2131,Z2131⟩,⟨(R u63 Z3037 63),(R (R Z7051 u82 82) u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z3987 u22 22)⟩⟩,⟨⟨⟨Z178,Z4244,Z178,Z178⟩,⟨(R u24 Z1130 24),(R Z5080 u22 22),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R u110 (R u102 Z2382 102) 110),(R Z6163 u118 118),(R u110 (R u102 Z2382 102) 110),(R u110 (R u102 Z2382 102) 110)⟩,⟨(R u127 Z3293 127),Z7439,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4516 u36 36) u100 100),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u92 Z1445 92),(R Z5316 u22 22),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u49 Z2597 49),(R (R Z6544 u98 98) u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3561⟩,⟨⟨(R u15 Z634 15),Z4740,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1786 u36 36),Z5457,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u24 Z2872 24),(R (R Z6754 u82 82) u98 98),(R u24 Z2872 24),(R u24 Z2872 24)⟩,Z3799⟩,⟨⟨(R u79 Z791 79),Z4901,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2165,(R (R Z5774 u36 36) u100 100),Z2165,Z2165⟩,⟨(R u92 Z3106 92),(R Z7132 u98 98),(R u92 Z3106 92),(R u92 Z3106 92)⟩,Z4028⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4038,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4917,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u110 Z2174 110),(R (R Z5781 u36 36) u100 100),(R u110 Z2174 110),(R u110 Z2174 110)⟩,⟨(R u92 Z3113 92),Z7144,(R u92 Z3113 92),(R u92 Z3113 92)⟩⟩,⟨⟨(R Z190 u100 100),(R Z4264 u22 22),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1174,(R Z5085 u22 22),Z1174,Z1174⟩,⟨(R u110 (R u102 Z2389 102) 110),(R Z6174 u82 82),(R u110 (R u102 Z2389 102) 110),(R u110 (R u102 Z2389 102) 110)⟩,⟨(R u127 Z3299 127),(R Z7469 u104 104),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4557 u36 36) u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1470,(R Z5324 u22 22),Z1470,Z1470⟩,⟨(R u113 Z2622 113),(R Z6559 u98 98),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3589⟩,⟨⟨(R u79 Z648 79),(R Z4752 u22 22),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1809,(R (R Z5467 u36 36) u100 100),Z1809,Z1809⟩,⟨(R (R Z2906 u104 104) u118 118),(R (R Z6762 u82 82) u118 118),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4092,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z938,(R Z4951 u22 22),Z938,Z938⟩,⟨Z2238,Z5858,Z2238,Z2238⟩,⟨Z3177,(R (R Z7178 u82 82) u98 98),Z3177,Z3177⟩⟩,⟨⟨(R u70 Z281 70),(R Z4308 u22 22),(R u70 Z281 70),(R u70 Z281 70)⟩,⟨(R u24 (R Z1203 u22 22) 24),(R (R Z5154 u36 36) u100 100),(R u24 (R Z1203 u22 22) 24),(R u24 (R Z1203 u22 22) 24)⟩,⟨(R Z2476 u46 46),(R Z6210 u82 82),(R Z2476 u46 46),(R Z2476 u46 46)⟩,⟨Z3412,(R Z7725 u118 118),Z3412,Z3412⟩⟩,⟨⟨(R u90 Z497 90),Z4628,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u90 Z1527 90),(R Z5359 u22 22),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2680,(R Z6595 u118 118),Z2680,Z2680⟩,Z3639⟩,⟨⟨(R u70 Z705 70),(R Z4795 u22 22),(R u70 Z705 70),(R u70 Z705 70)⟩,⟨Z1998,Z5606,Z1998,Z1998⟩,⟨(R u113 Z2946 113),(R Z6839 u98 98),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4152 u36 36) u100 100),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 Z977 24),(R (R Z5014 u36 36) u100 100),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2269,(R Z5990 u98 98),Z2269,Z2269⟩,⟨(R u63 Z3242 63),(R (R Z7252 u82 82) u98 98),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z308 15),Z4438,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u90 Z1324 90),(R Z5206 u22 22),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u113 Z2530 113),Z6252,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3462,(R Z7760 u98 98),Z3462,Z3462⟩⟩,⟨⟨(R u79 Z550 79),Z4668,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5377 u22 22) u36 36) u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2724,(R (R Z6647 u104 104) u118 118),Z2724,Z2724⟩,Z3694⟩,⟨⟨(R u79 Z746 79),Z4838,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2104,(R (R Z5710 u36 36) u100 100),Z2104,Z2104⟩,⟨Z3005,Z6877,Z3005,Z3005⟩,Z3886⟩⟩,⟨⟨⟨Z141,(R Z4192 u22 22),Z141,Z141⟩,⟨Z1052,(R Z5057 u22 22),Z1052,Z1052⟩,⟨Z2315,(R Z6104 u82 82),Z2315,Z2315⟩,⟨(R u63 Z3265 63),(R Z7346 u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u24 Z359 24),Z4490,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u92 Z1425 92),(R (R Z5271 u36 36) u100 100),(R u92 Z1425 92),(R u92 Z1425 92)⟩,⟨(R u49 Z2546 49),Z6428,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3524,(R Z7826 u104 104),Z3524,Z3524⟩⟩,⟨⟨Z606,Z4712,Z606,Z606⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5408 u22 22),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 Z2840 127),(R Z6712 u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3758⟩,⟨⟨(R u15 Z764 15),(R (R Z4866 u36 36) u100 100),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2138,(R (R Z5762 u36 36) u100 100),Z2138,Z2138⟩,⟨(R u127 Z3061 127),(R Z7072 u98 98),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4046,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4937 u22 22),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2189,(R (R Z5785 u36 36) u100 100),Z2189,Z2189⟩,⟨(R u63 Z3126 63),(R Z7153 u104 104),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z194,(R (R (R Z4274 u22 22) u36 36) u100 100),Z194,Z194⟩,⟨(R Z1180 u88 88),(R (R Z5092 u36 36) u100 100),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u110 Z2397 110),(R Z6190 u82 82),(R u110 Z2397 110),(R u110 Z2397 110)⟩,⟨Z3320,Z7478,Z3320,Z3320⟩⟩,⟨⟨Z455,(R (R Z4570 u36 36) u100 100),Z455,Z455⟩,⟨Z1490,(R Z5341 u22 22),Z1490,Z1490⟩,⟨(R u113 Z2633 113),(R (R Z6564 u98 98) u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3604⟩,⟨⟨(R u79 Z659 79),(R (R Z4758 u36 36) u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1815 u100 100),(R (R Z5472 u36 36) u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2910 u88 88) u104 104),Z6774,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4104,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z950,Z4959,Z950,Z950⟩,⟨Z2243,Z5874,Z2243,Z2243⟩,⟨Z3190,(R (R Z7186 u82 82) u118 118),Z3190,Z3190⟩⟩,⟨⟨(R u70 Z285 70),Z4328,(R u70 Z285 70),(R u70 Z285 70)⟩,⟨(R Z1259 u26 26),Z5179,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2505 u104 104),(R Z6215 u82 82),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3420,(R (R Z7739 u98 98) u118 118),Z3420,Z3420⟩⟩,⟨⟨(R u90 Z504 90),Z4636,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u90 Z1532 90),(R (R (R Z5363 u22 22) u36 36) u100 100),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2691,(R Z6607 u101 101),Z2691,Z2691⟩,Z3645⟩,⟨⟨(R u15 Z727 15),Z4802,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R Z2024 u101 101) u104 104),(R (R Z5616 u36 36) u100 100),(R (R Z2024 u101 101) u104 104),(R (R Z2024 u101 101) u104 104)⟩,⟨Z2965,(R Z6845 u98 98),Z2965,Z2965⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4166,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z986,(R (R Z5018 u36 36) u100 100),Z986,Z986⟩,⟨Z2275,(R Z5999 u101 101),Z2275,Z2275⟩,⟨(R u127 Z3250 127),(R Z7260 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4448,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 (R Z1339 u82 82) 90),Z5218,(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨(R u113 Z2534 113),(R Z6264 u101 101),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3488,(R (R Z7768 u98 98) u118 118),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z557 79),Z4682,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z5381 u22 22) u36 36) u100 100),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2764,Z6656,Z2764,Z2764⟩,Z3706⟩,⟨⟨(R u79 Z751 79),Z4851,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2112,(R (R Z5714 u36 36) u100 100),Z2112,Z2112⟩,⟨(R u90 Z3009 90),(R Z7037 u82 82),(R u90 Z3009 90),(R u90 Z3009 90)⟩,Z3951⟩⟩,⟨⟨⟨Z162,(R (R Z4214 u36 36) u100 100),Z162,Z162⟩,⟨Z1063,Z5069,Z1063,Z1063⟩,⟨(R u110 Z2327 110),Z6135,(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨(R u63 Z3269 63),(R (R Z7355 u98 98) u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z375 u6 6),Z4500,(R Z375 u6 6),(R Z375 u6 6)⟩,⟨(R u92 (R u90 Z1432 90) 92),(R (R Z5276 u36 36) u100 100),(R u92 (R u90 Z1432 90) 92),(R u92 (R u90 Z1432 90) 92)⟩,⟨(R u49 Z2550 49),(R Z6534 u98 98),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3550,(R Z7842 u118 118),Z3550,Z3550⟩⟩,⟨⟨Z613,Z4724,Z613,Z613⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5415 u22 22),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u127 Z2849 127),(R Z6738 u98 98),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3762⟩,⟨⟨(R u15 Z768 15),Z4881,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2145,(R (R Z5766 u36 36) u100 100),Z2145,Z2145⟩,⟨Z3074,(R Z7118 u98 98),Z3074,Z3074⟩,(R (R Z4010 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4058 u22 22),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z886 u22 22) u26 26),(R (R (R Z4942 u22 22) u36 36) u100 100),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z2209,Z5839,Z2209,Z2209⟩,⟨(R u127 Z3152 127),Z7158,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4292 u22 22),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u24 Z1189 24),(R (R Z5128 u36 36) u100 100),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6199 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3326,Z7622,Z3326,Z3326⟩⟩,⟨⟨Z472,(R (R Z4578 u36 36) u100 100),Z472,Z472⟩,⟨Z1497,(R Z5346 u22 22),Z1497,Z1497⟩,⟨Z2647,(R Z6571 u101 101),Z2647,Z2647⟩,Z3616⟩,⟨⟨Z677,(R (R Z4774 u36 36) u100 100),Z677,Z677⟩,⟨Z1887,Z5493,Z1887,Z1887⟩,⟨(R u49 Z2920 49),Z6788,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3842⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4120,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z966,Z4965,Z966,Z966⟩,⟨Z2249,Z5934,Z2249,Z2249⟩,⟨(R Z3201 u46 46),(R (R Z7238 u82 82) u98 98),(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R u102 (R u70 Z289 70) 102),Z4344,(R u102 (R u70 Z289 70) 102),(R u102 (R u70 Z289 70) 102)⟩,⟨(R u90 Z1267 90),(R Z5195 u22 22),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u49 Z2515 49),(R Z6224 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3437,(R (R (R Z7746 u98 98) u101 101) u118 118),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z517 15),Z4648,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u90 Z1539 90),(R Z5368 u22 22),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R Z2697 u100 100),(R Z6619 u101 101),(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3665⟩,⟨⟨(R u15 Z734 15),Z4809,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z2038,(R (R Z5667 u36 36) u100 100),Z2038,Z2038⟩,⟨Z2977,(R Z6864 u104 104),Z2977,Z2977⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4174,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1006,Z5037,Z1006,Z1006⟩,⟨(R Z2290 u100 100),Z6008,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨(R u127 Z3254 127),(R (R Z7275 u82 82) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4464,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u92 Z1369 92),(R (R Z5248 u36 36) u100 100),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R u113 Z2538 113),Z6276,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3495,Z7786,Z3495,Z3495⟩⟩,⟨⟨Z576,Z4692,Z576,Z576⟩,⟨Z1606,(R Z5395 u22 22),Z1606,Z1606⟩,⟨(R u63 Z2814 63),Z6669,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3722⟩,⟨⟨(R u79 Z755 79),Z4857,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2122,Z5736,Z2122,Z2122⟩,⟨Z3018,(R (R Z7046 u82 82) u104 104),Z3018,Z3018⟩,Z3980⟩⟩,⟨⟨⟨(R Z167 u36 36),Z4236,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R u70 Z1110 70),(R Z5076 u22 22),(R u70 Z1110 70),(R u70 Z1110 70)⟩,⟨(R u110 Z2377 110),(R Z6144 u104 104),(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨(R u63 Z3273 63),(R Z7378 u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u1 Z411 1),Z4512,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u92 (R u90 Z1436 90) 92),Z5308,(R u92 (R u90 Z1436 90) 92),(R u92 (R u90 Z1436 90) 92)⟩,⟨Z2594,(R (R Z6540 u98 98) u101 101),Z2594,Z2594⟩,Z3557⟩,⟨⟨(R u15 Z621 15),Z4733,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1765,(R (R Z5444 u36 36) u100 100),Z1765,Z1765⟩,⟨Z2859,(R Z6748 u82 82),Z2859,Z2859⟩,Z3769⟩,⟨⟨(R u79 Z788 79),Z4891,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2152,(R (R Z5770 u36 36) u100 100),Z2152,Z2152⟩,⟨(R Z3095 u28 28),(R (R Z7129 u98 98) u101 101),(R Z3095 u28 28),(R Z3095 u28 28)⟩,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4076,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z917,(R Z4947 u22 22),Z917,Z917⟩,⟨Z2223,Z5853,Z2223,Z2223⟩,⟨(R u127 Z3164 127),(R Z7170 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4299 u22 22),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u24 Z1199 24),Z5144,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6204 u82 82) u101 101),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3355,(R Z7696 u98 98),Z3355,Z3355⟩⟩,⟨⟨(R u90 Z488 90),(R (R Z4588 u36 36) u100 100),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1504,(R Z5351 u22 22),Z1504,Z1504⟩,⟨Z2665,Z6579,Z2665,Z2665⟩,Z3632⟩,⟨⟨(R (R Z695 u6 6) u46 46),(R Z4788 u22 22),(R (R Z695 u6 6) u46 46),(R (R Z695 u6 6) u46 46)⟩,⟨(R Z1896 u38 38),Z5504,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2930 49),(R Z6832 u104 104),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3854⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4138,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u24 Z971 24),Z5008,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2258,(R Z5962 u82 82),Z2258,Z2258⟩,⟨(R u63 Z3233 63),(R (R Z7246 u82 82) u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u70 Z294 70),Z4364,(R u70 Z294 70),(R u70 Z294 70)⟩,⟨(R u92 (R u90 Z1315 90) 92),(R Z5200 u22 22),(R u92 (R u90 Z1315 90) 92),(R u92 (R u90 Z1315 90) 92)⟩,⟨(R u113 Z2526 113),(R Z6230 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3454,(R (R (R Z7752 u98 98) u104 104) u118 118),Z3454,Z3454⟩⟩,⟨⟨(R u79 Z539 79),Z4656,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u90 Z1543 90),(R Z5372 u22 22),(R u90 Z1543 90),(R u90 Z1543 90)⟩,⟨(R u49 Z2706 49),(R Z6632 u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3686⟩,⟨⟨(R u79 Z742 79),Z4827,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z2051 u36 36) u38 38),Z5693,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u90 Z2998 90),(R Z6872 u118 118),(R u90 Z2998 90),(R u90 Z2998 90)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4186,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1045 u22 22),Z5045,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R Z2294 u100 100),(R Z6023 u118 118),(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨(R u127 Z3259 127),(R (R Z7285 u82 82) u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4482,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u92 (R u90 Z1421 90) 92),Z5264,(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,⟨(R u49 Z2542 49),(R Z6412 u98 98),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3503,(R Z7807 u101 101),Z3503,Z3503⟩⟩,⟨⟨(R Z590 u28 28),Z4704,(R Z590 u28 28),(R Z590 u28 28)⟩,⟨Z1659,(R Z5401 u22 22),Z1659,Z1659⟩,⟨(R u63 Z2823 63),(R Z6683 u118 118),(R u63 Z2823 63),(R u63 Z2823 63)⟩,Z3735⟩,⟨⟨(R u15 Z760 15),(R (R Z4862 u36 36) u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2133,Z5747,Z2133,Z2133⟩,⟨(R u127 Z3045 127),(R Z7052 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z3988 u22 22)⟩⟩,⟨⟨⟨Z179,Z4248,Z179,Z179⟩,⟨Z1148,(R Z5081 u22 22),Z1148,Z1148⟩,⟨(R u110 (R u102 Z2383 102) 110),Z6166,(R u110 (R u102 Z2383 102) 110),(R u110 (R u102 Z2383 102) 110)⟩,⟨(R u127 Z3294 127),(R (R Z7445 u98 98) u101 101),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4538,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1447,(R (R (R Z5317 u22 22) u36 36) u100 100),Z1447,Z1447⟩,⟨(R u49 Z2598 49),(R Z6548 u98 98),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3572⟩,⟨⟨Z643,(R (R Z4741 u36 36) u100 100),Z643,Z643⟩,⟨(R Z1787 u36 36),Z5458,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u24 Z2874 24),(R (R Z6756 u82 82) u101 101),(R u24 Z2874 24),(R u24 Z2874 24)⟩,Z3800⟩,⟨⟨(R u79 Z792 79),Z4903,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2166,(R (R Z5775 u36 36) u100 100),Z2166,Z2166⟩,⟨Z3109,(R Z7134 u98 98),Z3109,Z3109⟩,Z4030⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4040,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4921 u22 22),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u110 Z2175 110),(R (R Z5782 u36 36) u100 100),(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨(R u92 Z3115 92),(R Z7146 u101 101),(R u92 Z3115 92),(R u92 Z3115 92)⟩⟩,⟨⟨(R Z191 u100 100),(R Z4268 u22 22),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R Z1176 u88 88),(R Z5086 u22 22),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u110 (R u102 Z2391 102) 110),(R Z6176 u82 82),(R u110 (R u102 Z2391 102) 110),(R u110 (R u102 Z2391 102) 110)⟩,⟨(R u127 Z3300 127),(R Z7471 u104 104),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4560 u36 36) u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1471,(R Z5325 u22 22),Z1471,Z1471⟩,⟨(R u113 Z2623 113),(R Z6560 u98 98),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3593⟩,⟨⟨(R u79 Z656 79),Z4753,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1812 u100 100),(R (R Z5469 u36 36) u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R (R Z2907 u88 88) u118 118),(R Z6763 u82 82),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4096,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z940,Z4954,Z940,Z940⟩,⟨Z2240,Z5859,Z2240,Z2240⟩,⟨Z3182,(R (R Z7181 u82 82) u104 104),Z3182,Z3182⟩⟩,⟨⟨(R u102 (R u70 Z282 70) 102),(R Z4310 u22 22),(R u102 (R u70 Z282 70) 102),(R u102 (R u70 Z282 70) 102)⟩,⟨(R u24 (R Z1205 u22 22) 24),(R (R Z5155 u36 36) u100 100),(R u24 (R Z1205 u22 22) 24),(R u24 (R Z1205 u22 22) 24)⟩,⟨(R Z2477 u46 46),(R Z6211 u82 82),(R Z2477 u46 46),(R Z2477 u46 46)⟩,⟨Z3413,(R (R Z7734 u98 98) u104 104),Z3413,Z3413⟩⟩,⟨⟨(R u90 Z499 90),Z4630,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1528,(R Z5360 u22 22),Z1528,Z1528⟩,⟨Z2684,(R Z6596 u118 118),Z2684,Z2684⟩,Z3641⟩,⟨⟨(R u70 Z708 70),(R Z4796 u22 22),(R u70 Z708 70),(R u70 Z708 70)⟩,⟨Z2001,(R (R Z5609 u36 36) u100 100),Z2001,Z2001⟩,⟨(R u113 Z2947 113),(R (R Z6841 u98 98) u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4160,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z980,(R (R Z5015 u36 36) u100 100),Z980,Z980⟩,⟨Z2271,(R Z5992 u98 98),Z2271,Z2271⟩,⟨(R u63 Z3247 63),(R (R Z7254 u82 82) u98 98),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z309 15),Z4440,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u92 (R u90 Z1326 90) 92),(R Z5207 u22 22),(R u92 (R u90 Z1326 90) 92),(R u92 (R u90 Z1326 90) 92)⟩,⟨(R u113 Z2531 113),(R Z6254 u98 98),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3463,(R (R Z7761 u98 98) u118 118),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z551 79),Z4676,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5378 u22 22) u36 36) u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2739 113),(R Z6649 u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3697⟩,⟨⟨(R u79 Z747 79),(R (R Z4839 u36 36) u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2105,(R (R Z5711 u36 36) u100 100),Z2105,Z2105⟩,⟨(R u90 Z3006 90),(R Z6881 u118 118),(R u90 Z3006 90),(R u90 Z3006 90)⟩,Z3902⟩⟩,⟨⟨⟨Z146,Z4204,Z146,Z146⟩,⟨Z1053,Z5061,Z1053,Z1053⟩,⟨(R Z2317 u46 46),Z6108,(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨(R u63 Z3266 63),Z7348,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u24 Z363 24),Z4494,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R u92 Z1427 92),(R (R Z5273 u36 36) u100 100),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R u49 Z2547 49),Z6432,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3525,(R (R Z7830 u104 104) u118 118),Z3525,Z3525⟩⟩,⟨⟨(R u92 Z607 92),Z4716,(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5412 u22 22),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 Z2841 127),(R Z6731 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3759⟩,⟨⟨(R u15 Z765 15),(R (R Z4867 u36 36) u100 100),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2139,(R (R Z5763 u36 36) u100 100),Z2139,Z2139⟩,⟨(R u127 Z3062 127),Z7081,(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4048,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4939 u22 22),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2191,(R (R Z5786 u36 36) u100 100),Z2191,Z2191⟩,⟨(R u63 Z3127 63),(R Z7155 u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u1 Z206 1),(R (R (R Z4276 u22 22) u36 36) u100 100),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1181,Z5097,Z1181,Z1181⟩,⟨Z2401,(R (R Z6194 u82 82) u98 98),Z2401,Z2401⟩,⟨Z3322,(R Z7596 u98 98),Z3322,Z3322⟩⟩,⟨⟨Z459,(R (R Z4572 u36 36) u100 100),Z459,Z459⟩,⟨Z1494,(R (R (R Z5342 u22 22) u36 36) u100 100),Z1494,Z1494⟩,⟨(R u113 Z2634 113),(R Z6566 u98 98),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3613⟩,⟨⟨(R u79 Z660 79),Z4760,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1817,Z5490,Z1817,Z1817⟩,⟨(R (R (R Z2911 u88 88) u104 104) u118 118),Z6776,(R (R (R Z2911 u88 88) u104 104) u118 118),(R (R (R Z2911 u88 88) u104 104) u118 118)⟩,Z3829⟩⟩,⟨⟨⟨Z35,Z4106,Z35,Z35⟩,⟨Z960,Z4962,Z960,Z960⟩,⟨Z2245,(R Z5886 u82 82),Z2245,Z2245⟩,⟨Z3195,(R Z7187 u82 82),Z3195,Z3195⟩⟩,⟨⟨(R u102 (R u70 Z286 70) 102),(R (R Z4330 u36 36) u100 100),(R u102 (R u70 Z286 70) 102),(R u102 (R u70 Z286 70) 102)⟩,⟨(R Z1260 u26 26),Z5184,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u49 Z2509 49),(R Z6216 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3432,(R Z7740 u98 98),Z3432,Z3432⟩⟩,⟨⟨Z507,Z4638,Z507,Z507⟩,⟨(R u90 Z1533 90),(R Z5365 u22 22),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R Z2694 u100 100),(R Z6608 u101 101),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3649⟩,⟨⟨(R u15 Z730 15),(R (R Z4803 u36 36) u100 100),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z2025 u101 101) u104 104),(R (R Z5653 u36 36) u100 100),(R (R Z2025 u101 101) u104 104),(R (R Z2025 u101 101) u104 104)⟩,⟨Z2966,(R (R Z6846 u98 98) u118 118),Z2966,Z2966⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4168,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 Z989 24),(R (R Z5019 u36 36) u100 100),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2278,(R Z6000 u101 101),Z2278,Z2278⟩,⟨(R u127 Z3251 127),(R (R (R Z7265 u82 82) u101 101) u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4452,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1341,(R (R Z5237 u36 36) u100 100),Z1341,Z1341⟩,⟨(R u113 Z2535 113),(R Z6267 u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3489,(R Z7777 u104 104),Z3489,Z3489⟩⟩,⟨⟨Z562,Z4684,Z562,Z562⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5390 u22 22),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6663,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3716⟩,⟨⟨(R u79 Z752 79),Z4852,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2113,(R (R Z5715 u36 36) u100 100),Z2113,Z2113⟩,⟨(R u90 Z3010 90),(R Z7040 u82 82),(R u90 Z3010 90),(R u90 Z3010 90)⟩,Z3955⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4216 u36 36) u100 100),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1072,Z5072,Z1072,Z1072⟩,⟨(R Z2347 u101 101),Z6136,(R Z2347 u101 101),(R Z2347 u101 101)⟩,⟨(R u63 Z3270 63),(R Z7357 u98 98),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u70 Z390 70),Z4502,(R u70 Z390 70),(R u70 Z390 70)⟩,⟨(R u92 (R u90 Z1433 90) 92),Z5288,(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,⟨(R u49 Z2551 49),(R Z6536 u98 98),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3551,(R Z7846 u118 118),Z3551,Z3551⟩⟩,⟨⟨Z618,Z4726,Z618,Z618⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5416 u22 22),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u127 Z2850 127),(R Z6741 u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3763⟩,⟨⟨(R u79 Z785 79),Z4882,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2146,(R (R Z5767 u36 36) u100 100),Z2146,Z2146⟩,⟨Z3085,Z7125,Z3085,Z3085⟩,(R (R Z4012 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4060 u22 22),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z887 u22 22),(R Z4944 u22 22),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2212,Z5847,Z2212,Z2212⟩,⟨(R u127 Z3154 127),Z7162,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R Z4296 u22 22),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u24 Z1190 24),Z5131,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6200 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3327,(R Z7692 u98 98),Z3327,Z3327⟩⟩,⟨⟨Z481,(R (R Z4580 u36 36) u100 100),Z481,Z481⟩,⟨Z1499,(R Z5348 u22 22),Z1499,Z1499⟩,⟨Z2652,(R Z6572 u101 101),Z2652,Z2652⟩,Z3618⟩,⟨⟨(R Z692 u6 6),(R Z4784 u22 22),(R Z692 u6 6),(R Z692 u6 6)⟩,⟨(R Z1892 u38 38),Z5495,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2921 49),Z6792,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3845⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4124,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z967,Z4984,Z967,Z967⟩,⟨Z2252,Z5950,Z2252,Z2252⟩,⟨(R u110 Z3209 110),(R (R Z7241 u82 82) u104 104),(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩,⟨⟨(R u70 Z290 70),Z4348,(R u70 Z290 70),(R u70 Z290 70)⟩,⟨(R u90 Z1268 90),(R Z5196 u22 22),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u49 Z2518 49),(R (R Z6226 u82 82) u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3443,(R (R Z7747 u98 98) u101 101),Z3443,Z3443⟩⟩,⟨⟨(R u15 Z518 15),Z4650,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1540,(R Z5369 u22 22),Z1540,Z1540⟩,⟨(R Z2698 u100 100),(R (R Z6623 u101 101) u118 118),(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3668⟩,⟨⟨(R u15 Z735 15),Z4811,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2039,(R (R Z5668 u36 36) u100 100),Z2039,Z2039⟩,⟨(R Z2989 u26 26),(R Z6866 u104 104),(R Z2989 u26 26),(R Z2989 u26 26)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4176,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u92 Z1016 92),Z5039,(R u92 Z1016 92),(R u92 Z1016 92)⟩,⟨Z2291,Z6012,Z2291,Z2291⟩,⟨(R u127 Z3255 127),(R (R (R Z7276 u82 82) u104 104) u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4466,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u92 Z1370 92),Z5254,(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R u113 Z2539 113),(R Z6288 u118 118),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3496,(R (R Z7798 u101 101) u104 104),Z3496,Z3496⟩⟩,⟨⟨Z580,Z4696,Z580,Z580⟩,⟨(R Z1629 u28 28),(R Z5396 u22 22),(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u63 Z2815 63),Z6670,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3726⟩,⟨⟨(R u79 Z757 79),Z4858,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2125,Z5738,Z2125,Z2125⟩,⟨(R u63 Z3024 63),(R Z7048 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3982⟩⟩,⟨⟨⟨Z172,Z4238,Z172,Z172⟩,⟨(R (R (R Z1124 u82 82) u88 88) u118 118),(R Z5077 u22 22),(R (R (R Z1124 u82 82) u88 88) u118 118),(R (R (R Z1124 u82 82) u88 88) u118 118)⟩,⟨(R u110 (R u102 Z2379 102) 110),Z6146,(R u110 (R u102 Z2379 102) 110),(R u110 (R u102 Z2379 102) 110)⟩,⟨(R u63 Z3274 63),(R Z7380 u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4514 u36 36) u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u92 Z1437 92),(R Z5314 u22 22),(R u92 Z1437 92),(R u92 Z1437 92)⟩,⟨(R u49 Z2595 49),(R (R Z6542 u98 98) u104 104),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3559⟩,⟨⟨(R u15 Z622 15),(R Z4735 u22 22),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1782,Z5447,Z1782,Z1782⟩,⟨(R u24 Z2866 24),(R Z6751 u82 82),(R u24 Z2866 24),(R u24 Z2866 24)⟩,Z3774⟩,⟨⟨(R u79 Z789 79),Z4896,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2156,(R (R Z5771 u36 36) u100 100),Z2156,Z2156⟩,⟨(R Z3096 u28 28),(R (R Z7130 u98 98) u104 104),(R Z3096 u28 28),(R Z3096 u28 28)⟩,Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4081 u36 36) u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z922,(R Z4948 u22 22),Z922,Z922⟩,⟨Z2229,Z5855,Z2229,Z2229⟩,⟨(R u127 Z3165 127),Z7171,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u70 Z275 70),(R Z4300 u22 22),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u24 Z1200 24),Z5146,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6206 u82 82) u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3357,(R Z7713 u104 104),Z3357,Z3357⟩⟩,⟨⟨Z489,Z4622,Z489,Z489⟩,⟨Z1510,(R Z5352 u22 22),Z1510,Z1510⟩,⟨(R Z2668 u36 36),Z6580,(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3633⟩,⟨⟨(R (R Z696 u6 6) u46 46),(R (R (R Z4789 u22 22) u36 36) u100 100),(R (R Z696 u6 6) u46 46),(R (R Z696 u6 6) u46 46)⟩,⟨Z1977,Z5506,Z1977,Z1977⟩,⟨(R u49 Z2932 49),Z6834,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4140,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z973,Z5009,Z973,Z973⟩,⟨Z2261,(R Z5963 u82 82),Z2261,Z2261⟩,⟨(R u63 Z3235 63),(R Z7247 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z300,Z4422,Z300,Z300⟩,⟨(R u92 (R u90 Z1317 90) 92),(R Z5201 u22 22),(R u92 (R u90 Z1317 90) 92),(R u92 (R u90 Z1317 90) 92)⟩,⟨(R u113 Z2527 113),(R Z6231 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3456,(R (R Z7753 u98 98) u104 104),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z543 79),Z4660,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u90 Z1544 90),(R (R (R Z5374 u22 22) u36 36) u100 100),(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u49 Z2707 49),(R Z6635 u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3689⟩,⟨⟨(R u79 Z743 79),(R (R Z4828 u36 36) u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z2052 u36 36) u38 38),Z5694,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u90 Z3001 90),Z6873,(R u90 Z3001 90),(R u90 Z3001 90)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4188,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1046 u22 22),Z5051,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2295,Z6028,Z2295,Z2295⟩,⟨(R u127 Z3260 127),(R (R Z7290 u82 82) u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4484,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u92 (R u90 Z1422 90) 92),Z5267,(R u92 (R u90 Z1422 90) 92),(R u92 (R u90 Z1422 90) 92)⟩,⟨(R u49 Z2543 49),Z6416,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3505,(R Z7822 u104 104),Z3505,Z3505⟩⟩,⟨⟨(R Z591 u28 28),Z4706,(R Z591 u28 28),(R Z591 u28 28)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5402 u22 22),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u63 Z2826 63),(R Z6684 u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3737⟩,⟨⟨(R u15 Z761 15),(R (R Z4863 u36 36) u100 100),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2134,Z5749,Z2134,Z2134⟩,⟨(R u127 Z3049 127),Z7057,(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3992⟩⟩,⟨⟨⟨Z184,(R Z4254 u22 22),Z184,Z184⟩,⟨Z1167,(R Z5082 u22 22),Z1167,Z1167⟩,⟨(R u110 (R u102 Z2385 102) 110),Z6168,(R u110 (R u102 Z2385 102) 110),(R u110 (R u102 Z2385 102) 110)⟩,⟨(R u127 Z3295 127),(R (R Z7446 u98 98) u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4544,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1452,(R Z5319 u22 22),Z1452,Z1452⟩,⟨(R u49 Z2608 49),(R Z6551 u98 98),(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3575⟩,⟨⟨(R u79 Z645 79),Z4748,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1788 u36 36),Z5460,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u24 Z2875 24),(R (R Z6757 u82 82) u104 104),(R u24 Z2875 24),(R u24 Z2875 24)⟩,Z3805⟩,⟨⟨(R u79 Z793 79),(R Z4905 u22 22),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u110 Z2168 110),(R (R Z5777 u36 36) u100 100),(R u110 Z2168 110),(R u110 Z2168 110)⟩,⟨(R u92 Z3110 92),(R (R Z7135 u98 98) u118 118),(R u92 Z3110 92),(R u92 Z3110 92)⟩,Z4032⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22476 ok22476)
