import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1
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
private def s30431 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457297) (lf 76971183112204) (lf 90117)) (node (lf 10773348923201055662114) (lf 1008926174237950042) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 118211393151111) (lf 1008901981559586862) (lf 118211393151111) (lf 118211393151111)) (node (lf 843877) (lf 972882534281707562) (lf 843877) (lf 843877))) (node (node (lf 7453250302387237781643) (lf 3457359) (lf 9002956945263654748180) (lf 7453250302387237781643)) (node (lf 129205167022219) (lf 8043645186436697161744) (lf 129205167022219) (lf 129205167022219)) (node (lf 8781650092016033906830) (lf 1135020364117442638) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 136355080093864) (lf 945863686705791044) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 1243008891726479364) (lf 107215269134371) (lf 846774591849726002) (lf 1243008891726479364)) (node (lf 11289668611578869858322) (lf 9150449837458353291292) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 121510599237781) (lf 122610311200776) (lf 121510599237781) (lf 121510599237781)) (node (lf 16443547861) (lf 1098993770618060882) (lf 16443547861) (lf 16443547861))) (node (node (lf 85837127663781805736230924) (lf 1135001675037114412) (lf 9003002007648207601732) (lf 85837127663781805736230924)) (node (lf 9224227824150620029082) (lf 9298167911833444024360) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 121510733439179) (lf 1004421474092253204) (lf 121510733439179) (lf 121510733439179)) (node (lf 141304224719069) (lf 103358120001544) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1335435) (lf 3195173) (lf 1098955282677628940) (lf 1335435)) (node (lf 96218610196615) (lf 7600761199080276983824) (lf 96218610196615) (lf 96218610196615)) (node (lf 5973352517) (lf 8265105215404137693238) (lf 5973352517) (lf 5973352517)) (node (lf 1990891) (lf 1004423675128807474) (lf 1990891) (lf 1990891))) (node (node (lf 10537279629) (lf 3490139) (lf 90165322645540) (lf 10537279629)) (node (lf 33538124849165) (lf 8043744265628499492880) (lf 33538124849165) (lf 33538124849165)) (node (lf 102158438002440724053245970) (lf 981902374027870294) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1876141) (lf 1004413780866187334) (lf 1876141) (lf 1876141))) (node (node (lf 1745045) (lf 963877532305375248) (lf 1098987168514752568) (lf 1745045)) (node (lf 16443220147) (lf 9298140883638609985564) (lf 16443220147) (lf 16443220147)) (node (lf 65426781003847) (lf 105012756152332) (lf 65426781003847) (lf 65426781003847)) (node (lf 2039929) (lf 1099000919389798492) (lf 2039929) (lf 2039929))) (node (node (lf 778273) (lf 927841589735833654) (lf 1044953867785797712) (lf 778273)) (node (lf 106115557187741) (lf 819749697698054188) (lf 106115557187741) (lf 106115557187741)) (node (lf 68725987057749) (lf 860290893927120932) (lf 68725987057749) (lf 68725987057749)) (node (lf 2105595) (lf 1044938474622779400) (lf 2105595) (lf 2105595)))) (node (node (node (lf 10000375941) (lf 3162419) (lf 882786895388934164) (lf 10000375941)) (node (lf 3825541159) (lf 9150341744470226436112) (lf 3825541159) (lf 3825541159)) (node (lf 99740291233317385788735498) (lf 8265069192104676802624) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15638241477) (lf 120959097602104) (lf 15638241477) (lf 15638241477))) (node (node (lf 13892706443) (lf 3342691) (lf 990882084149657636) (lf 13892706443)) (node (lf 61026049810471) (lf 7822176177757792567324) (lf 61026049810471) (lf 61026049810471)) (node (lf 1744981) (lf 107764958093380) (lf 1744981) (lf 1744981)) (node (lf 7852679251) (lf 1004418179181199434) (lf 7852679251) (lf 7852679251))) (node (node (lf 14563860629) (lf 107212853608476) (lf 891816085681651772) (lf 14563860629)) (node (lf 31339772796951) (lf 7084333443002902364200) (lf 31339772796951) (lf 31339772796951)) (node (lf 9076798002144061472918) (lf 990896930777956364) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141303956185305) (lf 945837291111350280) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1564823) (lf 1008913531800387648) (lf 1564823) (lf 1564823)) (node (lf 516155) (lf 8043735273822407524396) (lf 516155) (lf 516155)) (node (lf 139103322218709) (lf 1004423674189283364) (lf 139103322218709) (lf 139103322218709)) (node (lf 8658067577) (lf 120952453726216) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 13356032135) (lf 3440961) (lf 7748515297854340235284) (lf 13356032135)) (node (lf 127554691580068) (lf 7822203192758487072784) (lf 127554691580068) (lf 127554691580068)) (node (lf 1613965) (lf 8043735292514105196622) (lf 1613965) (lf 1613965)) (node (lf 16040911015) (lf 972882535489667132) (lf 16040911015) (lf 16040911015))) (node (node (lf 10738606220) (lf 3539321) (lf 8560280133385698639910) (lf 10738606220)) (node (lf 4362461201) (lf 9150359765465805717532) (lf 4362461201) (lf 4362461201)) (node (lf 64327672045637) (lf 107758515421192) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727597867093) (lf 122610311200848) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12550627475) (lf 981891932425502760) (lf 9002902928456405270596) (lf 12550627475)) (node (lf 11511308769138242404392) (lf 864783494948585512) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 14564384981) (lf 1004406080929234964) (lf 14564384981) (lf 14564384981)) (node (lf 16846315707) (lf 846767993437601800) (lf 16846315707) (lf 16846315707))) (node (node (lf 1319057) (lf 981901277938794580) (lf 1319057) (lf 1319057)) (node (lf 1597507) (lf 7084369475098456277038) (lf 1597507) (lf 1597507)) (node (lf 1827023) (lf 1004423674323501094) (lf 1827023) (lf 1827023)) (node (lf 1157563659344150720) (lf 7748299120674179547148) (lf 1157563659344150720) (lf 1157563659344150720))))) (node (node (node (node (lf 155655) (lf 3277077) (lf 7305757406889440149516) (lf 155655)) (node (lf 11611218085) (lf 1117012567442522202) (lf 11611218085) (lf 11611218085)) (node (lf 1035945575395639430) (lf 7822257256844736544822) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 942183) (lf 1044928579018416170) (lf 942183) (lf 942183))) (node (node (lf 24740957921293) (lf 3277139) (lf 9003056024455457079316) (lf 24740957921293)) (node (lf 8633913990596238000266) (lf 9298023783451228373008) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 62128917192783) (lf 963886876006727764) (lf 62128917192783) (lf 62128917192783)) (node (lf 2056427) (lf 972885278027612228) (lf 2056427) (lf 2056427))) (node (node (lf 10182981046450943836164) (lf 878296495001272336) (lf 1044938474622779448) (lf 10182981046450943836164)) (node (lf 12550856883) (lf 927827292662120476) (lf 12550856883) (lf 12550856883)) (node (lf 134705007206597) (lf 127558314950664) (lf 134705007206597) (lf 134705007206597)) (node (lf 8121147447) (lf 1004423677678944344) (lf 8121147447) (lf 8121147447))) (node (node (lf 121506572181645) (lf 878307492130979886) (lf 990900775847329862) (lf 121506572181645)) (node (lf 35738222026797) (lf 6862972516317008347180) (lf 35738222026797) (lf 35738222026797)) (node (lf 9224371956933029675210) (lf 1044940126843371540) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980549821) (lf 5369167880) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 7158066364012550996100) (lf 3326245) (lf 8560280119092047478796) (lf 7158066364012550996100)) (node (lf 127005875364007) (lf 702640714223419408) (lf 127005875364007) (lf 127005875364007)) (node (lf 5973254153) (lf 9150593966940080570422) (lf 5973254153) (lf 5973254153)) (node (lf 1990819) (lf 1098983324385181746) (lf 1990819) (lf 1990819))) (node (node (lf 11610988677) (lf 3244381) (lf 1098968476816965668) (lf 11610988677)) (node (lf 103915460059277) (lf 981863891120898064) (lf 103915460059277) (lf 103915460059277)) (node (lf 133605092925651) (lf 9150593984532266614870) (lf 133605092925651) (lf 133605092925651)) (node (lf 7584211023) (lf 1004418178912763974) (lf 7584211023) (lf 7584211023))) (node (node (lf 3691175955) (lf 89619862257680) (lf 127550328799288) (lf 3691175955)) (node (lf 12684927125) (lf 6420241649148895789096) (lf 12684927125) (lf 12684927125)) (node (lf 103367511432038939215151174) (lf 882810539720867852) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 66527500640313) (lf 738667307118723080) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 778263) (lf 927843788759089210) (lf 1099005860212703312) (lf 778263)) (node (lf 103916399599773) (lf 837764096207568940) (lf 103916399599773) (lf 103916399599773)) (node (lf 12839492374438441861204) (lf 891817740586237988) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2105535) (lf 945863679390810120) (lf 2105535) (lf 2105535)))) (node (node (node (lf 13221666949) (lf 3309875) (lf 945837291111645204) (lf 13221666949)) (node (lf 57728185999399) (lf 6862963493724590800912) (lf 57728185999399) (lf 57728185999399)) (node (lf 15772377291) (lf 954868681635692608) (lf 15772377291) (lf 15772377291)) (node (lf 1876133) (lf 127558314950712) (lf 1876133) (lf 1876133))) (node (node (lf 1187857) (lf 3457393) (lf 8560280132286187012132) (lf 1187857)) (node (lf 855780147877691534) (lf 9150341751067296202780) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 51132995625029) (lf 76972189384712) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577896691) (lf 1004423676739420234) (lf 16577896691) (lf 16577896691))) (node (node (lf 118757994446996) (lf 783718705078321192) (lf 945859281344397372) (lf 118757994446996)) (node (lf 93696104730989123407757334) (lf 8264961092519480180776) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973401685) (lf 1044957718492545036) (lf 5973401685) (lf 5973401685)) (node (lf 1121531563521933528) (lf 1098959680723648520) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 8191210140627507527822) (lf 1135012670153392192) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1564859) (lf 8043744281021662281772) (lf 1564859) (lf 1564859)) (node (lf 16980353237) (lf 1099000915631702052) (lf 16980353237) (lf 16980353237)) (node (lf 8658034801) (lf 990907372917112840) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1138699) (lf 3178821) (lf 9002893894868871446548) (lf 1138699)) (node (lf 15570641060) (lf 9150368766067990708240) (lf 15570641060) (lf 15570641060)) (node (lf 44535523139655) (lf 8043744299713359953998) (lf 44535523139655) (lf 44535523139655)) (node (lf 1908841) (lf 1044940129527726140) (lf 1908841) (lf 1908841))) (node (node (lf 5570453523) (lf 3391869) (lf 7231970447087142141994) (lf 5570453523)) (node (lf 3020234769) (lf 783712104586002460) (lf 3020234769) (lf 3020234769)) (node (lf 121510599237843) (lf 111063492804616) (lf 121510599237843) (lf 121510599237843)) (node (lf 13724936103172250566740) (lf 134153237332048) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 14698373275) (lf 107213658914856) (lf 945863679390908484) (lf 14698373275)) (node (lf 33539064487979) (lf 927833889731887144) (lf 33539064487979) (lf 33539064487979)) (node (lf 136904298930389) (lf 891794096455729172) (lf 136904298930389) (lf 136904298930389)) (node (lf 9298289549712696230074) (lf 1044926379994693640) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 15100813457) (lf 116555749425187) (lf 15100813457) (lf 15100813457)) (node (lf 1614019) (lf 837765195719196718) (lf 1614019) (lf 1614019)) (node (lf 106389051217826615441096736) (lf 1004400584847409194) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3285391) (lf 6272631652368769122316) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138821) (lf 3391773) (lf 882782498147827724) (lf 1138821)) (node (lf 11611185285) (lf 1117015865977405536) (lf 11611185285) (lf 11611185285)) (node (lf 7047012421) (lf 8265006136212335362102) (lf 7047012421) (lf 7047012421)) (node (lf 1925349) (lf 1004406082942500914) (lf 1925349) (lf 1925349))) (node (node (lf 86321394720907) (lf 3424599) (lf 8117315080136474017828) (lf 86321394720907)) (node (lf 4094009387) (lf 927820695592353808) (lf 4094009387) (lf 4094009387)) (node (lf 6510223377) (lf 9150566961834990714964) (lf 6510223377) (lf 6510223377)) (node (lf 16846250187) (lf 990899676537126980) (lf 16846250187) (lf 16846250187))) (node (node (lf 14295408787) (lf 878301992559493136) (lf 945863679390810168) (lf 14295408787)) (node (lf 16308986035) (lf 954848890426392604) (lf 16308986035) (lf 16308986035)) (node (lf 8117540287063797563540) (lf 860268902083624972) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16712130775) (lf 1098997069152944216) (lf 16712130775) (lf 16712130775))) (node (node (lf 8117288054694580748428) (lf 1008901984982138926) (lf 8117540278809540624454) (lf 8117288054694580748428)) (node (lf 68723570860077) (lf 7895990184446622285868) (lf 68723570860077) (lf 68723570860077)) (node (lf 9224371956382669815962) (lf 1098959680724262932) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056879) (lf 127550328602632) (lf 1056879) (lf 1056879)))) (node (node (node (lf 2483101701) (lf 3260711) (lf 738671708118220820) (lf 2483101701)) (node (lf 8486285992611741450374) (lf 6715371526736136437776) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047094281) (lf 8265069188806141919290) (lf 7047094281) (lf 7047094281)) (node (lf 7852597349) (lf 107758515421240) (lf 7852597349) (lf 7852597349))) (node (node (lf 3154255887) (lf 3408225) (lf 7305793448880598712356) (lf 3154255887)) (node (lf 12684992677) (lf 9150593946049359642640) (lf 12684992677) (lf 12684992677)) (node (lf 133605361377491) (lf 9150593986731289870426) (lf 133605361377491) (lf 133605361377491)) (node (lf 16040943791) (lf 1004423676470984774) (lf 16040943791) (lf 16040943791))) (node (node (lf 1237127) (lf 783715955829489692) (lf 1044953867785797688) (lf 1237127)) (node (lf 103366039732372) (lf 7600833269868454576168) (lf 103366039732372) (lf 103366039732372)) (node (lf 135804250415315) (lf 909832137485139980) (lf 135804250415315) (lf 135804250415315)) (node (lf 113643749955258445145505848) (lf 76971182751752) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1319055) (lf 107214866874426) (lf 8560280160873489334360) (lf 1319055)) (node (lf 16980123837) (lf 8043645201829859950636) (lf 16980123837) (lf 16980123837)) (node (lf 15101305051) (lf 105014366961700) (lf 15101305051) (lf 15101305051)) (node (lf 2056383) (lf 1098986069003108360) (lf 2056383) (lf 2056383)))) (node (node (node (lf 2617319431) (lf 3277113) (lf 7231970434992514236436) (lf 2617319431)) (node (lf 31338833158153) (lf 7895981161854204739600) (lf 31338833158153) (lf 31338833158153)) (node (lf 8634058124478159274122) (lf 8265123235300205346880) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7047274567) (lf 1004410481660166204) (lf 7047274567) (lf 7047274567))) (node (node (lf 5435957261) (lf 3342709) (lf 972868784883171366) (lf 5435957261)) (node (lf 8781505959233624260750) (lf 6862963500321660567580) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 46734814781461) (lf 105014366601224) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880275) (lf 1098989367538212938) (lf 16577880275) (lf 16577880275))) (node (node (lf 1269787) (lf 878304193193394216) (lf 8560262131081817030716) (lf 1269787)) (node (lf 1107989974220161174) (lf 7084387486198430908456) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8120901719) (lf 1004392886789505044) (lf 8120901719) (lf 8120901719)) (node (lf 8389615707) (lf 846766893925957640) (lf 8389615707) (lf 8389615707))) (node (node (lf 6509830173) (lf 963883583041880142) (lf 6509830173) (lf 6509830173)) (node (lf 4362575929) (lf 981879284283686956) (lf 4362575929) (lf 4362575929)) (node (lf 1826911) (lf 860290894061338662) (lf 1826911) (lf 1826911)) (node (lf 8657969217) (lf 1044953867785797640) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 9597722763) (lf 3342661) (lf 9002920916466635718676) (lf 9597722763)) (node (lf 90068884478223274941366282) (lf 819734304535265296) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 100949364644900102929432590) (lf 9298122896727891165262) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8121032745) (lf 891820484734795844) (lf 8121032745) (lf 8121032745))) (node (node (lf 14161191059) (lf 3506557) (lf 7305793452179133595690) (lf 14161191059)) (node (lf 7583670289) (lf 9297978754052024352796) (lf 7583670289) (lf 7583670289)) (node (lf 121510330785989) (lf 6375997448) (lf 121510330785989) (lf 121510330785989)) (node (lf 16980549875) (lf 972892974609006674) (lf 16980549875) (lf 16980549875))) (node (node (lf 51129237020685) (lf 864785697394393132) (lf 1098986069003206724) (lf 51129237020685)) (node (lf 94905178124558541550600218) (lf 8265105207707556298792) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1117015867454570708) (lf 1004413777510744084) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 14020102025499227619388) (lf 93463857414152) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 352291) (lf 1117009268907638868) (lf 352291) (lf 352291)) (node (lf 1613893) (lf 9150449847353957941294) (lf 1613893) (lf 1613893)) (node (lf 141302345474265) (lf 882810541734133802) (lf 141302345474265) (lf 141302345474265)) (node (lf 3350935) (lf 8560027917512914272268) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204359) (lf 3359007) (lf 945832893065330700) (lf 1204359)) (node (lf 88859811120685952419553314) (lf 6346382602065745772560) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 5436399625) (lf 8265069186607118663734) (lf 5436399625) (lf 5436399625)) (node (lf 1925351) (lf 97862910869554) (lf 1925351) (lf 1925351))) (node (node (lf 11610988683) (lf 3277145) (lf 7453250307880231714852) (lf 11610988683)) (node (lf 33538124898317) (lf 8265096187314162008080) (lf 33538124898317) (lf 33538124898317)) (node (lf 50033618231379) (lf 9298167936022699835476) (lf 50033618231379) (lf 50033618231379)) (node (lf 16980467885) (lf 1044957722250641476) (lf 16980467885) (lf 16980467885))) (node (node (lf 1286293) (lf 927831143100301328) (lf 108857020432440) (lf 1286293)) (node (lf 133603213598867) (lf 8265105201110486532124) (lf 133603213598867) (lf 133603213598867)) (node (lf 9003002018649834291348) (lf 860278797688422412) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16577781975) (lf 1044956066809110620) (lf 16577781975) (lf 16577781975))) (node (node (lf 8117414157133615890572) (lf 1116999921649516590) (lf 1044946171204337738) (lf 8117414157133615890572)) (node (lf 68723839311901) (lf 9297942734051098345516) (lf 68723839311901) (lf 68723839311901)) (node (lf 53332555816989) (lf 860285396368900132) (lf 53332555816989) (lf 53332555816989)) (node (lf 1007711) (lf 103359462211592) (lf 1007711) (lf 1007711)))) (node (node (node (lf 4630618117) (lf 3309867) (lf 7748380189865518874644) (lf 4630618117)) (node (lf 2751782949) (lf 7822176171160722800656) (lf 2751782949) (lf 2751782949)) (node (lf 50033081278475) (lf 8265105217603160948794) (lf 50033081278475) (lf 50033081278475)) (node (lf 7852564517) (lf 6375997496) (lf 7852564517) (lf 7852564517))) (node (node (lf 9731956871) (lf 3514795) (lf 891802891542118436) (lf 9731956871)) (node (lf 1433647) (lf 6346436651858344083484) (lf 1433647) (lf 1433647)) (node (lf 8043744303020015894674) (lf 1117015860944175200) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1076488969238724782) (lf 1098987168514957382) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 14429642899) (lf 954852741669879836) (lf 7305793462074738245692) (lf 14429642899)) (node (lf 1098981675118133396) (lf 774711502401011752) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 118211661586583) (lf 122604942393356) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775456473) (lf 81367618715656) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1269903) (lf 963875884313002048) (lf 1269903) (lf 1269903)) (node (lf 16980091053) (lf 9298023798844391161900) (lf 16980091053) (lf 16980091053)) (node (lf 16980353243) (lf 1004418176631062564) (lf 16980353243) (lf 16980353243)) (node (lf 1958111) (lf 1044943972181000200) (lf 1958111) (lf 1958111)))) (node (node (node (lf 11208351879) (lf 3506491) (lf 7969840197942238478356) (lf 11208351879)) (node (lf 7046897705) (lf 9297933711458680799248) (lf 7046897705) (lf 7046897705)) (node (lf 14832722061) (lf 9298167925027583557696) (lf 14832722061) (lf 14832722061)) (node (lf 16577798375) (lf 103360469008444) (lf 16577798375) (lf 16577798375))) (node (node (lf 87970662170764) (lf 3424633) (lf 882796791798988838) (lf 87970662170764)) (node (lf 7583686701) (lf 7895981168451274506268) (lf 7583686701) (lf 7583686701)) (node (lf 51133264076821) (lf 12818251784) (lf 51133264076821) (lf 51133264076821)) (node (lf 16309182643) (lf 118760074313808) (lf 16309182643) (lf 16309182643))) (node (node (lf 10537361555) (lf 927848736896958504) (lf 891820483728162884) (lf 10537361555)) (node (lf 66524816023607) (lf 7600923341861002149928) (lf 66524816023607) (lf 66524816023607)) (node (lf 8120967257) (lf 1004400583371014164) (lf 8120967257) (lf 8120967257)) (node (lf 16980599019) (lf 972867685371379720) (lf 16980599019) (lf 16980599019))) (node (node (lf 1319069) (lf 113260637323342) (lf 1319069) (lf 1319069)) (node (lf 106115624304800) (lf 9298167914032467279916) (lf 106115624304800) (lf 106115624304800)) (node (lf 778319) (lf 1004413778718703654) (lf 778319) (lf 778319)) (node (lf 17249050817) (lf 1099005860212703240) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 11476787339) (lf 3293515) (lf 1044916484390387732) (lf 11476787339)) (node (lf 129204361732267) (lf 9297996761853464100880) (lf 129204361732267) (lf 129204361732267)) (node (lf 1071978770998051014) (lf 1008919573745631310) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 136355080093924) (lf 1004413780731969604) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 14161240211) (lf 3408255) (lf 891806190077001770) (lf 14161240211)) (node (lf 7583834129) (lf 7822284264148849655836) (lf 7583834129) (lf 7583834129)) (node (lf 117112149942421) (lf 122609640030216) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905641205973) (lf 1004423677276291154) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 85837127537679366701088780) (lf 1008900885470511148) (lf 9002956971651933814852) (lf 85837127537679366701088780)) (node (lf 102816351084699) (lf 981877085260431400) (lf 102816351084699) (lf 102816351084699)) (node (lf 67626072629275) (lf 945860935041040404) (lf 67626072629275) (lf 67626072629275)) (node (lf 139105067245789) (lf 846774590507466760) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1400995) (lf 117658683834454) (lf 1400995) (lf 1400995)) (node (lf 1026937276495052932) (lf 954858786031042606) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1013431976714764448) (lf 1004413778987139114) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3195149) (lf 765688907835981836) (lf 3195149) (lf 3195149)))))) (node (node (node (node (node (lf 155653) (lf 3178773) (lf 972854491232010252) (lf 155653)) (node (lf 88255274378863047984037892) (lf 1008926176385433690) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1035945575865442498) (lf 1116988373153480750) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 876645) (lf 990896932791222314) (lf 876645) (lf 876645))) (node (node (lf 1155085) (lf 3490127) (lf 9002983966861419020308) (lf 1155085)) (node (lf 6862972516324592599178) (lf 8265006115321614434320) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6510223439) (lf 9298276019115222040654) (lf 6510223439) (lf 6510223439)) (node (lf 136355080077480) (lf 945863680263340100) (lf 136355080077480) (lf 136355080077480))) (node (node (lf 10182981046450943836164) (lf 734172510832263184) (lf 882803388868755506) (lf 10182981046450943836164)) (node (lf 11289920815357227327522) (lf 7896134290838605381660) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 134704738771141) (lf 127550328659976) (lf 134704738771141) (lf 134704738771141)) (node (lf 9298276040563618513108) (lf 1098993765584724050) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 86322065875085) (lf 819750800632234030) (lf 9003056050843736145988) (lf 86322065875085)) (node (lf 9224227824150619963546) (lf 1116985074618597416) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 138003542139091) (lf 990896931314827284) (lf 138003542139091) (lf 138003542139091)) (node (lf 17249050845) (lf 107756703383560) (lf 17249050845) (lf 17249050845)))) (node (node (node (lf 1597579) (lf 3227941) (lf 8117513225325939146764) (lf 1597579)) (node (lf 127005338443943) (lf 7822122127965194256400) (lf 127005338443943) (lf 127005338443943)) (node (lf 7047094341) (lf 963870383332311094) (lf 7047094341) (lf 7047094341)) (node (lf 1925315) (lf 1044940128856637490) (lf 1925315) (lf 1925315))) (node (node (lf 11611021453) (lf 3539291) (lf 972867685371543588) (lf 11611021453)) (node (lf 103915460059301) (lf 8265105194513416765456) (lf 103915460059301) (lf 103915460059301)) (node (lf 102158438020455122562727954) (lf 9150566962934502342742) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2072749) (lf 108864469598278) (lf 2072749) (lf 2072749))) (node (node (lf 117108525670533) (lf 981874338628845584) (lf 972888576092618808) (lf 117108525670533)) (node (lf 12013838485) (lf 1008892085954936860) (lf 12013838485) (lf 12013838485)) (node (lf 47834326425623) (lf 122604942196748) (lf 47834326425623) (lf 47834326425623)) (node (lf 66528306077785) (lf 1099005865245966440) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 221207) (lf 100066497790006) (lf 1098997064119550032) (lf 221207)) (node (lf 12685107373) (lf 9150404810258172526636) (lf 12685107373) (lf 12685107373)) (node (lf 53332555767837) (lf 1004406082002976804) (lf 53332555767837) (lf 53332555767837)) (node (lf 2105591) (lf 1098981670956531720) (lf 2105591) (lf 2105591)))) (node (node (node (lf 11074117765) (lf 3195187) (lf 891794094777892884) (lf 11074117765)) (node (lf 2751782921) (lf 9297915697060171284496) (lf 2751782921) (lf 2751782921)) (node (lf 14698537163) (lf 927847083871420480) (lf 14698537163) (lf 14698537163)) (node (lf 15638241445) (lf 120952655151160) (lf 15638241445) (lf 15638241445))) (node (node (lf 11745222791) (lf 3211625) (lf 1044925280483409956) (lf 11745222791)) (node (lf 96218744414351) (lf 8043537106642709839900) (lf 96218744414351) (lf 96218744414351)) (node (lf 48933972369477) (lf 120959097626716) (lf 48933972369477) (lf 48933972369477)) (node (lf 7852679219) (lf 972888583004946506) (lf 7852679219) (lf 7852679219))) (node (node (lf 14563942549) (lf 1134996726765027356) (lf 7969885255928744820796) (lf 14563942549)) (node (lf 30239992635415) (lf 783718701655769128) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798001593970114710) (lf 990868890211549196) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445854497302812360920) (lf 972858889278226440) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1826967) (lf 105564055928896) (lf 1826967) (lf 1826967)) (node (lf 516151) (lf 8265096202707324796972) (lf 516151) (lf 516151)) (node (lf 123709890928797) (lf 1044940127917113380) (lf 123709890928797) (lf 123709890928797)) (node (lf 8658067569) (lf 127550328799240) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 891803995751956615) (lf 3506497) (lf 7969876226739257507860) (lf 891803995751956615)) (node (lf 127554691580068) (lf 8043564121643404345360) (lf 127554691580068) (lf 127554691580068)) (node (lf 1810573) (lf 8265096221399022469198) (lf 1810573) (lf 1810573)) (node (lf 16577781959) (lf 1004421476776607804) (lf 16577781959) (lf 16577781959))) (node (node (lf 1204243) (lf 3187075) (lf 846770192461004842) (lf 1204243)) (node (lf 7583834159) (lf 9297933718055750565916) (lf 7583834159) (lf 7583834159)) (node (lf 51132995510293) (lf 122608700391432) (lf 51132995510293) (lf 51132995510293)) (node (lf 13724936103172250681444) (lf 127556167467088) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 14698111123) (lf 1008898686447255592) (lf 909834882237677636) (lf 14698111123)) (node (lf 1405189058262908968) (lf 9150449844055423057960) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 136904298930391) (lf 882810540257738772) (lf 136904298930391) (lf 136904298930391)) (node (lf 16846250203) (lf 91264834125832) (lf 16846250203) (lf 16846250203))) (node (node (lf 1581217) (lf 981901280086278228) (lf 1581217) (lf 1581217)) (node (lf 565315) (lf 7822239238048180518958) (lf 565315) (lf 565315)) (node (lf 1843297) (lf 1044926379995160614) (lf 1843297) (lf 1843297)) (node (lf 3162371) (lf 8117234002149041668108) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 155659) (lf 3293461) (lf 846753701128798220) (lf 155659)) (node (lf 95119098552453) (lf 123156241973344) (lf 95119098552453) (lf 95119098552453)) (node (lf 8486466157489704943750) (lf 9150422830154240180278) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 942187) (lf 1098983323848310826) (lf 942187) (lf 942187))) (node (node (lf 9887580933094851559428) (lf 3342675) (lf 747687701855387684) (lf 9887580933094851559428)) (node (lf 8633913991695749628042) (lf 7822347307946563190800) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 53331750412305) (lf 9150548947436481200212) (lf 53331750412305) (lf 53331750412305)) (node (lf 1925323) (lf 1004421477313478724) (lf 1925323) (lf 1925323))) (node (node (lf 1243039678521843716) (lf 783715955024183312) (lf 1098981670956531768) (lf 1243039678521843716)) (node (lf 12282388627) (lf 9150512887853136592924) (lf 12282388627) (lf 12282388627)) (node (lf 134705007206549) (lf 134153237331976) (lf 134705007206549) (lf 134705007206549)) (node (lf 7986667575) (lf 1044953873624399960) (lf 7986667575) (lf 7986667575))) (node (node (lf 121508719730837) (lf 927837191689322542) (lf 1044943972181082182) (lf 121508719730837)) (node (lf 35738222026781) (lf 7084333445201925619756) (lf 35738222026781) (lf 35738222026781)) (node (lf 8191345281055680184474) (lf 1044916484390510612) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139104664395965) (lf 115454224302088) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1089541) (lf 3162407) (lf 9003001976861882023948) (lf 1089541)) (node (lf 127005338427527) (lf 9297861653864642740240) (lf 127005338427527) (lf 127005338427527)) (node (lf 7046995977) (lf 1116992771199991862) (lf 7046995977) (lf 7046995977)) (node (lf 1597603) (lf 1099000916571226162) (lf 1597603) (lf 1597603))) (node (node (lf 11611119757) (lf 3277149) (lf 7231970443788607258660) (lf 11611119757)) (node (lf 12684992683) (lf 9150566924451595370512) (lf 12684992683) (lf 12684992683)) (node (lf 118211795902611) (lf 9298167937122211463254) (lf 118211795902611) (lf 118211795902611)) (node (lf 7584210991) (lf 972886377539240006) (lf 7584210991) (lf 7584210991))) (node (node (lf 3691175943) (lf 107212048302096) (lf 990907372917112888) (lf 3691175943)) (node (lf 16443220133) (lf 6715389554328785485864) (lf 16443220133) (lf 16443220133)) (node (lf 103367511432038939215151126) (lf 882782499154460684) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 113643749955258445950943320) (lf 76969572139016) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 86441664369572614215221262) (lf 954865386523361338) (lf 9002984000946279481426) (lf 86441664369572614215221262)) (node (lf 139100906021037) (lf 7600923344060025405484) (lf 139100906021037) (lf 139100906021037)) (node (lf 12839366271999406669852) (lf 1004411579561197604) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2056439) (lf 972885277557686280) (lf 2056439) (lf 2056439)))) (node (node (node (lf 13221798021) (lf 3359031) (lf 990873288056438804) (lf 13221798021)) (node (lf 3825541157) (lf 7084324422609508073488) (lf 3825541157) (lf 3825541157)) (node (lf 14698504331) (lf 8043744292016778559552) (lf 14698504331) (lf 14698504331)) (node (lf 16443547845) (lf 134153237332024) (lf 16443547845) (lf 16443547845))) (node (node (lf 1140973581) (lf 3482023) (lf 9003056033251550101540) (lf 1140973581)) (node (lf 1071961176664260774) (lf 9297915703657241051164) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327672045651) (lf 105013292728328) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846332147) (lf 1044946177043005514) (lf 16846332147) (lf 16846332147))) (node (node (lf 14496743572) (lf 878297596123529256) (lf 990895278289190972) (lf 14496743572)) (node (lf 135801968418983) (lf 819747498674798632) (lf 135801968418983) (lf 135801968418983)) (node (lf 66526426882133) (lf 1098983321835044876) (lf 66526426882133) (lf 66526426882133)) (node (lf 1153058410315186392) (lf 747687700647411720) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 1318945) (lf 1135014321366990912) (lf 1318945) (lf 1318945)) (node (lf 1564855) (lf 8265105209906579554348) (lf 1564855) (lf 1564855)) (node (lf 14832803997) (lf 860280998456541222) (lf 14832803997) (lf 14832803997)) (node (lf 8658034785) (lf 1044950569250865160) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 2885787659) (lf 3227973) (lf 891794095449096212) (lf 2885787659)) (node (lf 1400875) (lf 9297942718657935556624) (lf 1400875) (lf 1400875)) (node (lf 43435743043599) (lf 8265105228598277226574) (lf 43435743043599) (lf 43435743043599)) (node (lf 8121098345) (lf 1044957721713770556) (lf 8121098345) (lf 8121098345))) (node (node (lf 10134659219) (lf 3416479) (lf 846770193803214890) (lf 10134659219)) (node (lf 7583670313) (lf 7084369465202851627036) (lf 7583670313) (lf 7583670313)) (node (lf 119311307530437) (lf 111057050353672) (lf 119311307530437) (lf 119311307530437)) (node (lf 139104933028083) (lf 134148203995216) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 8043618171440365453450) (lf 783720904101576748) (lf 972885277557784644) (lf 8043618171440365453450)) (node (lf 32439015923739) (lf 8265096200508301541416) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101272277) (lf 1004411578487455764) (lf 15101272277) (lf 15101272277)) (node (lf 2072701) (lf 846770192460890120) (lf 2072701) (lf 2072701))) (node (node (lf 15101075617) (lf 116559172206676) (lf 15101075617) (lf 15101075617)) (node (lf 1630403) (lf 7822284274044454305838) (lf 1630403) (lf 1630403)) (node (lf 106390194929471084095537184) (lf 105014769418282) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3293443) (lf 738667308461096972) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204357) (lf 3440925) (lf 7969876222341210996748) (lf 1204357)) (node (lf 15369347237) (lf 1135030262339436640) (lf 15369347237) (lf 15369347237)) (node (lf 4765294601) (lf 864791191529979958) (lf 4765294601) (lf 4765294601)) (node (lf 1990885) (lf 882810542271004722) (lf 1990885) (lf 1990885))) (node (node (lf 9731940491) (lf 3473751) (lf 765702100364902436) (lf 9731940491)) (node (lf 3020251149) (lf 9150512881256066826256) (lf 3020251149) (lf 3020251149)) (node (lf 7583965201) (lf 9298140914424935563348) (lf 7583965201) (lf 7583965201)) (node (lf 16846250155) (lf 1004423676336767044) (lf 16846250155) (lf 16846250155))) (node (node (lf 10537312403) (lf 837759150552727568) (lf 972885277557686328) (lf 10537312403)) (node (lf 16308920467) (lf 9150539909450900865052) (lf 16308920467) (lf 16308920467)) (node (lf 9003002018649834406036) (lf 666609717040283660) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16712130743) (lf 1098997064119607384) (lf 16712130743) (lf 16712130743))) (node (node (lf 8117414157133615939732) (lf 95668451278894) (lf 8560262136579375169606) (lf 8117414157133615939732)) (node (lf 68723570860061) (lf 8264925065921484406828) (lf 68723570860061) (lf 68723570860061)) (node (lf 1810525) (lf 1099000914557960212) (lf 1810525) (lf 1810525)) (node (lf 1056863) (lf 134148203675656) (lf 1056863) (lf 1056863)))) (node (node (node (lf 4630585349) (lf 3162411) (lf 9002749779680795328532) (lf 4630585349)) (node (lf 8486322021408760414342) (lf 6862945479326081286160) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7047159817) (lf 8265096210403906191418) (lf 7047159817) (lf 7047159817)) (node (lf 7047258181) (lf 122608700391480) (lf 7047258181) (lf 7047258181))) (node (node (lf 5301739535) (lf 3440993) (lf 882795692287361060) (lf 5301739535)) (node (lf 11611185293) (lf 9298167898639304491024) (lf 11611185293) (lf 11611185293)) (node (lf 120410953375891) (lf 9298167939321234718810) (lf 120410953375891) (lf 120410953375891)) (node (lf 16040911055) (lf 1044943978019749958) (lf 16040911055) (lf 16040911055))) (node (node (lf 1499287) (lf 819744752848519196) (lf 1098997064119550008) (lf 1499287)) (node (lf 134153036513444) (lf 7895981175048344272936) (lf 134153036513444) (lf 134153036513444)) (node (lf 135804250415303) (lf 909804096918732812) (lf 135804250415303) (lf 135804250415303)) (node (lf 113643749955257345633878072) (lf 972854491231649800) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1564833) (lf 1135009371618508858) (lf 1564833) (lf 1564833)) (node (lf 106115557073053) (lf 8265006130714777223212) (lf 106115557073053) (lf 106115557073053)) (node (lf 139103322218715) (lf 90166329475108) (lf 139103322218715) (lf 139103322218715)) (node (lf 2023663) (lf 108857020432392) (lf 2023663) (lf 2023663)))) (node (node (node (lf 4764803079) (lf 3326265) (lf 7305757411287486660628) (lf 4764803079)) (node (lf 57728185999397) (lf 8264916043329066860560) (lf 57728185999397) (lf 57728185999397)) (node (lf 14832722117) (lf 981890279399964736) (lf 14832722117) (lf 14832722117)) (node (lf 7047274535) (lf 909832140706365500) (lf 7047274535) (lf 7047274535))) (node (node (lf 5435957257) (lf 3252619) (lf 990883183661088806) (lf 5435957257)) (node (lf 3154485289) (lf 7084324429206577840156) (lf 3154485289) (lf 3154485289)) (node (lf 64327135158293) (lf 122606552645640) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880243) (lf 1099000918181838922) (lf 16577880243) (lf 16577880243))) (node (node (lf 3959660571) (lf 864783498371137576) (lf 9002983988851651575868) (lf 3959660571)) (node (lf 1107989974220062870) (lf 7822257249148155150376) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6510288981) (lf 860278798225293332) (lf 6510288981) (lf 6510288981)) (node (lf 8389615675) (lf 882795691481792520) (lf 8389615675) (lf 8389615675))) (node (node (lf 4362346513) (lf 981897979403911246) (lf 4362346513) (lf 4362346513)) (node (lf 4362543137) (lf 9298140892434703007788) (lf 4362543137) (lf 4362543137)) (node (lf 794719) (lf 882810541465698342) (lf 794719) (lf 794719)) (node (lf 8657838145) (lf 1098997064119549960) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 10403029131) (lf 3162443) (lf 945837291111841812) (lf 10403029131)) (node (lf 90068884532266470469812234) (lf 9150404794865009737744) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 131405532717255) (lf 8265123242996786741326) (lf 131405532717255) (lf 131405532717255)) (node (lf 108807751488355205487820840) (lf 1004411581708681284) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 12013723795) (lf 3539325) (lf 882798990822244394) (lf 12013723795)) (node (lf 4362412049) (lf 8043618171436002656284) (lf 4362412049) (lf 4362412049)) (node (lf 134705007206611) (lf 14965932040) (lf 134705007206611) (lf 134705007206611)) (node (lf 16443662549) (lf 1004421478253002834) (lf 16443662549) (lf 16443662549))) (node (node (lf 51131384569877) (lf 878307491996762156) (lf 7969939303522319876164) (lf 51131384569877)) (node (lf 103916399648939) (lf 963862686750916648) (lf 103916399648939) (lf 103916399648939)) (node (lf 1794139) (lf 105013293219860) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672658288700) (lf 972870983906312200) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 417827) (lf 981902379597906006) (lf 417827) (lf 417827)) (node (lf 6778691653) (lf 9298023799943902789678) (lf 6778691653) (lf 6778691653)) (node (lf 123709890961569) (lf 1004410480452206634) (lf 123709890961569) (lf 123709890961569)) (node (lf 3211529) (lf 9002749775282748817420) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1335431) (lf 3490079) (lf 972854491232206860) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 6420169578360718196752) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047159879) (lf 8043735279319965663286) (lf 7047159879) (lf 7047159879)) (node (lf 1990887) (lf 122607492530226) (lf 1990887) (lf 1990887))) (node (node (lf 86321394720901) (lf 3359067) (lf 765702101975515172) (lf 86321394720901)) (node (lf 4094009381) (lf 954842293356625936) (lf 4094009381) (lf 4094009381)) (node (lf 50033618214931) (lf 1117009263874408532) (lf 50033618214931) (lf 50033618214931)) (node (lf 1925293) (lf 1098986074036666436) (lf 1925293) (lf 1925293))) (node (node (lf 14295474325) (lf 927848735286345744) (lf 945864778902454328) (lf 14295474325)) (node (lf 8929061901273685835922) (lf 8265123215508996046876) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1761367) (lf 860280996711710732) (lf 1761367) (lf 1761367)) (node (lf 16577781943) (lf 1044957723861254236) (lf 16577781943) (lf 16577781943))) (node (node (lf 270363) (lf 1135002774548742190) (lf 990907372917112912) (lf 270363)) (node (lf 68723570745373) (lf 7084369473998944649260) (lf 68723570745373) (lf 68723570745373)) (node (lf 68725718605909) (lf 1004400584444756004) (lf 68725718605909) (lf 68725718605909)) (node (lf 974959) (lf 945859281344233480) (lf 974959) (lf 974959)))) (node (node (node (lf 2483200005) (lf 3326251) (lf 9002758786880050085908) (lf 2483200005)) (node (lf 31338833174565) (lf 7895963147455695224848) (lf 31338833174565) (lf 31338833174565)) (node (lf 12175256455500754599946) (lf 9298167921729048674362) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 6778560549) (lf 115461539381304) (lf 6778560549) (lf 6778560549))) (node (node (lf 11745239183) (lf 3539297) (lf 7969885242734605287460) (lf 11745239183)) (node (lf 3154468903) (lf 6715371533333206204444) (lf 3154468903) (lf 3154468903)) (node (lf 8929188018558074372242) (lf 1135030259722092640) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7584161873) (lf 1099000917913403462) (lf 7584161873) (lf 7584161873))) (node (node (lf 12282159239) (lf 963877533110681628) (lf 882808886426894396) (lf 12282159239)) (node (lf 134153036398740) (lf 9150359772062875484200) (lf 134153036398740) (lf 134153036398740)) (node (lf 9076798002144061571270) (lf 945860934504169484) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141303956283625) (lf 846758097832804360) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1564827) (lf 963877535526600768) (lf 1564827) (lf 1564827)) (node (lf 16980091037) (lf 8043708252224643252268) (lf 16980091037) (lf 16980091037)) (node (lf 14832853149) (lf 972882533879054372) (lf 14832853149) (lf 14832853149)) (node (lf 1958079) (lf 1098987168514752520) (lf 1958079) (lf 1958079)))) (node (node (node (lf 13355835527) (lf 3350935) (lf 8560136008302017871892) (lf 13355835527)) (node (lf 7046766601) (lf 6715398548333900709904) (lf 7046766601) (lf 7046766601)) (node (lf 1663117) (lf 1116998268758130752) (lf 1663117) (lf 1663117)) (node (lf 15638257863) (lf 122608163618876) (lf 15638257863) (lf 15638257863))) (node (node (lf 9731948684) (lf 3449251) (lf 7748515307749944885286) (lf 9731948684)) (node (lf 4362461225) (lf 8043555121041219354652) (lf 4362461225) (lf 4362461225)) (node (lf 64327403610181) (lf 6375800840) (lf 64327403610181) (lf 64327403610181)) (node (lf 9224480056519836713138) (lf 118753631862864) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10537361547) (lf 954870334661230632) (lf 7969885260326791331908) (lf 10537361547)) (node (lf 66524279136297) (lf 7822284270745919422504) (lf 66524279136297) (lf 66524279136297)) (node (lf 12691900407449987498068) (lf 105013293023252) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 16980599003) (lf 990882084149297160) (lf 16980599003) (lf 16980599003))) (node (node (lf 10805813393) (lf 113262784806990) (lf 10805813393) (lf 10805813393)) (node (lf 1153027620231151776) (lf 1116987273641852972) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1843423) (lf 105014501179430) (lf 1843423) (lf 1843423)) (node (lf 17249018081) (lf 666609714423037964) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 11476885643) (lf 3359055) (lf 1098959680724140052) (lf 11476885643)) (node (lf 102815948431499) (lf 7600923328666862616592) (lf 102815948431499) (lf 102815948431499)) (node (lf 999912930287337614) (lf 9150593980134220103758) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1117020816129425576) (lf 107764957970500) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 14161436819) (lf 3441023) (lf 8560181056392919564330) (lf 14161436819)) (node (lf 11215908652483279650832) (lf 8043645193033766928412) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 134704470319253) (lf 118753631862792) (lf 134704470319253) (lf 134704470319253)) (node (lf 16712114405) (lf 1044950575089516626) (lf 16712114405) (lf 16712114405))) (node (node (lf 85837127663781805736280084) (lf 1008913530458210348) (lf 8117540277710028996676) (lf 85837127663781805736280084)) (node (lf 138001260109995) (lf 9298140890235679752232) (lf 138001260109995) (lf 138001260109995)) (node (lf 104575551798932480008470554) (lf 945837291984273428) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16980599005) (lf 882803388063301640) (lf 16980599005) (lf 16980599005))) (node (node (lf 1466531) (lf 117660831318102) (lf 1466531) (lf 1466531)) (node (lf 1630279) (lf 8265105211006091182126) (lf 1630279) (lf 1630279)) (node (lf 9445746397716005191840) (lf 105014769614890) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3244301) (lf 801717704855011340) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 286725) (lf 3195157) (lf 1044912086343680012) (lf 286725)) (node (lf 10773348921001831055364) (lf 119857707090010) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 963883583311200390) (lf 1135002771931398190) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 942181) (lf 1004423674591936554) (lf 942181) (lf 942181))) (node (node (lf 15944059559947) (lf 3162451) (lf 8560280123490093989908) (lf 15944059559947)) (node (lf 8633913991695816810658) (lf 864770300809052176) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 7583965263) (lf 8043744303011894837332) (lf 7583965263) (lf 7583965263)) (node (lf 7181262891) (lf 1004418178778546244) (lf 7181262891) (lf 7181262891))) (node (node (lf 1243039678521843730) (lf 878294295977984016) (lf 7969885250431186681906) (lf 1243039678521843730)) (node (lf 11289920813158002606098) (lf 8043708243428550230044) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 119311307415701) (lf 127556167467016) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023543) (lf 990910678095855704) (lf 2023543) (lf 2023543))) (node (node (lf 88521223348365) (lf 837765199141748782) (lf 8117477228414757322822) (lf 88521223348365)) (node (lf 9224227823600260169882) (lf 1134999473396514856) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 121510733439131) (lf 990873288258060308) (lf 121510733439131) (lf 121510733439131)) (node (lf 17249050813) (lf 108856349229064) (lf 17249050813) (lf 17249050813)))) (node (node (node (lf 1335443) (lf 3260709) (lf 9002956940865608237068) (lf 1335443)) (node (lf 127005875314855) (lf 8043483056850111528976) (lf 127005875314855) (lf 127005875314855)) (node (lf 5436383241) (lf 8265123229802647207990) (lf 5436383241) (lf 5436383241)) (node (lf 1925283) (lf 1044932977064927282) (lf 1925283) (lf 1925283))) (node (node (lf 95118293049477) (lf 3178845) (lf 990882084149461028) (lf 95118293049477)) (node (lf 95119232770189) (lf 963849492611383312) (lf 95119232770189) (lf 95119232770189)) (node (lf 102158438020456222074355730) (lf 9298140915524447191126) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 138554170441900) (lf 108858027147334) (lf 138554170441900) (lf 138554170441900))) (node (node (lf 14295474325) (lf 1008895936393117712) (lf 118753162035256) (lf 14295474325)) (node (lf 16443138213) (lf 9298167905236374257692) (lf 16443138213) (lf 16443138213)) (node (lf 65426781003799) (lf 860290892316508172) (lf 65426781003799) (lf 65426781003799)) (node (lf 66528306077753) (lf 1099005860212703327) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 778267) (lf 107214598438966) (lf 1044956066809086032) (lf 778267)) (node (lf 12685107357) (lf 7084387488397454164012) (lf 12685107357) (lf 12685107357)) (node (lf 68725987057693) (lf 882810541331480612) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105583) (lf 891820483057057800) (lf 2105583) (lf 2105583)))) (node (node (node (lf 13221601413) (lf 3227955) (lf 909808493555810324) (lf 13221601413)) (node (lf 7046766631) (lf 6420241635954756255760) (lf 7046766631) (lf 7046766631)) (node (lf 15772278987) (lf 8043735284817523802176) (lf 15772278987) (lf 15772278987)) (node (lf 2007269) (lf 127556167467064) (lf 2007269) (lf 2007269))) (node (node (lf 13892706439) (lf 3285391) (lf 8560262117887677497380) (lf 13892706439)) (node (lf 131403384971431) (lf 8264898035527627112476) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327403610195) (lf 127556167467103) (lf 64327403610195) (lf 64327403610195)) (node (lf 7986896947) (lf 1004421477716131914) (lf 7986896947) (lf 7986896947))) (node (node (lf 10738647188) (lf 774711505823563816) (lf 8560181066288524214332) (lf 10738647188)) (node (lf 65424633258023) (lf 7084369471799921393704) (lf 65424633258023) (lf 65424633258023)) (node (lf 1777753) (lf 1044940126306500620) (lf 1777753) (lf 1777753)) (node (lf 1153058410315284712) (lf 990873288056143880) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1564815) (lf 107215269527616) (lf 1564815) (lf 1564815)) (node (lf 516143) (lf 954857686519414828) (lf 516143) (lf 516143)) (node (lf 16980386013) (lf 1098983323445657636) (lf 16980386013) (lf 16980386013)) (node (lf 8658067553) (lf 134148203872264) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 2751602697) (lf 3522881) (lf 8117450179329202356244) (lf 2751602697)) (node (lf 127554691580068) (lf 8264925050528321617936) (lf 127554691580068) (lf 127554691580068)) (node (lf 120959836651660) (lf 954876378217087054) (lf 120959836651660) (lf 120959836651660)) (node (lf 16577781927) (lf 990895278490615868) (lf 16577781927) (lf 16577781927))) (node (node (lf 3422724115) (lf 3219847) (lf 882798990016839722) (lf 3422724115)) (node (lf 7583686673) (lf 6862972507520915324956) (lf 7583686673) (lf 7583686673)) (node (lf 64327672045589) (lf 108864469516296) (lf 64327672045589) (lf 64327672045589)) (node (lf 13724918087124272316500) (lf 127550328922192) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 12550627467) (lf 1008913530189774888) (lf 7969903274725300846660) (lf 12550627467)) (node (lf 1405189058732695592) (lf 9298023796645367906344) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 15101272279) (lf 1004410478975811604) (lf 15101272279) (lf 15101272279)) (node (lf 16846250171) (lf 972868784883023880) (lf 16846250171) (lf 16846250171))) (node (node (lf 1843361) (lf 1008922875703066708) (lf 1843361) (lf 1843361)) (node (lf 614467) (lf 819750797209681966) (lf 614467) (lf 614467)) (node (lf 53332555800657) (lf 1044957720237375526) (lf 53332555800657) (lf 53332555800657)) (node (lf 3219847) (lf 8559955859918876213260) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326229) (lf 7969840193544191967244) (lf 77978150488493595035746308)) (node (lf 11342749829) (lf 123158389456992) (lf 11342749829) (lf 11342749829)) (node (lf 5436399685) (lf 9297996782744185028662) (lf 5436399685) (lf 5436399685)) (node (lf 106994141370981130044981282) (lf 105015306289202) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9887652990688889487364) (lf 3359063) (lf 747687703466000420) (lf 9887652990688889487364)) (node (lf 1417261) (lf 7896134284241535614992) (lf 1417261) (lf 1417261)) (node (lf 62127843434513) (lf 8265123246295321624660) (lf 62127843434513) (lf 62127843434513)) (node (lf 1925291) (lf 990899676335603775) (lf 1925291) (lf 1925291))) (node (node (lf 10537312403) (lf 878297594512916496) (lf 891820483057057848) (lf 10537312403)) (node (lf 16308953267) (lf 8043735265026314502172) (lf 16308953267) (lf 16308953267)) (node (lf 134704470204565) (lf 134148203995144) (lf 134704470204565) (lf 134704470204565)) (node (lf 16712130803) (lf 1044953867785855064) (lf 16712130803) (lf 16712130803))) (node (node (lf 121508719730829) (lf 954858789453594670) (lf 1098987168514834502) (lf 121508719730829)) (node (lf 68723839311931) (lf 7600842279266732589100) (lf 68723839311931) (lf 68723839311931)) (node (lf 9224371956933029675162) (lf 1044957719029415956) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980353213) (lf 118753161838600) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 872488965) (lf 3211559) (lf 738671706507608084) (lf 872488965)) (node (lf 127005875298439) (lf 6346436645261274316816) (lf 127005875298439) (lf 127005875298439)) (node (lf 7047159889) (lf 8265006138411358617658) (lf 7047159889) (lf 7047159889)) (node (lf 8929278100447367282850) (lf 105015977410616) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 6346382602072256233604) (lf 3318163) (lf 846766895268331556) (lf 6346382602072256233604)) (node (lf 11611234445) (lf 9298140877041540218896) (lf 11611234445) (lf 11611234445)) (node (lf 133605361361107) (lf 1117010363386036310) (lf 133605361361107) (lf 133605361361107)) (node (lf 7449731119) (lf 1004421477447696454) (lf 7449731119) (lf 7449731119))) (node (node (lf 5838921751) (lf 1134996725959720976) (lf 1098993765584617528) (lf 5838921751)) (node (lf 16443220117) (lf 6862963506918730334248) (lf 16443220117) (lf 16443220117)) (node (lf 103367511432038939215052822) (lf 1004410478438940684) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 113643749955258445950943288) (lf 846753699786227720) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1319067) (lf 981886984287633466) (lf 9003002015344788996178) (lf 1319067)) (node (lf 12953559213) (lf 7822284272944942678060) (lf 12953559213) (lf 12953559213)) (node (lf 12839492374438441811996) (lf 909832139095752740) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 2056431) (lf 990899676335603720) (lf 2056431) (lf 2056431)))) (node (node (node (lf 882795696851353733) (lf 3424567) (lf 1044916484390191124) (lf 882795696851353733)) (node (lf 2751766537) (lf 7600833256674315042832) (lf 2751766537) (lf 2751766537)) (node (lf 129207314800843) (lf 8265105220901695832128) (lf 129207314800843) (lf 129207314800843)) (node (lf 15369543845) (lf 882810542942093372) (lf 15369543845) (lf 15369543845))) (node (node (lf 1140957193) (lf 3277173) (lf 882796790993584166) (lf 1140957193)) (node (lf 1071961176664260750) (lf 6420241642551826022428) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 51132995624981) (lf 81370235961352) (lf 51132995624981) (lf 51132995624981)) (node (lf 16443662547) (lf 1044946171204460618) (lf 16443662547) (lf 16443662547))) (node (node (lf 14496825494) (lf 819747502097350696) (lf 1044938474622943292) (lf 14496825494)) (node (lf 855784546461073558) (lf 9150404808059149271080) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6510288983) (lf 1098955282677751820) (lf 6510288983) (lf 6510288983)) (node (lf 1153058410180968664) (lf 765702099425329160) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 2214830097) (lf 954876381639639118) (lf 2214830097) (lf 2214830097)) (node (lf 1564847) (lf 963864885774172204) (lf 1564847) (lf 1564847)) (node (lf 16980353181) (lf 860285396503117862) (lf 16980353181) (lf 16980353181)) (node (lf 8658034753) (lf 1098993765584617480) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 5033271307) (lf 3260741) (lf 7969885233938512265236) (lf 5033271307)) (node (lf 32438747504683) (lf 7084369458605781860368) (lf 32438747504683) (lf 32438747504683)) (node (lf 100948774286038799349235726) (lf 963883577471844430) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 66528037642281) (lf 1098983325056270396) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10403094675) (lf 3441021) (lf 7969840210036866383914) (lf 10403094675)) (node (lf 4362444817) (lf 7822239228152575868956) (lf 4362444817) (lf 4362444817)) (node (lf 134704738771155) (lf 122609103093768) (lf 134704738771155) (lf 134704738771155)) (node (lf 136905641320661) (lf 134155384815696) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1286173) (lf 878297596391964716) (lf 990899676335702084) (lf 1286173)) (node (lf 67623924949035) (lf 954855487496159272) (lf 67623924949035) (lf 67623924949035)) (node (lf 16711885013) (lf 909832138022010900) (lf 16711885013) (lf 16711885013)) (node (lf 68727329235005) (lf 882798990016725000) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 303139) (lf 116555749425219) (lf 303139) (lf 303139)) (node (lf 1663171) (lf 8265006131814288850990) (lf 1663171) (lf 1663171)) (node (lf 106390194929471084095471648) (lf 860290894329774122) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3318163) (lf 6936714439023520940044) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335429) (lf 3490077) (lf 891789697402585100) (lf 1335429)) (node (lf 8412490009117514285188) (lf 138549404860528) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5973352519) (lf 9298023804341949300790) (lf 5973352519) (lf 5973352519)) (node (lf 1876163) (lf 1004410480989077554) (lf 1876163) (lf 1876163))) (node (node (lf 95118293049483) (lf 3490135) (lf 6936741473815424745508) (lf 95118293049483)) (node (lf 33538124898341) (lf 9298086833846011674640) (lf 33538124898341) (lf 33538124898341)) (node (lf 62128917192721) (lf 1008922872280514644) (lf 62128917192721) (lf 62128917192721)) (node (lf 15772246187) (lf 1044942878508122180) (lf 15772246187) (lf 15772246187))) (node (node (lf 117108525670547) (lf 864780748316999696) (lf 1044942872669356088) (lf 117108525670547)) (node (lf 133603213631667) (lf 9298113862040845713436) (lf 133603213631667) (lf 133603213631667)) (node (lf 9002984002601856041108) (lf 860277698176778252) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577880279) (lf 1099000919121363032) (lf 16577880279) (lf 16577880279))) (node (node (lf 8117414157133615939724) (lf 107214061568046) (lf 9002983994349209714758) (lf 8117414157133615939724)) (node (lf 35738221912093) (lf 783720900679024684) (lf 35738221912093) (lf 35738221912093)) (node (lf 53332555817045) (lf 860278799299035172) (lf 53332555817045) (lf 53332555817045)) (node (lf 1007735) (lf 882808885621522440) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1409392645) (lf 3195179) (lf 747678905762365460) (lf 1409392645)) (node (lf 8486322024707295297670) (lf 7084306408210998558736) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663051) (lf 954865383100809274) (lf 1663051) (lf 1663051)) (node (lf 7047258149) (lf 108858027065400) (lf 7047258149) (lf 7047258149))) (node (node (lf 5301985295) (lf 3473761) (lf 7969876235535350530084) (lf 5301985295)) (node (lf 12684992653) (lf 1116971880479064080) (lf 12684992653) (lf 12684992653)) (node (lf 133605092909203) (lf 1117012562409291866) (lf 133605092909203) (lf 133605092909203)) (node (lf 16040911023) (lf 1044943972181205062) (lf 16040911023) (lf 16040911023))) (node (node (lf 1761431) (lf 837759151358033948) (lf 1044956066809086008) (lf 1761431)) (node (lf 134153036513428) (lf 8043555127638289121320) (lf 134153036513428) (lf 134153036513428)) (node (lf 119311441649815) (lf 105012756348940) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905775554793) (lf 990868890009567240) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1826977) (lf 927848738507571264) (lf 1826977) (lf 1826977)) (node (lf 139101174472877) (lf 864785693971841068) (lf 139101174472877) (lf 139101174472877)) (node (lf 14832853205) (lf 122606553006116) (lf 14832853205) (lf 14832853205)) (node (lf 2023647) (lf 972886377069330440) (lf 2023647) (lf 2023647)))) (node (node (node (lf 2617368583) (lf 3359035) (lf 7453331363877431509012) (lf 2617368583)) (node (lf 57727112224777) (lf 774698308261478416) (lf 57727112224777) (lf 57727112224777)) (node (lf 1663173) (lf 1008911877164236864) (lf 1663173) (lf 1663173)) (node (lf 6912794663) (lf 1004413780195098684) (lf 6912794663) (lf 6912794663))) (node (node (lf 82209907356971112272592904) (lf 3375481) (lf 1044926379994841126) (lf 82209907356971112272592904)) (node (lf 4362461229) (lf 7600833263271384809500) (lf 4362461229) (lf 4362461229)) (node (lf 51133264076869) (lf 105014500835336) (lf 51133264076869) (lf 51133264076869)) (node (lf 16846315731) (lf 115455096930384) (lf 16846315731) (lf 16846315731))) (node (node (lf 6107144219) (lf 878307491728326696) (lf 8560280145480326545468) (lf 6107144219)) (node (lf 9076653868811560468630) (lf 837761897184313384) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526963769429) (lf 860280997248581652) (lf 66526963769429) (lf 66526963769429)) (node (lf 8255135803) (lf 891802890870751240) (lf 8255135803) (lf 8255135803))) (node (node (lf 6509830161) (lf 1008919577168183374) (lf 6509830161) (lf 6509830161)) (node (lf 8657575993) (lf 1008900882047959084) (lf 8657575993) (lf 8657575993)) (node (lf 778331) (lf 1004410480183771174) (lf 778331) (lf 778331)) (node (lf 17249050873) (lf 1044956066809085960) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 11476770955) (lf 3244363) (lf 972858889278717972) (lf 11476770955)) (node (lf 102816082665643) (lf 7084387473004291375120) (lf 102816082665643) (lf 102816082665643)) (node (lf 113813078204559) (lf 9150566958536455831630) (lf 113813078204559) (lf 113813078204559)) (node (lf 136904835915945) (lf 909834889686761540) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 14161207443) (lf 3359103) (lf 7969876238833885413418) (lf 14161207443)) (node (lf 7583834153) (lf 8264979100320919928860) (lf 7583834153) (lf 7583834153)) (node (lf 121510330785941) (lf 115461539381256) (lf 121510330785941) (lf 121510330785941)) (node (lf 139104933028069) (lf 990907379560972370) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 51131384569869) (lf 954870334929666092) (lf 8117513256112264724548) (lf 51131384569869)) (node (lf 138001394393267) (lf 9150548923247225389096) (lf 138001394393267) (lf 138001394393267)) (node (lf 51133398278219) (lf 81370236452884) (lf 51133398278219) (lf 51133398278219)) (node (lf 14020102025499227422780) (lf 1044928579017981960) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 1351843) (lf 1008923975214694486) (lf 1351843) (lf 1351843)) (node (lf 11953940565910645915652) (lf 8265069182209072152622) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 141302345474209) (lf 891817740988891178) (lf 141302345474209) (lf 141302345474209)) (node (lf 3293449) (lf 747674509326467084) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1597575) (lf 3522847) (lf 990868890010124300) (lf 1597575)) (node (lf 88859811120682653817520134) (lf 6862891436130552741904) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5973270537) (lf 954863184077553718) (lf 5973270537) (lf 5973270537)) (node (lf 1892547) (lf 972882534818578482) (lf 1892547) (lf 1892547))) (node (node (lf 9731940485) (lf 3391835) (lf 8117333094534983532580) (lf 9731940485)) (node (lf 3020201997) (lf 9150539902853831098384) (lf 3020201997) (lf 3020201997)) (node (lf 102158438020456222141603906) (lf 1135023662652325972) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 2072805) (lf 1098986069003329604) (lf 2072805) (lf 2072805))) (node (node (lf 1220741) (lf 954852740864573456) (lf 972886377069330488) (lf 1220741)) (node (lf 12685041829) (lf 981870488190664732) (lf 12685041829) (lf 12685041829)) (node (lf 48934106587207) (lf 765688908842614796) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577650871) (lf 1098999268176199772) (lf 16577650871) (lf 16577650871))) (node (node (lf 270359) (lf 837769597188259894) (lf 1044950569250865232) (lf 270359)) (node (lf 12953559227) (lf 7822239236948668891180) (lf 12953559227) (lf 12953559227)) (node (lf 51133398294557) (lf 105014366765092) (lf 51133398294557) (lf 51133398294557)) (node (lf 974943) (lf 972880879511109640) (lf 974943) (lf 974943)))) (node (node (node (lf 4630683653) (lf 3178801) (lf 6936741465019331723284) (lf 4630683653)) (node (lf 22542605918217) (lf 8264898028930557345808) (lf 22542605918217) (lf 22542605918217)) (node (lf 12175328513094792527882) (lf 1135009369001164858) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1908965) (lf 118760074313784) (lf 1908965) (lf 1908965))) (node (node (lf 13892722831) (lf 3162467) (lf 8560181053094384680996) (lf 13892722831)) (node (lf 7449468967) (lf 6862945485923151052828) (lf 7449468967) (lf 7449468967)) (node (lf 8929206032956583854226) (lf 105015306608690) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 13577380161132323209296) (lf 111057050402890) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 14429642887) (lf 981870486713819164) (lf 7969876248729490063420) (lf 14429642887)) (node (lf 1499191) (lf 9297933724652820332584) (lf 1499191) (lf 1499191)) (node (lf 8191327264458147414166) (lf 945832893937762316) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141303956283609) (lf 882786895388639240) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1826971) (lf 981891934036115520) (lf 1826971) (lf 1826971)) (node (lf 9298023808194401632412) (lf 8265069181109560524844) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 139103053766813) (lf 1004421475165995044) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445859000902036996286) (lf 972888576092618760) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 11208417415) (lf 3375425) (lf 9002857866071852417044) (lf 11208417415)) (node (lf 128104447402149) (lf 6862972500923845558288) (lf 128104447402149) (lf 128104447402149)) (node (lf 1810629) (lf 1135012667536048192) (lf 1810629) (lf 1810629)) (node (lf 15638257831) (lf 945860937725395004) (lf 15638257831) (lf 15638257831))) (node (node (lf 87970662170764) (lf 3473785) (lf 7969885243834116915238) (lf 87970662170764)) (node (lf 3154452497) (lf 8264916049926136627228) (lf 3154452497) (lf 3154452497)) (node (lf 48933972254741) (lf 14965735432) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007157) (lf 122610042732624) (lf 2007157) (lf 2007157))) (node (node (lf 12550643867) (lf 963862690173468712) (lf 8117459212916736180292) (lf 12550643867)) (node (lf 66524816023593) (lf 7896071247040891846696) (lf 66524816023593) (lf 66524816023593)) (node (lf 123709622509781) (lf 122605479067668) (lf 123709622509781) (lf 123709622509781)) (node (lf 16980598971) (lf 1044925280483049480) (lf 16980598971) (lf 16980598971))) (node (node (lf 12953329821) (lf 1135020366734786638) (lf 12953329821) (lf 12953329821)) (node (lf 1153027620231151776) (lf 1135001672419770412) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1827035) (lf 91265841102886) (lf 1827035) (lf 1827035)) (node (lf 17249018049) (lf 6936642381429482881036) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 13624369291) (lf 3408207) (lf 7969939277134040809492) (lf 13624369291)) (node (lf 102816082649227) (lf 7822284257551779889168) (lf 102816082649227) (lf 102816082649227)) (node (lf 1071978770998050958) (lf 9298167932724164952142) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 128108541542568) (lf 107758515519556) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 7748434236364146507923) (lf 3506559) (lf 990885382684540970) (lf 7748434236364146507923)) (node (lf 11216124835161132335144) (lf 8265006121918684200988) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 121510599237829) (lf 122610042732552) (lf 121510599237829) (lf 121510599237829)) (node (lf 16712114389) (lf 1044950569250971730) (lf 16712114389) (lf 16712114389))) (node (node (lf 85837127663781805736280076) (lf 94568939651116) (lf 8560262135479863541828) (lf 85837127663781805736280076)) (node (lf 7010609527555859234970) (lf 1008898683024703528) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 104576584825608357357961242) (lf 1004418175557320724) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980598973) (lf 891810587452260360) (lf 16980598973) (lf 16980598973))) (node (node (lf 1351717) (lf 1117010368419266646) (lf 1351717) (lf 1351717)) (node (lf 5839118407) (lf 8265123225404600696878) (lf 5839118407) (lf 5839118407)) (node (lf 1153045214564941984) (lf 93464864358442) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3293453) (lf 846753699786588172) (lf 3293453) (lf 3293453)))))) (node (node (node (node (node (lf 548869) (lf 3227925) (lf 7231970430594467725324) (lf 548869)) (node (lf 10773348923200854310916) (lf 119859854573658) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1035941177349128326) (lf 7084387493895012302902) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 876647) (lf 1044940128319766570) (lf 876647) (lf 876647))) (node (node (lf 15944059559941) (lf 3227987) (lf 9003001981259928535060) (lf 15944059559941)) (node (lf 8633859947400709554314) (lf 9150449830861283524624) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5436465169) (lf 8265105231896812109908) (lf 5436465169) (lf 5436465169)) (node (lf 1958123) (lf 972885284470063172) (lf 1958123) (lf 1958123))) (node (node (lf 1243039678052057092) (lf 774708755769425936) (lf 972880879511109688) (lf 1243039678052057092)) (node (lf 11289920815357025861650) (lf 8265069172313467502620) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 134704738771093) (lf 127550328922120) (lf 134704738771093) (lf 134704738771093)) (node (lf 8121147479) (lf 990910671653404760) (lf 8121147479) (lf 8121147479))) (node (node (lf 103914386137229) (lf 864786796906020910) (lf 972886377069412422) (lf 103914386137229)) (node (lf 1548349) (lf 6715398563727063498796) (lf 1548349) (lf 1548349)) (node (lf 138003407855819) (lf 1004423673115541524) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980549853) (lf 111055640920072) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 1597587) (lf 3309861) (lf 8117540246923703418892) (lf 1597587)) (node (lf 100617059360903) (lf 8264843985735028801552) (lf 100617059360903) (lf 100617059360903)) (node (lf 7047159877) (lf 9150566945342316298294) (lf 7047159877) (lf 7047159877)) (node (lf 1990851) (lf 1044957721042681906) (lf 1990851) (lf 1990851))) (node (node (lf 10537246853) (lf 3195229) (lf 1044925280483213348) (lf 10537246853)) (node (lf 11611234469) (lf 8265123208911926280208) (lf 11611234469) (lf 11611234469)) (node (lf 120410953392339) (lf 1008923971792142422) (lf 120410953392339) (lf 120410953392339)) (node (lf 1957999) (lf 122608834707526) (lf 1957999) (lf 1957999))) (node (node (lf 1237015) (lf 1008913528579162128) (lf 120952453726264) (lf 1237015)) (node (lf 16443138197) (lf 1134992876326748188) (lf 16443138197) (lf 16443138197)) (node (lf 65426780905495) (lf 846753702135431180) (lf 65426780905495) (lf 65426780905495)) (node (lf 66528305946681) (lf 1099005867393450088) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 188431) (lf 878307492936286266) (lf 1098999263142838352) (lf 188431)) (node (lf 16980091067) (lf 8264979109117012951084) (lf 16980091067) (lf 16980091067)) (node (lf 68725718556701) (lf 1004410480049553444) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105567) (lf 107757508788232) (lf 2105567) (lf 2105567)))) (node (node (node (lf 11074183301) (lf 3277107) (lf 81369229623316) (lf 11074183301)) (node (lf 31338833174537) (lf 6715389541134645952528) (lf 31338833174537) (lf 31338833174537)) (node (lf 13893197963) (lf 8265096213702441074752) (lf 13893197963) (lf 13893197963)) (node (lf 1876165) (lf 127550328922168) (lf 1876165) (lf 1876165))) (node (node (lf 13892968591) (lf 3441009) (lf 9002983975657512042532) (lf 13892968591)) (node (lf 131403384971407) (lf 756690506821730332) (lf 131403384971407) (lf 131403384971407)) (node (lf 48933972369429) (lf 105012755791880) (lf 48933972369429) (lf 48933972369429)) (node (lf 7718199347) (lf 990902975072010314) (lf 7718199347) (lf 7718199347))) (node (node (lf 118757994446996) (lf 878296496611885096) (lf 909830484191166524) (lf 118757994446996)) (node (lf 93696104730989123407855638) (lf 7822239234749645635624) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287348821) (lf 1044912086343999500) (lf 53332287348821) (lf 53332287348821)) (node (lf 1153058410315284696) (lf 1044916484389896200) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1826959) (lf 1116999922857476160) (lf 1826959) (lf 1826959)) (node (lf 1581247) (lf 9150539918246993887276) (lf 1581247) (lf 1581247)) (node (lf 15101304989) (lf 1098968476817285156) (lf 15101304989) (lf 15101304989)) (node (lf 8658067521) (lf 972892974139195400) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 9740061023700435124228) (lf 3547567) (lf 8560172037099036901396) (lf 9740061023700435124228)) (node (lf 15570641062) (lf 783705507516235792) (lf 15570641062) (lf 15570641062)) (node (lf 1695823) (lf 9150539936938691559502) (lf 1695823) (lf 1695823)) (node (lf 15503777959) (lf 1004423675799896124) (lf 15503777959) (lf 15503777959))) (node (node (lf 5570207763) (lf 3375485) (lf 972870983906426922) (lf 5570207763)) (node (lf 4362444841) (lf 7084333436405832597532) (lf 4362444841) (lf 4362444841)) (node (lf 64327135043605) (lf 108858027065352) (lf 64327135043605) (lf 64327135043605)) (node (lf 13724936101522781798484) (lf 127558314950736) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 14698111115) (lf 92369916395560) (lf 8117477227315245695044) (lf 14698111115)) (node (lf 1531963) (lf 8265069178910537269288) (lf 1531963) (lf 1531963)) (node (lf 16711885015) (lf 891817739512496148) (lf 16711885015) (lf 16711885015)) (node (lf 16846119099) (lf 990883183660941320) (lf 16846119099) (lf 16846119099))) (node (node (lf 12953329809) (lf 1008922877850550356) (lf 12953329809) (lf 12953329809)) (node (lf 680003) (lf 7084387489496965791790) (lf 680003) (lf 680003)) (node (lf 106390194929471084095537232) (lf 860285396771553322) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3260675) (lf 9002677717688710758412) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1106053) (lf 3375389) (lf 8560136003903971360780) (lf 1106053)) (node (lf 15369314469) (lf 1117015863829921888) (lf 15369314469) (lf 15369314469)) (node (lf 5973270597) (lf 7822284278442500816950) (lf 5973270597) (lf 5973270597)) (node (lf 1892581) (lf 860290894866645042) (lf 1892581) (lf 1892581))) (node (node (lf 9887652997285959254020) (lf 3408215) (lf 7969741127546529169444) (lf 9887652997285959254020)) (node (lf 3020251173) (lf 8265069165716397735952) (lf 3020251173) (lf 3020251173)) (node (lf 7584096337) (lf 981901274516242516) (lf 7584096337) (lf 7584096337)) (node (lf 16040943787) (lf 990899682979577924) (lf 16040943787) (lf 16040943787))) (node (node (lf 1220755) (lf 819744752043212816) (lf 107757508788280) (lf 1220755)) (node (lf 12550824083) (lf 8265096193911231774748) (lf 12550824083) (lf 12550824083)) (node (lf 9003002018649834406084) (lf 134155384815624) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16712130791) (lf 1044957723592818776) (lf 16712130791) (lf 16712130791))) (node (node (lf 6936696433977169445004) (lf 981880387217866798) (lf 7969939304621831503942) (lf 6936696433977169445004)) (node (lf 33539064438813) (lf 7822203208151649861676) (lf 33539064438813) (lf 33539064438813)) (node (lf 9224371956933029609626) (lf 1098983322371915796) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445872513900345000124) (lf 120952453529608) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1409359877) (lf 3227943) (lf 6936714443421567451156) (lf 1409359877)) (node (lf 6715398561535624495238) (lf 6420223621556246741008) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 5973352457) (lf 864793390553235514) (lf 5973352457) (lf 5973352457)) (node (lf 1876069) (lf 107764957872184) (lf 1876069) (lf 1876069))) (node (node (lf 1171471) (lf 3375457) (lf 8560136017098110894116) (lf 1171471)) (node (lf 103915460010125) (lf 1008885488885170192) (lf 103915460010125) (lf 103915460010125)) (node (lf 133604958691475) (lf 1008926170815397978) (lf 133604958691475) (lf 133604958691475)) (node (lf 16040943823) (lf 990900776048754758) (lf 16040943823) (lf 16040943823))) (node (node (lf 1237139) (lf 878296495806578716) (lf 990910671452045368) (lf 1237139)) (node (lf 16443023509) (lf 7084324435803647606824) (lf 16443023509) (lf 16443023509)) (node (lf 119311441748167) (lf 891817738975625228) (lf 119311441748167) (lf 119311441748167)) (node (lf 113643749955258445950812216) (lf 891789696731021320) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1319063) (lf 102265521045562) (lf 9003056058540317540434) (lf 1319063)) (node (lf 12953559197) (lf 7896071249239915102252) (lf 12953559197) (lf 12953559197)) (node (lf 123709890978005) (lf 1004413778584485924) (lf 123709890978005) (lf 123709890978005)) (node (lf 2056415) (lf 1044942872669356040) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1105927) (lf 3211577) (lf 1098959680723943444) (lf 1105927)) (node (lf 7046766629) (lf 7822194185559232315408) (lf 7046766629) (lf 7046766629)) (node (lf 129206509461643) (lf 963875880890449984) (lf 129206509461643) (lf 129206509461643)) (node (lf 1892455) (lf 882808887433527356) (lf 1892455) (lf 1892455))) (node (node (lf 44531361882121) (lf 3309941) (lf 91264834273318) (lf 44531361882121)) (node (lf 1071961176664227982) (lf 6715389547731715719196) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327135158341) (lf 122605478772744) (lf 64327135158341) (lf 64327135158341)) (node (lf 16443662515) (lf 1044957722653294666) (lf 16443662515) (lf 16443662515))) (node (node (lf 14496825492) (lf 878301994170105896) (lf 1098981670956695612) (lf 14496825492)) (node (lf 1107989974220161190) (lf 9297978760649094119464) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 66526963769431) (lf 860277698713649172) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056315) (lf 90163711868936) (lf 2056315) (lf 2056315))) (node (node (lf 4362346525) (lf 963883580894396494) (lf 4362346525) (lf 4362346525)) (node (lf 1581121) (lf 8265123224305089069100) (lf 1581121) (lf 1581121)) (node (lf 9298167940976811344028) (lf 105014500982822) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 8657969249) (lf 990910671452045320) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 5033517067) (lf 3293509) (lf 9002902902068126203924) (lf 5033517067)) (node (lf 32438747488267) (lf 7822239221555506102288) (lf 32438747488267) (lf 32438747488267)) (node (lf 100949364644900102929465358) (lf 9150548944137946316878) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584161833) (lf 891820491177246788) (lf 7584161833) (lf 7584161833))) (node (node (lf 12013707411) (lf 3473789) (lf 8560136020396645777450) (lf 12013707411)) (node (lf 7583834157) (lf 9150404801462079504412) (lf 7583834157) (lf 7583834157)) (node (lf 119311307530389) (lf 12818448392) (lf 119311307530389) (lf 119311307530389)) (node (lf 16712114419) (lf 972892981051457618) (lf 16712114419) (lf 16712114419))) (node (node (lf 33537050976269) (lf 878304193461829676) (lf 1044942872669454404) (lf 33537050976269)) (node (lf 94905178124558541550665754) (lf 9298113868637915480104) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711950553) (lf 909808494965243924) (lf 16711950553) (lf 16711950553)) (node (lf 14020102025499227619420) (lf 891806189405683720) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 319523) (lf 116561319690324) (lf 319523) (lf 319523)) (node (lf 1728707) (lf 864786793483468846) (lf 1728707) (lf 1728707)) (node (lf 106390194929471083827036192) (lf 1004406082405629994) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3326211) (lf 738667310071709708) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1138823) (lf 3522845) (lf 909804095912099852) (lf 1138823)) (node (lf 1368103) (lf 6198808649475800924176) (lf 1368103) (lf 1368103)) (node (lf 7047094343) (lf 7896134305132256542774) (lf 7047094343) (lf 7047094343)) (node (lf 1876131) (lf 1004413779524010034) (lf 1876131) (lf 1876131))) (node (node (lf 10537246859) (lf 3211609) (lf 7231889378995314442276) (lf 10537246859)) (node (lf 24741897609229) (lf 8043735258429244735504) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728595) (lf 9150593983432754987092) (lf 1728595) (lf 1728595)) (node (lf 2072811) (lf 1044942872669577284) (lf 2072811) (lf 2072811))) (node (node (lf 10537312389) (lf 878307490117713936) (lf 1098986069003108408) (lf 10537312389)) (node (lf 133602945163411) (lf 8043744272225569259548) (lf 133602945163411) (lf 133602945163411)) (node (lf 9003002017000365523092) (lf 1004392886252634124) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577880247) (lf 1044956072647655516) (lf 16577880247) (lf 16577880247))) (node (node (lf 8117414155484147122316) (lf 1116988376039227438) (lf 9003056051943247773766) (lf 8117414155484147122316)) (node (lf 68723839311917) (lf 9150368781461153497132) (lf 68723839311917) (lf 68723839311917)) (node (lf 68725987057755) (lf 860280998322323492) (lf 68725987057755) (lf 68725987057755)) (node (lf 1007727) (lf 891816085010481160) (lf 1007727) (lf 1007727)))) (node (node (node (lf 2483134469) (lf 3244331) (lf 7231871355800711905300) (lf 2483134469)) (node (lf 1384489) (lf 7600815242275805528080) (lf 1384489) (lf 1384489)) (node (lf 58829979639883) (lf 8043744288718243676218) (lf 58829979639883) (lf 58829979639883)) (node (lf 7852564549) (lf 122608834625592) (lf 7852564549) (lf 7852564549))) (node (node (lf 9731956875) (lf 3490145) (lf 8560172045895129923620) (lf 9731956875)) (node (lf 846771849111306380) (lf 1134986279256981520) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8929206034056162730178) (lf 1135026961187209306) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16040714415) (lf 1044957722384859206) (lf 16040714415) (lf 16040714415))) (node (node (lf 12282159251) (lf 878307490923020316) (lf 1098999263142838328) (lf 12282159251)) (node (lf 134152365310100) (lf 8264916056523206393896) (lf 134152365310100) (lf 134152365310100)) (node (lf 135804116164807) (lf 76972189941772) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775554777) (lf 747678904554258440) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1269911) (lf 954870336271843392) (lf 1269911) (lf 1269911)) (node (lf 12684992669) (lf 9150449846254446313516) (lf 12684992669) (lf 12684992669)) (node (lf 139103053766869) (lf 945860936114782244) (lf 139103053766869) (lf 139103053766869)) (node (lf 2023615) (lf 990900775847247880) (lf 2023615) (lf 2023615)))) (node (node (node (lf 4765048839) (lf 3391803) (lf 846758099175309332) (lf 4765048839)) (node (lf 3825541129) (lf 9150359758868735950864) (lf 3825541129) (lf 3825541129)) (node (lf 1810635) (lf 9150593972437638709312) (lf 1810635) (lf 1810635)) (node (lf 16040927463) (lf 105015977574460) (lf 16040927463) (lf 16040927463))) (node (node (lf 87970662170764) (lf 3408249) (lf 846767994779959334) (lf 87970662170764)) (node (lf 3154485265) (lf 7822194192156302082076) (lf 3154485265) (lf 3154485265)) (node (lf 64327672078421) (lf 105014769303560) (lf 64327672078421) (lf 64327672078421)) (node (lf 16846315699) (lf 122609640030288) (lf 16846315699) (lf 16846315699))) (node (node (lf 6107389979) (lf 927833893154439208) (lf 9003056046445689634876) (lf 6107389979)) (node (lf 35737953558569) (lf 9297996775047603634216) (lf 35737953558569) (lf 35737953558569)) (node (lf 8120901717) (lf 860285395295158292) (lf 8120901717) (lf 8120901717)) (node (lf 16980599027) (lf 90165322481672) (lf 16980599027) (lf 16980599027))) (node (node (lf 6510092321) (lf 1008919579315667022) (lf 6510092321) (lf 6510092321)) (node (lf 96718788228421268288241696) (lf 9150593961442522431532) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 778327) (lf 909832139229970470) (lf 778327) (lf 778327)) (node (lf 17249050849) (lf 1098999263142838280) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 13624254603) (lf 3260747) (lf 990873288056635412) (lf 13624254603)) (node (lf 96218878664843) (lf 837748703044780048) (lf 96218878664843) (lf 96218878664843)) (node (lf 131405532684431) (lf 9298140911126400680014) (lf 131405532684431) (lf 131405532684431)) (node (lf 136904835899561) (lf 909834883244310596) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 12013756563) (lf 3383707) (lf 8560172049193664806954) (lf 12013756563)) (node (lf 7583637521) (lf 837755300114546716) (lf 7583637521) (lf 7583637521)) (node (lf 134704470319301) (lf 115455096930312) (lf 134704470319301) (lf 134704470319301)) (node (lf 16980582645) (lf 990907373118521426) (lf 16980582645) (lf 16980582645))) (node (node (lf 85835946946058649289785356) (lf 981891932693938220) (lf 8560235113882099269700) (lf 85835946946058649289785356)) (node (lf 103916399583387) (lf 8265123222106065813544) (lf 103916399583387) (lf 103916399583387)) (node (lf 67626072694859) (lf 122605479264276) (lf 67626072694859) (lf 67626072694859)) (node (lf 16980599029) (lf 97860293378056) (lf 16980599029) (lf 16980599029))) (node (node (lf 1368227) (lf 1008923977362178134) (lf 1368227) (lf 1368227)) (node (lf 14295801989) (lf 927837188266770478) (lf 14295801989) (lf 14295801989)) (node (lf 1153045214564942040) (lf 909832139498405930) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3178765) (lf 6936741460621285212172) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1204363) (lf 3178789) (lf 1044912086343876620) (lf 1204363)) (node (lf 100617059377319) (lf 7084252365015470014480) (lf 100617059377319) (lf 100617059377319)) (node (lf 7047012361) (lf 8043744286519220420662) (lf 7047012361) (lf 7047012361)) (node (lf 1892515) (lf 990896933328093234) (lf 1892515) (lf 1892515))) (node (node (lf 95118293082253) (lf 3473755) (lf 846766893926121508) (lf 95118293082253)) (node (lf 4094009357) (lf 9298113855443775946768) (lf 4094009357) (lf 4094009357)) (node (lf 102157552558725185994768402) (lf 8265123247394833252438) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16980418733) (lf 1099000917779185732) (lf 16980418733) (lf 16980418733))) (node (node (lf 14295408773) (lf 963859940119330832) (lf 1044943972181000248) (lf 14295408773)) (node (lf 12685041813) (lf 9150566931048665137180) (lf 12685041813) (lf 12685041813)) (node (lf 48934106587159) (lf 860285394758287372) (lf 48934106587159) (lf 48934106587159)) (node (lf 9150697582724241866934) (lf 1098999263142862940) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 270351) (lf 878307492667850806) (lf 1098993765584617552) (lf 270351)) (node (lf 106115557187757) (lf 8264961094718503436332) (lf 106115557187757) (lf 106115557187757)) (node (lf 68725718605853) (lf 122606552809508) (lf 68725718605853) (lf 68725718605853)) (node (lf 115457138689183988937637950) (lf 990895278289027080) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 4630814725) (lf 3244337) (lf 9002776801278559600660) (lf 4630814725)) (node (lf 57727112241189) (lf 756683909751963664) (lf 57727112241189) (lf 57727112241189)) (node (lf 12175328519691862294538) (lf 7896134310629814681664) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16443580645) (lf 122610042732600) (lf 16443580645) (lf 16443580645))) (node (node (lf 11745222795) (lf 3260771) (lf 972867685371740196) (lf 11745222795)) (node (lf 25841409253391) (lf 7084306414808068325404) (lf 25841409253391) (lf 25841409253391)) (node (lf 8929206034056095482002) (lf 12818571320) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1990771) (lf 945866978798223434) (lf 1990771) (lf 1990771))) (node (node (lf 14429905047) (lf 981874339434151964) (lf 8560172059089269456956) (lf 14429905047)) (node (lf 31339772796967) (lf 6715398561528040243240) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798002144061571222) (lf 972882532268441612) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905641238745) (lf 81369229328392) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1237135) (lf 1008911880586788928) (lf 1237135) (lf 1237135)) (node (lf 532543) (lf 927836088755142700) (lf 532543) (lf 532543)) (node (lf 15101305045) (lf 990896932388569124) (lf 15101305045) (lf 15101305045)) (node (lf 2105473) (lf 118753162035208) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13355901063) (lf 3408193) (lf 882786896194338836) (lf 13355901063)) (node (lf 11342758052) (lf 7084333429808762830864) (lf 11342758052) (lf 11342758052)) (node (lf 14832672909) (lf 7896161339924160348238) (lf 14832672909) (lf 14832672909)) (node (lf 16040911047) (lf 1004418178241675324) (lf 16040911047) (lf 16040911047))) (node (node (lf 10738606222) (lf 3506553) (lf 1044926379995037734) (lf 10738606222)) (node (lf 7583686697) (lf 774704905331245084) (lf 7583686697) (lf 7583686697)) (node (lf 64327403610133) (lf 107764957872136) (lf 64327403610133) (lf 64327403610133)) (node (lf 68727329415253) (lf 120952655151184) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 14698127515) (lf 963877533915988008) (lf 8560181070686570725444) (lf 14698127515)) (node (lf 1405158271937331240) (lf 8265006128515753967656) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 136903762043093) (lf 860290892853379092) (lf 136903762043093) (lf 136903762043093)) (node (lf 16846315739) (lf 91263223513096) (lf 16846315739) (lf 16846315739))) (node (node (lf 15100813469) (lf 963886881576763476) (lf 15100813469) (lf 15100813469)) (node (lf 140750441922720) (lf 6863008546213539004462) (lf 140750441922720) (lf 140750441922720)) (node (lf 1827031) (lf 990883183862710310) (lf 1827031) (lf 1827031)) (node (lf 17248821441) (lf 666609716033650700) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 13624500363) (lf 3440975) (lf 8117513229723985657876) (lf 13624500363)) (node (lf 129205167055019) (lf 7896071233846752313360) (lf 129205167055019) (lf 129205167055019)) (node (lf 1071978770998018190) (lf 1117005965339525198) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1117020816129425576) (lf 122608700489796) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 1220629) (lf 3539327) (lf 1044928579018293290) (lf 1220629)) (node (lf 1466419) (lf 864776897878818844) (lf 1466419) (lf 1466419)) (node (lf 134705007239381) (lf 120952655151112) (lf 134705007239381) (lf 134705007239381)) (node (lf 16980549845) (lf 1044957723190165586) (lf 16980549845) (lf 16980549845))) (node (node (lf 85837127663780156267462668) (lf 107213927350316) (lf 9002983993249698086980) (lf 85837127663780156267462668)) (node (lf 9224227824150620029098) (lf 9150593959243499175976) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 104576584825608357357895706) (lf 972882532805312532) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17249050869) (lf 972875381952888840) (lf 17249050869) (lf 17249050869))) (node (node (lf 10773096719422698307588) (lf 1135024766928781398) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 127008023109831) (lf 981880383795314734) (lf 127008023109831) (lf 127008023109831)) (node (lf 1153045214564909216) (lf 1004418177033715754) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3326221) (lf 891789696731381772) (lf 3326221) (lf 3326221)))))))
set_option maxRecDepth 524288 in
private def p30431 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b6491851fd87c647f22e1c1df0b8548461e09210a55b190442251e1879247828e6c5bd23990b2e1e682ca85a30f3416844818bc21202141c1f905050a1e0fc8286850b07e414245898bba1622228c3ed08a111ee2f0847a88f3178423c447f8bc211fa1a7c3cb069d0d4e1e5835286ab0f2c1aa44b787de12da1c2c3c907090dfe1e4837e86fb0f241be423383ee08ca11ac1f704690a260fc8288897f0fbc25f44b987de12e2117c1f7045d10261f584088a87177c2a145418bbe150229fc5df0a7d0d361e5834c86a30f2c1a8431b83f60c6a145c1f90515102e1f5840a880f0fac203440387d6100a202c3eb080912f61f784bc8a77177c29d453d8bbe14f21ecc3c707b117ee2ed85fa8b2317742c8458d8bba16322c5c5dd0b15163e2ee858e8bf3176c2fc45f78bb617da2fec5db0bf94a2e1f592aca5131924945527d87de49f2931c1f924c518ae3159288a4070f2c90152b780b208c2166c22f04661984166480b915a202c083489591722252426c8db1099233e46786e4a56b078406f52b382ba063a467c86f119d4ac60f183dca55f491c46752ad80c2199c20552ab83f61d743ab831aa553030c05f8028a2e7187400e8230a1b70f2c389813306a141f62e987d30bd5418e17482eb150940e681c84c509be136c8305039a072134c2679062a07341f4273917289770fbc25d5037a06e40e427390daa06f134c2679036a54f073c1c5815302f545de27384d322ed203e0a985d72546126444d889d11ee23ac407888f02f6067429552a58c7a19fa40bc867102d4a8e0ab8755093215f2950c1e102894a7e3ae837e8bdf174c2f7529d8bbe176c2b8529b879604cc1a6529982b200a294bc1d10b46174c3e592410e564a5645988d991b62362949c5d303a2168c2f552919892313c24c8c52a51f197433d4fd78c9a3f5a8c0d087230213448d644bb8db212ea946c3ef07d2145225dc0fb097515ee0aa84990af54a2e02182b304294a2630e801d04650e061e48380a50f06b40db81449077216c41d5285836a070c0a25283a4ea07640db8192a50303c425e527f863600a413e8165070549f62ee85df096d49ee33286610f7949e613a837e860b07cc1825277898e13447d5527583b205125f8c2e517e149ce1f780f1097549c63ae8380a4df0fbc25d47f5915a1fd2936c1e1029949ae343862ca4d304cc1a9526787d6196c20343db878e078c1d883da87070f241c1526587921d741c152638d2a01fc14442cf879a0b3a930c3c703ba0f6292fc2cb24bb1ad4358862ca4b7496c8be841f22b5496e215841323250f7e3ef83dea4b320cc3fb525781a2034c79552558f561e843a552538f861dca928c1350a7d21e61f2868510f24932927c1ad036e051a926c1f100de09ca437c8ad10dd492e0d681b7029947e6073803b09a647e4924d1f1020d491e456880a901b216c4064fd7809608527e4cfc909ca13347e64fc99f92134c7eb52458c32186c3b451cb8cce472a921c63d0cba4882115c7b10f5a08ac16852418aaa17aa23ec5db017a11f291fc7df03d60f7291ec7d907b948ee3e383d6a473174c3e784950bd948de91087d50f7948d61f585e10bbe102a919c1e9243d053e3ef814e908301bc13840e191c6210206dc0e10362036a2ffc2df05ea297a0a7c5db03d617fa06cc0bd01b1052e0a581af029d48c607d84be868f0f0c1a3522f8c860852916c02923a20c5c1a8522b8366071406c52298ba617b40bc9227916220464758810a44b078c911c135029948863ac87570c59487e05d80de842b07d410a423183ee08c28e5c1f7239548761e387dd07bd486e1e383dea43305542bf51df8bc2031c8ef521790c622de45c88b6a42b01040758028a42704cc0f1814ca4231d540ab836e8b87176c2e185fa833302ec0f380d6832f065c0d68198a41718d4102520190421fce47287f28e9b482c90047498e9a1e8c3a4520ba41610ac7c6520f849e0a3c101520d8f1a0ef2905c647222548260f68295040d481e0f18148830702b40c181850391481615d90e6a4071c7409f8350a40318f4898487390e6238c43451ff819a3e328fec637007a139c1fa51fb89a6039c08451f98c72081a8fbc1d1035617ac40c88f7115d47d61f386c101ce128a8f9c10923e32094404c8c5101147be43988e30fed47b639a873b0f7947ae346862d00460a228f4c75b0b19479e03a80aca3cb176c2ff51e38e721d043de51e18eca0dfa8ebc0050006475a075c0ed01d607228efc6b708f947761e682cca3b7178435b8480a3b3017c01451d78d860c128eac1330289230e2f0847c9113238c439483391c620ca429c13503911fc63f888528fd31fa444447e58fca230a423c7e9108d210e43a88d3110d20b641688e5108521e621e87ed8fda20e2164c3cd05911fb63f68878906b20b44728834908b14141fc482b91c620aa1fcc3e907f120de42288d3106d200645a88cb1001474e09c813d0051474609d81370051473e098812f00510f761e383dca39b1d6c0af858ca397018411951c990aa23dc47351c7835e06dc0ca51c583ee007430e8234a387104421584271f69080e0f68202a3831ea43d0815d070146fe48689c5122e46f61728988921b24344ca82e1125546ee17191b985f22972486c2e305f224328dbc05900ba07228dac2e305f229a28d9c1d707ad) (ReplayFast.packedGroup 6 0x4e429cbc1e525a31f5c968539582a61d4c1b7534383d64d0a9c9c7c50b2e17b29c8c1df0bf54e3e3ed85bf0bf54e363e9938b83aa12442f753898e1604b41a4537383ce487297ec39b04da4bf20ccc1e7017606649b953718b4a05f247ec0ff11f92dbe2d28b6e8333066403a81e707b20eb49b848f3872623ca9c3d38704b6093485353879f22093c7a75385a3a200a41858350a70713b42a1521580ea07e490a53818b3e167464c52b9a57217aa9bfc7970d790dc60a983930ea60dc29bec6190c1e1a925e9d37d17a61664571537d8b2e169456d537b827e150a9bcc75125a54dde383872e81eb03e407a81c8a6eb079c90d5373a3ba1e9490d5371873a4dbe3468288a6db0ec4987536b875e49829b4c15d074a063a9b3c3c902ba07229b2c56b07f14d8e0af84490b1d31fe05080da95272a4c65c8ab5091631fa549ca93092a123463d4a939562122454953618d6e031c23f534b825a4d2a9afc0750d071a34143437190aa0dc2340c6810c1e1a0a08fc0c3044e0b3a088c111023e00a29aec4a70a7d4d3635b934ca6b70b240df8354a6b31d443ba5339a67205ea237c46f26af220445a5355826a15029a9c2f705e22cea916c5eb245a1dca969c7c525a54d4695482cea6934d2425387ab0b194d3e1f783ed0b154d3606382cea6971c2c1a35349894e162c29f844b23a54d1e8ef926324d14d1622581670b1d4d060a6814b023e473a978c443268121fe978887ea6871f7c2fe53418f421e9499fc58f267b06e4461533b902e05f299cc81510b123ce0a9875311e605f299bc04101594cd613b91dca6670f0442a87ef06de049c17f8350a66305542be532f8372163a996c66700c21022934c0c724d14cae04687ff10e14ca63348266a64f028406c5325a45a17aa991c1b901bd4b1e3ad92c68a3f216c0aa87510356147c2be53218a1a0fe298fc16907014c7644888b2a63722744585319902a218a98bc7ad25a94c5644688af0bdd4c4e09a8542a5f7054c97d531182c2072297dc39325f54c3e0f3923c90fb227443e530d8e2a1ef2369c6d30f794c2e3d282cea613218c45b85eea60f129c2c687ab0a7d499613a92d50372499291dc39324754c162d287c50bd94c0e3ec92b0a60309d43d087a5070606e496a52ff8f5a0e0a97ec15325f71d4c1b852f98d1a0a1297bc64b07f14bd614e8ff890a7177c4294117919a217a086c117021a00a2979c88311814bc6448852ca5df159491152ed82be4b1a975c7d70b8a49fa974c2c9059e1ac414452e783c24b6c972c1bf02894b8e05a8470a5c31d9c2c852df8a9a0ff496ec70b025a14b291dc7530b4a1f1491d52db83c2035a96cc13306a10c663b0816106320e1296bc0bb25ab09d48ee48f38eea205e40b88f2a5a748ec2f652d18b8a17f241dc1df10754b3e32d8478a59b057c2c752cb8d5211ba964c1550b3e15fe3a8857ea58f110c2c752c583b2046c0c852c38886477a960c443257f05a43b3858ea57b028c06e52bb8176477295cd22702f94a8e90b85eca52f1aa41fe8470a4ff07a42fe527982aa1d4424c857ca4d31adc8ee525f8ad617ea921c7510af949060df814ca4771dd4916c8cd11610f7e1e383de9077171c2fe481b9076206a914c1dd243548660f1921aa41f06ac460520b8ea2232a904c7c50b4a17aa8fcd1e7015a02fc16451f783f649fa407c59d101d060e0208182a3d70f2c91651b38ba647da166c1f70599418e1e5926891ff0f3492f48fd83a248a247dc555252d15ee2ea857a91f31f2c92048f783f247aa475c2e720c523a62ea92a290f301bc43c48e5879a49e22ffc2f70bfd238e0fb924291b70efc91d48d383da47e2420c6851081232e2ea9218917318e490448ad83da482a450c635241d0c060f9830083ff07b40ff427383e209ca138c1f104e111061f284408bdb174c2f6434987860d2210ec1ef043908660f78218843707bc10d443d87ca10f2102c1ed040908060f68200840f07b4103430783e60c1a181c1f30605219e1df91b287af0efc1eb43f587c60fd2250c3e7094112761f3849c894b0f9c252449f87ce127a2bfc5d50afd11be2ec846e9033219c40c486590ce21920d5c8b90355205645c8814910722e4441485b91722282006c85b001920a642d88288fff216c3ff47eb915a1faa3fec8ad0ff9232646588c89103232c440489191b62242466c8eb11d12276475889c90af23ac42b48bd91ee22f23f7c8f70fdd226e47b889a911b23dc446487b91ee21ea42ac8f710a9212e47b884a918b231446648ab918a22aa44cc8c51131214646288509153234c454487591a621d241fc8d3107d1fee46987fa912f239444b484f91ca213a40ec8e310391f8e47187e2910b238c442479f91fe1e7a47ac8f90f3d230647e879e917f23ec3cf48bd91ea1e7a306c8bf0c19207645e860c9037230430641ab903606aa40cc81d03551fbe40c81aa801b1fbc00647eb8fd600323f3c7e700191f8e3f1800c86df0f041b7437187820dc22bec5d50af914a62eb85288a57175c295452d8bae14b2236c5d908d911c62ec847088770f9421d443f87ca10fa251c3e7094517ae2e985ea8bcf174c2f345e98ba617a283ec1d720f94a7e1e4929ea3d317748f443df83d60f7a928c5df24a149c61e49270a5030fbc940523983aa48e2926c685249908ae061822aa463)) (q (ReplayFast.packedGroup 6 0x1afc17f8e4b115a1b9211ec255047608f466c467f8e420c7ca0486130d7e186c19381fd27a619fc12a821707923bec7918e6904ca133c3738ccb02420e345a9467f84aa085c0fe867e99eb095410b825e99970f1c0908b5a8cff097c33f48ada7a60bfc72584cf1c750bf69e98255047e0bf401f8ccb064e502435f88ad104a23142158cf51a164fec674c4cf0dc9332e17e8ce90856332a674cce905f933be35f86e499d300fc12a823f115a4f4c674842b19e933a6413886f19cb13441fa47e5a7de209a339c45b1ce90bf66948255047e0bf4456820100760a346b193c9063e502a17ecd29103e208c410882b107e1f9412a8653047e33546f88ce50ce60954329823f051e0aec17e821906b238ba672c6bb1cf5335e15d8df099ab0f241e6868d27ed2fde0368575087d095675984611d6634147378cd51b961eec0e281b3079a0f1c22a847f01ba09546978d351a62374c35d846918860b845fb42559d6607140d980dd08aa48ac6748cef1a0a18d466a8dcb07920f346728255019a080c41387fd27ea023466b80692839335e6828cd51b9637d420f8cd6a4573acc1f8942519dd3ace6828cd51b963acca1394169d67341466a8dcb2826337a74ac24f040537ee12a88ac9a0b39bc6828e6f19aa372ca168eb29bef09341014dcd819a0232677ccef19d337346748cc7998e00cc0168d28998f337c01c8cc699d333547378dcb08aa48ac6748d0519ca331a674ce6f19aa372c0168ce89b9b118466a8e6f1b9a00cca0a8d049b9b33547378dcc99df39bc66a942b19de11846e6d4191d2936a616b82ed17dd33bea158e6f19aa372c3dd81c5036606ec6778dcd1b8636a46cb8da51a2a4f8c68c845d090236b41558dbf1b6211a46d081950d7605d45844dcd9cde33546e587bb038a06cca0880d71be2381c66b8df51a36033422a847f1bf637346fb4cefa85639bc66a8dcb19de3a547598d051a8a1154066829300d63b8c76593f508d21a14751c7f7111210f2677ccd5038a06cc06b8dcb19de1154a178ce5083e10c4751542f998e107c6974cefa8323352674cd3501a6374a672c1c50f7611fc6728cef19d21aec0688469152150b620c8ee2a85733547378dcb284e504c68254279cde33546e5842b08263acaa12ccd5051a346414e828f284a118468d52ad8d9a49ba737c1c10366051466a8dcb255a39bc66f8ce5081a33ba737d2ad19aa372ca138cd51b9639bc20c8e7aa55b0f2c66a83cd0cba08d400792ad285307040d9814c9c97392c1938e0ca84f104c2128ea2a84b0a341478d191be1508e07383c907964f4c18d86cf1e014f8619883370c7e1e2c9f0542181ca039c6cc93d31b6d507e15b941d8d1a0a2aa0dc73f0cf1206e342881b249950666e594179cde107c66f54159b96504e208842b19c934661e483cb079a0a1468c8282a8230a9c97c540fa81e18d43198da4a81f3a5431d8dc2a81b2ca41708b2ea81737c414a8e4ca8130f241e5940781de0c6aa02c2f905ca2faaa01c4d109ce138c6db8dc51b7e1b34a00c64527ff1e1c38153fd918a1b929fdcd0b0e4a33629fcc6cd01e213ec93753f780ea0a2a9fac06b01194f8e1e483cd278f1a5403f828a9e171a1421e4ddb853a080a6ebc0e5278d374e3dd81c508fe35146978d311b9b11a435d8a909b970f2c1e68d958cce018411a4d539aa6365478887251e15365639487271e45354e71e8e450e46392a68cc619002e08d266accd51ba6354c6ca8d19006e4f8a68ccddb19aa374c23084551a32375c0368dcb1b9a209c3fe93e781a202326e6cd191b9a372e6a98d9527ce0a5c6e54cd59bb6109466a53f380de1a1421f53f18f1a06341de53ef90de0fd29f6c18d07920f1c9f5c78b27c94fa641288c50dc54f9e14692f8a7cb0ad41de53e388c234629f0c73f27bb1b3438153d58076041a9e9c3c90796374607d86d90635373e02492ac9b9b354c6ca81ff0496373a41bc1ff279a0232000c001000609cc41b83069aa70f241e393d327aa4f246e593e127ba354c19183291b9a37441b4829117494f866e781c103660f446e893df865205129eec0ff27ad4f261e483cd27914f6e025864d8c9a0fe29ead3d527b30ca49ebc1c1036605129eacdd127a634649ea8dcf038a06cc1e38cd501ae0f440668a4aa7ab0a646e592f987920f3497c53d384124a2410493d327aa0ac46e8480b860a202c42452af820e4abc37253d59b9e354c68c81b303760f341e3838702de0f440c78abf15ce0b7c57f53d3865237446e7820907a234640e281b3078e335406b80cd04ae28d29e8c06b011d4f3e1e88364a79b1fec411532180924c829e5c64107f14f2603a8282a78f041c8f888aca78b00ec08391f104094ee632081c103664ee2939c52f24e54f0e29793c18cb610229dfc6c701d21282990c64b26414ef602483f8a7771b0c37253b987f201240a253b78d9a4a029dac12102914ece1e0875311794ec60fc81f705951b4e36b86d2a75f1d4c3ba533580524aa499a53ad807607fa9d5d1dd059e09e4111862ca753079409a85fb0f4615029d3c7070aa21caa9d2c1b111854e8e0db859088df0754059846f0bdd224e05081db03291e460598893111a220445784710f224e2a9d0c1e307b147660e480f523b14e7e0b487670b1948b63e2922ca73b1f6c3a3539b816e02e401453998fb6) (ReplayFast.packedGroup 6 0x6240c68d5709c6139c70f88ad1c5106360c48aed173a063427184e1099213546c48d8f1af208f46bf418d83122bb45ce8c0909a21374273818d1e3a3c5c77a8f05047b18fc366873f0f121c0a0c6caed0c7600fc11e8205103e20cc0708337031a09540f7821707920f2c1e683c70f160ef414682bb108211647228261067e2cfa22cc4e709ba134407282550c7e116433f8e3b0e060cfc35f830488b34f8422c8ec2981309546c193ed1b1e08e426d8d7f099e35e431d803f04aa0814607881f0c0e193c32a88891ace14bc201840908ce006425c85730b0235b40378440973b30245ce4c0f8c7600fc1f1825503de1b0c102881f103a1a1422c8d6c973b0954329823f0c7600fc6ad833f040a207c4158b9c9813095411f863b007e138c2738205103e20ac607818d04aa194c6048e40981f0f241e382b5077a1e241e383c9077a1e3478e4c09867e2e7615d821895db204c1e483c71aaa138c2738e031c1622b60c693ea831306244098de7115a37ac12a83cb079a0f1c19f8be3181e0b545ce48ad8c7600fc576481385524f220c4c189066d09b646c8812831306246ab863b007e2bb412a826d067e356a0c4c63b007e0f241e388ad01ca0ad43c4818884db0f241e583cd18122f8c1368b9c915b18ec01f8255115a3832668c0e919a1341631d8cd9807e081a66ac63b101700fc4054cd18d8e128a605c2bb1081301e17e8330968f0a3414a93c91be12b9615d8ae495db0a34405c7e5040d1fc643288e08dff0aec12a409f85fa369404f8d9c83130ef40b68109101221b41fa41879a9e139c6e2409f9a2a027c3f881871b6e13442678d4f065a37120c3c7f1031213046cc8255067e085c1e483cb079a0f1c0c38d4f09c613746df8dbb031a4f841de8dc305521bfa0c3c255042e0f241e583cd078e061c1de82a91b2e090415d825f167d1fc66cc8255067e368412a821707960f1c12083d104be2d120c4c1891b32095419f87f11b4236641e483cb06661bdc605836919aa365a3f8c76b0fe20cb437b880a8fe306246cc8255067e371431b86c30dc623443f88363048e3342424c6210e05202e2608d4f09a2139c27184dd1b6e37146df8dbb10161e2c198480b8d9a366412a833f042e0f2c1e6870327c218446e18cd90dff09246cb826105762cfa0c4c72109820624a018d4e831336641e483c70dfe37142708dbf03120ccc15a920c8dff33546cb8255067e0f241e583c7065a36841b483d1180d027e6cc8255067e345404f86050c6e371466a8d97100a353c37f8db701d236b2402c0e5007a202a04fcd99013e353c12a833f04aa085c1e5825f048204845a346ff87920f2c1e384fb181e302419681191b420e2c576409f9b32345404f8255067e09044248db7007a039407f81c103660f2c0838803100a052441580e1109e0c141af86090d8608646e282e109da29ba04fcd99007a039412a833f04821bfc0b6809f02124f244018d971056038415d8beb8432182418246ff9b3203fc12a833f07920f2c1e683c719aa365c15d8be306620cdc37f93e4909300f40728255067e1b1c18293ef10910bf69e982fd1cf6369468a8db71a0a371419383211a9e36746d084d119aa365c780825507920f341e382bb07a22f9c5f58ae707261bfc5f94f019b4233546cb81b30376064c6ce8255038206cc1e683c705760f445f584ff0291341617e8e7b1b4a345468294091a9e00f41e483cb0636038c9e98db7099e374a77dc871101b20340834d05a7a636dc26786c10c4233646cb8d051b5b118c22d8dbf1b5a01bc34285750946210c21f4d058c4233646cb93d31b6e133ca108d4f063e36746828da09beb09046fa4e87854a4f22317c3d104aa09041e683c705763a1c3174eb39056086a743c209168139ee19193d69ba7041c404886d23f934d6717862f84aa0f341e382911a690bf69e9825503fa0bf4317940f0c7618e46948e811d360c8419386cf19aa38bc7268d631be208ec01d8e6f052a4eb44139247020e130426684c71d1e3acc7434b53807e08f4102467f89ba1344777873f1e0119ce26783f485fb19cc01f867f05fa4f4c12a8dd3047639ec6c48d791df6363c2678b529df74f4c6bc8255047600fc3678205104e21bc1fa863f0982130c2648d7f1d66360a73dc2551ba608ec339803f05fa4f4c102882710de47f473d84c109ba13442718efb1e023bbc77a863f0d9e3ace39f93fe9cf7095401f88ac9cdf038ca114dd38ce619fc11e8dd29cd31f941014dd39ab600fc9e98e3b09a22d4a685c63d0cf119ce33f93d304aa34a47408d63007619cc6e98d0b1cbb134c07392489ba7032401d82551d360c847178e4d04760814411883f053637d46e94e4b80a2019a339c6731ba733546f8467384aa08e401d8dd3051a080c40f88330ce5374e12a83cd078e4f246f8828f057629145c582f9172919fe17e82552812188418f867f1a5238bc7268cd9047637c414a8201103e20cc6e94df585760f4417d4dd399b237c412a867383de0aec42086729a6b0aec1e88b8a8cff095401f867f11a220a4685c2390409341612a83cd078e0f4415d812117d533661e483cd27ed22b611d8b528cff00fc18f832727a608f4102867f104a21444568cd91a0a133c9e78e5c9a0b00fc11e8205104a21449e78e6c99b300fc665c23d16a71f9410248ada812))) (q (q (ReplayFast.packedGroup 6 0x201c49e806b03e222847608ec51cf218cc01c83f510d221c44428c0f0c16306c1938e16983713ec76083e70a0e3b1426085df0bc203a4250800d0a3a013c2028ea0981f22141f3806b03e20c9c70b80e90d8e1284006881d0a3a013c32792351d41228634288a11d0a15d45fb88770fd233441938e1491431a14319803907ea21a4438888910522fdc19788a11b7124f66f98df91bfe381431980390aea0fd4434888519a20c9c6f4480789f61434260808b100e0cbc6d38dc11b7236bc319803907ea15d4434888519a20c9c6cd48078a0e13ec28684c1011618d401b87fb127a0aac69d88070bb6177c2ee8e8b1d0a39e42ba8bcf0a9a2f2249ec4c10a1a13ec28387fb0106177c0da81bd0bba065449e8e8b1d0a39e47498e510aea05d458b86fd1e0124f601b8635100f0fd431a8871105233623fdc0370c6a0a841968e511cce397c72a857507ea21a44428cd1064e3842302c72b11b222fa2f2d2950e6113c62778d5689471b0c373443d897249f4009861307f1040e942864b0a064ef2045c08b1a9210f42788103098239047678e811e1e13b428384ff1dfe363478d80e7007a15d42f283f50c0a203425145e5820613c47408f0f09da3bfc2838d8d007a039c2608efa89e3022c6a485e509e1040e0458d490bbe17740818eff097249f400c861b246a3adc2308e99081a3b9a278c4631e35040e0458d4908c63c6c0458d491c823b3c2ba8103099210f62308e988207176c2ee85e1191a36fc630408b9c823b3c0e185df0f6a17742f084f101163c6c4038e990206353c77f85750ff613246c68e491a12104c75b928b1bca0d4c1938c1b067e389a081c8071d32040c77f84ed0879040e045880702423c6c7208ecf0aea020c0de92c509823a6401c806d07ca365c2ef85dd0bc236340b880e7127a2c14081880307fa1f8c73d8eb6900f070c0da88070a0614340a3480781163c6c3228e411d9e353c77f87fb277a36323fdc083036a06f42ee80ff02e206442ba84cd1619022e78b8c0f1b1a1e1c04584ff087b3a04787408b806a3904767806d0bb617742e78db702da3b9c0858803100e202444487fb10da022c1fa8603090e10f2607c7870bb617742858e0289e33c9c2f28f1b09e2303c6ab8eff0d82176c2ee845d1d3200e431b84cf07ea21b446286e70ed6380a6e9c7452539303e09084f19e4e177c2ee8d8d006a47cc6078e6b07de48c42788e271d3203946e94e6b9e4e36348f980351dfe039c74d4c0f9b1a00d48fd8eff181e20244368f1c981f039c8f980350bb617740818c0f02da39ac3c685cea3f747cc2ef85dd0972038c74dc45d1d3547ce2738f169e3b47f478bc45d1d31179694285e51e2e3bfc0908d569e2f04847208ecf0aea3c9c74c84e11b2e1e9c2ed85df0f6a1774646854d1e1e1d142b845e59c823b3c6cb8647009213e477f857507f21e9c2ed87b50bba141478787430bca154465845e58bca3b9a780c5db0bba2c6c2a78b1e89f313e46ab4b158bb6177458a8c930b32326277ac5dd0bc201fc34a84509c8311547738e99081a390274dcdd31d313a3e00b80ac9d0310a46844e7b809e1012734c5df0bba3502720ceb70bbe17742f08403080a186400b84509c7700fc7344e2986a20d4c1868e1f844a18b2706c1212509380e08c85ce9b7f120c7734db789ce13447938d4f1dfd36b605192da9b2f3b9c2ed85df0bc2365c6358485194d365e773848f0bbe17842418c6c9b07070c2ed85df036a35b42a885590aae4ed46434d6d9e1e33f42188edc9acf0aec10d4d5b81e212fa6abc5df0bba352a6a7c6cd24f9352e07884b89a830fbc9184d3b9e123c6c2138e929a632c54697c597161934863b381690705347e2e985a10dc223e494a872e9a370e9c9384d158fb649fa688c0570435335e30584a297d70a845f54ccb8542081a607c16f23f530263ad8588980f1db458a4beb82de47cc1034be380da02325cec15f0b2118369fe860c901b2034445478b8e3a4dea13dc27b02ca0df2005c0e9060e1e2c103400180021814100881f10660384005400186060004423882503fd2d4e11c820280170c0c180860b001609ca5a3c82710de182601f863b07e906261c986e6813f18240c4809f0c7600fc2608cca95db18ec5a948ad8f9a1bfe1eb87f10e5d19fe15a83c9078e4fc2304c189013e0bf412a8e131a52358c22c82550472039401d88ad1d361824726867f168e07fa33fc0e50982207c41380e1248e0c1408486c702e63a042798e8e8c1300ec07282550c1208620c4c09f05fa095460381891c2634a46b18813007603946f8867f0dfe0aec10c48ad8c721b0c10283050f17038440f46ff84aa08ec71742198dfe207c10286050c020c1441682188dff20ac0708bea8cff0bf4709845904a918264098cd688b30cfc717426f8dfe37c20c6c1c1036605220c4cc07013e0bf412a81c1036600fc31d81891a3e3444072818d1a36348419f823b040a207c41580e1060a182435f86c7043a34ec02780571a5e05241e483cd0a5e10249378619003e0a2a0c6c18d1a4209541e583cd067e0aec5f1423d8fde21720c6c0e50c7600fc26884e309ba139c69d8d411a7e352c3668d2104aa0cfc11d8205103e20ac0708889060a0c04305860904320874137804f00ae34bc2978405096e119c2b98581088234c20c4c3c9078e) (ReplayFast.packedGroup 6 0x1b92006ccb70b3232ea003c037011600142ee85e1053a0f9441387fd0d16115422884f100d24f9c73f4005801a013c002800708ba022c24d8aa903163a12003c08b0a16140422e80370c6a126c003818910e220a41f2c0370c6a0a7474a4189884e10f2003ce8b085a39fa002c00d009e126c04587a7036a06240028007007211741f28e791d0a369c374832907ba13e4260850b0a023a7c74586310d821c8c58982a71be61a1430644f989361174742808b0317020c0e381b51cfe037435d80d10bbe177449e4189961a1b74006804f0936020c04587a70bb61ed42ee818909f21fec14f8da303161e342e785010e86071c2ed81b50bc203745498db489f30a343d781bd0f6a011c1948649042a0c8c1c086db09f20a7c1498dee89f31ee40e3868d050a23dc11182ce87cb369c194829f1ca10626006804f08ba022c586863109361e9c0da81891cf23a146d386e907ca1b0419483dd1ca22c4c1538df303e2206c1b4864c8313126c04586310f5e06f4504832903120c8c1c08c0f0c9e0fd4434887110da03843ff88c509f22c7c0464c0f80d24dbc6074b1f81a23b5c72d8e1b0d822c7a504c08b0c62126c6dc8daf099e01b41fa8a091b69062604586310f721ebc0e387a7036a06f419482a707ba47741c18c0f0c9e0fd40c488710ffe02340688e5a8c9f1b7424d84c1099e136c3278ef28313022c318849b07ea21c443687ff118a02340c480d10d823b5a607c06d00d637e20c4c08d011e06243738399185e0b945f34b1f8dce03a41c9830696270ca472886dd01161e9c3da87451c660f443928bb6961b00340278aa908ba369c1978e9e860703841814aa989e2022a504c0d1265524f654d8aa909322a923fdc7251b3d13e604793d100d201b49b78df889e310ac2118cf2893713d46ab443d9d163c543398ef2801b003402743e79aca10ac66741f383e63242027c04f011507ce64b85991625013e6bb8431199d00ae2ef85dd09d610f2006c00d0056013c1f3849b03e613e404587a70f6a1d0c27884f90ff615d42198cf88ff7176c2ef85dd1962153465144f18bb617742f08ef30aea32c463a84831db9126e0278d830e42176c2ef85050ae10f9e04583e703e63b121f3c43319d907ce282864e809f00ac006808b009e13c424d83e30c6600e41f387fb1d823b4c26486c107ea21a449e881d03da07cc6d783231c2d24f62ef85e10ca619446ec928b1d411fee0458633127a10ac3fd493d807213245fb887307e91fee2788cf887cf00ac006804f0936022c27887fb00560034027849b011624f4015800d009e126c01c808b0c6613241fa8869110a0f9c5048e2b064637246878871105200e46fd4a098c160034015804f0936132401c808b0c660fd443688c50dca1c942158cdc8937022c73c8e9f09361c9471946e98bbe178432986511baa4a2c739464d8646385224dce9f09e23a1426585750f4e1ed43a285dd02423242027c02b001a022c3d387b50e86013c73c8e9f1d16135c39186e91baa126c6ea81c30bbe1ed42ee8c911412143c9188e1506aa309c19f8e328937194c0f7872309ae18c41f285751d0a355c24d864d0d7e1832374ce8b0bbe1784945841b1ce5013e3da800d0f4e1d0c015808b0dd2013c39287231c7d1ba6374808a809f013c374c4271e2919362ed85e1086e31ec2cc811b1615126e2ef85dd1ab5013e01c86330bb6177427083f510da2314027850f1922325c2cb86e8809f138431985df0bba03c467784be80570034015804f0936022a027c08b0a0a3c242198d008057013c0158039006e3a4c3268dc0809f3c84027808a8c9f1e9c3da8dd2809f013c749851d8092128632383f8809f193c6ab8ef90d8212843188ec900da0f942ee84cf07ea21a44388885105220740278cd11c420c8c6e0851d053a2f0228ec28d0a39013e6ab8ef907ca177c2f0804f086e317a327c1ed03e637041918e208943177c2f086530ca237849458eb0801b022c0069285100e128424dce9308563402027c49b0fc6013c75880531a01013e02785df0bc21012250cb1f0c9e303c58684c919b21284671802d099233640368c1b011d3366197829d1b4d306e26487f70ffa22244138bf70c060cbc6d38ddb04a638ca586cd4f1619303e6a78575161b3a143fdc42b19f1193e58f806d1a9e193c2ba8e850c6600e41fa88710ffe1fec047816d02ea167c72f87891629228634686a48ff70cbc14e8db88c9f177404181b5037a193c4508b0c8c9f176c2ee8c8d1a9e05b40ba864f0b4a2c543c4832f0ff6368a58fce79127b10ac67648a1865a0652403c64b2779193e2ed85dd094232345e085a50d46324a250c5db0bba168c2d38bcf0d4632ca006c083011606d40de800d1b0e35c40c884a100da13043278885100e354431a80370a3a209c3fe886f011e0fd40ba8d651ac213dc1908d7d07ce3562403c64f110a13040e181b5064a35641f38d7d09da0522327c6fd00da17743fb881f0a3a35441958d611aba05d404780391aca13dc2818d7d1b0215d43948b1e8a3b18d401b820689430034250829f1ac11286195829d1aa10f9e2ba8cd0801b022c260850d09f6141c403893d00d607c44508f091df23b2474983e70d0a18cc01c83f510d221c444283271c4203a436384a1001a207428e804f0c9e48d475848a18116130428684fb0a0e)) (q (ReplayFast.packedGroup 6 0x1f4c9518866a7cf1f3c2f745e78f9e179a92dc66b27cd17062b585c10bf5470e92d91c2a7df4fac78a53879b523b0452a8e7b9cf62ed278ad38720ce3c545da82db172942c6215841f21614fb67ab90b30856430a9f5c6490c7a09a277cc55909063be29f3c55927c14f9601f83f4a7c31f3c45a85ee8d73483435c53d78c2e185458653d597660b8c5c953cf827e0d4a9e6c48f14a54ede01f82049d673acc40f525f8b7e497a9dacbab05f22932400c7a52431035640080d49a23195468853ab8926121452650f9a1e643e42098f70a7532e6c17c8a46a72b073c9c7c39911b54e1e8338f1516714e060f480dca6f7122459b5379806e4fd49b8d3cd04054d8e3d293748337055499d93588303302c570417f82fe066c0c04f218ad63c829afc5a51bd2489c0c04ea189ce3352749ce9305d63a82749ca1705e22ae241ace99106a2ce452a82dd172939564758e931672395452a5353880e030c1644e5ba57a018472d5335993631241ac8c1ca64f0bbc1788a7ca6130bbc1788a86a60b0dcc19b52ef96c20d645a552ed98060b5c55a524994820bc45c1480589ce0cfc36188049b5336a417782f105b2297a86ad0d51f2209147af50d584b6090c86a4f4b84ae09047a54e99a4920bc416c82eb145d23ae74c88eb05de0bc451a52c78f96179285fd0bf258e10bc2108f52a58f42cc2148f56a17f3d6485f84252169419e83382ef05b20bac5a052c581764ad2833d06716c20b545a152bd80c208c2847cf590486423a78ec0bf1e394a5e1768c430916315294ad29507ad47ee7ab91fb21654a563f88730a4fb1c2468f527985da31546218c5b03aa02cc24587cb08e24d5c2f751c39fa2470c7d552739f763f642088fb0a493492451f82d314cd492616b82e9168548d602f8535081136a66d48a8505aa299a833c2e705a62fba74cce9911d628fa6b0d0671ac24222918c7a523d53a3e0078e8e906b48c416f82f71489086e41a821aa46328b41728b28a17742ec9188f53081e3d52918c41d085242c277cc1d71df148ae430884d2711485e1908350a41b02f495a50bb9eb242d420990baa3f7104c85c4b97976e0b8c5cb51f3a39a0bd45d583fd175d47368e68b30a3d707a48f248e191aa23844258865069206741eb51cd87fa2cca793cb9b05ea2caa790c5bf184d3c7603a82c89e370ff42964f17a6a6295a78acf1505c60bd45944f15965e0b7c5c54f0f83ae156477c4f09949e0be45d64f018ce22ce277fc1bf01ad3bee83e921710cd3be63e9930910cd3bce5db82f516753b9e5db8ed385f2295a767c2e5172d3b2605e80de9d8b007c0564ec19d820b941718a4a9d832e2c17c8a448bcb15642f285ee9d6f087c8314ea185ee286274dc7090e613a6617682e916c13a562458bbe9d273a4c52582f514593a4e17b82f9165d076e0ed80a101ad3a2e0ae8380918f23644634e8181760b2245ac8b511921af273dc2e1172939e656682e315a539ae0d681b901ad399e2119006872f2e141cb8b609cb71adc6c64e5585e62ed2005c6c7001539262b4938e9c834ec499a4e2ba4ba4eaa713c62723d52a4e2ca8a92831301ac0c44ce5807a33925f5c03717d5347e3e08d1e9c43165c9bc4791890e1e426ebc03b1bad11be245846e9b3707449b84d498cae366a698cd491a61386e01d82049c2f00e41fa4e118ada4ed2702c5992701380e24292969bff167493c457b8b3a15ea47cc5d311f137ee2b293a89bf30e4c9ca44ef89de49ca6f7c5bb26c537a60e893049bcb16e49634de183ca4bba420c5bb25d907c60f8884090cf1f4c4334ddb855a4d7a27dc4fb276d0f6e3ec83da9bb317748e64dd585360a3c875480b8c76138c4054dd3a70e092c12c8f5c9b93195c32c87bc9b8307b43f1881f03fd347e2aa8d1e9b7f1c241a34d2184ea34826dcc07500e247726dbc5ed26ae11c26dac15f0b1936be0ef85f89b47187430a86789b3f367c212841922b5367e7da840d1f55365e0db81af032131e66cb8d9f090e124c63c4d9f9b2e2a3c2428aae9b371a1c31e862c9b2f124424784831521363632f84069b0f016c0e44d8384ae4e1a6b0c4e109ce421269dcd611b06352420f8d3a9b0735846988fa7082e3eba6b0cd831a92358469d4d839a623e926b0cd49086245626add0c3083242f269dcd3b22dd35262128d489ab3104421190b89a9310ac209918a9a7710c420c915e9a6334c47e184111f6534c6211840d1f7134262f080bd039133be0fb83eb0cce4882676c5d30bae32a266cc6af0c59335e2d8844319a34bc42fe81ad0362163c667c7ad11853246059848d0d5211c2613c1eb0fbe17ea60dc6cf0e05303e03a828898171f7490c4b1f817a079c95e4b1383b64c9a04dc6fd0e9102460ec92e701360244586d1cf02892a4e2a388e9263617a2504c1d102f524f617782f914a523de36183049037039c9e247fb865e4a12374cd31161d193e6328c9509162a6a326c57519ae2fda306c405001e0fe227cd1f127a904064139247020113c626986e488a3477411a443d81ce134c08343e7899e3aa20c5c5df0bc2100a006c1f10522302a003c00d164d00160458005000e11541f384550116062c2788e7e8317115422b808b09e2020c0da81bd1b4e3a4c1948e51032a05d406880830116071c0da80dd0d7628a20c4c299011f05d4047404f8d82) (q (ReplayFast.packedGroup 6 0x7948f24e8186220e0268fcadf07322f724a3c7c10dc21cba433c1eb033e151435b8bbf01661a9c3d98eb70aca2e845e6848710fd16f60f58bc50d6e2efc52a80b327de25f44bf925d033e1e9435387b317aa3a542de88671d6e2e843a386cd0aa621fc9288bcc90cf067c0f585bd0d6e2f5474a8bbf14aa02cc35387b30a8a3adc2b3944b174116f635b8bbf17aa3a5452a80b30d4e2f145ed855503aa1f2c2f788af10f611c41fd88bb10ca22cc46c87ad0f4a1ecc90c8eb7176a2e841ac88670e12515468f872f070e19a45ee86dd0f1e11742de48e19e0218b20f5c94711c21e940f581e91d0107ae470894703d61ac435a93ef0f663c5c2b78ee78dde4e720f5c1eb243925ee2df927e928f2384919894711c21e944bd854503ca3b9c2fd8557282925ee470819f0d6a1adc9f786a70f664eac33c8947276a3b9c3358eb727523784201897b149629441ac83fd223d25ee17c80b310fe2eba4a3c3df11c124f646c94430dba4dda470c19f27de20044a3897912f62ecc49e88e101761ad435b87bb0f72078496d91cd0806024c04e91cf028a03ac0148b9f8442018a470c6b50d620c543d98bd711c215142ab944928822f0a470c6b50cf22f5c05d87d112f625e43dd87b90f66078496d8eb704ce2e7c0ed821704423c24384835915ba024c04e88e10716473c0149311174d251e96289469e1319aca2a494790021ac435a93ef0f4a1ecc78b89470a8a154c2ac8f091dce1bb43a34947a7de1ad435888011e2e1adc15c9403033e1e943d991f305f2075c9f388b3112248c47dc89470ace494436687469f73087c7dc523185722004a0191f303ae4f9c45988d90f9e067c3d98ee70cd6515475b93a8a3e7200435b93b50f9e1ecc525938b115e21ec648943d1002292c35381d524b63b9a416c82d060d473609a856724d93ee6186834e9e4f1e943d994529e2f3c5c17c897112e618b209ec53f0a7604f42034f0187de0fac29d4ef383f60fbc36c862c928f293452392df14a10c564bc897b0c59067e9f787a5100239540f0819f176a0c545ea894717b63a062b791e4928f1adc0cf8bbf100239549f78bb5062a2f544a38bcd07fa1ad42018b390cfa3c041ae911e862b51144bf925d0d6e2efc35a867d0f4a1a9c3d984830fa6075c18a8bcd0a9a0ff42f788b3115e224443d92df08e22e840d38f1b0e0e511c5ed431583ae1f4c35b8bbf090651144bf925d16721ad433e87b3026a50645ed8f0106ba179438483151741067e4008e5527de1ad433e86b7033e251c2018e8123e60bd43378bab090a462a740c6b50d6e200472a819f128e100c9f7867d1d0215bc9184e81a39a2cc42428ef31e02462a4a3c1e10f4a214e2b291e4833f251c9f786b50cfa20043d287b31d020bd40cf9453176d067e35b88011d020bd45d58bb30cde0ae4a0193ef0d6a19f44298403175e47cc0cf82571f71396e1868350833f1c1c2ac87cf0bca1cc40cf88df1106380a429c8011d020bd45d985590f9e19bc15c9403128e39540f080bb0f761ee409a88531cb63c9c1ad87091d36179446a819d03a2212c569834926ce056c10b92e89cb704d44008e5b1ca90c5618a878b0db24b62740c8010572500c4a393ef0d6a19f435b87a50f662cbc59b8b3103ae3a04a0c8b330a9a4f9c459889125be3c9ca23d0db0d9e1d12a0cc7a50f6604d42b387430d9a14fa740cb3710022cbc0eb87d10d6e2cc415c9403128e4fbc35a867d1caa51143538ef31e0215649f388b3115e224446c887b28aa3c9c09983151d02511c8e6941916653a0635b8e810ae25132a2ac3591d35251e4008e55288a1ac435a93ef128e18b417a8972a8a71bbc3a24e81827e396e18a878b0db2480a18ac6b10d6a1adc3d98e5b080e3a041aa8017062a0a22a21c70b025a1eb43d98891109a510aa28c13324d9513e18692d8a89b2cec59991cd1e0215448c9544b90fe2f32a24c5590aa22f2a85ed0bd082642daa23c78b07de12a492e4f018cd63c02a22c1f903ee3a02a21c52b2696125c17f86daa88312a49284f179212241c3164947928a251c92e4dd39e2e2f6a6c1cd831ba550fe2a8887ea87b0fec1fe8baf026a159c2a047958f2a1dbaa1dc38d0ea650e63708772a86f01e496d543583a2287aa06c4831499502e2a0940b0a754c9603c8286a1bf46848b58411230d42362c881b70a8521fe096887e97171d440aa8a5f8ee6205e40b817a945b4c949d7487f87fa1c2c43f45bda2524464208910e848b0914861823921bd0916127824521190ba62de92cc85a70ba45168b8b05ce0b4c52f4b8b94960b6c5224a2d85d228b451782d514690ba6a0682e905e60b745c5540da81a0bb416b8b40a8670c2490150ffa1fe10ac87953ef90024fbaa18c12d0a5550be78e92e89d2b3a5452a52499e2e0bac924542d97060ba455a542b86360cdaa13d01f0e4a4082a12c39d1751231e798901f08564042399c6bd118e1cca534c2d905e229a292dc48f24b5508ea1182f105ca2e4aa11ca6505b2294aa10c5b10bed50760d6858c90ff21fc238541988e21c1c0d38f1a9ab3356486154178b4a0e6477d54158b7e3c22a09cda91d81502e09c84bca813087c1305403891e2e4c35b8485177935666ac90b2a7df4fbc9f592c51ca94ffe1848d1aa7fb163c2c4816324dd4fee0e893e0a7e329c41768c12a547) (ReplayFast.packedGroup 6 0x27f2621c55113ed2dd60e8935e954b18f4919400d90660032257c7ad0f66189c36d84af00511ee63dd87ad0f721e949fd487f80e601c40e4446f90fe11bc08d87a5243223aa548c05b080d21fe962887e91fb1a3c143487f88de1e949ba8f148b872dfc2a68b748af301ec0e4446f8236170c177923105da2ad43d987a5243236a475b8a7106b21adc548846f27de1ad49198de1154a100c2a883fd223a15ac2bc45c3a4621e9490c811b0b864c246d482f10d6e29ec23786b527de48cc6f084850cd621fa2e1c46f0f66046c3d29219246236a475b8c5b27e22a146d486b7188602cc3538de1090e50fc627446fa7de046c3d2921924622e446d482eb24ba1ecc75b86b70f5a11bc17682ef156a29c4548920d06b23be41ca838914522e5453b446f8f4a4864918811b08de0bc45418da90d6e29ec244930927de1ad491985590cd646842e1887f94fe100c1fe918a8b8715842bcc6b704ce09a4110820d1b1a170a237c7a5243248c4542811b1b521adc62180b3252e316c3d98eb727e21c241e18c550ba61f2c9f78b9105d6497435886b50f5a1a9c2ac938b10fe49e423788af27aa313c1fd88bd026a150c77986cd0962314c3a885950eaa15e462e8c2f172a0e9c57f8335011223f29fdd27b046948c696281e127de1ecc91893faa807168c77d53fba7de48cc9ce8267046a02e495a4ec9a39e3b2401453d58f6627146248c4f10ce4972918d23324614e7632b866104cd4d8e4e589b5137626dc49b89a70f821b842ec870727694a0e08c9282a64706b4991535b836e0d426eacdd5215a0a4484d53298b6a162298fc5a507364bf4949d1c9275d46ce2cc8155236549262da939ea41b31541768aaea3cf010c8f34e8b8f5a1e94231878e972b0e945ca4e7b863a09a25cac3111d152e465c8892905da270a5c8c2ef05e22452175c2eb138a0bb449542eb85de0bc448b42e785d62714173896885d70bac17789548bcf07e40fb81fb26b5067e924942c8237179c08d819f0f4a1ecc5ca8c0b1e2a39ec52a81e1241a2f542b79451029a052c5c88746a41b47345e68c0b176a1a9c0eb854d0fa6483424183fd252617ba400c6570cf9179e08d8bdb0bce1e9440092e383ca497a949d35725c549fe248940c900320042f3811b033e4fbc3d98b9517aa3c5473d8a5503c248cc9188ba124fe2f342b088faa4ff1564353925b241b48345df525b816a120c43f523182664b640a2832304d123ee090814a8bcf23ec0cf93ef07be179a764c10f02892e365c6814a9d2b07dc0fa825e9cf30b845234947849a3d9247dc11b033e1e944be897f17b62f545e292191e2a39ec52a88fb15be046404848fb83c21e9490c8bb503ae15543e587b32526168c45988b111b220444a38ba111f64ca4a2a494782664b640a2830901fe4a9c5d447f1839e0e6446d87f1128d33661d7923e976336342a14ba5835e14fa118c311263d04ee1a8834f027608c25cbc1bf01bd297e093854292f7169c52f411b833e1e943d98cd926c63c5408d897b0ade4e740a5926d28a22e463a5832f0262195c3ca497b8f4a336408d897b27de046c0cf93630bcf48cc78a8de104d2099c996820d0b870fe469d411b8f4a1ecc2f3811b0ada170a3cac23504bd046e2f38cd90f2a046c93a81bf03b51e569b1819f172e39e40cf936327aa0744353925a8bcf33643d687a50bce1e5437b8b91077604643c7846325cd2e460cf93630f2a1ecc3d285e727aa3a5437b87450cd233648e68b910a92123c35393fb1cf11e560cf93630f2a39e408c814b24ea2e3609a85708f2b4d8c0cf8b9727aa1e5478a8e950aaa1f3c66c93ef03a2168c94988b1102223ec919826691f707843dd87ad0f721e9493d823500b204c496d81c9028a020c0a880ff02f11e569b187b320c6513c91845e7833e4d8c74a93d519b207843d9927f0b421e548e68b91091e15242f388b3115e224442a88fb1cf2500ca2092df1d922e3247dd3d50b4215242f388af10f62c4c5c681db015e380a3cac19f26c63a5493f8cd9172e1e5463f8e788f2b067c66c93631e2a1b842aa85a10f9e174c0f087bb0f5a1ee43d286a70f664a4c45988af1162236442a88cd0f2a500ca2083c30e120d6447d93b5117a19a45d2875104ce2ec493d823502d246daa01c133280547a60db91e8a6c74d8c66c4b8d971a2eaaa01d40306a1510e25684430b1151065c382e3173550f634386a4971b0b8c5c6541986120e02a0ac1f703f60d3aa01c2ff061237e45d253b5a7661d4c1c993a991ce1dca988c5d71bfe1d4444e88f4a5d319ac3984b9197220b8c5d7527f97720b8c5cc526b8b4e49aa5d2cba505c62e22935cdf90726054c99c52338cae19e23cac7cf0dc216843ca8946a4631e943dd87b90f5a49ec0fb819f27de48c4171897324d548c63d287bb0f721eb493d81f712da49aa74acb8f05c62eb266cc19f0f4a4864a09493d816a380a2e1c6fd0e8d16f63598cd8847b0b945c441eb85ca29220cfd2c50d6e07ac5df85d927de25f44bf925d033e1e943d98a55016616f490c8eb7176a2e841df81d310ce2f3409691f317b60d6449e8bd503ca15ac2fd85c10b8616bc5ee8adf17a20e6446d8155047924f652a81d31d2a24f28f9c7a50f661bb42b68746927b1f4c1ac854f0bde24f445948678ac251022dec1eb14aa16f443387a51e2f))))) (q (q (q (ReplayFast.packedGroup 6 0x241c4848a5114ae3b048e792830bae1c1c993929907760e9452680af14b229243548e030ea64bca586c0ab012e029c0ef8bb905f20bb44bf897d16192ee605080ab29220f7c2e38bad0ade025c05381df29262eac1758bb512e61f243359283175e0eec3708bb885d72e441758b0c975b0f7ca48856b01560284527ca4f175a0be41768bc4949f293c53e54958fa21f34a17cab505da2f6a527ca9b05de293a94cc3cd26ce072494c942e975702bc66c83df292215bc05580a1012e029c0ef85db08de52544b8897314962ed476091cf01664c9c5d5549597220bac6d491cf079a0b3c0e4929984424a62993c1df0bb64c9a5d7c3df2922159405580a1012e029c0ef85db292a25c45d78ec1239e4e9c46f88831c064c9c5d5549587be52442b280ab0142025c05381df0bb62e446d482f1239e29fc9d388df1106380c53d9327818e4d9c9a34bad975a4c9c62451afa35e460aa49cbb72612316aa48c1190295523e2a489f09e371c1c2a88f1aa91b186c548548b8d9e0c6a66cc0ab0142336472a54898812016c4614089839a0e6c044819aa90f1a2435243b5876a4c0a900c1e50ade206e3ed91e4821718ec268881a820b033414e920100cd000e08580030209506e32d867c8caf195ca0d4abd871a2af2a42c3ad247d094e1f5825298b32afc5b2839316a12c9e1c68b26987730ec62c4afb8b46165457d546f995e32ec2cf8b22a89f168c2ca8b1ca79f2e042cf8ac49cb71c5c72d4fb98e2e3ee2118c767046117060f285c0a6931c5ca274b958ec22e52174c75b05d14af638e93cea3b3199c95e4def8ec637ba8c5c3eb23b1147e2ea851ea1a74d3c9a446b98d461ae4a39946e84a7197c31642498492094c84850a5a1a644d411f90a4940f27ec503849913dd106e8c59159083645ba8c5c427081e462aa32d46524b9311620784270842462a57ccc4715f216646225483836e1632435c5a9115221aa598cb31167146be8d784d1211108563248214a8df51bc2374c298aae15446444b7f96fe0d5c1ae8c28a90326c41c58940a6f72c1c1c58c30916b1f3c45a85ec92d325a45b04c57965e2cec1ac8b2a96634dec5984c11a24a3e34218913095fb3bfc9364af595ea2bf25bfcc5706b630425a4cb5f16920d645bf547d83ae51f2a3fcb5f039e2b12a3ec1d1157d51ee2158413232d3c2e0378f0aa35b131c26c91aca8f30da45685477872a2ed291ec3b1247951d68e792a0a40348040ff512d85be0bd44c35049a082413c26790489f9b0d741ad8b9a9f6314e42c84fa99f52139c268912c9f53445c26991109e7b3ea479e8f41099e3d227d4cfa909ce13447e64fa99f62134c7d446e78d821b9aa39c65728e318f433e496996aa0e2c563494b929625a44e282df131125a617a82db1329252e4b4894b05c62552989cb972646037c6848a90a5df4c4c2b84b71a5de2e0a2e1c5c30aa215645b850ffa21e3e2421591289ee343fc7b68f7508463dc287fd0ff086251c2a26d44d1f423e542118f98a89b5134218842b2275513689f842522994e768e7814c985b1b64a26483780d60a5c41b4b8d83c22e3257ecafd185a0e3c5d9507f83ea08340144b8d971a05121cac39515be0e2457b5065a0fe133c83246b9a58a1a1c9ce86b8a8e3109487b4ba7891e4f8257acba715ea0e2456e546f8f4a1ecca36c6f70e8951ae221847a872b0e541c58ba8974f0e541c58ba69c5350547144e1fa82a04fc9e78e5b1c3d4de614b9378a8d31c1c2944c3b98760e341cc8af4987730ec1c58b24a8cf09d40ae83a90705205e3a98153102d51961dc827506224a7aa31c75102aa167c2be4817902e1dd29c0c0a32701518607886daa85750ac19d420b841609a2470c46f154a3be2433c8670ac22382a2bca1d15112fcea2b82f917e5517e37085550b4248b2a2ec5431375516e80080cd1f1151660fc81f5056d087602b821ca52704940cb4a1d943a287c1c98a7497c34a4c97d4a7197c229c250ec38d07322872a2ac56502915016a0294551891515e5f982e1180951561708bf894c3298453e4c03a3461c948d04a6195360b8c5304be598062a225f0cbe105f22f9206ac0d50bd9514e1718a1aa89b03ec25e4c139f26104c88b4be197c2304aa25c3ad2561512608c9274a8570e8ca155447876e046419d544185ca2b9a9adc30926b60e025f9cc5d05ca2fca62ac70906b24a52538ca6d18aa29c25f0c2e517c150fe3e28db68bcb07543e584910bc950b60d685fca7f71f343e48a84a36b24a4171891497cb0b845f24c5585c6296a601ca6b05c62ada5f6cc5518060be45f64c55a85a2aba601cc5505c230025f8d3fb17e2316c1708c0297e346d45f853fba7f62ad25f6c2e517d912fe2da84bf0a2950b653282e315054fee8da8a86a11b1eb43d9908ca7e308241304a2d8b4a28b213dc3a3061209ea9eac7cd07ad316657e8c2d07263162399c66b0f921cca205c65f08154d7e05e847aa52b1f3494a52978172018a8c3c05300a24372255c4ab0a7d45ee94b917b0862105c7da517b9fa210648c94c238e0e1c246114fbfa2f63f3c20991909b3f367c7df916b0826461a94bcfbf2342107c8c352799f7e45ac21591a0a4631904919520d8cbe100a77fc1af1dfd363662e8aff072630ba5cbc1af172d310e6218d8d1421310e2ac8c429df308241344d8d8a9a) (ReplayFast.packedGroup 6 0x330e5518493194d12b62eb85d313ea176463585d5193e27dc3d685bd095a4ca2660ccd718e119669008565114a19642d885d50bae328c2df85c5190a1b8465246598aca345424e8cd10aca10ec6a688a50bb2175c32c85d90bae31bc2e884c11a861b846bd8c7098eb17642ea8c74990711e4461852f07fe06e43af859098ef423423c4b0b952e124c647475f8ebe1d8c31645878c72132c3b686e6893b115c21d8d4d114a17642eb85d31ad2110c24e8c6b1616161c63785691a86317a2c3cd690886175c24e85d90ba631ac2c388a4961717642eb849d1ad2110c5858c6f0ba631ac6a688a50ba235ec63886e10cb12c2e2eb85d30bb2480463545878b0e19662b58c5e8b0f175c2e985d918d61b849cb8c70893b35a42218d4d114a17642e88659093a161c2ae85631af6319c6418c7709c2132c27285a70eda33345858e4f076e4df46854c778cb217646b484430b0e158c2ae8c67093a115c2a288a519823644757841919fd161e24e86591ad2110c22484571a9a22942ec85d10ba6275463d855f0e82318c63b8cc30b0e361677b8cc1899e134c7488dcf1b09161e1f6858698ef17642e98d690886196463d855f18c612743a089d508920fb46a688a50ba2138426584e5199a330474185878b0e12c463b449d8cb235a4221845708763534452849d19b617642b18d4318cd19666b4844308ae10ec6a688a50cb212742b28cda893b10ec26084a7093a3bf266dc5d90ba6350c63146599a9a0fb46b484490ba61764221856513aa196439084570876229475a8c7d07b631046ec86810ba617644ea86591c3e30641ac8e350832336a6ecc5450bb206842e9852f21ee4e7c6ec906326f6315460c4ebf8cb619e275ac5d3088617643708d8b8ac2318a6bdd2d10fae1d6c0d98ec09ad3115c68a856508ae345421d8d4d114a17542e98d690ac2350c64647e99d6a103474b449d8876229424e87e908aa116c4368e971a8e18dc70b4d6f8ac232326b4c5d30baa35a42ec8c731a9a32bc91986790926196c55380bd08fd35a622b85671a2933366e78ccd1af610642978d689a873c6427084e51a7b3a5c9de8d8a9a2b17542eb8d15194134ce0f285fc9a2b175c2ea85d3193e229468a8ca31a6615ac6424d338baa174c2eb8c9f0dc24e5c6524d158baa174c2eb8c9f1a2a124c5504d1d8f6611cc2a14d13884a341a63bcdc90c59196632c87150c5931d663a86e118ed343602180ac99d7105c738443b884610ec6864cc98846343221dc42d08c2117422a843b086233ea21dcd4d087613044528cc909ca10c46894cc9886233fa21dcd4d114a10ec6758431199133ae68e8bf7086233aa68ec877115610c467f85d50ba616ac0b88d13a77a333221dc5d50ba61414275843b110e127469e8ef71d7e35ec5fb817110ee22ac2d5443b8bb217542eb85d310ea22a46b78d431a66344c2d5843b088205cc0348d1d1a4e0aac341936f23be4afc639855d18d135be45488750baa174c5fb8ec7294635ba768c04507f13ae63ed85f69d3b1a2c2c44dc78d1618b2220c5d90baa01bc34284409a9b191c6a64cf7880633ec2978cf69b233bdc2978f0697ef17642ea8bf689eb13d4940449d8baa175c360849c9a9b18f46a684250846341a6a6c63d1d2e34362188ce097ef01b421d48a5914a3a742128d0c914b52746c88d0d086210642178f251d723c4c32d88a5001e10242978f0317ee127c266845d1e3d2fdea4e8d910c8222940258dc7008a35344458887105221d433e82371c36117422a86031e3e2fdc76854a382e216aa24fc5d50bae039c24f48a58bb217542e9864708c20fe46a6845d08aa130478f8ed102e201b42d5843b11122292a50c56518d1527e3889250a93b34342188425085e3c9474e8dcf1e25526e3638304a9330a9c3415497899233525a9c63b16a545de2b3917686071f3c2f6400184760cfc0ff8001103e182c18152a383ae4a8a8dbc6eb0dea16f287bc061292d43c60f285f8a17b1c443a250b1a36e08d27b6d0f121ee107c7b64f7f9efe42c485e54978cce101a7bfcf5d1ea610447aa4f7d8e3215027bdcf7f1efa103c7bd533982a64ce497d54438596477406182328da31b5436887bca3931f043a992fb23921dca9fdc6cb0d921ef271fc75f288538f671f8e3d03911c3e387870d0c594c9e104833aa4531f7491452f3837e11fa94cc7131d6d48363e781d5092a17ba8d7c53900be10228bbc7110a812d0e02293ca945f28bc5a18a3f05c22d82530d40514c10bae17585c7224304646cb94488cc7198c3de4ec19b9219e26b0ca510d01304e32e825e9773304c8904a2f97720be41718a2e97732d041728a34975f4cb416786b72419077e3ed856f0bf5056e08c82eb0b8e077c0c88bb90bf615bc5d7815a99b346bc8bb8d6097072d8c52082f91705056e0ad815d03724dbc23791dc97730bac0ef85c7032206e40ad815d032e1e948ee82ab26dd0b460fb82d0975f0edc08c8196820300ec080820485d704641754bad87764a0a424c64510921a925d5c6230c2a1a92586d48908f1294612f8a4d8cba19e2484c61b0cf10bae1ef94910ade02ac05085c7175a2c34175949317562a1448b93fb0cd64a0c5d783bb0dc22a22175cb0d01420f7c04b80a703be0bac05080ab292215bca4a83bf19b20f7c2b28097014e171c0ef85db14aa)) (q (ReplayFast.packedGroup 6 0x2e765588e89084a33ea558c42f0842338232cc5d70ba6196407a80d91a9a22945588b9d0b2206e446187b30f4a12b464386e10e8e33b25cec0f51932175c2e9865913ea27dc21d8d4d114a1eb43af84790cb62e742da8c86955706dc0df8ccf0b21196607a80d90a7619643d98a138f5a11cc9d1853e8cb303d432c81bf0971196606c853b01ea14fc3d584a90973110c46144a9837211d42c840f581b235342ec85d50bae174c07a84a91406327c6398a01097214ec1ff86590a7e1c5434b862c8cb317542e986588a7714f429d81bf0f6611fa25cc0d9114a03d425485d50ba632cc25c812101b203d428a851308a612a42ea85d301ea03642eb8c9f0bb231cc509853f0f66230c0d881469427174c25485d50cb3175c09a8c9e897317542e985d7193e3234370949f196112a62ea85d7095212e42fad201194512e62eb85d5097212a465280d9114a1b8425a8c84895312e407a80d90876353445285f5098212a432c8c7507fe19e45ce465990361c445d245f58bea036407a853f035e47943d2881b0bf206fc29d84b91a9a22942df865907fe230c33c845308f917d606c85d90baa1e8c3d985f723ca06c42fa88c30b7e31822fac0d901ea1e8c8f281af0a7a0fac2fb87190e221c5425c8d4d114a16fc2fa49e1a6320f5a2fac5d50cb2278424e44b981b21f5c2e285f68953079440d91e50f461e943eb854125e6196207ac4a901b203d425ac5bf21e111f606c843b097103d62548c0901b210ec6a688a50ba212d48f592eb03d21e943d487db0bf203d432c84bd08fa186c229867909733c342108e96896b12a406c88a50baa12d42fb87db0fae2aaa25ac4a901b23c5c25485c51812036421d8d4d114a17542e887a50f521f6c2fa8659096a03d423f88c3092612e41ff8c8f0cf2284a604c0d9114a17540d885f9103647943eb85bf0cb202f4555c4b50926323c65a86e1196d19662ec85d518ea318225aca9715561b8455644a98bb217542e98c73184217642ea85d318e612a446185d7193e19641ff840114020fbc6a68445088e18b425a80290ba617546578493154e027406d4a139a863c3422984db1d2d12a62ea85d30bae327c32c85371402176463983ef01b210ec6a687a50b7a32bc2548493191a2a9c50991cd2465284e2ea85d30e863c342ab8cb08cb3174c2ea85d918e6175c64f83ef01b2196423f87b326a919662e985d51402176463985d7193e03646a681bf1efa15043d9871508f21276222862c81b317642ea85d70ba6127432c80d9193e31cc509852f26be3022509c49d0cb217642ea85d301b231cc5098c339186308605e8c09954e124c6574b9d89823bf426784d31a79284e2e980d90cb217542ec8c73195e124c5538a1316262c6a509c5d50ba6196406c8caf09262a9c604843b1a9a22940b686b90baa174c58d84c11966173c2d38d851a85283e23c847b0f6606fc2a140d99866196424e8d4d0bae174c50780d907de2e746108cab142633fa610cc33093a30842dc8ccc984312746198659141e03645ce86b30f76175c2e9852f194e124c55181e126252e762eb85d3118611e40dc852f1bca32aa06cca0f1866196424e8d4d0ba62ac463b83eb01b2230c64181b914261d6c2c840d9893a1eb42c88c330cb2283c5588c77080232642e98b9d092616e45598a1301b12e7624e8c330cb2283c64c85d30b7232ea558cc990bae174c2dc8caa941f30cc60484c10cb212746a681a10bae174c6108c55141e27dc4fa857118722ac43d987ad0b7a2e742c88ca70db62c640db849305fe2a8c93580ff25412ac64618479037203142c884090f561e8432d8744941f127461088a51a9a19646048c330dc2174c63b83eb1562283c6414ab18cb2302461988a50dc212746108c770f5a32e42c884010ba6124c55880d9141f159c50740d982c6059c0d683eb0052027406c4cb98ba6159c65c4ab18ba6159c5584c21914a353421d849d0cb230246198cd10982174c1f78c210a5e12c423c935f0b7a336e4928493141530862eb85d31842330e9af8cc29843174c2eb85710976436c610932d19b6196c7128e47067e378a66dc5d70ba627d42c285d10812003c00b805b11861eec653918b092607845514cd1898206842eb85d3257e350c64c83ef199a14bc996865b13ea15c461c91af0ebe1ce483194490b1e4a1c6108b1901fe169c9358e43067e377a666c47908f61eb49974c998b12162c3d6933c986717642e986590bae31ac4528c09186631f4370856718f531560b492e098671964604849d0876353445285b90ba6176417485d718d613042a2879d03424afc2b38cdb18f60f6c620937b18aa4a5460c835d257a2d9c11286789813196424e85d90bae174c6198cd1193231ac6318c7d094e16dc6044c998cb2175c2e98ccd19a230cc32c849d1a9a174c2b089e513ce3264641875b0b7a12c46b4c5b90b11334632c85d50bae174c6b78c9e986719642ea85d319a235bc32c8cd10bb2174c6c58d4d093a196466885d31866230c23c81b907d614bc641858b1a2b16d44f24c33893a33443d68c33094e4ca2619c7ad0f66353424e865919a21e643c985d313ca279c2de84b10b122e742c886db0b262c3c0b482ff186637e41c9885511ce1dd267fc4b10b79334632c85d70ba6333664385d70ba6196424e85d918d6353425688c3017a) (ReplayFast.packedGroup 6 0x15948f58cd7152d03d625c8d3301ea171425c40f58bae100407a84b90baa335c65244018972335c200453786b21fc2200c0d9098210043908d4d0e06306c25c80f50dba1e743cc85d50ba21e4c2eb883b0a6e169c0f291e50a8a16e49fd8ca10a82124c6258aa1163e11ba2dcc79d0baa175c1e383cb04aa32f46258c1f067e1fc22a0c39924a623b446c85b88a6f17542eb8cd7162d12e6200872101ea130406c85d50bae174c64f85370972150458c843b0beb1b2c3668db48a83175c2e98cab0982169c2eb85d30baa327c3cc81a50342329c65586dd08864b0464c8c390d9a0e4c38185410c96020c23244b981ea175c2e985371956175464f84010e42130406c86dd0f3a1e640d087930b2650043b786bf0d9a23b447388d910aa12e458c844308ba118c62a8c390726205c6fc8ca7108613742dcc66b0e5512e636585d50ba6175c25c4541a676494a29bc5d50ba6175c07a8c9f01b216e42ea85d30bae327c3ad84c108864ff43668c988a6b05a43b38380880310042eb80f50ba614d458c8ced01b21bdc65585a70a6e15041cc92b11899150607a840119da174c2eb85351632036437b8cab0b4e27dc37789f50df616f42ea8c9f0dba1e640d281a10f261dcc4788815088605f446180bd01a22a8a29bc5d70ba6036437b8cab0dba1e640d281a10f260e1c3b988f1102a05f404185d70ba6034406d8aa28a6b10042e980f50bae33b408c9229189a14d41db83a517964d1c16a8bfa8a6b07642ea85d30bae327c0af85bb032512e64208c9e8803335c07a85d50bae17d207ac40101ea12e42ea85d3184112e607a81b110a511de6648d131d2d11ce3d585370951100607a81c50ba2036420093fb017a06e42e9844319ae379423c83eb07fe11cc38887bd0ec6191466d862c88e7130406c843b8c8a1c0a200c0f5037e130406c87b30d661abc23b85410a860fbc36684010e7e32d43f444018f6603d40df84770a86036436681b90982379438181638c9631d207ac43b097203d421d946b080214d429780d9142613043d684730b22058c0b381ad19320fac2dc88e1005232de08e81449427159c07a48e18c2e18a4381443b81ea10ec47088c308f615945094cb58c960fe400a862c94271abc06c85d50ba62804322825291c30fb421d897901ea130406c8a1311c212f4297802508fe16f463ac63f0fd125e635983ff08fd1fa63f4842319d5238607a856501b210ec2e985d5140204d468e847f07fe25e221dc0f50876036436686cf0baa17442e98565026a34749fd83cb04aa32f4612833f197d10ee07a91df1186036430986570baa174c5468caf0ac60364309865711c2036436686cf0d7e10ea470c0d90c26195c54685d5196a19c44708b78951b036436686cf0d7e1aec21d48438baa175c73b8e831a5603a4252884317ed10ee2ea85d71d9a389477e80e9094a221c43a844117ee38246ed8d4681eb036407a843b0f662a34558c6cd24a12a363d98f010d5e130406c940b151a192c1fc801504a52a3606c8a8d0f7616f221dc0f5098203642e888c308fe10ec1ff8a13151a1eec1f6849c951b17542e98f171401284e1f6864b07f2005424e497987da19146e340f581ea12e221dd3fb0d9a1b240e0853e81eb229406c843b0d9a1ecc78086af0d6603d431648a581b2192c3ddc63f08931124744842d1d2d112621184211e1910ee3d98a130a7503d63d680f5036e110c7d8847a81eb005435b87bb0f6613042e985410a7e11cc1fc8cd714162644249892503c234242c2846501460b644bc40d981b203d4224942101ea11242d8843b01b203d42248a8d0f4632dc63a87a1114a17642fc81ad03d2163c5588c6509262a2a21dc0d901ea112454687a3196e31d46a683f90b62003c2fc81af0a8210ec2034cb78b5e4d74636c1af0bf1318630d861f07fe12b2546c44901ea17642eb8a8d18c21f6c66b8c6e98c30364224942101e92a3622480f501b222942ec85d718c22a343708c6d0bee47942d981b1097231c2636c8a5151a1b8422480f50bb2175c3eb8cc0951b036422480f50bb2175c63a8c5f0b5e17e40f48c6d09262a3263ac44919ae03d2630c44901ea03643d294209813058c0144ab19562136c26b84c51d2216047414ab19d12133c2708ef10b023c1a38ac7d50e8d112606c84490cb111f63af847d1d3a18b232cc659082a10bc67346599d56106467d447d89621c52224c5d30bb211f42eb8c6b01b210ec32c84490e2b1c5409e443b81b210ec32d8f0d085e341a224c5d30bb211f44eb89d50bae31ac07a80d91a9a2294203875f0c5a003c32c813d0e2231ec558844926512ac62e985d918c60fe42ab8ef1099e3a2232cc407001e03d406c8d4d092e129c1fc8ab119ee109474444ad8b7a11e423f844d037e3df4316447d8cb203d425684b1094e0fbc06c8d4d08fa2e941fc8443002a16f423c4ba5974a3a242068eaa974b10542108e7088fb03d422184ad07fe196407a84b1094e0fbc6a6847d07f200542de875f118606e422e858e88fb11f48ef84ad07fe196429b80d91a9a2e9446181b1017a174c33c921d17d92e963d28747246512b606c8b9d01ea110c60480d9087635345d28f0d0cb612b2604c5d70ba6330a5d2c415085e339c07a8443087635345d284ad8812003c02d83f9095a230a5d2c65b1a0d196607a84430cb1))) (q (q (ReplayFast.packedGroup 6 0x317c2a2879d18de07949cb82eb0bfa31c458187a3073214dc2d38c171cca04cc90b4253834a15ac0b1422b8cb6100a0d2c16301b22e7411585b10343069432585f90bee06b43ed81a10d9a13dc381422b81b22e74325816301ea17642ea85d718d208ac28485c503ca479440d87a315621c0a115d0f102c506963eb85b30bed06862c687a10bed059e0b38c0882c7058c0d08b9d1a9a03640d281a98e7e3afa0d2c477034335340d083f9008a036c07a8c788343174c07a85d91a9a275c4ea85d718d6175463980d90a06142425383f708fa434c38c81b726b9058e32c85d301ea17646a685d718d6158409a816307f201249508c7882c717642e980f501b2058c0d28d4d0bae31ac2b085670e060f6c6208c7b0a8a175463986dd0f3a06840d487930fd219a439588d5109608ac94a838726f605a493893ff05fe0d1c60c422b81ea17642e98d4d13ae175c635835906ba30645b3871d0d2e387a0d2c5d30bb2175c63585d518e61b2c36686c90a8606dc2c684ff0dde4bba0b1c0f50bb217542e98c730b76058a0cac1d9028d058e0d280d901ea17642ea85d318e6058c6188195074a065a0cac76702be0cb4193838082c7175c2e985d901ea31ac4ea80d90baa31cc2fa8d4d13ae37bc316871902be1744115832d032a224c0d981dd151e31041298c7d0efe1d6c35187bd177a49740b14253871a0344693422b83b206420d2c0d901ea17642ea85d318e617d40af8d4d13ae27542eb8c6b1bde025c05580a70c5a2ef422d82e9259a162c95f84a709660a243818029245208ac620816385aa2fd208bd33b0ee503d623988a501ea12742008253022e1e943d080d90ba64bc422188410f0216d423c88c302c61c0c29c81b9036202f43ee84a9034a32ec2498ab2895332542498a98834b174c20080f509521e8406c86dd0f3206940d08793095a03fc193832d12f60e0461d44ad88e60522254cb230926289a24ec47304a603d43d287a101b2110c4618163036206fc9fc814888e7094c08b80f50f4a1e8406c873d25e2110c3c084ff08f2230c0b187030362030429784ef24de004c9eb440199ae094e200825288a715ac25a42538ba6175407a82530bae327c3d180d924a213ec0a542538ba617542eb8c9f0ac2094a224c1e707b1094e2e985d501ea094c22485d7193e1c843d180d908e63094901845318a20d745bb8eb7064e2ff45c682e1154d114e07a82530e42045c22980d888e7174c2ea80f504a61124390811701b20d6462884538fb210ea224c25308a6235c466840101ea036436e87990baa1e4c2e98caf0926112455387d9163e32cc5e78b130ee20e6c58d445381b21b743ce87930e5e10b4396444984a61c8407a80d90efe1f82200c0f50baa175c3ef8401189632842498aa1017a0bbc9c08bc8880303d43eb82530e42045c3d180d908021c0c2ae8453174a11241ff867888a7157427b850918da14fa200c5651149094e08b80f5080203d412981170f4a03642ea85d314062804658873d195e22942498aa7017a25e424e88c28803094c3d18565026a0794878814909ea4942129c5d50bae174c64f87db1945045e07a80d90dba1b3c12984010fb61f5c3ef81170a8a15943d1879d0baa06843c985d7194a312c65184730dfe175c2ea84a91895045e07a84010fbe1f5c3ed825301b21b3c3d186dd0f3217540d087930bae114c6528c4b194643c42c98473022e12a61ac92d9183d11ce2ea85d7070e0e641c68b17238230da08bc773022e4f52229c0f508021f6c06c86cd0c26186c3d287a30a7e19e40d781bf0bf2230c22984488803094c06c86cd01ea1e8c2ea85d70ba6327c92885d304a6175407a80d90c261cf465784010926140c55383f9008a036a200c6130c3619e423b425381b21b3407a87a50f42110c0b1c4790952230a07ac0d90ba603d420084b902c6094c30986cb0d9a1b2425691df141e11cc55584a90a7e230c27f8c950cae2a32239c0d90baa174c23944ad81b2094c20080f50baa174c22184738de63232129c1630972100407a80d90ba6094c256847309fe27946a685bd0886320a239c8a50972094c2568163080203d42e885d31a2a11ca256c3ef07da0fac63b44738b7a3184256875f0c5a113446181c508e61ef2129c1630972100407a80d90baa17442e98a03191a2804279850909fe14ec1ff8449114a16f431682530f561edc3888ec084a714fc0df81c111861a443de416381b212e40b183ff0a8210042e985d504a6280407a8c8d0de6280c22287010c59058e2ea80f50ba610041298c8d01b21bcc20084b904a6175407a85d3191a058c2a08a01140603642de847f037e1114316871927063df20b1c16301b1150620082530baa03d42e98c8d01b21bcc20082531a9a174c2ea8a01140616f42e982530802175461942538972100407a80d90ba6110c64c8ccd07de1b3425383ff0a5e2794129933f0c8a1d7a129c0d90d5e094c65a87ba897312e407a84010ba6175c64389f513ee175464f80d90b7238fc22186450b7a4cf42a045b98baa174c2eb8c9f088617542e985d7193e036464c8ccd09da13dc32d84488a831d7c316844d0b1d12e620085d70ba603d464385d50b6a327a200cd330b7e100407a85d50bae335c642440199ae34cc20085bf019203d42ea8b0a880334cc06c840109fe3c5a200c0f50baa) (ReplayFast.packedGroup 6 0xece1d9926090fb06c48ee4853a18a1c94863484b888a230a421cb8310860bdc17a8a8690872ad41798c5a9083524ca1793091da5202e54d8b6d05e63122342c2f705f22d6a03ec3cd017e01f40e4467f8e2214fa305c2cf0bff4fbca1e444f8d1a113a16ec5ff05ba182a317c1b1059d0b7616e82db1509182e53382f317dd161e1d693a08b03306c1984519a40a434225fc4bf0a31144e8538723215111f651a83591461113e9b7828500f20b3a21fc44f11850f8e34682ad0d490c0e8ec91cb24d2480c94542e981760b3a160c1350e22159c29f4295816615347019357241909ce34682ad181d081e2b590f08337078c8ea418d8c36184c33c4189843e0b3a0bec30921b5023e383855125d101a60a9839302f901562cf819a801707442cc8303263615f2004c00914860be45b2400985ea0bdc544400184aa07040e281b30376000470e93d31dde015478280091cc201a46bf8323064e36ec71e8f110476161c31c88d11052002c10040698012398402a8f05000238749e98eef0f621ea40d981bb01fe05cc266819300d236ec1928f110f1e144c6034069800238749e98eef00aa3c1426680091cc205cc0738255038207140d981bb0076042440488251c7a08ec9d6800b851a0622004c1bb000238749e980551e0a06cc77782550382071418e8321063e36ec7888d7f1c7a18e426580e704764f12000c00b04de117412a81b3037607040e280011b7601a471e833f0f520cbc78880091cc21ec41e483cb078e3c143c7876d182a30341c5928315e101a60008dbb001239840d981bb1afe023c782819302e601a2047c00b04de117c6bf80091cc206cc0dd8d3f031e05bc0008dbb00123984034c25507920f34a088e0106d22b9202ac00b08ba09ba000c00100d200dc69f400183660024730808f1c020da402a828d04aa07040e281bb0001023e02a808f006e0ab469f408f879a0f249e38ec300aa0a340048e61001609bc12a8ddb1a7e08e40ff88270ffa023c22e8f04811f01b4047405580aa0024730818904aa0f241e6836905762e220c4c29500ab4be4700400980aa36ec12a81b3037607040e2818d1c7a08ec19f832d1e2218e4005826f04e60804103881f056a038469f91d711ee00240c442738a760a3c70042078f6e1ea43a383cb1746354c0f7c1212771062614682550a7611f47004069801611841374055838206cc19481488017063400594111c020ca473081c1038a06cc0dd862f1c79002e1f8867f00160154196809e80ab002c29d8e011b760a5c33f80551e0a202c1968d7e80ab36ec005853b1c020a5c31d803f040e209c43787fd103e2224419806b0cfe210470e83e304aa07bc1968d7f01ca1f8c02b805510961a1470b924d03e23c2c672843f27ea4f441b682c1090e11c443e82e8801719fc6dd88411c3a00fc31d83c9079a398442182a10312081c41387fd00163804346828b00d202340688ed880170a84103881f01c220cc035836904e6002c926860b1dde3b0c18386cd09e6160407184bc908736ec4208e1d1cc200fc12a81c1038a06cc0dd83cd1a7e376c7008369052a00060008e3c83133c146dd867f007e18ec3d881bb0542081ca4b880b104e3bbc6bf87fd09f606242c793e31c0119fe6dd88411e2219fc42183329097115c761484390823874788803f0c7609540e081c5036606ec29d8e01052e081c40f80e11c7a0cfc11d88f7001211f23f2c4e11c2d19fe6dd803f0c7634fc4218e610cfe3c1457684e10fc9210e1e68ddb1c02210470e803f052a22e41b4881f1066493422d8ec290834f4c77788411e22133c1f882fd031a0c7c73082a119a921069e98eef07e20bf431d86dd064e35fc73784d106422fac730483b9d0e027a3f4d31525bd1f6e2ef930c8f77129c924479d81764e023ccc69f28c91e4e2d2877187264eba3b1c6c101ce4aba396c63919951c061d18d208dff06dc1c046f98fba4ac2348c7611d0119661d683d88c0f4df49524579873a0f62141c28300f215e2300c6f70e9112de2c184b68beb3ea482445d181d2526a2dcc6750cee18b22a1c8e1066511de23b915a8a831864308867885a307e416844598b8e36ba185c71306a109c6185834c84df09c413792f91a6a37c2137c271070e06cc0dd83cd078e150415382b31be209bc69484591c260c8c6b1818f02de2b9c1e88e2e88b309541e483cb079a11622a0c54104de0ab4694828d04aa369411c803703fe209c3fe83c9079a09bc9e38e7500da02340668cde8a8309546d2823904e2085c1e683c71c5e0f4412f8b4088b30da422c8bde84e30954726853b1be209bc66f80510486150414682b5056234a466382711b491506726853b1be207040d98541051e4f7c6d24541879a393429d826f04aa337c1218b29042e07040d993df04bd14ee15592f88a73196ca3845098dee1c5225cc047245d12b677084ad0116127475884191a0112d606e8c78895b3b842188d0089530a9c10a449d8bbe1784115447d857609c223bd195099e463a138c06b043711dc3018601043609c223bc2030886207c239c607106609c2221ceb3040510060f28148868f166c47442e98b3a4cc2129c89d111d069637c86ed0c59058e196814881eb074495c40d98bae17542ec80f502c60694a508163034a15940b185b104a6069407a80d924024d0c2eb85d9187e)) (q (ReplayFast.packedGroup 6 0x15f429288bd08d71aac4e240b5801626241f583ed016202d448b935f136906b60ed85b5269e06b40db8e1083b705e44e085a503a21f14005801d07d218741f683ef136e076c62a89a702a60e4c3a98b131376151c2f5922d115e22c442a88111bf2282417f80ff09a6139c86d9111046a267c19f903683b726dc0bc89c107de26f440e81998b4a07443e285471bfe4c6c2f54179801626241f583ed138a2d9c4dd8179136e076c4de81991bfe245c44f888126be24f44da41db8b624d3c0d681de82f315a42df8178833346f4005c46b0016076c0cc89cb0c56269c3a989370aee271458b89b50e0a1e744e0848910351c162358baa8c5711ac30a86230d4a002c0ed846b033215dc4e589c5126e2c5c4da83ef07da31544de879d138207442448e208aef002c0ed846b0332272c49b80bb070e0e4c1cd89a712e64b5c13a82c90f5a0dfc184862b0412028c15b446b80164db4594800b017611ac23192da88d7076c49b875513822c5c4da81550b3207442ec83e907d60fbc2418b030bd222bc45d8793138a1aa43e793e10fd645d4746915d0aee11ac1fe88bd103226ec3828a5e8fd716641f5842b08223eda3c9c59903a22c0c2f488af11360fa41f583ed22ce461446584110f2e4f844e24755a5d6002a287c6b92575076e00580bb03b5002e005850f0b0e2eaa3a7c1e3026625e41a846bd87d60fbc2e985d70bb2275c4e88565171919463d982ca8a7b0fac1f785650a7917b61f683ef02aa054c4bb8c5512dd14864a88c5512c114461ce923e8a1f0f6c0054439835a0f7221bc55f168104961f483ef024a14420bcc3e907de1bf4287415b8fba512a0abd23b1bd103561ed86a480172c5c1f683ef122e26d421b86a70f5a27145af895505e225cc35e8589137a055c49b800b1382035435189cb0f861d442cf865111de1dd206ac917086e1a9c3d68b5f0d7a055c49b800b138207341f783ed0b1226f44e282f112e6020c35189cb0f86167c57b82b5055a23cc0d68383134d002e1f783ed0b1226f40e689c505e225cc58b89b5091a02cc3e785991b6e056c04180d500a62e744e287cf0b32073458b89b5091a02cc06a81550bda22c44088179005e22bc43d92cb08720bc44b9895512020ae41f08751001601a44d380e704ea1fac413883904124eb40f8909c82b70fa41f6846482af0fbc1f684370f5a1af42c489bd138a245c1788973162e26d424686a70f6602cc05594670d46269c4e583c10eaa055c3e1815b13820754290415b8d7a10dc4e2891705e225cc05586a313961e949c8815b0ad626da290c5d907d60fbc9c98597287e38844578387113622f48e3857d0a42517235ec437138a245c178897316be25543d687b3162e26d405985d907d60fbc2c986bd1382075491c88af1176226c3a789370b76172ca3389bd136e269c1e0815711d21e4c40c474f938a245c17889730e9e2e7635189ca8e9f245c2c989c516be255435e89c1247222c446687cf08c619443a7935913791af623186bc971b04d429e4b418e223c0258fc3eb07de1c24383899f0f1626ea581c3ef0ab215344e3881d858226ea21bc91716be255440e84368dbf0794724415b82b627143e18b5f12aa2c5c4da891707da0fbc32885a711de1dd49ac86de91df245c05983eb11e2220c7018dfb137522d60908510903b2d044e282f112e61a8c4e587c30d7a020c2318b03055a0ad449b91dd037206c49a785fd137a4c042cf88f3134d1af64e282f112e61a8c4e587c3162e26d4354848d07d20fb423285930b62171c4de89370ca24d6447788c924021af433589c6886f271448b8b5f12aa2c5c4da86a9091a02cc4e081d50f9e10dc49b881d139616946f4943f1162233445a8b1f0ca21d3c71089bc963f0754041841f01a920764e282f10d4625ca3c9c12728b91d3e1f683ef18aa1e4c4d346df8e9e2c7a328c9c505e225cc1c38393134e082413a82b6886f2c5c4da89c505e225cc05587cf03aa2554354848d016624041f083e907d60fb423286a30b2616ec2e589cb0bda36dc45a89bd136e22bc45886690ca21d4443d88cd0ede4b2c36f8631086e207440f8209040235625c1c1e503bd2d9e38885631e012d7e4e282f7122d2ca659489bc968307340adc15b126d2ca61f683ef0eb635a258bc6b7162d2c9e4d3875118aa26f258fc58913792c661fe92df0a9a1e4258bc3eb07da031c2404b1387de0b02585c3ef0aa6155c2a48a11058227da581c0ab17552bde3d285fc95e3346c3ae83270f1d2bb606391da8327076408c819295cf0c2418541598ea237fc3e086e111364ea2089c1590226064a572d30506752ad61c6945e956304d40a44aab826a159c0a44aa385f22d7a550c7830ef61ef2547c64511d92a3637d87489463168c07a4a13a2d6468c2739074829f15940a74a0fa0f613448cf4a038ac2494240dc5a503a24b4a0f4c1e9103525264b3894905c6254a500c6870d121ef24fac9f51e2918be31783dc93eb395423782e893cb1a8434d862c833f067c6e9497b956e0bcc62e49798f46486a47bc2f514f923b692e862d0d1a4772470c3b7032d23463d086da91731a1c34692ba914b36344528af7073230f2452c38b164d227651482e115d117e62fc85f7112706c43d291dc911f1b3425e44ab8e2212aa3a5c7b30f4a1d2a21fc0c1087d1bd637586f50c59) (q (ReplayFast.packedGroup 6 0x2d4013472f86124b62382c39d27411bfe24c86738a56068c921462b87d20fac6d18d3a8bd71c241ac872e8bcb1eac3c743478ea6075c55a42538b82094c1a345b5a02216d480c45c1893250c22dac4cf204115de35c82e88a7b19c41ad85e48a471f5c2e0451f84120ada235c01d0c3a07848ea8794878b0e8c184833085c70b8c16a82ef13290b8e4bf82e312d907fe1049446824b02ac47040b58a3e151409283c503fe151423581251d72279c2a480b4824b049429e80b483ff178c0ff8c4287c716640e887c5171507fe05a85470bc615141e283e2816b11ac2a283e907de02d445a89de824b0fbc2a2846b03fd02d6092893b08d61514313861507da0fbc260855313ee309c0f285fb016a077c3df87a10fae073c4fe858913fe1c0c4f983990b4e1b848d68b8a824b15142bb812508d64e6429185490a8a11ac9cc812507c515de092853d0aed04962358545024915de2da82eb13ed14f62a8948e88d7147c29e85e3188615141e2853d0a8a15dc2f5846b0b6917ae2a3854f13e116d64ef855513f915de29e85e30a8a2d042a685228a7b14f42df851f13ee15142a883c5142114f62da85770a8a11ac29e45b59616279a2bec42d22bd002e17c82e5001602d460589988aef15242a8920113e114f64ef8557240227f2292c12106610f161f483ef0dfa0f12291cb0b13bd147e2a2846a8a2b073c0aa817a88ef1d443e3877288d70fac1f78b8c87c715344f343e18c764eda1e2c1210a290d860ae837c860f437c20684232325087631d8e3a83ff0fa445a410b981602d2013c0270c3a342c1f483eb2385009e390810b004e18541f4821d216a444c12f81ed227a07fc147829d21ea404c13983a707c507fe1f480271f5600c4085823703fe2094428830700160d8419e91c4860f042c11b83e9004e3eac01881ff104e1fd440f883307d6456c02983ed22ca019c08282f905c2404c4bf81f1055243d210ec3e9004e444c0f6913d0652052a085c3e907d6185430e867d2385009e0a5802708260fac1f491c31b46042c88e81ed0652450a0f6c38707a21be405a402787d60fa48e186150c3a009c11b867c804f0fac7da810b07d2470c1f7802704ba147c8b9878b162e06764af83fd12b1009e085802707d63ed47b281ad10620fac1f491c31f1a368c3908851108e0fbc7e385d106c23dec1e8831d1f39042e1f483eb217618ec1e28027238618741f7810b1f8e3e341258205103e209407088c510a217447bd819d0e42342a0cec3ef1f8e0d841e88f9d063e0c840ce804f1fa5042e1f483eb217618ec1e280272386104c126911d040a368c412872110a20d8a013c33d07d60fa48e1801d0c3a0fbc013852321760f1431d81ed082609348c7910508d6081436382351b4620940058721118a44741e89143021641b419684770dca46520f6c3e907d6148c85d863b078a009c19e801d0c3a0fbc7e38f7b0d8e07b41198235046e002c1028f8d07a20d644128f9d021623147a1832d19d23f4a0f6c3ef1f8e03a436383ed1f7a0fac7da81ed0c460f8410e8f65040a015c40f87e310560384037806d1a220c1c7b98f3305720d9c9fb4523804e0cf41f583e92386147c1f585230826441488e833f21b9148e1f483eb1ef63e3419f8f648a3f007430e825d0465009e19e8627004e0fa41f583ed07de0c6c62a851f08263f1c7de852321760c7419283231f3a4a3479e8f8d07a2278c05a857507be4dac98185cf1f7d148e01f863b07de147c2098fc71f1a092c102882710de148c19386731fa5148e01f863b0a3e104c7c6824b040a209c43783ef1f8e0fa47a1927707e9147e19e83eb07d2007430e83ef1f6a463c28f90bb049a11ac11a911d00160f448a1810b063e41b228fc323029511ae1f583e92386185430e81fd04be19f221bc309069e0d343d586fe878b00cc01f8f58843b423c11c894683b718ec10141ad8caa08720cec3e907de40e48bf908309a246aa0bcc20904bd049e2099014816b002c4c480b51396271435182d912e502d605a893718fe002c8df40b5886e002c4c483c507d20fb40bc89c7163e1f040d681db138206741c9846b117a23d4473885725fa25cc05a81cd122e028c23285930ee902d60ce8179138e1f0421b81ad001626241e28b1f03b6270423588f510ae37e417f879f02a602d41f683ef1032049c4dd812d133e147c4de85b10b121eac96c451f801626241e28179138e2c7c3e08437035a076c4e0846b0f3e06740a980b51032149409389bb1182216c1b3816d0ed60fac2cf857d0a3e4d8c29185bf0ad64642292c1db1382049c4dd819d072605e44e383eb07da335c4de84790b3e05643d292e3136d11ae2ea85d9137a335c4da419d83b627040ce89bb026a14f20cec525033a11ac0bc89c70f8206b40058989078a10dc58f83ef07da269c62a89bd0baa22fc4488f1a8a4b10dc1f783ed134e31544de815502f2271c3e08b1f001626241e281ad0baa1e7c0ed89c1016a206409389bb2622114c4db4127824e14f2235c3ed001626241f589b5138a4d7c1728916886f0fb41f78753164d076e0d68179138e1f0458f800b13120f141f683ef0ba607442d28b030bd622bc45b88c127662c9a0d6c00b08d626220bcc0b502f227043e285a503b606b44de87511606055421b89bb03a2174c0058989078a17ac8d988af1136) (ReplayFast.packedGroup 6 0x364775452181b23a9225ec0d91db512be00582b900364aa223bc393102d11c63e28a2c878718a425743c1806e20da1b7c7cd1e110db63e2931e86d71f1ca1d4361852237d21a2c7171c4d0d0e3868ee68683006c1a082e105ca270a1a0d1b500350b6e05e88c285ab006c16a82d9138502d674a80b485a3036472c40b5816a0b6c16889c300360ae489642db80360ae44a442d185b6006a122c1af07b902d637c81fb03ea0f6c2928542815f04d48bb40258362486a00dc0b5003602bca2282d1004a122c49440af803602d412281fb03ee07e4a2293b105921ecc35387a50f5a24a405781b90362179c1c2921b0f9e24541a082ef120d0d0648a81d71226243c2e9834506860ee44968341076e240a1a0c75303ae0f0c2e981531bd2169445792a310aa1fbc1a0836e86870f0c0fd81f703f24404875834321ad0d161c38361078109161a28245016a07dc0fc93b105921e940d88e9512a60f7430b8625075a0ec43524345848a0be474a8966804b00944ec401b803602d450581f703f251149d882c9124a1e940d882f9243626fa1a1c36b06da0d0c1a2920e848b02d4012944508e20914168892909162762122c6170c3e08dc0fa81f70cfa0912238c0b5288a006c50582f712490b4600d80b5004a11c4168892488e3006c05a8025092a12344ea43c1922a244c1c5890285a3122448c42538b3a23a2012c0c70d6e0b4200dc2eb016a4ec43d281f903ee0b240d885fd016a51149d881f7269a07e416480af03621ecc2f3847103f606e43d68385037e1e943538629004a006c2c991e50a8a4b442d884bd08ee14841e0892d121e244c491891d04a6247a290c9dd134227344e789a904a6274a1e0c521078224cc49a893f1272094c4a143c1878226b44ce89ab135e26cc1e1870b0f864c421e0c6170c4a1a941e089a3140a285412989ea87830be41e0948513910f060a983c1039a17643a987c30ee223c44738883035622f42938c9084a71c2c129452193f2185c31286a505f252144dc44778f662ec2238c7a524bd10e67f6829321290ea6147829d1fed02d605a896b0872261c1778992816b1a8c05a43398eb61e3a05ac3391262266c05a8439130e264c3e881fb03ea0ccc19b83a3130a03fc21c89870732073c090898d0b4e205a1b0c0ab28b10ce605a81fb03ea0edc08c8338816b10e44c386a3133602d41cc838d12620d844c240b5816a24c41db81fb03ea046419840b593261a8c4cd86dd0872261c3e8828d03f607d40e780b5131e05542cf875107522e2c08b88f101fe00d442d920b00da0be419883a3130a2f84046925903e102d621c8987039e264c351899b0dba1f4405a898502a61d4c2388773022e23c4041881502f603fc17c92e7121511c605a89850ea610e44c381cf0fa20efc2d285a71322263466b86fd1316265c2ec86a908d6260c3848359117a21749c7446b83f607dc94d43a98b3e11da1b0c1fb03f20ea41b044398b0e0f6c30b86250d4902d60b480b487df07ec0fc83a7253d0fb63d587a3073a10e41c043eb80161e621f4c7cb1d350f4e10483b706750c2e005947485cf14bc99642e38e6e1cf43de42bf9b3e0b8c15f8421081e3eca171c2bf1f4a10547d342bf883a10bc214915883bf16742d385a319650676805914b02e2415a05ac1fb03f21d9c1c2402785ba28ba011c80b0d0a23dc51c401d803a3e5420f913e803b104c2088fa0801702d431580270ade007400582e2803b007424784930f3a249a005c00b07d20c2c209910e803b008c00e819d00160b9c7c8419d833a1044011419d8046007400583eb223e10ac7c2402380160fa41f5910d003a445420f8f82803b18ac1e983e90c56002c1f781df22220fac88687550e7e445c718819d134a0f0c05a801d0046188c30e83ed098217d426582c10ade04644fd8a07141a3e0c4a0812d07fa315420c81d113b626c42f48b1702a622bc4ca823505161fbc86682bf21c9077e31587550e7e11ac00583e907d62ee426781de88d718ac1e9c7550ada27ba171c00b07d20fac7c182e31f090c56356925a8617002c1f483eb221a109488c42e780160fac209842b223d0b8e2068f88833b06743f141ed826651220cec1330c56002c05a80270ade15b450689ef28920674a01894083bf002c1f483eb07de446c88884131f150676099862b15ce5124a40410b8e16170206ec1e50b8a077a005c62b02160374005819d120a0bd4495419d816a002c01382e3162e1af41ea83d30c5607b41f683ef05e62564160856f0ada121c059819d12be25944ad8791163217bc4a788af0e2621ec238879b0f2e14b429481a309324ccc290400b80160b9c315400b85c62c5c06e83d507a618ac39083ef18f20c2c00589db05824a643cf430b962e31e431580b507de246c493892b05824a649f3892108d62442171c90d01bb0f3c171894b0c560374173c56f0ea9037605d83cf05c60f5431581ed016a189c30a86230c3a07843aa856d05ce0374050808301460c52171c30b258a0b8a18ac31512ea24bc2f68a308f3f02d44d28a0d0fd227ea235d31d25bd0c2e05a80270c56008c3f5820908d6097c0a091c506162b9c18f879e8fd702ec6d647e3821618aa3cfc0a3283d1e761f583ed090a123c9af89d68f2b1f54a364793909e20823c5c42b21f50d4e38983528eeb1f741cf92b08eab)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x160e181b5029a058c25687a70bb61ed4002818b09fa00ac97787451b9e4a12002c08b1a1e00140b184ad0bb6177c67192850936140467c88e90ae21b0439088ce8117058c25681c3036a071c04585010289022e0e3808b037a0014128803102c612b43d385db0bbe1ed42b887210e8a4a1424e849b1b9e238c31c8205104a23141c486e507c2128c73943e188260f9a1c4c6c30d82104c75441c7838e0f82045c1c707c24a1422f8163095a142c416808b07121fec73f445f82c612b42858806800b00142ee8cd3038e36f2002c1c3036a232c2ee8cd31aa20014045849d1b9e22046d540058bba334c3348163095a03fc0028d1708be10ac6d347fb8862338a3d7c7af07c335b424e83e11d59071e219841d085e022c24e8ea6837b070c0da88cb19ba071c0e181b5037a1ebc71e8d5d0ff612746e78e37082638ca3fdc163095a022c0028d2308be10ac71947af838606d42a2814c8bbb38342ee81c3036a4a740a645dd8ff607d40b184ad0f5e1e9c2ed87b50bba1d14942849b008e0c8c36d81190b9e1a5c35185b9245d23a66878cf9099e338a306c6910c59178627e93da8317058c25685df0bc2062c27e860f0c1912d632284b491cf033452248e39a1e3a7c2098eba919703fc0a248c18a0a0512326c889110a19320b1ce0d02c5120e05080ab270d0f8624183e119f922fe32e867c8907107424148818826369a251c4a31cfe104c67944d78b2e2b0a25ac68d0f120aac35244a3881a10646714483882a33ca1f0c4191db90bbe31c84a2853328ac5128597144d058e17781630906176c2ef86f70ae107ce5a383e082c717742ed829911961e9c0da921b15f2071c0e181bd096a07cc0b188bf1c7a0f44731416385de070c0da816283e70a6446585db0bba07ca25ac2ef0dee120a1eec88118c50e26215808a85330bbc6a781c70bb606d42f0829907123a1423084b51dad0e2624182ef0f12353c14c8e5f0d46232c2c987a7036a06f42718d7d07ba2bc42ed85dd15ea16542d18afb15b60e245794299899a132414c88cb11c6135c23088c1000a12744738d771ae211a46b548e7838606d46e7814c9183071c2ed81b50bc212d469c44d7899a132424186a305de1e2446588e30b261e9c2ed81b5037a17747288d6507ba39fc5788af50912513a14cc4830d460bbc3c488cb0f5e06f477a845b08aa0e0c6f98e511aca34b4193829902ea51e470a44839196120c4608b148907176c2ee81df090616542cd8b24890717742ed81df1642168458d42ef9196176c2ee82ef09ae239c47188e90906168c65744838bb617742418b1a91d316542ce8b2291c7238c2ce85db0bba178458285a318e5239e17784d70bb617742f088e70b3a168c2428c7291cf0bbc26b88cb090a238e2ed85dd0bc22c1c2ca8b0489af238c76b8d571dda139426b48e389963bb2177c8cb0b261ebc3d385db0bba230458a878f0d46238c5888ad705de0ec457c48e38f4e232c4608b150d46176c2ee88e30b322f0464782ef24322be2471c8cb11822c543d787a70b261e3c2ed8c950d462f0c2ed83b105de311a460c8cb0bb617744608d2f161d23062ed85dd0b4a167c64644d79182135a467c637119e4f92465c119250923066c984cb09c235f40158d6489af135c6c048bf8bb6177c2ac88bd8aa2321a416c73f25391b0e36086c31d0a39a470a452d8e164d2c1a8852d0d8e20b468846af8f661e9435986af0d5a1d1a45dd409043e3ee4106820f026e0fb63ce881686a31c2ca18424587da4d6c1a887a1048922d634b869d0e1d2206245848d19291ab637d86ef0c59189606080c502210d0605a83410c4a24b41d883b9110118961a0801b05ae0b8431280b5075a0ee44e44625816a1ab44b843418ed6185c31286a5016a0eb41a0489f881234ea440cb91120d051e396814690f718f4352405f80be361a044c59f01111a560b4876707465062143c07f0d2a0a1a42bc1d9250e063a427c0c50051211e0ea945e90730e140e482c3256d16de253935d0b6e47a241bc561244520c63d987a50e8920862d7855d0bf606bc9ae481d8d9a13dc93746638cba07dc31f873b23da4fec349862c8cbf197c331400b801623b240dc00b151d1bd600586f49033002c4f2481780164d422dcc00b0b71069600581a49023002c65a475f80161d7a0b3c00b02cd1c3e005870e9017002c8db47ef80164e723f5c00b1c511fa6005907e8fcb002c76445bd801616f2048c00b01211f8e0058d488fa3002c72047cf80164e6a3e5c00b1c551f1e0059384821b002c0864111801604423cfc00b24291e76005925c8f37002c9a04799801647da3cbc00b11fd1e4600588e28ee3002c91b475b801648823aac00b23a11cb600591ce8e27002c8e94029801600a2316c00b0c591c3633593a68dab29a497646bd8d7a0a3c97a46bda1360a4c7f746ad87622602354cd5b1eb911c60e884708a7b1c2429e43ab87564992047c7c9011d1a1601f8b528caf030c5cf46298c7e195a18ac54d06290d16314834483b700fc0ed44ab8abe12aa25bc6d5096d18ae01b872c84e318dc3f24137826e09c221fc6af087d189e06c8d748c47036473e461f81b233c230ec0d91dc9185606c8ede8bfb03646ee45ed81b238622f4c0d91c71179e06c8dfc8b8303646d9454381b234da294c0d91d79149e06c8ed48a4b) (ReplayFast.packedGroup 6 0xb6c38a4857920a3e8442b8f98920b24148a284192299241642b890490fb452c8a390570212452242bc41708623e5a375c70f0e8910e60a0814303850f9e08c885685370a3405a8183041e18341068921030602d4146862905360a761ed83d9122a21f214dc28d016a060c3148221041a0a748ee81b1017e1f9200ec01d053644e214ec28d016a060c3148221044610e41e6820f05861a3448a83e7053a244c3ad926325b62104375845d11861e3c87b87d718f21c8c14f914d1f32241620f91408e47509c80046eb851a02d431488c30e2910e610680b50c521c8c21c82cf102e1bac49247239b7208341118221120a1fa495d91dd015a1bae0d8846302250a061ec92b103624c2a044d10b22121c8c883405581060e6c23193450dd6015404442638502098a375c39b00aa0db65148a77155e2adc1b68a6681130b5c6028ae901122ffa1cdc6eb124e0b5c602839b15d1249e514839b156d249602191f892332464805407380e602b2341c68321d92486167881703720b2c48a844f061e346a48dcf6b05263cb248cc0d1019a3e6248ac64911410f9e40383e70fd1241648287e8922724743524905a6de0f9e0b083e680ab0bc416c8a1b14d6015453146eb85e20b6450d839b14d51a0e149900c8c534fbc306c46f1e4e1e721f3c27f04c702d4107860c8307241431e83e7030611841318683051a42fc37582cb287a18a474546eb887218f49a6846111421bac0d880c325a2499c63c91fa920b060c230826312251b4e3d587a10e890f9e482865d0c7a060c23082630d060f3414683e70da619e42ee90be92274fb44898f53086242da489c423084a3d72482c18308c21a0c22d91df0e2b43dc69d46878362044a21cc0bb0dd5017603a805d266d0f9e05a93ef08de1a1c489418381b6060a1d4c7ad0c521e3a0c1c2630d06060c31e84390d1a02d414681850e290a761e6829c8307098c0c1829f1fe23fbc2188f28853b191440d89150d49060e13184390d1a1a0c146829d1236060a14ec26308721a0c05a828d0306061631e868d1231060e13190af04c6241202ec0750306061402e83e6853745142158f9684c70ea43468683016a0a3413180bb053a1bac14d863d1233198c35246eb816a248214dc29b053a1184a26429d8d06098c05d83a90d1a02d4146829d0c7a1a9433186b9059d198e1e682c50cba247a14ec68304c602ec14e829b016a0a3480786630c160b3c3d287ad27de11bc3ce86eb0f1e1174733900a8cc70a6c14e8919201d098e1d4868d05361a0c146826308c2198c48d944c924745047cc84132275248630582cf0d3a11bc3ce86eb1d15198e1d4868d0d060f3405a828d058a198c31e865d0d4a247e33c891d8e1e0e22331c26308c20a6ca26426387521a34341828d0cc6098c48dc63d0e2b1a9412f862fa8e623ac3ec862e84c71a0c331934d053a0a6c146900b18f248fc1318e548cc70ea4346829d05361a0c1e680b5051a0b1448c900f0c7a1b4c32e86a50cf2177438786630e29246614e829b0d06246480384552016477c87b84172011246614e829b08563cb248bc311066524563bf84a287530a6c14783a908c243a46ea84251ed5244ea1e86610dea3a2a21cc43905220a7c7f44905a15a10c47a846838d06376c06d89048d071a0c489909505263fb423090ab1ea2109485649138d060a3c1d4846121d23dac21290ea92231f746854905a74236a236ac6d51d311a0e14d8291053e1a0c7f48461212e426c2128f4c8dab112483346838daa376c14694370d051b563468ddb053e0a6c482828d1b524ac498187dd0d4a1b5431e86451fe21c947f94905920a0a6c148829f2126376c7f5490f81de00a2482d09f051e0a748718ddb1ff913e627c93ac92072414481490d8efa126a485c2cb270d1d7e3af85889213092c9d6490785560cea482d27f090e2ef2481d40d14a5240631c8e1a91df15b447748ff88aa448a47bc4611fb5180e14e860291eb0a7447b460391ee180c47a48f781a200dc9b888f291eb03440368ea311e700dc5f1413d8e2204f2477c1a5031523b618886b9077923a63408c0b004d238e51b83fd1475200e09083348c9b1d7c2c7410981ce05c401a864d10060422225c167089602020b2c165119f058401448cb805a373220dc41b21bd22060d892e490ff0f2c09981c29073043c08e84ae905b15b447d424586120e74122480784fa059497f91dc8ff7191c00547bd8fae17142fd47b58b4e06f23d7c1e5026a51523d3c05d00b2070a3cfc50327b51e4638885670e8d1dc63b887912102138483047918992132c8344771a0ca421a372d2031b29077603d81c282bb07740ae83a1031d1b4e31e8791290d1b464848702800b001441c405f800a017a331c0050cc5197e002865e85c70014171407d800a01f2361c0051401177e0028aa08bbb00148f14283800a0a0a2edc0051d811536002887e895b001436844a3800a4fea24ec0052161126e0028dc888bf00143694451800a4d9a1f3c0050f3d060e002818287c3001493d4389800a1dc20e4c00523d903ae00280ea838f00143de41c3800a07220dec7c12871045e0a98753022d06d60e7838b13c24a9a0c5c70f0e8d058e1b9830908a1040e1cc92a28117186c309867c8057153464540058116058c25685db0bbe00143d784ff0ae2040c39f8aa919c5)) (q (ReplayFast.packedGroup 6 0x126c31687650706244c12f91f30e864f6c148476581760074146874f079a17fa3a7c0bb012200741469387078e302c2ff47438776249238cc62f25b11c56024812109410a1e14384648dab1a243b4429b8682097402189251e3a0a6a35ec4eb27b5181e35e825e812302ec00e828d012218f4185937320ce0f3445c86a50f0a1df424d867c861718f4303928f0f0a27d41e3830b0c0d113e3be9473038d0e2631e82f08617243495241638082052a048c09126e60f1c0b142d59d2a0274049830a82c702ec00e828d0bfd024604892db016e0b5405c816303c218320b1d2e70123024402082d5021e1f3c95a409185aa078405d801d051a052c44091d501224a840e0812f02621b54227825f0446113c0b186770e7e0e2419b88ed0f39058e2378679257636e431f81628dab4a84098812f038207848ea928701761af416b825e8d7b197424e460d823a1f92147d1fb051e43e22ffc63d1a164df43c2877d0bb5058e0b18336889f097478e87e8800f001c2d2859716390ef63d987a50e8d0e2633b87390cea0e242ee83bd088f1d843b285b88763196c7be43858ec20e1214fc29f05050dde887872522e10db6387874285e31b0c35242d781261fa20f3c447118502ee227801d075e113c00e83b10176079c74c844f003a0e741ef86bd05ae0b662a2814a85af00741c382d906da0b5c6008c0515d211c45f442d9803a0e1c17882d9143629ac52e847114c9079e06d801d089e0ddc05d81e71d3239ec3a741e786ee113c9ba87a3282a079c049809d0f8e02e406f437788c2113c00e83b1017617fc74c801d06ee113c14683af1a1a099c00b937d0469182e02f84088bff024c00e8377008607d4194830a86ef02ec1bb82691d310dde22783770762007229bc7a7045d0dde22781e7078e0a341bb937d2625113e05d8da9089e3bfc833801d0d7a4a82227c01d089e010c0fa80bb1b52419c04986bd0615113e05d826920cd0dde05d8f7f051e376c3c541098e1214da080c635020102ee227801d0762113c05d8109051a39541bb92ba889f042405d828d089e17fc8ee81c5836220e48ea40058612001202cc3cd0596477402c81c4889f4df42ff944286ef1ad430643738092211205dc109003a0a3405d821500224dbc1d38914838b0f8411940bb803a02ec1d8828d073a4dbc05f860b002e0ddc084937d0466078c43f40bb8d1a042415c801b079a007414680bb074e1e143be869d26de39540e28017089e071c1f0862f046502ee14683730176042416192db11d50dce131860a817702ec00e827306e60a344508645066d02ee1468075003a09cc1d29337051a02ec30582c50e291af6194826885131f6c38c862c82c7058c144462994fa2a741ac8a6e8c1b0ae400d846f0d6217d637a8830853b2a2c2448a98821309a415c801b003a0a3419481090bea18a414e45f587b62452084c28d04d2007419486490572006c3068109053b22048ee4109851a0ae400d8269041a19243068921044600741958329079a1a3448a82c3070618b43be87850f1a0e9c14e87db04e6498c99691db0d7a21040a585f5098215ac63c87230d061b548d2919920f204248ce46d58e4a463420f8fc48d073e24894841f223117d69ed8a4f0bea33643b88f3d0d061c9421584cd22f11af61468269003a24541d3827306524b9a35cd04b226e134c89546838bea336439291808c5f1c6c38b862c85130a24310831a8a0b1ab419b43a9889e0b2a1cdc68d0c590e3e9348c790d790e0e15c801b079a1a34162891286ef0ddc03d936e853f0ddc0e1429d8572006c1e687850d2e1a74256862c8523184c4508465074e498a02ac77d0f0a071a00ec01d00aa1b520c1c92303063e5c2068f94830710642129138803b007402a828d03064a24324867d0cba4df406d862e803b0a340c18055042a00449448fd7053a526441a90671dfe39ac0f3930f078e035c684937d15220074148878a853b060c1468055042a011c94480b50c520a749738e5485371cb4a244281859e098e0d881bf107205120e5c6b10f3a2e54144407388423e7202ac1cb00e60a3402a938707b64ac49be891080ab072c02a818300e60974146820d041e02d49a6828112421ecc3d2846f0d6a1ac4a1e85090d5a0ea422e85c90b8a293c63c82631246453c89d8403099e14bc8a4426385220a7c8088ff920423cc420982c7099e405480c852f175d072e02a80da838b1ae4a1e405580aa060c1468073038a2e5c05a809324da083c0e586750e821ce413141c58366071406f42638d861a9435c8912839709741068d0b0cb64a5c0e54055830601cc12e820d041e0a341318055270d098e05a8921124a1ecc3d2846f287a17341d48508839707843f240ad95fe0e3c6174089811202b48ab872722a102b6392872922a501ce482829b03060e0c056949900f601ca056c183123602b4218842b0866072c34193db08ba115428284eb098221f4805407383060a6ca4c828d0d1a0a14131838300e6215a1c1c39b120a036a149cfff083e40120e5d007052643a2056d00f052643ba039c66704cd01566ed8183041a083c146923f26d60f6c95883d9015a01cca4387bf03960e0c02a490588c22414a26439b85360e6c6d449058536376c23082911ee10e6e9b583db07351e2e7b689050f163dba482c41108263dd238ac46108b6) (ReplayFast.packedGroup 6 0x25ae3d0942c8b2316445b5453f826a14fc3d1896a92db2c942cd8b1a92d71eac3d9828892cb290c1c98a3292c701b484c496180723fba4afc92f144e1234583495d8f561ecc3db82888ee300ac3b8437f86121cbc3d5837e92b70e7437c494fa4e651ec8b0841f23051da604b81908917122c3b4458f82d214d4187858e920b169c562448b920a0d741ab8aee80bf122c00b801900bd0f9e4a783e692b307948ea4919923203440698f2c87cf0edc1f340638e5a018a4abc25704823d824a7c119129d255631790628c4b1894440494f814a0254396927483bb01e40ee429f80263b12053d325053d025e05380970e591c960a0854d8a9a4cda318c7250c620a6a46ad1ff200521f65118a970b3e2a7a3c9c6e114711e2e51e8a17148611c4519434f946a285c1cc8a42851f4f241478c0e81030d3c1a6862f037e1a2c040472b91aa1caa280c50109fe0cea26bc5a509ad18061708359167d0f8e09083e28a9f0ccca03833a88ef092c12b8f56809b02a4026441b9f12090c86743e38c824ef2166d4890455058e0b181e5029a04c425c924b10fe50a41ef8e5505d221f416643658f16315a10ac3650f2608120b1c14b01fe08540b1841b0a9e1d2436e894f003a2cdc59787d303ae180459e811915720e642d283e308ee2cd419385351659153e20d8163042a007459b8b2f167625549368b39026604d45958b3306b2153c335913092ab106c72a494f865a1d2220dcc0b03c648f49be81e3029a04c49128163042a106c204917a92932dd459e41638d02253c605816324d23c520b1c681181612e40b192db1ca9058e10a894928a207840498162929f21f44a4c681181639524a2c1f9129d21f60fc84b902964b6c936804100ea1cb225cc1b1248111f623e8a40842b052c10a8949029612e438787678cba51c210ac14b0ece360c02382148ecf052c25c8835003a04843b34835906a251412b88348e1f21f43878f4a92a7495ca2d4423a4f2254c7e884231f55254e218842522f92546317834e929f1a4c356494d8c8222fa4a5c94b1eb608ec7b3494b84a2091c84846938d1e1a4c0e4494992921d220b5c0f30635017e0b5805e92930cbc6c149478b3e2a9a4a2c24b1eb1233e320941a8ecb16f423c438186fe0e0413e88ce8c43077c2d0876484f709ec467837c8c271884309448b8916102216fc2df128a2acc2468c7c928b122424a8a948917491432f440b8d6e102a07bc01d01ed0ba678a811b05d10b7e55b8cbb0916320207bc01b128a0b7c4be40f381e603da056c395015a51da4a0c83f05f51d163db87a90e8922f645e89409287191436187770d4912ce3ea874486ab12cc33f4317862e0d52375c69f0dd522f633888bd18b5250645e8b60927f1f54375493da29640740b79076903709e440d493ba4d2498c5764939a68e43da49bc6190c2219f249ac6ad077924ce17b82f515050db63ea836c8c27184c352493195722cdc59e8471165924be5848a2909162c8a496c5bd08fd24ae3ce82ce823f047c3e848bd8cde19ac5b148b99cb6206240dc2290c591fb60f887ed27e5001e2f1800680bb346402e47fb924a1fea14dc4d30535002e492800a8bd7249440d4105849a04121f7c7cd0bd50fae1f783ea8e1b1f243864817a762205a3e5c9250f951e5e492879685f7007417d47618ec222e2422c8bd108924a615291e6924f07449044915854e2452403c0bf100d1a1600e86848caf04c432b44ab827212aa492d44506810f8610b83e08ec7134c3b14105806204120acc59d02b1248e1c991c892430e4c99c47c7a82a1f1a48dc4ed27b9046e00e811a81fb1b3c07e491196ba0ff45ac490d9f12093485043158dea1d1a07bc0f70385058e0b19223062a006a45ec24104a91dc645e8c96881f1dc4887840f223121164228254920b2c041ad8aea91db043c0a448eb91da23aa18ac963129a255c18a895c91db31641cc838b16ad23ae5658abd157d22e6188837e8057154c2ac802a8e271c4c29780628f4f093486440bba56a2e5c3d380b701750a2614481c68f4f085c12a93230f4d11c61c9847090fb1c3c7a78243211503f636680fc8e1f08e4126824b1ebd0db6387836d0eee071a422c2391b3920d67c6824d21451d9e3b385530aae2f5a3e7c4171f751efe08e810f00511e2e7e68bb706ae2e8a3b8c421082a44321f0c25507c11d9e5e3855917851d5632f860a8b87107c7ab459196de2b020dbd47d28fd02060db80810ea9163e3b3858e8afb168c2d08aca8837151491185c2860f106c2be830722b6105c8be457d988a10542be458f8b1e1644274926e8ed32b2455d8359157d1d962ca8b208e9f43fc237c46f0862109488a446f9f06108c7c8444f8c1e186c381438f88623d52185c41708323d720b1c1630fdd0a6e01787628523499c201800f0abe0fe2075c72d005203ac0a4428f8d26071a05dc1e10c1a4a82048cf7d04690076148828f01220a3400e80bb061623ac74c87dd243606c4a3991dc85230a3c048828d003a02ec18588eb0fba3a641e6863d06821a34450870f089d0a3e3a7809101760074148846f051e0a6c900838e85370974194888105910a3e05d874f24d202441468463053611845c1825f18f243dc147446f8e9e0a44146846f0e87098c8ee42918e9e0f3405d863d01220d0400e828d0d1a22843c2878d0efa))) (q (q (ReplayFast.packedGroup 6 0x72c1d243bb8442088c4af862c874b0ea440b82cf074a1a1a1b7c64904c6048a089c50f08c6046c0218db923ba109c68681b10776044a047c08f15bd0a5646f889510b619ca047c08f15ae0a5456e836f07be2b4a0c0c2172699023e0498a19011e2b4c17c8ade811f06040478f2115b9023e2478559011d0dbe04989a4852b178c3be8553011f2b7c0498a19011e0be41ed8ad2811f023c567809314320a5456c871d06de3adc49e4295811e2b3c0498a1905ca0a545668ad5135a0dbe0498e92811f1f1c5708093143207549f388b311b222441b78ad925ba0fec047835915a6024c50c82e5052a2b3456a93a1073a24ea1b7c13515c61f1c5708093143207549f388b311b20dbc3e78ad70ac2048490387a68f9f0e1c0498a1903aa1b84a2f83ef0ea62b4c1ce8ad086df04d457188b311b21f3c56b856102420dbc9038ad28f9f1b841f793a115a51f1e60587a78126286417c8ad28efb123c56e47718556228218ac7d5116a1a5c18a46558236244a02bc65500ae181a2c8d3c10f4d15f62be85908bf718f448f42c38b5e129c41085fb0f565072015c02b0ee10176161805c8ec31cfc36846eb970e39e45cd43ff87fe219a32fc7d70b8a1a744b9460d8f462342303cd6705762504417448f891e2b7a224c7850efa268216bc2d708621f3a16bd19708323f6216acfc52352107c8c641e18ec22642097c41f202903de00f830f26dd037e68f8bb48127036c0508092816f04bc4764093816e03dc0b181e1029a037c74a809281ef028c06fc0b715f9035e32f8408817739b42738d5e816f02dc05180da81731e1c37540b783c2035c05d8c0b01be02dc05c88811362010474a87e4817b181c13440bb81ae02ec94480bb01ae020c0f080f7078e0f7c9b6937508921e8c1c380df243e4c8c05c80bd110203fc02087c70a6e1c3c00e8ab9166e2cc44a440f783c226c405dc0bb01ee190c33c865b01ae097416a8141021e4a5c16b42d585aa035a07bc0bb04be197468540bb84ce3a540f080ba81af26e477f81e101ae02e405b814501ee18324dcc1e101ae02e405b8eff028a3a54306480d901a47d204ec1f700c200a2049c093013a1cb24dbc56115611f1e05b87c692871eac3d08942936b1cb40888148936744d48268171200908ee11d90a4918323040a647a7a65a0992127c24f0f4d26c690f8f14935f05c42d6423ba19208ec870464f97a6193a0c4c11b03124e1a4d6c21f269925b64b68a5693431a5c144499982364e1c1e681c692db00747678bda921b2e645668b8908e22e4a482ca6113121b845f8447788ee24322bec57d120a2e02261c4dd098635e23d3c7a71fa925761f082349257166c51241479f9e033481340d381a6051a2c0c1b1037e20e40a442df8b020cea14ec2df053912366338a9d091a326a487d1891f82107c8d246eb8d321e0c37541cb83f2072a433c95d10cd22ee4cc8c028d1f24944954355924a22ea09cc13906a90b1e34782c691fb07ec487439b83f20e6a296c12d0a5900161e580048e27003c389466383ee198a148c65b0521072e0e588fc8da318fc36846e996fe2d22310c6e90c4225b24afc3110701193e5ec8bcf0b3e2b721eec76508f60c4c427429d8c9e0f7414e4893a562224c1ec492fa5620f643d293a4892b00745cc8a5905ca2f72244c0fb0db2268216fc4890b4e0b7a244c92f12be1254497848912bd26ae7f1902b09a6408a4d4c11b084e4e1a1eec49507b9048e9be86130015045609181150051269e345887a927b007456682e515bd06760ce893c81a7034c0688f34934b0be450c490b8236242a4d1ca5317aa0be45d943398fae16cc19c42c7858e4c9238bc21f257904ee30d871702752686257899f8f3a4772373c4cf0dcd26761728a7492bb1e8c4ae499b8dc2210a4ccc7270e5246a24cbc1d528690dde1bb916e8fd73e4c7c184cf1f1518be099862f0fd526561ae835b14d9264e6ca8264931f515c50e8a79071628aa4c1c8c308f61acc2044761931e1394265907284f70be4a20422d8ec209ec116862c8b7b213c2de88c287832a6c2428a8a807703341e04035930600d401d8fee930740c401b8fde833b260c0ce497b801225ec5c24991931e466c2699076931f41ec8cf84cd234d059e3af858b045a059a4c6c14713190b1611082c48fa308843e843858f2e0b240dc8384931b407486083c121f9258e13b83ea83cf00a442781e683b700e41fa88710ffe20a404693f503b6258a033c03100cd262e3288d9493132fcc5f24651a4d219424c3cbaf0186031c20243198f2e0c641f546518ca243dc3079352930b0e2c61a498382e605d47ef49818eee1dfc2ed406380c600a22f7c17102ea416a2bec57d0b210fae25782c8858b0b143e843ab83a217ba127c25b049e3d6a0a3d01d019a3f02052c3eb0755025604a80a503b204340a3497f914a23ac00482f71439194693490f70f2e523416443178ca20c5a216c2cb0f2e0b243d987ad095e03bca304427895e477218bc797059206fc18b84ae8847108c2168979084e10cc7d34979885a45bc2148fc292ef12442478a3e909f030442745e58f4617924b2c965142d12262448a208e17308c615870b195900ae01585570a9232a2216c42f084210b47d7497594fa2a7c1cc8a228887194c22149738eb61e3a4b8cb110926288a4b7c16f2051) (ReplayFast.packedGroup 6 0x2ee000801d04de09546af94111b4208e410e84c10c3602ec3518760800306ec07283c907960f34a0f86a3003e0ceca4580008377024c1e483cd078e1a8c4c48119114a263c172827b07261b020c3c6731bda083c15b8093030e0c8c0dd420f81060bf4051818683770f240d981bb079a0f1c159818f01261a8c16e85c2813f027c0edc0a703660f34339809304120d1204fc1db04d6029c1e683c7013e020c15b829083b709ac05381ef0de20adc33940e5879a0f1c0498712814f039434893d9014d061e6f382191bd5029e00e826f038206cc1e683c7013e024c05382dd057a0cdc9e9818714c2087428b85bf1b8a115c5f6863703b612446d84187813e007413783f3030e1b2c9bc80d1041d0af633986a3064200060498341003a09bc1e583cd078e009c16e8a71057a1a6c10e84c10da21cfc2dc80010d9a130a10cc25507960f341e38218857b09546cc833f1b39086619f8a7081cb039419680e504320ca46e142199e46039418f8e23003a095410b83cb079a0f1c0fe823904c239143a28365067e2d341dc8121168a2d3c049858f0f2503963758255042e0f341e380e504c20b4a072c25504de1bac6e18685103e03846c486e5007200741db83b901ca3a8479140e584aa370c11c8cc5042e0f2c1e386dd0642388c1308e4501ca0cfc1808219060a2aec5a28b4f057a1b140b883d527691bae158801d04aa0f2c1e683c71c8a024c18e8e23067e1baa372c01d04aa0f2c1e682fd1a8a388c0f78813013e381c15782bb170e0cfc72246cb9aaa3a8470546a98a5e4ab232cc84f08f51956049892882e719540b98171201d19564b791548c67039c406462fa02205bc89d461b84de13740004601833a007404745ef9fca421400e85ef011d167643e8a2b0b3a2ab22edc581059d170e10488ea8897008c4cd897a80430084225446b812623a2161c46b0c5d010e159804284671574161422f8466186c0fb860f133e08ba296c1d70126265a1eec52d271107ee0fd83dc82cf07dc0b3458f86ba1802225c017089506160fc8184891307ec244454d83de1532166c65b059908c6118858e8a7707e440d45339df20e3e526817885af15ac3cd42d585ae0b52185c6a90a660c2c1c745338b8642e220bc417223e10647c84417882e10c47c2442d935610b412384cd204910b626584e51fc1102e2658f40862b1a742ed849b06290f665288268814f1a34155853b014d00963ec8024874f0e9c861863321650e9e31a863b22dd0dd63df833a86c30dd419d40d58d660b6c8ef8361270e186430780d486c31acc46181b105b6477c1b08659004d0d8635984790cce196c9f8434587b2009a14fc643074d091e123836120d10a460499386848f3d2483d840b08aa0d14320853320f610b4837865b0cfa41c4123829104bd0a5e78591ef052d0a461a2864120f614cc3a08739085a41bc32d867d209e3d246c781f50d860a7c32a4247868a1904216906f0522119c32d867d209e091c996825d0abe40cc5a186031fcd10b620c8f48848f0d147a48641046e091c2164533a0f60d147a486410cf2196c20c906e885b22fc81d43459e920d14844440b885e420a203c3d114950d8683d84251e910d16218907a853f0a3415982a704ba0ac47f3903f20764174066806b068904be798812f203d083e6b98ea11dd106460dc81b1032106be15882a71125024632280610cce102429984071b9607dc39e86c30c5a1b2c36787db0d6e1b92003c00728dd01062d28946805707bc159811906c20c8c194832f10064f6c15981190ef2078c0f281af0082058c19189291d1e0a7c197820f04ba02449c384270f66102c01540919d1e0a7c90180910236109a048cd950121083e15981190ef2078c0208163041e24a4197842d270d00ae3a493550056470a3bcc32907b20acc08c804112520a7c4d4422da3c208b421b472982424f6a392caff04f6287a389c209004d07be0f7869186521a420f7c1ef0de30f341e386db81261bc20f7c08303de0bf436d83328de3009c104938683df024c1e683c7004e095410b81ef04cd1b6e19786908d830f241e683c717d246e45f34691879a0f1c67a86878126009a339c0930f621ea43db83c7133115de11289548a2719144c043898c7a4df41c48678812b024c1a080948a1f024c1a087ee88a3261c9b0409783b2024c1a0811908a2025a278d3db04d10e263a087390711114608c8880812f114404b9368852f00dc14b93f486db1d2c1b6413b861a04ea247d31711c911ce36084f0877706c40df81488753192c2818ed0874f097445f43a58c7200c41288204870b0ab432843618286024c392434587a2095c02883610576181c239883c85d307d4109821104ee0d1440d4003a3e2000a169c2e905a50e0614480d686f71f6472a436f8f021de437b849b0cf50c6631c93e904090c462a78333061e0dec3cc42c781260f7c72a42498126395211dd0a5049208ea0e5c5130e521c9c865411384d2058a07bc5691d7101d603a811b075101d63248075063a0e9c48a838480eb01d4023864911024a1c348868e80eb1924492831904fa01d43d987a50f5a1e74a1e82c70de20c441d3878f0db6346c1c085350b920cd46a58713249501d63248319102e058407b8d1b1229010e32489252512010c1b7811304e61a3403a875d074e0eec2bb8d0d08c6)) (q (ReplayFast.packedGroup 6 0x362120c24105b303fc16c42a1803a3352120c62704820da431142738fc618fc68582730c5908ce11984bd01b20a84168c04505fa00ea150c4770c4508ce23b80d908c21074670421d84661e8c18240d9843a0364293421d843a0f9424f80b500761e1c32286270a161b3427d84ad27ba160c220861c81b3087424f82d10076189c19385ed01b2150c2ea85d701d21b1c252888b10520cbc2e082a11a09127e01d832d0c4d0f9610e862700760f9424f861501b208743138543007617542e981750b5622ac4368609065e170224fc61501b2132429384d5097a0874313803b0d9a13bc29084778826187a22fc5f10be6117a10ec03b093e149c36680d90a86175c2e984ad0c3a11dc2798457280214a4390873f17ee12f443b84dd043911de256861d0076191424f85270a86036430a817108ee127412093dd09da12f2256c0d90856187a24fc54301b2134424f888710ea22a42ea85d317ee14a422b94a30c290366311845501b111de01d85d50bae174c390873f097a13642d5855b112e229a06cc54301b214a2220c7e303910c163d0830487cb0cb41684369a64200ea139c68903910906214861e807700ec12080d9803a0362120c2730a8500ee01d8528843b22642ad403b807609cc2928543043a1154311421d86d2187412085d50ba609c4270821d10e221b43b6882911560b442d581710c4e0ca41f285c086d31a2c43d876b043a090622b8614843b17542e9827109c221aa01dc27300760a342a184550a52036630f806d17ee47bc465403b84e6149401d85430c4617a431b803901b214a41b4861d0c7a087411b8241117e17f21b4c03b04e6150c31185250c6e036429480390bd2096410ec637051a17542e983f5043a115c43685c10c2a22ac15885a90eda0b4206ccbf710e6385a01dc2730a4a188c27086150a8600ec06c82d10bce0a9c2e0862b103e22245fb84570a51036615585e6807703641b482d10562170423b803b0c3d0da613584e7070e0adc14685d90c4e115c294887906d20c8c2f642738a4a09cc2ea85d308b6118c23085e70a52188c30a844109c221dc44488ab10d216a48fe86090eda189c2e0832905a109ce00e8ddb055a17642ea845b23be2eec1398463257d129e00e8df6832b18fc39f867a817302e437b85e50f29063e0498341095e09dc39681c2812b04640ca8131249e07641db8095031d008e04980228947128c9d0801d075a2e3a251c09314c1102e2fa83ea862b046c8ee9386848f3f24123840b1e890006000831482d700040b5436d80020db21c4c00107111276000851283bb00040ee438180020e021b7c00106dd11260008448893700042fd40d78002035a05ec0010179123e000853e891b00044a2448780021a4a079c00101e50bc600082f088e700044a1405580020152144c0010511117e000875481d7000407544438002182a21cc0010871105e00085fe87e7000429b43eb80022472171c00105c50f5600086c2879b00042ef43cb80021772141c00105050f2600084ac878f000425143c1800212721bec00109350d96000845e839300040e441c78002071a0e1c00103850d1620b8682860b4d742539482860309047b141df8c4238140ef8c930b4a3232034c5a503a237a4913806885fb140c97b428b8002077414542dd92ee28f42498b7c855f302c0498e5525324e1a152c6b1126908b615282af0422084c0fa830904590b5e211941b057d0b4e12b82411e6d0af6008801f041d09560088254852f1b7419a426f8c6a110a12ac01f12c508e687b829f1a7508660f282d6841f1f4440b41ef843e05e2081c5a50205076e000849b07c2099a0e5c4db09ba091a0ddc1bb03963da412090d48397096486a41bb84ae43520c3c0010c7a1cec39a86750d861bd417840f781161a3c01340d5a0ae061c22e9057037611847ee81cb20b63cec06680f7003a036c63c846708aa415406a806d11961fdc4448f0b207a06cca3882a7046e180c81741cb9e7610c482b40f79e7606ec22a905520ae11847ee8647086210bc20c905b20b2414c07b83f927b6003c8179267049a0706233860281ef03dc2ae8aa5059906ee82b8187830e41420d9d3cd14a9061e2128f3a829f11a414b405f88a606cc15c805f0376053c2498487030d06ee1758453012625c402f939708a606ec2498c9c8377017c0e681b32402114c04981bb0396326c62487c107320f5c0119335135a07020e5c49300bd06ee02f81b308a606ec249805f08a6323c66b81c1890e31920ddc85f119a218c42d9201012605542cf857f086a477c24687c1092631241cc935880bf0004049845303822a5c9cb8a9f05d6288c0d981e507824d848ef84352592228c43281bb0fbe053c02f41bb81262a7c511897503750706229809319ae0f020ddc09314fa073c90088db004618a44d683c08367114c04983df14c1017e288805e830f2fe42288c6481cb09d41be81b9091d02ee0e588532145029e11083ea813f20944628472800300040e081b31182024c1e683c7004e1bc400093b904d10006378800104aa19a410b83cd078e09843434001814e027c0008e07017635141e683c9278e3b2c0ed88451b86503c47a8ee2800319cc0c380010177020c0f7883a80030f341e493c70126000472980bb01ca0c8c71682191c1d0396692826f108a368431d88f51cad) (q (ReplayFast.packedGroup 6 0x1e940eb85e3079e024c0d98f0f033e4e1c1c383690e2e0e545d0870909b249c40b0820c89b31c24187820d97aa024c4be81b3258e067c9c38669100e1124106826889671f5437b84af83821e3a253c7d50dee1e42220c2eb17a9051e2af8146878b492c25c8440845b08b41e243f387e606ea246c15f0a2d119e257802687430e849d0444da4960f02224c0290442205a019c03307e9111e049890a8863024c01f442b82620512053c00f014d00860088020884b007448444198062129a1bdc23706f508762ae821c87db024c1a0426f8d3a112211fc23f04dd0d3649283ec86130c241a6440f8b0e067a020c6a3033d001e0208493000d101e0cf85870707024c421435b8dde1bec3e54311876e4a4a0a3c7110b6d01ee153865080574e1c015861326fa01ec3248263001501ee015937d0c264e1c03d88390bd501ee0158613270e067c08d83cb066603bc21384af102e06241108310805700741b4808f028e00ac03d4147a70e067c08d83cb021e109c40b868d04d24fac331407ba70e067c08d83cb003a02d4197864900ea09741118221021e048441c87bf084e293c03d83830872000432f884106b6155404485a3028e101c00644038846159c44f43eb94662d4417c8b54879b325417c8c4687970054008800f0f7d00fe00e896c806f0f2c01f803720210f2e4b090b2838f1f5445a81c68737119400085ce86fb024c420435b803a268a147c741088e1ce4147431d832e180204fc09f12010ba631f867880b713a42978d4b0b0a4f0c02d8438851309a439f863f1ac108c62978d411de63744201831d089a08c2113c65b2469086e3218ebe83f31ddc1ad40018f1a1a5c35180b50f061dec000837d0236126a000c6a30f1a02d43c186970d3a1dec00085c50b921e1c49f857102360a22000c78d2606171434e86970d46024c0e080b50f061dec3c38001031611a445d884083831e0c3bd81c103f218f428541f988ba1d3a0e0c1c103f21a8c08d41f988ba1e0c3bd837d0c7a1e3405a83cd07960fac388800d0d160b3420741c18f1a02d43c388b50965053e11382e881fb06e425780fd08cd00360068f8c80d7480463c400da24a10c4230800c805b137426c400da24a00342159131005a51c412f88352146400c212911300d6447422a90f70382448a035c1f921ce00348519003084a444c46a814f11fd00b680181f921ce01ac0068835003a428c016842b2262196c32e918721a2146410d41f9885644c400681f9048313ec68541f9885644c40fc8675083107e634681f9001a428c12086390d5a44ca120c00d085644c412082ab11aa00748519003005a129c41388250ffa23143a6839b0d7e1c8488390a3091a44cc371876d11e644bc22b9122848323540b18237003a00348519003048211548928093224629542428602848310ac898816302363a5446a8237001a428c801874d222618ec2099379223a090445090e6801b0074892843120064494067842b226200b420c825d012643440068a5500ea2914a09851907b62452006d00305620a9c88390e708aa4fd43fb800d224510ae3348c1088333e342158c11224a1064467911c88573e34889874d082610ac88e941b22610e3e1c786808037006c8ee4521a66a312464d835d16da147c0f78a4e8a3f501454d421d8b5e087228bc1350ac24c1a236c3fd08d9144e922837c8a230f2c285c37d0cf113ee609868089e7162c4b5858888fb41dc893919b1f82469431891a688d721f42ce85a7125503de60580930c8611ac13180f686af11f44ca835689db365412f42d18c720b4226ec47911860b34255884e89b3190491892cf0cf113560498c78888f111c1e544c982b61a0225fd32d04bd12f6400847888d300740d9446786260cd2218c42522250fa625f926e86af2904543835714e509260498a288487411c1f4904111ee3ce41f4904108aa411400e806d11961fe43f98431205a092482680cf005a0a7c81a82431c9510c6124904d07d241040fe824d08aa4114301846708d2410c87b825f119d0fa62128f3886b71dfc0e342c781260d0430786190aed09262189046833f0924605801d06b60b1c0cf824907b64e849b5839d1261067e163801d06b62cdc0498559033d0d6e25e8093033e0b1c124801d05ee294c2ac866d05ee00742648a4706b60fa41ed88df26d6296445b8927011d132600e83db048a4dac52c8a4908e2023a25ec01d16720dee124837b073a092400e923f17aa302c5ed84bd174214f4261c09314a912f6124824506f700741bd808f26d609221bdc0930492302c00e819f17520b1c5ea85590492078c00e8bd524360dec2388bdc8803159c4c342d38ad61002121c2d31e72090c81a44ad876e147a254d499002212a2252cdcf26421d1a24fc44724a9102e34e8697081510be3eb85f6882b10bc79884151e5d10be217841d202911de06680668533262c12f4041853201045568599156503ee07d83368883079443f427b84f6514a00dc2b900361e72080c0e7020100ee01d8604835700ec0d543e58c92002a1b4c5cd175906ce0d9849109262f52120c6970cb6126a119c4ed255908ae00e88ca827b18fc1e3862c81b3196c09e822a8077090425e80d9046600ec0d4c63f035108ce119852081b3187430f8241097a03642158622860b13b435442d181ce13349e240d985a2) (ReplayFast.packedGroup 6 0x12f2065c18d015a1d92061c40f27d6302c29992190fb24fac0a593a103c612e492592130652048c05e40bf8a06052a020c04107da025c9be82090c7e19d46b040979a161bbc1394041893a1a8c3c480b5030d00160028ac7032a030c1c380bf16f2001456382eb16fa01045b68093147e1d444238097080d030e0208b6d000a2b1c1758b7d017e2de42ca8093147e07540ec811901862d840ed8b850ea2025c20388f90aaa0d1c42386e111662d541cb88d925662ce41f7822d1695025e0028ac7012e2d5405f8b79012628fc1758b7d03aa076408c804116da0b745498aab16e5030e06183db1709030e0208b6d000a2b1c1758b7d017e2de40498a3f0df2101c1d980110ea2211c1c883a116a902fe0028ac702be02fc2dd8192817f001456383b7033d00160208b6d017e2dcc06184070a9600145aa80cb16fa11c40f640cb800a2d5405f8b730186101c383804116da152c0b681e507be25a407a8b7101962de440780ff23a9032e08580c307be101c5b087cd02da00144b48b55017e2dcc0498a3f039a01045b6857302b22e142d3836b022e0bb449188f111060b8466b80d101961fb42368b6882b31f5c2d98d328217030c203804116da1b845c283df16c2024c51f82ed037903d6061840707be2d843e6816d000a25a45aa80bf16e61c1c0208b6d0a96024c51f81cd07ae1fc44568863170a1b7442d80f504a62de207ac3390772067a002c0bf16e601045b680f5170a00145be81990349001607a8b85017e2dcc06184070e0e01045b6854b03ca0f7c5b087f107322dc40ac81330e5e0c245bc87ab0cca05a400240f5833e0f6c04981ea818702fc5b9804116da48045be85a30a8e03d44ad817d16c22d2c83e88b31122042c0618b7881eb2d540a9804116da02fc5b9920116fa151c2d1816d012628fc2388b8507b62d844b487d3003a03d459c80830772246205fcde1017e07b60ed8b8483d7029401341db803a06f63518b38817f2df40498a3f017e07342388b5500822db4a198b4b037a125c160840724fa1c145b841bd924e22bc44d9463034b2de438280c3812600740ed8b38817f2df4020855316d901062298b7d017e101c2ac81a503c6114c5be8041170a030c238857916a906962298b7d017e101c2ac80c300822e145b0845316fa02fc0498927282e2dc40cf802724762d541d1827506fd030e0498a3f018600440d282ed16c106969b58ac6817f02fc5b0811182b6067a05fc09308a60b740cf80bf01872b1c2e581bc817f0f3c0208b8508a62df40498027017e055c5aa40bf833e259c2b681a525aa030c1dd80bf0221069635883bd0d6a06920edc701004d075e04982dc838b164c10341bd81560c420dac55d03ca488a0cac369170906261d18916828f051c392417fa75600420b0c01d00224e1c1ed936b073a0f7c24a808f121a508c0ab81ea828f09ec44e4139a3762fa41708a7681bb13fc31f836f01b904263ee90bc81d3007400840df8e92101a06ec73f089e0652056c65b1a15004609c8bd500220f7c0cf8093031207149c34011974204e45ea819f02360f7c5da8147011e073c049938700220d645ed8b830ade176c2c0859304420c5406e8bdd029609ac4be80ff0f7e248413e8ba8802304e45ea83df01264e1c52a8147011e00445e280e901be171409c8bd5028e0f7c0498a55270e023c0088bc501d2037c21785450159037e07f808f02722f541ef8bb517ba037c2d3939510c6205428a817f17a203342d88f8e81d3051c047813917aa0f7c049938700222f143d78bcd0a9202b2008c13917aa0f7c5da811b12fa08642918011003e2f74213939504d609f442e8371175102b609c8bd507be2ed40498a5505c2051c0478ba106f600342b585650ade2f145e68bdb0e1652540848bdd0fae03a40cf8387015a1d744cc84af0d92076c38f40e9825a073c1eb88ad10c22244426852b01d2132c26981b4828f110409cc13903ae0584047936b176a051c1ac81ed174105862618139019205840de81d7905a2f6a0ded387176a051c0cf872106b22e841638d0b06a905860b093a124321f645ee8471284905862a288fb02730584605819f178a058408d897d176a024c1578a55270e2e842a9938d116622bc448889b037a04d405785670e220b0432885db0a12125c1108bdd2892023c91d946317522f4413e827f027212c43f485b904d106f65e692df08a22efa0b0cbc517b605841c68bb501264e8490c8a55070e1f640ea8bdd041a517a0b0cbc517b6075c0498a5503aa23e445888cd02c22ed49d09219070e1f645ee81bd041b1d4ca12416181262f6c2f1819f079e051c1ac8ba103121c5c2b88580828f178c1e7816103ae2f141b3808f0b3216945e88bdd071a024c10683510f76051c0568f0f17b50e361e7829086cf075c5e2859306d22f742cb8bd10522178c049848d06a308345e68987258644641fe8bbe841b4b0c48141d78b461684106808e82c305840eb855917b5075e0b0882d0aa62f120b0c3cf1df6067c1c3838d02c22e8421b821f0521058677d907d11662364006838d06ce2134448838706f6075c1e7809314aa0b841ca8bdb07de1b740748bcd02c215845e2927d17ba1d7425740e9a6960d4407483dc872b0e1c04b80df0eba12ca1c6c3cf015a2ea41b4838d17b908361b48bdc82c3178c1e787e117b6))))) (q (q (q (ReplayFast.packedGroup 6 0x44ec3b6916c80bb04147d34057a21e002c14f82b3054e0ac486c901121e644ec06683d100ad00a601480930016443c02e806920223e9c12b80cd00ee0ca4191913b01ca0f4451a83b3076a259203bc06920223e9c066910f04ae024c1a0800b20be0f9c50b82b10c5d01a6159800a80bb00a4104800a805334ec88790b300d2195c02e800b1f4e020c15f881f106601dc05480a301260d043df802880ef0ae4005801d04ee01dc03f4029803a45c4859905f11a645a4049834101f600a203fd0f303e2458a034c05d22b2002c7d3841f22de51cc156863d117e0b2a02ec05d00d21a0469d4069a166443c01b901122b234ec125801d00d10176859910f049600dc8089159003a34ec02e8069807e080c41387f51f4e014c23b405da6c2002c0ad90b3221e092c8ac8093015e001448882f911c500fe31c807e8017046c03480a101a20174005819f00d200fc9c382230442100a01fcc0b001701748b7801d0022036c005866b1081002e06d80a100ba19249d0921906520cac3c2888106ee184c9be800b007d036e03480a10236034606d845b05b608e2050c05d00df09a40cf405d81a243cc02e819f00d20974859910f1f4e020c40f88890cba07dc00e806f22da045c43d89a722c611949f98573025202841c4854103d2193a094c01d00224e1c24a83df0b2e508a08bc11b0d2e126a037c0d121e6067c034825d2166443c7d38083104e1ff422b846322c64044037822a81a3017431e88a100020342041c3a500ff01048b8405d80d2067c7d3807f22b2014c049825d2166046c02e91dd036206fc44094490a9a0414808405d80d2067c110825d03ee020c034819f1f4e01fc8ac80530126097485981f702360414808805d181e052c308828f07b101fe034819f044209740fb811b00fe06c48ee8939010709f43df8ae50146052a03fc069033e08840fb80830252089c08b811b23ba477c03f80eb0796052a094c08300d2067c11081f70386045c9a38cb702c9045e87b8068810701a40cf8221018e499a034c19f010601a412f408384ce067a034c64300d21a34352800100ea0342034cfa721b2046c87982cb0576045c0498083003a00449c383df07b64daca118495011e4e84034839d1711045e00e90110126239a083c19709160d5c37484910339040e049897e81d311e423d876503f6030437983c281bb04e45f3899d027230ba068cddb050d018e0498341001e005c00c84b900c502e64ae82648163284c0b6917109be417a046c541050901b6289867c80734d241ab400d801a3e24046803901b6115431f804101a201b4340400d9f1200347c140a38e7e0104340408d88b63e24020819f014618fc94484631ac20344036cc790e7e3ae2006c421081a00340d48f848073117400e89531e563e0c01c808d0486115c0588f871f2601b499591fc811b3e247958f83007200744a984571f0e01b404687ff10e202c47c9863707ea108420687eb0167003402d8f84816318f402080dd05ad02ae60583cd1531021e043801d0b0e2f12043c02301d202160428c49010e0f6c64e4087810a312409480ab16220f7c9d08c95073e055c61a408581562c440498a9b010a02cc0438c89015e129c64e80b110b20b84251865104d609d497d8c348163129c64e88b7240202ac5888c95020e37a2043c3cf01262a6ca028087192a146c04280b301262a6c94c8c1d130e2c649b08c64810f0214059856f010e04ac33b8a8c810f0f3c0c940858162326c0818c290162326c3e6808710c223640818c8926ee1b7438387310cd221340558b11012608240428195193a4d2c1dc811681630f3c0498a9b280a27ac05c86770cea04ac64a80b10faa0ee437b875b095d04ae2b783430b021f2a05cc1ef183a08240818c8901562c444f580b904c2327410b922b2729040e09584a70162480464a40b1993a02ac58880b1020504ae0558b1119361f340438863116e04ac0f2812d192904ae64d808710c604ac64d87cd116e32540558b11025b041c2ac83aa8257159409587bd193904ae2b28c9b026a02ac5888093010a0ec468540878f9a0f3c0498a9b01562c440e6939507ae29840438c9c815702ac09a94488157024c54d80ab189204ac179800482570bac64a8c8901262a6c0558c490256307458c8c6508a20b84251412b812602ac175811903b204cc0a4857125322982055c0ab05d63252055c0ab2452326a055c369193a1f140498a9b0ab24e2c45788b110aa23341b48c9d023204ac1d98593002216ec0558c8f02ba1d4461a839124221dcc17f83af052d02ae05580e88257046400e8125178904a602f810781623252059c093033102c604984911535021e0528984810b2a6c9ca8861109a06540428709034e02c40598349094606046324085a72a21844268195010a068c0a981551b7e30d464782ff074614d2042c195272a218c40a83991536074c1df8209046e0a340d5812b025204b4644808502ee366c07f87af192902164f489ed010e02143f38dc11012427c083824302f60cb42d280bb0aca3252095c12b032b065460e40b9877202e20ccc3cf0a4106561aa83cf14c1064e049851e822b03140c880c1022905b60e58a1282bf0b4480c41598c823afa09ec7590eae16e4369411785fe0cca085c13d0e760ba203cc07900fe120207ad06b20f2107c79f40d18a72) (ReplayFast.packedGroup 6 0x491c21e90190cd202e405884bb1bae3fea05cc0691fbe404427280b8817f00fc80884fd09d6057c80e40bda02202bc334812f05fa004c1829019099a02e622e901c8153404407380a920320b6480d80a3016314bc09740af807e007427c40a981c6039c40e9018805f00bc79840a18ea61ed2040c12105a501be040868d12a101b6698806901e9000e0b884e500062402024c77707c1006600393970d4611a2003c0070032191ca1e84550682012463c86251185006600c804988a6001a00cc00708aa0d043238c7907ee1a6c00c862507fe230c99687a50d6623bc065826703760b7200ccc790682196400c80e8805b00642558408800f01b422a864708ba4f6c28e83f900ae003c0248c79005a1a6c03787ad0d663bcc2c48007058222044c1400784820f64003409b861a08d2037cc791102230a016c04927b600b40d9404988ba012432393db26864e1c45085f9071201ba024c45d0c8e0fe428e93db00ae01b423084552686004c007805f029615bc0f2856512b222049438c1b0976260c202942b015210b4123818d0092082c067835680db01b404d845d0a3a049204dc45d00da1184188406d88c211541a08647287a117403683f7013631e49b2845881370454461406d88ba191ca1e846108aa14740c888c305d631e2024c2470d72026c235402d88aa191c146845d005a1184352943d068231e4461843f018a04340c8402d851a191ca1e8455068201b4024802d18f211743098647290e50f422a876511864cfc16680ad037e30b41c4867e805b0d041fb802d18f101263238455051a184c036804926fa50f40508c79161a230c0d889b681430a3422e8647290e50f422a80a103be4cfc14e40a188ba093c13482dc80930d0402480ef0b7a31e204dc0cf052501b638a8057866e02fc04983410c8e0cc43c4805708e64df4a1e8849012e0b8c089405786621e2425a8647012611742308057076e01b40518681117e3ae4387809a80db0cc404983b7075a191c02b8789096a115497b8013001e11742308d83000a026c057888f00da028422740af89e6068448d85630465026e16e857d131901b634d834110321d7c356806d01a6285c01c8077136501b6235807709263f0c066901e80af01041344045803e050c9908056800f0b74003824e803f01b422e801f001e004c024804b008a05146cb809b066e028686d814b250e02842b68567255a052c39e83c705c61cdc943845d015e11542c540af83f21b5423983a3066102862b6856708ba2e0c04987b30f4a1eb441880d7255a1634050806b0f2a077c48740a190621eb43d2834126c2202c3dc80b903be08ec16e890e8137007c024814b009601b40518336803f11745c1809b279615b400f80a10f661e94252814a814302840a5401f81260d0400f80191369027e01f8069013d026e250856d013501b6036851d00da03bc22e8b830ada14341de80a180920fc4049834100d231e40a6813103cd01b622e809306820514943876908ba052c2b3856d0976220494391d5015202849ed8b83012602bc05880bd01b601b41b080d081b711f412782dc81a319043a088010a2102f644091d5028a04c422e814b0ace15b425d9287015202bc05093db01261c8411b8591013e01ac9b080bc81630514098888101e64754050814b0ace15b425d93db08ba024c1a087210faa4aac22a81c7116a035c23d879528e601ac11b809e815f03cc0a5856d08ba2e0c049834103be4aac351811b038d02a62c6939f0dae05aa04fd077234e43048cd8639013d02860a585670ada12ec9ed845d1706024c1a080a305fa192c36783a9064205148ea800f0026365c440831b0dee4e7c0ef824f014201ac16e85911259028683b91a52182466c0ce8100813b19d42dc83130a09020e2b993cf09ae1664565406d8c821a043a0806c802b005430b83f880ff19d43a440778cd6101a034c7150015015e1f18748807f00fc029c05304ae09647e140539f12096c894403f846e1d9c20d8257060100c61e782148053047447e400b8052002c29c8030801700a4018805304ba12fc02b800b00d249a413b82790d6e031c01480311f4e014c12e90b3007e106440f88850cb6024c1a0851b021645c403b809d00fe03bc07880ed220645a49df84c5087245aa03fc05300ae002c034926904ee00a403b809d01c600c412e90b30cb6024c1a086b704f2042c8b88237003a417c46984f922d20b9c05840778062002c029825d07960132034c02921ee014e029825e80af015c04980310052443c013805304be365419e90b3049600fc7d38419104a21441b1805d8e4202b2029c02900623e9c049800b05660ac488780ad202244ec12b86f9019a0f441048a34806345bc014800b003a00c415c80532022443c328825905560a9c89d90b3074e0f441008823107e0bec0668fa680a7002c0148385006300c40058209005200c41308d9500164cb409f822501260d0445c4031a2de00a4049800b003a47640138fa721b206ec1e780510ca600141da83b307be014c8598031047e10cc172866b0f161dd4203405380a24a24254901121e6033430340299a76002c02980290126132401340578b0e002a029cd3b22b23e9c029823701260d0400593eb008245c402b90b304be3584018865d0e4210748b587410e720f5431686bf0632017480882b508c6)) (q (ReplayFast.packedGroup 6 0x56c343401581620012001c14f002a000c0ae92548007067c00a9269269a000c01a82790452032a01ac14f000600549a686b705c6472c01a4015829e00543a58053097243dc1674053829e00d669d8045029500566058003029e159c0aa898700d6076469d806d1a62014c1d4845d002a001448781710161000e0a78721033e1b4c418874902221a8c2b68567130e01640ac810305460aa40af815500d6050c69d806d05aa34c4185803500a60cdc22e80030976027a0afc14f0e9205762b384508207159c4c3815503b2040c42b4159a3ba06c40aa405984ea0e8c0be930100b105562b3801f02a7261c69d40fd85921e5c0df80fc80cf2a8c033414f8c7a51cc45f8280816302c417c8abe813b0fb4152403d87da00f2049c3ed0139001e049800680d7024c035414987da1c6201cc0930071037604980dc820f024c08340ab812602aa04bc3ed012d051e1f6892c827b0fb409e413f8126119a09cc3ed089104de04981608263024c0bf402b812600aa096c093284504ae1f681c68253024c1f5412787da127a08bc3ed031504561f6840a821b024c18a410b87da061a082c09303650406049844a81f7024c0a340f5812625ea079c3ed06e903c61f6836c81db0fb43df40eb87da0e02074c3ed127d039e1f6826e81cb024c24a40e381262622070c3ed091d037e049835681b70fb41f340d987da255206bc093069d0356049893281a70fb407540d187da1932067c0931a19032e1f686ac81930fb435740bf87da2062004c093001102f61f685b88173024c5f640b5812628ea058c093142d02be0498a348153024c525408981262922041c09314e901d60498a7a80e7024c53e406f81262a12033c093147901760498a1e80b7024c53f405781262a1a02ac093151101460498a80809f020c5bd84d716ed011e2b48680803301447a880550032013c0238f81066a0104002829f12ad00667cc805d00ae3e6403380930082006402d40679f32024c29c80190305015e033804780a23d447c08643008e01547bc8f99016a015c15382b3053e024c7b5891900de3d8400c82bb067e060c3288a5a80cf3e6402ec6bb006501560288f510646013c7cc8055006e016e0288f5100ae060c993853880af024c0cf93a104ba007400880752825015602883251ea101467c080511f2a013c7cc80551f46028c0394055849601447ca804f03e6136c27084cf09ce060c7ce8f9f1f36016c06a4051806e3e62027cf99006e513201ed3f10cce1ab201bc093003100ce049914d00325132018c08901bd00be50784cf09ce41ca013d001004e024c0184027802600cc7f7863b07e200dc0138237005e0814412885100aa407c391841106c6405419e899280633cc400980331fde18ec1f88037004e08dc0178205104a23142098429202a406c018804f0a5e12fa018c01300663fbc31d83f1006e009c11b802f20420814413886f0852406c2099015007a00c441288c5103e038441580550e420d640c680511fbe13bc05490191fea1b9c2e88d95265a1dac7fd834b14062412028d1fd002500f679880331fde00bc009863b07e200dc01382370826405410a805d0e4500c600980331fde18ec1f88037004e08dc1e78205104a21441af833d00aa3cc420984ed2029009e017902100aa004c0198fef0c760fc401b8f312002104c12883a5202a209c8ec87f51fea014403388c701921a040138721006100be01e802e80ab00d4017c02f203500f600983f10146231a01ac03d080200d401ed0150026104c798403580260fc405688c68067015401e9021006609743218f31006a4064009819f0826405410891d92396053c2448302806700cc810803d9e62004c0518429203500ce321801300ae00cc7988413202a196c11383530cf100ce02b92bd002640040198fdf1fea20147fd86370dba00f41f8901b0e4e1d8c80c8137061a0fa202bcff51e62004c80080331fbe20147fd8643085200d480d90190826405432d8230806b00cc7ef80130c6e0a6c39080ae8067004c1f88f31005e406c051902100ae004c017901b0146408431b8f31006621b44628413202a086c39080348067004c017901b0146408431b80331e6100be0178f30806b4eec01a40af8436049a054c01307e206b480a818d09de16d40f9404fa042004c1f890190b6a013a02bc4e10b6a407402d812680ab004c1f888c6806b0c8c7fd402f8852004e009802d80d2052a00ac01320363cc400a8433203d005680880150026406c02581f50c964f6c27b841502b2196c01680d90dda18b422285bc802b40440348fdf0026406c01f8fef002a400421280a9015e209426084c710a2406479886cd083a40540ac865b0e4220441b18937090e0cf414c4015a03e004c80d84331e61004e0348fdf002a028c0978fdf002a404417e8013060a406407380a3203e00bc05e8fee805f40447ef879f002b404481080151fde00bc80f8f310d7a40643189000805f012c01793cb0bc21af4260901d203218cc2ba8455202d0056810803f202207f400a901900ae373c7ef80351cba240200ad021002a015202bd02100ab02c480f4015a02213ac81081fd007e373c7ef80151202207c4448057097614c402a405783fa373c02b40558c82015c22a8c2d0db2405c2b987e327e60cec7fc80550ee102c601f80691fbe240401780bf104e) (ReplayFast.packedGroup 6 0x90c00c83291e9e0bbc18f8f76808b0004175804505661954067934300e20432022cf4f008700347c98f8f09c20a82006c00d07e21d3a00bcb830d0246c2007c00f002e0794287403d81aa019a016c393014100ae00183828053000c080401f80ee0012008c19f003e0044134814b0e52108a00fc01f033e00440008565130e15ac13493db1a750096900800080430794000401f80160a42008c01d0022007c1ef93a118160084218812d020a156409b40218042007c0f1814d003e00841ef81e3023606fc09a91dd02960f2c287898700f2053a010c11b00421d0c2a2801f07b6078c1ef801d002204b4072936b0af2023c238801d047a0222010c01f03c615e400f81e30236067c01083cb02820774141810f027100860cf801f1816046c010825d11020b3c0464021803e066c0518337003e302c0f18881031a05aa00fc01f04c60a4200fc10d0522046c0c282ce80270bac000400b87be0006000800b002621ec346838901860a4408692690ca206c40df814f0289004e00580010c264df4009801f033e099c87b932d0042042414880c707ca09a2010d0f70c8a024445080c324d20a4200fc013001600049be801f037206c454884750886031c010826707821c74012854500520bc43f0892f003a041409b4029a7d60082012c01f001600049be80131522031c0618290803f004c010826721ee002c00093eb0d4a50f44254013802634ec230845d2241004e00e800b020a004c000861326fa009469d87fb0362007a012c00b05221be40618545026d004e00581050022023c0008013033e099c10f843101ca04b4148866b02ae15640e88ba7048a1aac5c4401380160414000937d033e099c69d83f108aa191c22e80690026048c0dc80d10c9e243a009c00b052208d40f1842a8003004c0148d0b0cba002c20b930300020da400e802b088e041418e86550481004e00086970d3a00a401083690016099c00e811b0022023c082826900260094996806119de03ac07387d900560df4148866b008605cc2f74013a1ee34ec698806d121e11840b88012804b002c08d936108fe0094148402980421f5401482670d3a1a5c08a804901d100a6010800b021604f408d812a8043067c005c6a30b0e008401e804504be002c34081bb000a01dc019802d004200f4022825f009a00a419980ef023a04fc00586810376046421c88eb06f201aa014c04d005a008401e825f00161a040dd8407000a075c01485450dba191428387030232161c0db87e100ee0f1c35393e10dd21cca026c6a30b0e0084022833b06621b3c322802d007a097c00582df0a06013c187804d069a00d2027c045004200b419d864500160b7c280803d04be1a040dd8005024a23ac04f4045807a008412f83ad055600f43438263059100f60148021001600f434091cb1b06075c0028045056a0edc1d68d3b00da01dc09780b108ba05c48d24045807a008400586811b06075c01491cb1a6234ec1a2806908c211742c38106807b0084005802f8d420f62014c029005e089434d86a1017e0c340a4402f80521a6c3508149061a02fc11480348053418c9a4802e80430a9c32482090422008401483170276418c017c71b017d00a6010864900160e3c10482a7005a016410882090c920acc01b837308ba115435e879f007e1a8c4708167009e11f2010c64900160e3c10482b3054e0ac401680211316016401a837308ba06bc0838344804319241088209054e0ac4016802106e603f401a402184120a9c02c400b8006056c016856d0412018c014802d0e721d041ea80bd0d460104010833b055600bc9b084d5001500be016854500fd008601680290e721d041ea82090126010405e81890d46047402281430282097c01082c5051500860168141028607fc2a2807f014e098c076809900fa00841cd400b84121ce43a083d5017a01043348545066e0f4c1b286d90d4e00f401781e108ba002a03fc0b901c608240c480dd08e203ec24184ac80c708240168567097d00a634d8267005220c433080ca805300a42b6802c805313c469d8267005a0b9c996866700c2024485e80bf0c1a026c1338061057a194401482a7120d00f604280ab0a5a4f82016c02d000600f434f87d50d3203c40208116807b00b401e815500c6057a01ec03d005a000c04a8c0b0172038c07d815701ba05f4093807f00821d2c04b407f805a000c605803d0172038c04a80fb02ae0374056807f031202fa04bc00303921bf4133820b25ee365469d403d805a000c01b869b0d420b0c04b803c80c700b406480ad000605542c0926926c20af4030835b00c502b601682090005018e15580f2807b1d2401e8306805b018c340802c80c71a8403181590d46030c3f080ad022203049198ef881831a8c06187e102b202b423f80c5018102b634d90f7265a018433380e102ba0f2405f406384ce063405680630222051c060c3bb018203b20afd0f70221057635b87b882b30564016c42307e200dc01641599a160b1c340414f89aa01a41f882be812f18f40a7865d117e025c0a583bd023a0114087820f1b2a0afa0aac5db013b1ad404e414f82f2000a049c10f0125044626a82bf07e200b2081c2890295027e03b803280d700d4001819f056e1a0423083851a75016601a80030d02194469d405380061a0201ac19f0b0e1a1a001c19f0006))) (q (q (ReplayFast.packedGroup 5 0x237c46b889510b62334022802d00a2020c0b487010d2a0fca003c1c50dbe000c024806500ae013c337856b03ca16fc00b8551106e016a001c003000e1a046c18048800f22f43408009065e3f64003801f0ad600a2003c681117a001c7e883f112f1002645e86811e8e052c00483f10ad6008c01b84e309a23f547e580191a61001e0018681117a3ebc00f8049000e00fa004c545009e007c024866f0012011c2d885bf0b8e00fc242849300aa01d403980510ade15943e187510d02015c02d804b1a061b8438386a70075011e7d68fd5008e253400593db12950026024804f003e0024175803f0926017c2d3805c809f013c62985b100de0124032801f18ba0bac5c18aff0d0222f402c856b010e169c7ea4059809e314c2d88b83117a1a0462d82eb15fe01bc0248065003e317402c8087043a313c2a88fd080b3169c2ab8016809f016445e8c5b003e31741758aff0b3e013c043856b03ca16fc00b85512446313a02cc04f0dbe021a027c003003e31742cd84c10ae601bc024806518b622f43e086e10aae013c6279291274e1c1c14a404f8d0215947e8404b8f86016c028805700ba1c1c2a5804b0cda1b84395404b8932152c446889b28d215ec1fd843508f10126024801f16c901260578005092600ac39088bd0002012c0268b5d05d62afc0278b5b0ad60122027c7c90dc2169c9d388d711ba2334464937f0edd01366f08000809700ac2ab855116b606d45ae4049815e0014249802b0e4222f434091a080371c8400d40458e0e152c37f40379e8e3ebc2738fd8803f1a8c008401b8ce2007a00cc4ff060a14bc07c8571096e117a006c00d003234ec00d8267033e01ec01a401b8002378499640198c9200040259364801b09a40cf8269001a1a8434d8035000601dc00c801b0e9e00dc894401b80020f7c06f803901b2098c29d801a803309a4351800d000601dc01a800109263f0c06685650032054a021c0350b02004405b80d3031e08bc12a4027804e0c1a00ac01500862bfc179824880870bdc17a805c804f261c01a4019800e1184013400b9f12002c01b8f82801b09a46c180048017010c146801900163d3c7c4800d1f260fc466a8ea109b61fac237840d0166090a021c00b1e9e0a840008019038216c4309800d1f260fc427387eb09ea090a005c001003216fc0e0800d1f26010c00582090051010e0218f89003a04c2021c0190382002c022401980863d3c3248f8900320fc400e846f047204c41c7817901ed006600c800d1f263e3c2708001268601141508f4e808b245493486da803300347c98f8f09c200042f1876b008a3cac138886d118a22ac2d689af02ea) (ReplayFast.packedGroup 4 0x2ea006c001214d002e86580018016014c0068001001607940a5924b078a003c08e80428017002c01181fd003a00041a1825f0cba02fc008400b83fa002c011804100120cda005c00b005a005c010801903fa007c13181630296047407783270d02022c1de811f25aa153a016c017003207f400f802d064e052a016c1fd002e006419d801101de07f400c801f00420474107809d0039007e00480a30675005e00f8023004200640fe811302964e84a488327000600c400a80070716005c06b401f801200640fe833b0d9e00042b7801e804707f41344021804200d200fc001003e15ac21d402183fa00841938102804300640fe833b001209a412f865d00460084226402383fa0cec00483c5000100760fe824080330c7c00c401b803600aa005c24d0496002a00cc14b03fa00640064005800a075c01e80150252055c07a4017814a04a2004c0110b0e005c0048269003300941204017800200d4029801f01ea000c003802b001203fc08c812104c6378400a8d83004600a421c81cf0732001405a85a702a205ec136870c80130f2c1978329002204849d08209042600d4000801f1bc24d940148053130e253a003c2f305f20012001c0010092007400f804f00060bac0f2800700ca0154039805d0152169c900868100ae1b846f0805b0e1a)) (q (ReplayFast.packedGroup 2 0x1a04004804d004d002e00082b3001600562c38025001e1a04001801b00660f44121900502de036c00a400b85620006012800f0d02002c0048001080d002e00780250d02161c00580010055002e19d800f004a1a041db83b90b0e0e8c001802b0036002c006802906ba15ac002400f8412009401740018002) (q (ReplayFast.packedGroup 1 0x3c3408009000200342c38013000600ac1e8800706ba00cc06f803907720e8c0998005010210ea004c00f0b0e006a000c00100161ca4005800f004a) (ReplayFast.packedGroup 0 0x22000400182b3065e0cac00a4003804a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30431 : (runProg 6 (evenMask 217) (s30431,get4 s30431 0) p30431).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 51] [30] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 45] [30] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h24 h36 h68 h76 h88 h90 h92 h100 h102 h104 h118 h120
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30431 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3395,(R (R Z6975 u92 92) u104 104),(R u1 Z4 1)⟩,⟨(R Z886 u26 26),Z4694,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z1809,(R Z5503 u120 120),Z1809,Z1809⟩,⟨(R u49 Z2509 49),Z6330,(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨Z244,Z3684,Z7162,Z244⟩,⟨Z1069,Z4854,Z1069,Z1069⟩,⟨Z2029,(R Z5836 u120 120),Z2029,Z2029⟩,⟨(R (R Z2698 u100 100) u120 120),Z6546,(R (R Z2698 u100 100) u120 120),(R (R Z2698 u100 100) u120 120)⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z3930,(R Z7581 u104 104),(R (R Z480 u12 12) u26 26)⟩,⟨(R Z1256 u26 26),Z5146,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2175,(R Z6016 u68 68),Z2175,Z2175⟩,⟨(R u90 Z3011 90),Z6670,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨Z697,Z4310,Z7765,Z697⟩,⟨Z1496,Z5309,Z1496,Z1496⟩,⟨Z2326,Z6152,Z2326,Z2326⟩,⟨Z3215,(R (R Z6818 u68 68) u92 92),Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3489,(R Z7021 u104 104),(R u65 Z29 65)⟩,⟨Z949,Z4760,Z949,Z949⟩,⟨(R u36 Z1829 36),Z5639,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u113 Z2534 113),Z6436,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u102 Z288 102),Z3739,(R (R Z7231 u92 92) u104 104),(R u102 Z288 102)⟩,⟨Z1093,Z4889,Z1093,Z1093⟩,⟨Z2107,(R Z5854 u120 120),Z2107,Z2107⟩,⟨(R u118 (R u102 Z2798 102) 118),Z6572,(R u118 (R u102 Z2798 102) 118),(R u118 (R u102 Z2798 102) 118)⟩⟩,⟨⟨(R u90 (R u76 Z501 76) 90),Z4028,(R Z7659 u92 92),(R u90 (R u76 Z501 76) 90)⟩,⟨(R u90 Z1321 90),Z5186,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2203,(R Z6054 u92 92),Z2203,Z2203⟩,⟨Z3071,Z6700,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z730 15),Z4438,(R Z7824 u104 104),(R u15 Z730 15)⟩,⟨Z1529,(R Z5349 u120 120),Z1529,Z1529⟩,⟨Z2360,Z6190,Z2360,Z2360⟩,⟨(R u127 Z3248 127),(R Z6836 u68 68),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3553,(R Z7108 u92 92),(R u65 Z66 65)⟩,⟨(R u24 Z975 24),Z4782,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z1897,Z5728,Z1897,Z1897⟩,⟨(R u113 Z2570 113),(R Z6478 u92 92),(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3774,(R Z7274 u104 104),(R u79 Z341 79)⟩,⟨Z1142,Z5066,Z1142,Z1142⟩,⟨Z2136,Z5915,Z2136,Z2136⟩,⟨(R u49 Z2920 49),Z6608,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u76 Z595 76),(R Z4180 u120 120),(R Z7698 u104 104),(R u76 Z595 76)⟩,⟨Z1344,Z5211,Z1344,Z1344⟩,⟨Z2240,Z6086,Z2240,Z2240⟩,⟨Z3114,(R Z6742 u68 68),Z3114,Z3114⟩⟩,⟨⟨(R u79 Z752 79),Z4540,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5398,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2386,Z6220,Z2386,Z2386⟩,⟨(R u63 Z3265 63),(R (R Z6865 u68 68) u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3616,Z7131,(R u65 Z130 65)⟩,⟨(R (R Z1018 u88 88) u92 92),Z4806,(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨(R u118 (R u102 Z1969 102) 118),Z5818,(R u118 (R u102 Z1969 102) 118),(R u118 (R u102 Z1969 102) 118)⟩,⟨(R u113 Z2633 113),Z6514,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R (R (R Z405 u68 68) u88 88) u104 104),Z3864,Z7392,(R (R (R Z405 u68 68) u88 88) u104 104)⟩,⟨(R u24 Z1190 24),Z5086,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2153,(R Z5991 u68 68),Z2153,Z2153⟩,⟨Z2977,(R Z6640 u104 104),Z2977,Z2977⟩⟩,⟨⟨(R u79 Z656 79),Z4236,Z7740,(R u79 Z656 79)⟩,⟨(R Z1416 u26 26),(R Z5265 u120 120),(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨(R u76 Z2272 76),Z6128,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u127 Z3163 127),(R Z6768 u68 68),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4654,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1659,Z5432,Z1659,Z1659⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6280,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R Z3316 u120 120),Z6895,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3417,Z6983,(R u1 Z9 1)⟩,⟨(R u90 Z901 90),Z4704,(R u90 Z901 90),(R u90 Z901 90)⟩,⟨(R Z1815 u100 100),Z5591,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2515 49),Z6339,(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨Z261,Z3703,Z7171,Z261⟩,⟨Z1074,Z4858,Z1074,Z1074⟩,⟨Z2038,(R Z5840 u120 120),Z2038,Z2038⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6551,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨(R Z484 u26 26),Z3988,(R Z7640 u92 92),(R Z484 u26 26)⟩,⟨(R u90 Z1262 90),(R Z5169 u120 120),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2179,(R Z6020 u68 68),Z2179,Z2179⟩,⟨(R u63 Z3025 63),Z6676,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z715,Z4328,(R Z7778 u104 104),Z715⟩,⟨Z1502,Z5315,Z1502,Z1502⟩,⟨Z2342,Z6158,Z2342,Z2342⟩,⟨(R u118 Z3221 118),(R (R (R Z6822 u68 68) u92 92) u104 104),(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3496,Z7031,(R u65 Z34 65)⟩,⟨Z961,(R Z4765 u120 120),Z961,Z961⟩,⟨(R u36 Z1833 36),Z5648,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u113 Z2538 113),Z6446,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u102 Z292 102),Z3745,(R Z7237 u92 92),(R u102 Z292 102)⟩,⟨Z1110,(R Z4895 u120 120),Z1110,Z1110⟩,⟨Z2112,Z5858,Z2112,Z2112⟩,⟨(R u63 Z2814 63),Z6580,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4038 u120 120),(R (R Z7670 u92 92) u104 104),(R u15 Z524 15)⟩,⟨(R u90 Z1331 90),Z5193,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2210,Z6062,Z2210,Z2210⟩,⟨Z3091,(R Z6714 u68 68),Z3091,Z3091⟩⟩,⟨⟨(R u15 Z737 15),Z4482,(R Z7831 u104 104),(R u15 Z737 15)⟩,⟨Z1534,(R Z5360 u120 120),Z1534,Z1534⟩,⟨(R Z2369 u38 38),Z6198,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3252 127),(R Z6842 u68 68),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3560,(R Z7112 u92 92),(R u65 Z70 65)⟩,⟨Z979,Z4787,Z979,Z979⟩,⟨(R u102 Z1905 102),(R Z5735 u120 120),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u118 (R u113 Z2574 113) 118),(R Z6484 u92 92),(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩⟩,⟨⟨Z353,Z3829,Z7287,Z353⟩,⟨(R Z1176 u88 88),Z5071,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2141,(R Z5955 u68 68),Z2141,Z2141⟩,⟨(R u113 Z2940 113),Z6616,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R u76 Z614 76) u92 92),Z4194,(R Z7712 u104 104),(R (R u76 Z614 76) u92 92)⟩,⟨Z1366,Z5243,Z1366,Z1366⟩,⟨(R u36 Z2244 36),Z6092,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R Z3121 u92 92),(R Z6747 u68 68),(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u79 Z757 79),Z4550,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5403,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u102 Z2391 102),Z6232,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u63 Z3269 63),(R Z6870 u68 68),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨Z194,Z3632,Z7136,Z194⟩,⟨(R (R (R Z1022 u68 68) u88 88) u92 92),Z4811,(R (R (R Z1022 u68 68) u88 88) u92 92),(R (R (R Z1022 u68 68) u88 88) u92 92)⟩,⟨Z1978,Z5823,Z1978,Z1978⟩,⟨Z2647,Z6522,Z2647,Z2647⟩⟩,⟨⟨(R u1 Z426 1),Z3874,Z7434,(R u1 Z426 1)⟩,⟨(R u24 Z1194 24),(R Z5099 u120 120),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2163,(R Z5998 u68 68),Z2163,Z2163⟩,⟨(R Z2991 u26 26),(R Z6650 u104 104),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4244 u120 120),(R Z7748 u104 104),(R u79 Z660 79)⟩,⟨Z1452,(R Z5289 u120 120),Z1452,Z1452⟩,⟨Z2280,Z6135,Z2280,Z2280⟩,⟨Z3175,(R Z6776 u68 68),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z793 79),(R Z4661 u120 120),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5451 u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2476,Z6300,Z2476,Z2476⟩,⟨Z3324,Z6902,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3452,(R Z6994 u104 104),(R u65 Z20 65)⟩,⟨(R u90 Z907 90),Z4716,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u36 Z1821 36),Z5604,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2526 113),Z6408,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨Z275,Z3719,Z7184,Z275⟩,⟨(R u24 Z1078 24),(R Z4880 u120 120),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R u36 Z2048 36),Z5845,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u113 Z2743 113),Z6555,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u76 Z489 76),Z4000,(R Z7646 u92 92),(R u76 Z489 76)⟩,⟨(R u90 Z1268 90),(R Z5175 u120 120),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2184,Z6030,Z2184,Z2184⟩,⟨(R u127 Z3050 127),Z6686,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z719,Z4354,Z7787,Z719⟩,⟨Z1509,Z5321,Z1509,Z1509⟩,⟨Z2347,Z6167,Z2347,Z2347⟩,⟨(R u63 Z3234 63),(R (R Z6826 u68 68) u92 92),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3503,(R Z7046 u104 104),(R u1 Z38 1)⟩,⟨Z966,Z4771,Z966,Z966⟩,⟨(R u36 Z1837 36),Z5683,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u49 Z2543 49),(R Z6455 u92 92),(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3759,Z7248,(R u15 Z308 15)⟩,⟨(R u118 Z1120 118),Z4899,(R u118 Z1120 118),(R u118 Z1120 118)⟩,⟨Z2121,Z5864,Z2121,Z2121⟩,⟨(R u127 Z2847 127),Z6588,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4130,(R Z7679 u92 92),(R u79 (R u76 Z543 76) 79)⟩,⟨(R (R u90 Z1335 90) u92 92),Z5200,(R (R u90 Z1335 90) u92 92),(R (R u90 Z1335 90) u92 92)⟩,⟨Z2218,Z6070,Z2218,Z2218⟩,⟨Z3096,(R (R Z6724 u68 68) u104 104),Z3096,Z3096⟩⟩,⟨⟨(R u79 Z744 79),(R Z4504 u120 120),Z7843,(R u79 Z744 79)⟩,⟨(R u90 Z1539 90),Z5368,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u102 Z2376 102),(R Z6206 u104 104),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3256 127),(R Z6847 u68 68),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3585,Z7118,(R u1 Z91 1)⟩,⟨Z984,Z4793,Z984,Z984⟩,⟨Z1923,Z5743,Z1923,Z1923⟩,⟨(R u49 Z2597 49),Z6496,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u24 Z369 24),Z3849,(R Z7338 u92 92),(R u24 Z369 24)⟩,⟨Z1181,Z5076,Z1181,Z1181⟩,⟨Z2145,(R Z5962 u68 68),Z2145,Z2145⟩,⟨(R u113 Z2952 113),Z6627,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z618,Z4208,Z7724,Z618⟩,⟨(R Z1390 u92 92),Z5247,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u36 Z2250 36),Z6104,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u63 Z3127 63),(R Z6753 u68 68),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z762 15),Z4628,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u24 Z1617 24),(R Z5409 u120 120),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2401,Z6250,Z2401,Z2401⟩,⟨(R u63 Z3273 63),(R Z6875 u68 68),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3641,Z7151,(R u65 Z221 65)⟩,⟨Z1046,(R Z4835 u120 120),Z1046,Z1046⟩,⟨Z2002,Z5827,Z2002,Z2002⟩,⟨(R u36 Z2667 36),Z6535,(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R u65 Z441 65),Z3878,Z7444,(R u65 Z441 65)⟩,⟨(R u24 Z1198 24),Z5126,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2167,(R (R Z6003 u68 68) u104 104),Z2167,Z2167⟩,⟨(R u90 Z2998 90),Z6655,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z689,Z4270,(R Z7753 u104 104),Z689⟩,⟨Z1471,Z5299,Z1471,Z1471⟩,⟨(R Z2289 u100 100),Z6140,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R Z3199 u54 54),(R (R Z6786 u68 68) u104 104),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4668,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1712,Z5462,Z1712,Z1712⟩,⟨Z2492,Z6310,Z2492,Z2492⟩,⟨Z3328,Z6914,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3460,(R Z7016 u104 104),(R u65 Z25 65)⟩,⟨Z939,Z4752,Z939,Z939⟩,⟨(R u36 Z1825 36),Z5628,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u113 Z2530 113),(R Z6423 u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R u102 Z283 102),Z3729,Z7194,(R u102 Z283 102)⟩,⟨Z1084,Z4885,Z1084,Z1084⟩,⟨Z2084,Z5849,Z2084,Z2084⟩,⟨(R u118 Z2788 118),Z6560,(R u118 Z2788 118),(R u118 Z2788 118)⟩⟩,⟨⟨(R u90 (R u76 Z497 76) 90),Z4018,(R (R Z7653 u92 92) u104 104),(R u90 (R u76 Z497 76) 90)⟩,⟨Z1280,Z5179,Z1280,Z1280⟩,⟨Z2188,Z6038,Z2188,Z2188⟩,⟨(R u127 Z3061 127),Z6691,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z723,Z4364,(R Z7800 u104 104),Z723⟩,⟨Z1516,Z5326,Z1516,Z1516⟩,⟨Z2352,Z6182,Z2352,Z2352⟩,⟨(R u63 Z3239 63),(R (R Z6832 u68 68) u104 104),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3524,Z7062,(R u1 Z42 1)⟩,⟨(R u24 Z971 24),Z4777,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z1886,Z5694,Z1886,Z1886⟩,⟨(R u49 Z2550 49),(R (R Z6467 u92 92) u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3763,(R Z7258 u104 104),(R u79 Z331 79)⟩,⟨Z1129,Z5057,Z1129,Z1129⟩,⟨Z2131,(R Z5869 u120 120),Z2131,Z2131⟩,⟨(R Z2855 u120 120),Z6599,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u79 Z551 79),Z4162,Z7688,(R u79 Z551 79)⟩,⟨(R u90 Z1339 90),(R Z5205 u120 120),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2230,(R Z6076 u104 104),Z2230,Z2230⟩,⟨Z3105,(R (R Z6736 u68 68) u92 92),Z3105,Z3105⟩⟩,⟨⟨(R u79 Z748 79),Z4530,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u90 Z1544 90),Z5372,(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u102 Z2382 102),Z6212,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3260 127),(R Z6853 u68 68),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3595,Z7123,(R u65 Z126 65)⟩,⟨(R u24 Z988 24),Z4798,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R u102 Z1959 102),Z5749,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u113 Z2622 113),(R Z6507 u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z3860,(R Z7355 u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨(R u24 Z1186 24),Z5082,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2149,(R (R Z5982 u68 68) u92 92),Z2149,Z2149⟩,⟨(R u113 Z2958 113),(R Z6634 u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z645 79),Z4224,(R Z7734 u104 104),(R u79 Z645 79)⟩,⟨Z1401,Z5260,Z1401,Z1401⟩,⟨(R u36 Z2259 36),Z6120,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R u127 Z3152 127),(R Z6759 u68 68),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4638 u120 120),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R (R Z1653 u88 88) u92 92),Z5414,(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6264,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3294 127),(R Z6882 u68 68),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3668,(R Z7155 u104 104),(R u65 Z232 65)⟩,⟨Z1053,Z4848,Z1053,Z1053⟩,⟨(R Z2024 u104 104),(R Z5832 u120 120),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z2694 u100 100) u120 120),Z6540,(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩⟩,⟨⟨(R u65 Z450 65),Z3882,(R Z7454 u104 104),(R u65 Z450 65)⟩,⟨(R u24 Z1202 24),Z5141,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2171,(R Z6008 u68 68),Z2171,Z2171⟩,⟨Z3005,Z6660,Z3005,Z3005⟩⟩,⟨⟨Z693,Z4298,Z7758,Z693⟩,⟨Z1490,(R Z5304 u120 120),Z1490,Z1490⟩,⟨Z2315,Z6146,Z2315,Z2315⟩,⟨Z3209,(R Z6807 u68 68),Z3209,Z3209⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4682 u120 120),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1762 u100 100),(R Z5491 u120 120),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2502 u104 104),Z6320,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3373,(R Z6939 u104 104),Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3412,(R Z6977 u92 92),(R u1 Z5 1)⟩,⟨Z887,Z4696,Z887,Z887⟩,⟨(R Z1812 u100 100),(R Z5506 u120 120),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2510 49),Z6334,(R u49 Z2510 49),(R u49 Z2510 49)⟩⟩,⟨⟨Z247,Z3686,Z7166,Z247⟩,⟨Z1070,Z4855,Z1070,Z1070⟩,⟨(R u36 Z2035 36),Z5837,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R (R Z2699 u100 100) u120 120),Z6547,(R (R Z2699 u100 100) u120 120),(R (R Z2699 u100 100) u120 120)⟩⟩,⟨⟨(R Z481 u12 12),Z3978,(R Z7590 u104 104),(R Z481 u12 12)⟩,⟨(R Z1257 u26 26),Z5166,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2176,(R Z6017 u68 68),Z2176,Z2176⟩,⟨Z3012,Z6671,Z3012,Z3012⟩⟩,⟨⟨Z702,Z4318,Z7767,Z702⟩,⟨Z1497,(R Z5310 u120 120),Z1497,Z1497⟩,⟨Z2327,Z6154,Z2327,Z2327⟩,⟨(R u118 Z3217 118),(R (R Z6819 u68 68) u92 92),(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3491,Z7023,(R u65 Z30 65)⟩,⟨Z950,Z4761,Z950,Z950⟩,⟨(R u36 Z1830 36),(R Z5640 u120 120),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u113 Z2535 113),Z6438,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u102 Z289 102),Z3741,(R Z7233 u92 92),(R u102 Z289 102)⟩,⟨Z1107,Z4890,Z1107,Z1107⟩,⟨Z2108,Z5855,Z2108,Z2108⟩,⟨(R u118 (R u102 Z2799 102) 118),(R Z6574 u104 104),(R u118 (R u102 Z2799 102) 118),(R u118 (R u102 Z2799 102) 118)⟩⟩,⟨⟨Z503,Z4030,(R Z7662 u92 92),Z503⟩,⟨(R u90 Z1322 90),(R Z5187 u120 120),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2204,(R Z6056 u92 92),Z2204,Z2204⟩,⟨Z3085,Z6706,Z3085,Z3085⟩⟩,⟨⟨(R u15 Z731 15),(R Z4458 u120 120),(R Z7826 u104 104),(R u15 Z731 15)⟩,⟨(R u90 Z1531 90),Z5350,(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨Z2361,Z6192,Z2361,Z2361⟩,⟨(R u127 Z3249 127),(R Z6838 u68 68),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3555,(R Z7109 u92 92),(R u65 Z67 65)⟩,⟨(R u24 Z976 24),Z4783,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R u102 Z1899 102),(R Z5729 u120 120),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2571 113),(R Z6479 u92 92),(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3794,(R Z7275 u104 104),(R u79 Z343 79)⟩,⟨Z1167,Z5068,Z1167,Z1167⟩,⟨Z2138,Z5939,Z2138,Z2138⟩,⟨(R u49 Z2921 49),Z6610,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u76 Z604 76),Z4186,Z7700,(R u76 Z604 76)⟩,⟨Z1355,(R Z5219 u120 120),Z1355,Z1355⟩,⟨Z2241,Z6087,Z2241,Z2241⟩,⟨Z3118,(R Z6743 u68 68),Z3118,Z3118⟩⟩,⟨⟨(R u79 Z753 79),(R Z4542 u120 120),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5399,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2387,Z6222,Z2387,Z2387⟩,⟨(R u63 Z3266 63),(R (R Z6866 u68 68) u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3618,Z7132,(R Z139 u68 68)⟩,⟨(R (R Z1019 u68 68) u88 88),Z4808,(R (R Z1019 u68 68) u88 88),(R (R Z1019 u68 68) u88 88)⟩,⟨(R u118 (R u102 Z1970 102) 118),Z5819,(R u118 (R u102 Z1970 102) 118),(R u118 (R u102 Z1970 102) 118)⟩,⟨(R u113 Z2634 113),Z6516,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z406,Z3866,(R Z7423 u92 92),Z406⟩,⟨(R u24 Z1191 24),Z5087,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2154,(R Z5992 u68 68),Z2154,Z2154⟩,⟨(R Z2987 u26 26),(R Z6642 u104 104),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u79 Z657 79),Z4238,(R Z7741 u104 104),(R u79 Z657 79)⟩,⟨(R (R Z1418 u12 12) u26 26),Z5266,(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨Z2274,Z6130,Z2274,Z2274⟩,⟨(R u127 Z3164 127),(R (R Z6772 u68 68) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4656,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5436,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2454,Z6283,Z2454,Z2454⟩,⟨Z3317,Z6897,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3418,(R Z6985 u104 104),(R u1 Z12 1)⟩,⟨Z902,(R Z4710 u120 120),Z902,Z902⟩,⟨Z1817,Z5596,Z1817,Z1817⟩,⟨(R u49 Z2518 49),Z6346,(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R Z269 u38 38),Z3706,(R Z7176 u92 92),(R Z269 u38 38)⟩,⟨Z1075,Z4876,Z1075,Z1075⟩,⟨Z2039,Z5841,Z2039,Z2039⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6552,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),Z3990,(R Z7642 u92 92),(R (R Z485 u12 12) u26 26)⟩,⟨(R u90 Z1264 90),Z5170,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2181,(R Z6026 u68 68),Z2181,Z2181⟩,⟨(R u63 Z3037 63),Z6678,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z716,Z4338,(R Z7779 u104 104),Z716⟩,⟨Z1503,Z5316,Z1503,Z1503⟩,⟨Z2343,Z6159,Z2343,Z2343⟩,⟨Z3222,(R (R Z6823 u68 68) u92 92),Z3222,Z3222⟩⟩⟩,⟨⟨⟨Z35,Z3498,Z7033,Z35⟩,⟨Z962,Z4767,Z962,Z962⟩,⟨(R u36 Z1834 36),(R Z5650 u120 120),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u113 Z2539 113),Z6448,(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨(R u102 Z293 102),Z3746,Z7238,(R u102 Z293 102)⟩,⟨(R u118 Z1111 118),Z4896,(R u118 Z1111 118),(R u118 Z1111 118)⟩,⟨Z2113,Z5859,Z2113,Z2113⟩,⟨(R u63 Z2815 63),Z6583,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z529 15),(R Z4040 u120 120),(R Z7674 u92 92),(R u15 Z529 15)⟩,⟨(R u90 Z1332 90),Z5195,(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨Z2212,Z6063,Z2212,Z2212⟩,⟨Z3092,(R (R Z6719 u68 68) u92 92),Z3092,Z3092⟩⟩,⟨⟨(R u15 Z741 15),Z4486,Z7836,(R u15 Z741 15)⟩,⟨Z1535,Z5365,Z1535,Z1535⟩,⟨(R Z2370 u38 38),Z6200,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3253 127),(R Z6843 u68 68),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3572,(R Z7114 u92 92),(R u65 Z71 65)⟩,⟨(R u24 Z981 24),Z4788,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R u102 Z1906 102),Z5738,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2575 113),(R Z6490 u92 92),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u24 Z356 24),Z3830,Z7291,(R u24 Z356 24)⟩,⟨(R Z1177 u88 88),Z5072,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2142,(R Z5958 u68 68),Z2142,Z2142⟩,⟨(R u113 Z2943 113),Z6618,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u92 92),Z4196,(R Z7714 u104 104),(R (R u76 (R Z615 u68 68) 76) u92 92)⟩,⟨Z1382,(R Z5244 u120 120),Z1382,Z1382⟩,⟨Z2245,Z6098,Z2245,Z2245⟩,⟨(R Z3122 u92 92),(R Z6748 u68 68),(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨Z758,Z4552,Z758,Z758⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5404,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u102 Z2392 102),Z6234,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R u63 Z3270 63),(R Z6871 u68 68),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3635,(R Z7138 u104 104),(R u1 Z200 1)⟩,⟨Z1023,Z4812,Z1023,Z1023⟩,⟨Z1990,Z5824,Z1990,Z1990⟩,⟨(R u36 Z2664 36),Z6524,(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R u65 Z434 65),Z3875,(R Z7437 u104 104),(R u65 Z434 65)⟩,⟨(R u24 Z1195 24),Z5116,(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2164,(R Z5999 u68 68),Z2164,Z2164⟩,⟨Z2992,(R Z6651 u104 104),Z2992,Z2992⟩⟩,⟨⟨Z669,Z4254,(R Z7749 u104 104),Z669⟩,⟨Z1464,Z5294,Z1464,Z1464⟩,⟨(R u76 Z2281 76),Z6136,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3177,(R Z6782 u68 68),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z794 79),(R Z4662 u120 120),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5457,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2477,(R Z6302 u92 92),Z2477,Z2477⟩,⟨Z3325,(R Z6905 u92 92),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3454,Z6996,(R u65 Z21 65)⟩,⟨(R u90 Z908 90),Z4718,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u36 Z1822 36),(R Z5605 u120 120),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2527 113),Z6410,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R u102 Z277 102),Z3721,(R Z7190 u92 92),(R u102 Z277 102)⟩,⟨(R u24 Z1079 24),Z4881,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R u36 Z2049 36),Z5846,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u113 Z2744 113),Z6556,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u90 Z491 90),Z4002,(R Z7647 u92 92),(R u90 Z491 90)⟩,⟨(R u90 Z1271 90),Z5176,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2185,Z6031,Z2185,Z2185⟩,⟨(R u127 Z3051 127),Z6687,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z720,(R Z4358 u120 120),Z7788,Z720⟩,⟨Z1510,Z5323,Z1510,Z1510⟩,⟨Z2348,Z6168,Z2348,Z2348⟩,⟨(R u63 Z3235 63),(R (R Z6828 u68 68) u92 92),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3517,Z7052,(R u1 Z39 1)⟩,⟨Z967,Z4772,Z967,Z967⟩,⟨(R u36 Z1838 36),Z5689,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u49 Z2544 49),(R Z6456 u92 92),(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3760,(R Z7250 u104 104),(R u15 Z309 15)⟩,⟨(R u118 Z1121 118),Z4900,(R u118 Z1121 118),(R u118 Z1121 118)⟩,⟨Z2122,Z5865,Z2122,Z2122⟩,⟨(R u127 Z2849 127),Z6590,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4138,(R Z7681 u92 92),(R u79 (R u76 Z544 76) 79)⟩,⟨(R (R u90 Z1336 90) u92 92),Z5202,(R (R u90 Z1336 90) u92 92),(R (R u90 Z1336 90) u92 92)⟩,⟨Z2223,Z6071,Z2223,Z2223⟩,⟨Z3097,(R Z6726 u68 68),Z3097,Z3097⟩⟩,⟨⟨(R u79 Z745 79),Z4510,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1540,Z5369,Z1540,Z1540⟩,⟨Z2377,(R Z6207 u104 104),Z2377,Z2377⟩,⟨(R u127 Z3257 127),(R (R Z6849 u68 68) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3587,Z7119,(R u1 Z92 1)⟩,⟨Z985,Z4795,Z985,Z985⟩,⟨(R u102 Z1955 102),(R Z5744 u120 120),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u49 Z2598 49),Z6502,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u24 Z372 24),Z3854,(R Z7339 u92 92),(R u24 Z372 24)⟩,⟨(R u24 Z1183 24),Z5077,(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2146,(R Z5964 u68 68),Z2146,Z2146⟩,⟨(R u113 Z2953 113),Z6628,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z621 15),Z4210,Z7726,(R u15 Z621 15)⟩,⟨(R Z1392 u92 92),Z5251,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u36 Z2253 36),Z6106,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R u63 Z3128 63),(R Z6754 u68 68),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z766 15),Z4630,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u24 Z1623 24),Z5411,(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6254,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3274 63),(R Z6877 u68 68),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3661,(R Z7152 u104 104),(R u65 Z225 65)⟩,⟨Z1048,Z4836,Z1048,Z1048⟩,⟨Z2015,Z5828,Z2015,Z2015⟩,⟨Z2669,Z6536,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z446 65),Z3879,(R Z7446 u104 104),(R u65 Z446 65)⟩,⟨(R u24 Z1199 24),Z5133,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2168,(R (R Z6004 u68 68) u104 104),Z2168,Z2168⟩,⟨(R u90 Z3001 90),Z6656,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z690,Z4272,Z7754,Z690⟩,⟨Z1478,(R Z5300 u120 120),Z1478,Z1478⟩,⟨Z2295,(R Z6142 u104 104),Z2295,Z2295⟩,⟨Z3200,(R Z6788 u68 68),Z3200,Z3200⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4676,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u36 Z1726 36),Z5463,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2493,Z6312,Z2493,Z2493⟩,⟨Z3352,Z6916,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3465,(R Z7017 u104 104),(R u65 Z26 65)⟩,⟨Z940,Z4753,Z940,Z940⟩,⟨(R u36 Z1826 36),Z5633,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u113 Z2531 113),(R Z6424 u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨Z284,Z3733,(R Z7195 u104 104),Z284⟩,⟨(R u24 Z1087 24),(R Z4886 u120 120),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2096,(R Z5850 u120 120),Z2096,Z2096⟩,⟨(R u118 (R u102 Z2789 102) 118),Z6566,(R u118 (R u102 Z2789 102) 118),(R u118 (R u102 Z2789 102) 118)⟩⟩,⟨⟨(R u76 Z498 76),Z4020,(R Z7654 u92 92),(R u76 Z498 76)⟩,⟨Z1287,Z5183,Z1287,Z1287⟩,⟨Z2189,Z6042,Z2189,Z2189⟩,⟨(R u127 Z3062 127),Z6692,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4366,(R Z7819 u104 104),(R u15 Z726 15)⟩,⟨Z1520,Z5341,Z1520,Z1520⟩,⟨Z2354,Z6184,Z2354,Z2354⟩,⟨(R u63 Z3241 63),(R Z6833 u68 68),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3525,Z7067,(R u1 Z43 1)⟩,⟨Z972,Z4778,Z972,Z972⟩,⟨(R Z1893 u38 38),Z5704,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2551 49),(R Z6470 u92 92),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3764,Z7260,(R u79 Z334 79)⟩,⟨(R u24 Z1130 24),Z5060,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2133,(R Z5870 u120 120),Z2133,Z2133⟩,⟨(R u24 Z2878 24),Z6600,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u79 Z555 79),Z4168,(R Z7690 u104 104),(R u79 Z555 79)⟩,⟨(R (R u90 Z1340 90) u92 92),Z5206,(R (R u90 Z1340 90) u92 92),(R (R u90 Z1340 90) u92 92)⟩,⟨Z2236,Z6078,Z2236,Z2236⟩,⟨Z3108,(R Z6737 u68 68),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z749 79),Z4532,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u90 Z1545 90),Z5392,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u102 Z2383 102),Z6214,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3261 127),(R Z6855 u68 68),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3613,Z7125,(R u65 Z127 65)⟩,⟨(R u24 Z989 24),Z4800,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R u118 (R u102 Z1960 102) 118),(R Z5750 u120 120),(R u118 (R u102 Z1960 102) 118),(R u118 (R u102 Z1960 102) 118)⟩,⟨(R u113 Z2623 113),(R Z6508 u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R (R (R Z402 u68 68) u88 88) u104 104),Z3861,Z7356,(R (R (R Z402 u68 68) u88 88) u104 104)⟩,⟨(R u24 Z1187 24),Z5083,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2150,(R (R Z5983 u68 68) u92 92),Z2150,Z2150⟩,⟨Z2961,(R Z6635 u104 104),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z646 79),Z4228,Z7736,(R u79 Z646 79)⟩,⟨Z1403,Z5261,Z1403,Z1403⟩,⟨(R Z2265 u12 12),(R Z6122 u92 92),(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨(R u127 Z3153 127),(R Z6760 u68 68),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z786 79),(R Z4640 u120 120),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1655 u92 92),(R Z5415 u120 120),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6266 u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3296 127),(R Z6889 u92 92),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3680,(R Z7157 u104 104),(R u65 Z237 65)⟩,⟨Z1057,Z4851,Z1057,Z1057⟩,⟨(R Z2025 u104 104),Z5833,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z2695 u120 120),(R Z6542 u104 104),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R u65 Z452 65),Z3883,Z7458,(R u65 Z452 65)⟩,⟨(R u24 Z1203 24),Z5143,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2172,(R Z6011 u68 68),Z2172,Z2172⟩,⟨(R u90 Z3006 90),Z6662,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z694,Z4300,Z7759,Z694⟩,⟨Z1491,Z5306,Z1491,Z1491⟩,⟨Z2317,Z6147,Z2317,Z2317⟩,⟨(R u118 Z3211 118),(R Z6808 u68 68),(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4684 u120 120),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1765,Z5495,Z1765,Z1765⟩,⟨Z2503,(R Z6322 u104 104),Z2503,Z2503⟩,⟨Z3375,(R Z6964 u104 104),Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3413,(R Z6979 u92 92),(R u1 Z6 1)⟩,⟨(R Z888 u26 26),(R Z4698 u120 120),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R Z1813 u100 100),(R Z5507 u120 120),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2511 49),Z6336,(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨Z249,Z3697,Z7167,Z249⟩,⟨Z1071,(R Z4856 u120 120),Z1071,Z1071⟩,⟨(R u36 Z2036 36),Z5838,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u49 Z2719 49),Z6548,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),Z3984,Z7600,(R (R Z482 u12 12) u26 26)⟩,⟨(R Z1259 u26 26),Z5167,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2177,(R Z6018 u68 68),Z2177,Z2177⟩,⟨Z3018,Z6674,Z3018,Z3018⟩⟩,⟨⟨Z708,Z4322,Z7772,Z708⟩,⟨Z1499,(R Z5311 u120 120),Z1499,Z1499⟩,⟨Z2328,Z6155,Z2328,Z2328⟩,⟨(R u118 Z3218 118),(R (R Z6820 u68 68) u92 92),(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3493,Z7026,(R u65 Z31 65)⟩,⟨Z952,Z4763,Z952,Z952⟩,⟨(R u36 Z1831 36),Z5643,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u113 Z2536 113),Z6439,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨Z290,Z3742,(R Z7234 u92 92),Z290⟩,⟨Z1108,(R Z4891 u120 120),Z1108,Z1108⟩,⟨Z2109,Z5856,Z2109,Z2109⟩,⟨(R (R u118 Z2801 118) u120 120),(R Z6575 u104 104),(R (R u118 Z2801 118) u120 120),(R (R u118 Z2801 118) u120 120)⟩⟩,⟨⟨(R u90 Z504 90),Z4034,(R (R Z7668 u92 92) u104 104),(R u90 Z504 90)⟩,⟨(R u90 Z1323 90),Z5189,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2205,Z6058,Z2205,Z2205⟩,⟨Z3086,Z6707,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z734 15),(R Z4460 u120 120),(R Z7827 u104 104),(R u15 Z734 15)⟩,⟨(R u90 Z1532 90),Z5352,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2364,Z6194,Z2364,Z2364⟩,⟨(R u127 Z3250 127),(R Z6839 u68 68),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3557,(R Z7110 u92 92),(R u65 Z68 65)⟩,⟨(R u24 Z977 24),Z4784,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R u102 Z1900 102),Z5733,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u118 (R u113 Z2572 113) 118),(R Z6482 u92 92),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩⟩,⟨⟨(R u79 Z344 79),Z3823,Z7284,(R u79 Z344 79)⟩,⟨Z1168,Z5069,Z1168,Z1168⟩,⟨Z2139,Z5943,Z2139,Z2139⟩,⟨(R u49 Z2927 49),Z6612,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R (R u76 (R Z612 u68 68) 76) u92 92),Z4190,Z7702,(R (R u76 (R Z612 u68 68) 76) u92 92)⟩,⟨Z1356,Z5236,Z1356,Z1356⟩,⟨Z2242,Z6090,Z2242,Z2242⟩,⟨(R Z3119 u92 92),(R Z6744 u68 68),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4544 u120 120),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5400 u120 120),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u102 Z2388 102),Z6230,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 Z3267 63),(R (R Z6868 u68 68) u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3619,Z7133,(R u36 Z160 36)⟩,⟨(R (R Z1020 u68 68) u92 92),Z4809,(R (R Z1020 u68 68) u92 92),(R (R Z1020 u68 68) u92 92)⟩,⟨(R (R u102 Z1972 102) u104 104),(R Z5820 u120 120),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u113 Z2635 113),Z6519,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3868,(R Z7424 u92 92),(R u1 Z414 1)⟩,⟨(R u24 Z1192 24),Z5090,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2155,(R Z5994 u68 68),Z2155,Z2155⟩,⟨(R Z2989 u26 26),(R Z6643 u104 104),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z658 79),Z4240,Z7743,(R u79 Z658 79)⟩,⟨(R (R Z1420 u12 12) u26 26),Z5267,(R (R Z1420 u12 12) u26 26),(R (R Z1420 u12 12) u26 26)⟩,⟨(R u76 Z2275 76),Z6132,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u127 Z3165 127),(R Z6774 u68 68),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4658,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5440 u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2465,Z6284,Z2465,Z2465⟩,⟨Z3320,Z6898,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3420,Z6987,(R u1 Z18 1)⟩,⟨(R u90 Z904 90),(R Z4712 u120 120),(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R u36 Z1819 36),Z5597,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u49 Z2524 49),(R Z6402 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z270 u38 38),Z3716,(R Z7181 u104 104),(R Z270 u38 38)⟩,⟨Z1076,Z4877,Z1076,Z1076⟩,⟨Z2040,Z5843,Z2040,Z2040⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6553,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R u76 Z486 76),Z3992,(R Z7643 u92 92),(R u76 Z486 76)⟩,⟨(R u90 Z1265 90),Z5173,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2182,(R Z6027 u68 68),Z2182,Z2182⟩,⟨(R u127 Z3045 127),Z6679,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z717,Z4342,(R Z7781 u104 104),Z717⟩,⟨Z1504,Z5319,Z1504,Z1504⟩,⟨Z2344,Z6160,Z2344,Z2344⟩,⟨(R u118 Z3223 118),(R (R Z6824 u68 68) u92 92),(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3500,(R Z7041 u92 92),(R u1 Z36 1)⟩,⟨Z963,Z4768,Z963,Z963⟩,⟨(R u36 Z1835 36),Z5659,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u113 Z2540 113),(R Z6450 u92 92),(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨Z294,Z3756,(R Z7241 u104 104),Z294⟩,⟨(R u118 Z1112 118),Z4897,(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨Z2115,(R Z5860 u120 120),Z2115,Z2115⟩,⟨(R u63 Z2826 63),Z6584,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4046,(R Z7677 u92 92),(R u15 Z531 15)⟩,⟨(R u90 Z1333 90),Z5196,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2214,Z6064,Z2214,Z2214⟩,⟨Z3093,(R Z6720 u68 68),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z742 79),Z4494,Z7839,(R u79 Z742 79)⟩,⟨(R u90 Z1537 90),Z5366,(R u90 Z1537 90),(R u90 Z1537 90)⟩,⟨(R Z2374 u38 38),Z6202,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R u127 Z3254 127),(R Z6844 u68 68),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3575,(R Z7115 u92 92),(R Z87 u68 68)⟩,⟨(R u24 Z982 24),Z4791,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z1911,Z5739,Z1911,Z1911⟩,⟨(R u113 Z2577 113),Z6494,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u24 Z365 24),Z3847,(R Z7333 u92 92),(R u24 Z365 24)⟩,⟨(R Z1179 u88 88),Z5073,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2143,(R Z5959 u68 68),Z2143,Z2143⟩,⟨(R u113 Z2946 113),Z6619,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u92 92),Z4202,(R Z7715 u104 104),(R (R u76 (R Z616 u68 68) 76) u92 92)⟩,⟨(R Z1388 u92 92),Z5245,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u36 Z2247 36),Z6099,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R Z3123 u92 92),(R Z6749 u68 68),(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨(R u15 Z760 15),Z4622,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5405 u120 120),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u102 Z2394 102),Z6242,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3271 63),(R Z6873 u68 68),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3637,Z7140,(R u1 Z201 1)⟩,⟨Z1025,Z4827,Z1025,Z1025⟩,⟨Z1999,(R Z5825 u120 120),Z1999,Z1999⟩,⟨Z2665,Z6530,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z437 65),Z3876,Z7439,(R u65 Z437 65)⟩,⟨(R u24 Z1196 24),Z5120,(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2165,(R Z6000 u68 68),Z2165,Z2165⟩,⟨Z2994,(R Z6652 u104 104),Z2994,Z2994⟩⟩,⟨⟨Z671,Z4256,(R Z7750 u104 104),Z671⟩,⟨Z1465,(R Z5295 u120 120),Z1465,Z1465⟩,⟨(R u76 Z2284 76),Z6138,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3196,(R Z6783 u68 68),Z3196,Z3196⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4663 u120 120),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5460,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2478,Z6306,Z2478,Z2478⟩,⟨Z3326,Z6906,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3456,(R Z7002 u104 104),(R u65 Z22 65)⟩,⟨Z913,(R Z4726 u120 120),Z913,Z913⟩,⟨(R u36 Z1823 36),Z5607,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u113 Z2528 113),Z6412,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨Z281,Z3722,Z7191,Z281⟩,⟨Z1081,Z4882,Z1081,Z1081⟩,⟨Z2050,(R Z5847 u120 120),Z2050,Z2050⟩,⟨(R u113 Z2745 113),Z6558,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z492,Z4006,(R Z7649 u92 92),Z492⟩,⟨Z1274,Z5177,Z1274,Z1274⟩,⟨Z2186,Z6034,Z2186,Z2186⟩,⟨(R u127 Z3056 127),Z6688,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z721,(R Z4360 u120 120),Z7790,Z721⟩,⟨Z1514,(R Z5324 u120 120),Z1514,Z1514⟩,⟨Z2349,Z6170,Z2349,Z2349⟩,⟨(R u63 Z3237 63),(R Z6829 u68 68),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3519,(R Z7056 u92 92),(R u1 Z40 1)⟩,⟨Z969,Z4773,Z969,Z969⟩,⟨Z1871,(R Z5690 u120 120),Z1871,Z1871⟩,⟨(R u49 Z2545 49),(R Z6459 u92 92),(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3761,Z7252,(R u15 Z320 15)⟩,⟨(R u118 Z1122 118),(R Z4901 u120 120),(R u118 Z1122 118),(R u118 Z1122 118)⟩,⟨Z2125,(R Z5866 u120 120),Z2125,Z2125⟩,⟨(R u127 Z2850 127),Z6591,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4142,(R Z7682 u92 92),(R u79 (R u76 Z545 76) 79)⟩,⟨(R (R u90 Z1337 90) u92 92),Z5203,(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨Z2224,(R Z6074 u104 104),Z2224,Z2224⟩,⟨Z3099,(R Z6727 u68 68),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z746 79),Z4524,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1541,(R Z5370 u120 120),Z1541,Z1541⟩,⟨(R u102 Z2379 102),(R Z6208 u104 104),(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u127 Z3258 127),(R Z6851 u68 68),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3589,Z7120,(R u1 Z100 1)⟩,⟨Z986,(R Z4796 u120 120),Z986,Z986⟩,⟨(R u118 (R u102 Z1956 102) 118),(R Z5747 u120 120),(R u118 (R u102 Z1956 102) 118),(R u118 (R u102 Z1956 102) 118)⟩,⟨(R u49 Z2610 49),Z6504,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z375,Z3858,(R Z7340 u92 92),Z375⟩,⟨(R u24 Z1184 24),Z5080,(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2147,(R Z5966 u68 68),Z2147,Z2147⟩,⟨(R u113 Z2955 113),(R Z6631 u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z622 15),Z4212,Z7727,(R u15 Z622 15)⟩,⟨Z1393,(R Z5255 u120 120),Z1393,Z1393⟩,⟨Z2254,Z6110,Z2254,Z2254⟩,⟨(R u63 Z3140 63),(R Z6755 u68 68),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z767 15),Z4634,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u24 Z1624 24),(R Z5412 u120 120),(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6256,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3291 127),(R Z6878 u68 68),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3665,(R Z7153 u104 104),(R u65 Z226 65)⟩,⟨Z1051,Z4838,Z1051,Z1051⟩,⟨Z2016,Z5830,Z2016,Z2016⟩,⟨Z2682,Z6538,Z2682,Z2682⟩⟩,⟨⟨(R u65 Z447 65),Z3880,Z7448,(R u65 Z447 65)⟩,⟨(R u24 Z1200 24),Z5134,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2169,(R Z6006 u68 68),Z2169,Z2169⟩,⟨Z3002,Z6658,Z3002,Z3002⟩⟩,⟨⟨Z691,Z4288,Z7755,Z691⟩,⟨Z1480,Z5301,Z1480,Z1480⟩,⟨Z2300,(R Z6143 u104 104),Z2300,Z2300⟩,⟨(R Z3201 u54 54),(R Z6790 u68 68),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4678,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1737 u38 38),Z5484,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2496,Z6314,Z2496,Z2496⟩,⟨Z3357,(R Z6925 u104 104),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3467,(R Z7018 u104 104),(R u65 Z27 65)⟩,⟨Z941,Z4756,Z941,Z941⟩,⟨(R u36 Z1827 36),(R Z5635 u120 120),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u113 Z2532 113),Z6430,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u102 Z286 102),Z3735,Z7198,(R u102 Z286 102)⟩,⟨(R u24 Z1088 24),Z4887,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2104,(R Z5851 u120 120),Z2104,Z2104⟩,⟨(R u118 (R u102 Z2796 102) 118),Z6567,(R u118 (R u102 Z2796 102) 118),(R u118 (R u102 Z2796 102) 118)⟩⟩,⟨⟨(R u90 (R u76 Z499 76) 90),Z4022,(R Z7655 u92 92),(R u90 (R u76 Z499 76) 90)⟩,⟨(R u90 Z1319 90),(R Z5184 u120 120),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2191,Z6043,Z2191,Z2191⟩,⟨(R u127 Z3063 127),Z6698,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4422,(R Z7820 u104 104),(R u15 Z727 15)⟩,⟨(R u90 Z1527 90),Z5345,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2355,(R Z6186 u92 92),Z2355,Z2355⟩,⟨(R u63 Z3242 63),(R Z6834 u68 68),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3545,Z7071,(R u1 Z44 1)⟩,⟨Z973,Z4780,Z973,Z973⟩,⟨(R Z1894 u38 38),(R Z5706 u120 120),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u118 (R u113 Z2568 113) 118),(R Z6474 u92 92),(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩⟩,⟨⟨(R u79 Z335 79),Z3765,Z7262,(R u79 Z335 79)⟩,⟨(R u24 Z1136 24),Z5061,(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨Z2134,Z5903,Z2134,Z2134⟩,⟨(R Z2880 u54 54),(R Z6603 u104 104),(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨(R u79 Z556 79),Z4169,Z7692,(R u79 Z556 79)⟩,⟨Z1341,Z5207,Z1341,Z1341⟩,⟨Z2237,Z6079,Z2237,Z2237⟩,⟨Z3109,(R Z6738 u68 68),Z3109,Z3109⟩⟩,⟨⟨(R u79 Z750 79),Z4536,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1550,Z5393,Z1550,Z1550⟩,⟨Z2384,Z6216,Z2384,Z2384⟩,⟨(R u127 Z3263 127),(R Z6858 u68 68),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3614,Z7127,(R u65 Z128 65)⟩,⟨Z1000,Z4801,Z1000,Z1000⟩,⟨(R u118 (R u102 Z1967 102) 118),(R Z5751 u120 120),(R u118 (R u102 Z1967 102) 118),(R u118 (R u102 Z1967 102) 118)⟩,⟨(R u113 Z2624 113),Z6510,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3862,Z7365,(R (R Z403 u88 88) u104 104)⟩,⟨(R u24 Z1188 24),Z5084,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2151,(R (R Z5984 u68 68) u92 92),Z2151,Z2151⟩,⟨Z2965,(R Z6636 u104 104),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z647 79),Z4230,Z7737,(R u79 Z647 79)⟩,⟨Z1412,Z5262,Z1412,Z1412⟩,⟨Z2269,(R Z6124 u92 92),Z2269,Z2269⟩,⟨(R u127 Z3154 127),(R Z6761 u68 68),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z787 79),Z4646,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1656 u88 88),(R Z5416 u120 120),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6267 u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3297 127),Z6890,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3682,Z7158,(R u65 Z238 65)⟩,⟨Z1063,Z4852,Z1063,Z1063⟩,⟨(R Z2027 u104 104),Z5834,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R Z2696 u100 100) u120 120),(R Z6543 u104 104),(R (R Z2696 u100 100) u120 120),(R (R Z2696 u100 100) u120 120)⟩⟩,⟨⟨Z455,Z3885,(R Z7470 u104 104),Z455⟩,⟨(R u24 Z1204 24),Z5144,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2173,(R Z6012 u68 68),Z2173,Z2173⟩,⟨(R u90 Z3007 90),Z6663,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨Z695,(R Z4302 u120 120),Z7760,Z695⟩,⟨Z1494,(R Z5307 u120 120),Z1494,Z1494⟩,⟨Z2318,Z6148,Z2318,Z2318⟩,⟨(R u118 Z3212 118),(R Z6809 u68 68),(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨Z864,Z4688,Z864,Z864⟩,⟨(R u36 Z1770 36),Z5499,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R Z2504 u104 104),(R Z6323 u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3378,(R Z6971 u92 92),Z3378,Z3378⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3415,Z6982,(R u1 Z7 1)⟩,⟨(R Z889 u26 26),(R Z4700 u120 120),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R Z1814 u100 100),Z5587,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2514 49),Z6338,(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨Z258,Z3701,Z7169,Z258⟩,⟨Z1072,Z4857,Z1072,Z1072⟩,⟨(R u36 Z2037 36),Z5839,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6550,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z3986,(R Z7638 u92 92),(R (R Z483 u12 12) u26 26)⟩,⟨(R Z1260 u26 26),Z5168,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2178,(R Z6019 u68 68),Z2178,Z2178⟩,⟨(R u63 Z3024 63),Z6675,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z714,Z4326,(R Z7777 u104 104),Z714⟩,⟨Z1500,Z5314,Z1500,Z1500⟩,⟨Z2338,Z6156,Z2338,Z2338⟩,⟨(R u118 Z3220 118),(R (R Z6821 u68 68) u92 92),(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3495,Z7027,(R u65 Z32 65)⟩,⟨Z960,Z4764,Z960,Z960⟩,⟨(R u36 Z1832 36),Z5645,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u113 Z2537 113),Z6440,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u102 Z291 102),Z3743,(R Z7235 u92 92),(R u102 Z291 102)⟩,⟨(R u118 Z1109 118),Z4894,(R u118 Z1109 118),(R u118 Z1109 118)⟩,⟨Z2110,(R Z5857 u120 120),Z2110,Z2110⟩,⟨Z2806,(R Z6576 u104 104),Z2806,Z2806⟩⟩,⟨⟨Z512,Z4036,(R (R Z7669 u92 92) u104 104),Z512⟩,⟨(R u90 Z1324 90),(R Z5191 u120 120),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2209,Z6059,Z2209,Z2209⟩,⟨Z3087,Z6708,Z3087,Z3087⟩⟩,⟨⟨(R u15 Z735 15),Z4472,(R Z7829 u104 104),(R u15 Z735 15)⟩,⟨(R u90 Z1533 90),Z5359,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2367,Z6196,Z2367,Z2367⟩,⟨(R u127 Z3251 127),(R (R Z6841 u68 68) u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3559,(R (R Z7111 u92 92) u104 104),(R u65 Z69 65)⟩,⟨Z978,Z4786,Z978,Z978⟩,⟨(R u102 Z1901 102),Z5734,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u118 (R u113 Z2573 113) 118),(R Z6483 u92 92),(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩⟩,⟨⟨(R u79 Z346 79),Z3828,Z7286,(R u79 Z346 79)⟩,⟨Z1171,(R Z5070 u120 120),Z1171,Z1171⟩,⟨Z2140,(R Z5954 u68 68),Z2140,Z2140⟩,⟨(R u49 Z2932 49),Z6615,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u76 (R Z613 u68 68) 76),Z4192,(R Z7705 u104 104),(R u76 (R Z613 u68 68) 76)⟩,⟨Z1364,Z5240,Z1364,Z1364⟩,⟨Z2243,Z6091,Z2243,Z2243⟩,⟨(R Z3120 u92 92),(R Z6745 u68 68),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u79 Z755 79),Z4548,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5401,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u102 Z2389 102),Z6231,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3268 63),(R Z6869 u68 68),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3620,Z7134,(R Z162 u12 12)⟩,⟨(R (R (R Z1021 u68 68) u88 88) u92 92),(R Z4810 u120 120),(R (R (R Z1021 u68 68) u88 88) u92 92),(R (R (R Z1021 u68 68) u88 88) u92 92)⟩,⟨Z1977,Z5821,Z1977,Z1977⟩,⟨(R u113 Z2636 113),Z6520,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3873,(R Z7429 u92 92),(R u1 Z415 1)⟩,⟨(R u24 Z1193 24),Z5091,(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2156,(R Z5995 u68 68),Z2156,Z2156⟩,⟨(R Z2990 u26 26),(R Z6644 u104 104),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4242 u120 120),Z7744,(R u79 Z659 79)⟩,⟨Z1447,Z5288,Z1447,Z1447⟩,⟨(R u76 Z2278 76),Z6134,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u127 Z3166 127),(R Z6775 u68 68),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z792 79),Z4660,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5443,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2475,Z6298,Z2475,Z2475⟩,⟨Z3323,Z6900,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3451,Z6989,(R u65 Z19 65)⟩,⟨(R u90 Z905 90),Z4714,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u36 Z1820 36),Z5601,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u113 Z2525 113),Z6406,(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R Z272 u38 38),Z3718,Z7183,(R Z272 u38 38)⟩,⟨(R u24 Z1077 24),Z4879,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R u36 Z2047 36),(R Z5844 u120 120),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u113 Z2739 113),Z6554,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u90 (R u76 Z488 76) 90),Z3998,(R (R Z7645 u92 92) u104 104),(R u90 (R u76 Z488 76) 90)⟩,⟨(R u90 Z1267 90),Z5174,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2183,(R Z6028 u68 68),Z2183,Z2183⟩,⟨(R u127 Z3049 127),Z6680,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z718,Z4350,Z7782,Z718⟩,⟨Z1508,Z5320,Z1508,Z1508⟩,⟨Z2345,Z6166,Z2345,Z2345⟩,⟨Z3226,(R (R Z6825 u68 68) u92 92),Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3501,Z7042,(R u1 Z37 1)⟩,⟨Z964,Z4769,Z964,Z964⟩,⟨(R u36 Z1836 36),(R Z5660 u120 120),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2541,(R Z6454 u92 92),Z2541,Z2541⟩⟩,⟨⟨Z300,Z3758,Z7245,Z300⟩,⟨Z1119,(R Z4898 u120 120),Z1119,Z1119⟩,⟨Z2119,(R Z5863 u120 120),Z2119,Z2119⟩,⟨(R u127 Z2846 127),Z6587,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4128,(R Z7678 u92 92),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u90 Z1334 90),Z5197,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2217,Z6066,Z2217,Z2217⟩,⟨Z3094,(R Z6722 u68 68),Z3094,Z3094⟩⟩,⟨⟨(R u79 Z743 79),(R Z4502 u120 120),Z7841,(R u79 Z743 79)⟩,⟨(R u90 Z1538 90),Z5367,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨Z2375,Z6204,Z2375,Z2375⟩,⟨(R u127 Z3255 127),(R Z6845 u68 68),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨Z88,Z3582,(R Z7117 u92 92),Z88⟩,⟨(R u24 Z983 24),Z4792,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z1913,(R Z5740 u120 120),Z1913,Z1913⟩,⟨Z2594,Z6495,Z2594,Z2594⟩⟩,⟨⟨Z366,Z3848,(R (R Z7336 u92 92) u104 104),Z366⟩,⟨(R Z1180 u88 88),Z5075,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2144,(R Z5960 u68 68),Z2144,Z2144⟩,⟨(R u113 Z2947 113),Z6620,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u92 92),Z4204,(R Z7717 u104 104),(R (R u76 (R Z617 u68 68) 76) u92 92)⟩,⟨(R Z1389 u92 92),Z5246,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2248,Z6102,Z2248,Z2248⟩,⟨Z3124,(R (R Z6752 u68 68) u92 92),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z761 15),Z4626,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1606,Z5408,Z1606,Z1606⟩,⟨Z2397,(R Z6246 u92 92),Z2397,Z2397⟩,⟨(R u63 Z3272 63),(R Z6874 u68 68),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3639,Z7144,(R u1 Z213 1)⟩,⟨Z1037,Z4831,Z1037,Z1037⟩,⟨Z2001,Z5826,Z2001,Z2001⟩,⟨(R u36 Z2666 36),Z6534,(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R u65 Z440 65),Z3877,Z7441,(R u65 Z440 65)⟩,⟨(R u24 Z1197 24),Z5125,(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2166,(R (R Z6002 u68 68) u104 104),Z2166,Z2166⟩,⟨(R u90 Z2995 90),Z6654,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z688,Z4268,(R Z7751 u104 104),Z688⟩,⟨Z1470,Z5297,Z1470,Z1470⟩,⟨(R u76 Z2287 76),Z6139,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R Z3198 u54 54),(R Z6784 u68 68),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4664 u120 120),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5461 u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2479,Z6308,Z2479,Z2479⟩,⟨Z3327,(R Z6910 u104 104),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3458,(R Z7009 u104 104),(R u65 Z24 65)⟩,⟨Z917,Z4751,Z917,Z917⟩,⟨(R u36 Z1824 36),Z5626,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u113 Z2529 113),Z6420,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R u102 Z282 102),Z3726,Z7192,(R u102 Z282 102)⟩,⟨Z1082,Z4884,Z1082,Z1082⟩,⟨Z2083,Z5848,Z2083,Z2083⟩,⟨(R u118 (R u102 Z2787 102) 118),Z6559,(R u118 (R u102 Z2787 102) 118),(R u118 (R u102 Z2787 102) 118)⟩⟩,⟨⟨(R u76 Z496 76),Z4008,(R Z7651 u92 92),(R u76 Z496 76)⟩,⟨Z1277,Z5178,Z1277,Z1277⟩,⟨Z2187,Z6036,Z2187,Z2187⟩,⟨(R u127 Z3057 127),Z6690,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z722,Z4362,Z7795,Z722⟩,⟨Z1515,Z5325,Z1515,Z1515⟩,⟨Z2351,Z6174,Z2351,Z2351⟩,⟨(R u63 Z3238 63),(R Z6830 u68 68),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3521,Z7058,(R u1 Z41 1)⟩,⟨Z970,Z4776,Z970,Z970⟩,⟨Z1885,Z5693,Z1885,Z1885⟩,⟨(R u49 Z2549 49),(R Z6460 u92 92),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3762,Z7254,(R u79 Z328 79)⟩,⟨(R Z1123 u88 88),(R Z4902 u120 120),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z2130,(R Z5867 u120 120),Z2130,Z2130⟩,⟨(R u127 Z2852 127),Z6592,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4148,(R Z7684 u92 92),(R u79 Z550 79)⟩,⟨(R (R u90 Z1338 90) u92 92),Z5204,(R (R u90 Z1338 90) u92 92),(R (R u90 Z1338 90) u92 92)⟩,⟨Z2229,(R Z6075 u104 104),Z2229,Z2229⟩,⟨Z3100,(R Z6732 u68 68),Z3100,Z3100⟩⟩,⟨⟨(R u79 Z747 79),Z4528,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u90 Z1543 90),Z5371,(R u90 Z1543 90),(R u90 Z1543 90)⟩,⟨Z2380,Z6210,Z2380,Z2380⟩,⟨(R u127 Z3259 127),(R Z6852 u68 68),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3591,(R Z7121 u104 104),(R u1 Z104 1)⟩,⟨(R u24 Z987 24),Z4797,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R u118 (R u102 Z1958 102) 118),Z5748,(R u118 (R u102 Z1958 102) 118),(R u118 (R u102 Z1958 102) 118)⟩,⟨(R u113 Z2621 113),(R Z6506 u104 104),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z3859,(R Z7346 u104 104),(R (R Z400 u68 68) u88 88)⟩,⟨(R u24 Z1185 24),Z5081,(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2148,(R Z5970 u68 68),Z2148,Z2148⟩,⟨(R u113 Z2956 113),(R Z6632 u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z634 15),Z4222,Z7731,(R u15 Z634 15)⟩,⟨Z1399,Z5257,Z1399,Z1399⟩,⟨(R u36 Z2256 36),Z6118,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R u127 Z3151 127),(R (R Z6757 u68 68) u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z768 15),Z4636,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1629,Z5413,Z1629,Z1629⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6262,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3293 127),(R Z6880 u68 68),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3666,(R Z7154 u104 104),(R u65 Z227 65)⟩,⟨Z1052,(R Z4846 u120 120),Z1052,Z1052⟩,⟨Z2022,Z5831,Z2022,Z2022⟩,⟨Z2688,Z6539,Z2688,Z2688⟩⟩,⟨⟨(R u65 Z449 65),Z3881,Z7450,(R u65 Z449 65)⟩,⟨(R u24 Z1201 24),(R Z5135 u120 120),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2170,(R Z6007 u68 68),Z2170,Z2170⟩,⟨(R u90 Z3004 90),Z6659,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z692,Z4296,Z7756,Z692⟩,⟨Z1481,Z5303,Z1481,Z1481⟩,⟨Z2312,(R Z6144 u104 104),Z2312,Z2312⟩,⟨(R u118 Z3208 118),(R (R Z6806 u68 68) u92 92),(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4680,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1756 102),(R Z5485 u120 120),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R Z2501 u104 104),Z6318,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3372,Z6935,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3488,(R Z7019 u104 104),(R u65 Z28 65)⟩,⟨Z948,Z4757,Z948,Z948⟩,⟨(R u36 Z1828 36),Z5638,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2533 113),Z6434,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨Z287,Z3738,(R Z7227 u92 92),Z287⟩,⟨(R u24 Z1090 24),Z4888,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2105,Z5853,Z2105,Z2105⟩,⟨(R u118 Z2797 118),Z6568,(R u118 Z2797 118),(R u118 Z2797 118)⟩⟩,⟨⟨(R u76 Z500 76),Z4026,(R Z7657 u92 92),(R u76 Z500 76)⟩,⟨(R u90 Z1320 90),Z5185,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2193,Z6050,Z2193,Z2193⟩,⟨Z3068,Z6699,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z728 15),Z4428,(R Z7822 u104 104),(R u15 Z728 15)⟩,⟨Z1528,Z5348,Z1528,Z1528⟩,⟨Z2358,(R Z6188 u92 92),Z2358,Z2358⟩,⟨(R u63 Z3247 63),(R Z6835 u68 68),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3547,Z7081,(R u1 Z45 1)⟩,⟨Z974,(R Z4781 u120 120),Z974,Z974⟩,⟨(R Z1896 u38 38),Z5726,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2569 113),(R Z6476 u92 92),(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3771,(R Z7273 u104 104),(R u79 Z340 79)⟩,⟨Z1141,Z5062,Z1141,Z1141⟩,⟨Z2135,(R Z5907 u92 92),Z2135,Z2135⟩,⟨Z2912,Z6607,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z557 79),Z4170,Z7694,(R u79 Z557 79)⟩,⟨Z1343,Z5209,Z1343,Z1343⟩,⟨Z2238,Z6082,Z2238,Z2238⟩,⟨Z3111,(R (R Z6741 u68 68) u104 104),Z3111,Z3111⟩⟩,⟨⟨(R u79 Z751 79),Z4538,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5394 u120 120),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u102 Z2385 102),Z6218,(R u102 Z2385 102),(R u102 Z2385 102)⟩,⟨Z3264,(R (R Z6864 u68 68) u104 104),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3615,(R Z7130 u104 104),(R u65 Z129 65)⟩,⟨(R (R (R Z1017 u68 68) u88 88) u92 92),Z4802,(R (R (R Z1017 u68 68) u88 88) u92 92),(R (R (R Z1017 u68 68) u88 88) u92 92)⟩,⟨(R u102 Z1968 102),Z5817,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u113 Z2632 113),Z6512,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R (R (R Z404 u68 68) u88 88) u104 104),Z3863,(R Z7380 u104 104),(R (R (R Z404 u68 68) u88 88) u104 104)⟩,⟨(R u24 Z1189 24),(R Z5085 u120 120),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2152,(R Z5990 u68 68),Z2152,Z2152⟩,⟨Z2971,(R Z6639 u104 104),Z2971,Z2971⟩⟩,⟨⟨(R u79 Z648 79),Z4232,Z7738,(R u79 Z648 79)⟩,⟨(R (R Z1415 u12 12) u26 26),Z5264,(R (R Z1415 u12 12) u26 26),(R (R Z1415 u12 12) u26 26)⟩,⟨Z2271,Z6126,Z2271,Z2271⟩,⟨(R u127 Z3162 127),(R (R Z6767 u68 68) u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z788 79),Z4652,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R Z1657 u88 88) u92 92),Z5431,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6279,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3300 127),(R Z6894 u104 104),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3683,Z7159,(R u65 Z239 65)⟩,⟨Z1064,Z4853,Z1064,Z1064⟩,⟨(R Z2028 u104 104),(R Z5835 u120 120),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z2697 u100 100),(R Z6544 u104 104),(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨Z459,Z3886,(R Z7471 u104 104),Z459⟩,⟨Z1235,(R Z5145 u120 120),Z1235,Z1235⟩,⟨Z2174,(R Z6015 u68 68),Z2174,Z2174⟩,⟨(R u90 Z3010 90),Z6664,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨Z696,(R Z4304 u120 120),Z7762,Z696⟩,⟨Z1495,Z5308,Z1495,Z1495⟩,⟨Z2319,Z6150,Z2319,Z2319⟩,⟨(R u118 Z3214 118),(R Z6813 u68 68),(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨(R Z885 u26 26),Z4692,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1808,(R Z5500 u120 120),Z1808,Z1808⟩,⟨(R Z2505 u104 104),Z6328,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3380,(R Z6973 u92 92),Z3380,Z3380⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30431 ok30431)
