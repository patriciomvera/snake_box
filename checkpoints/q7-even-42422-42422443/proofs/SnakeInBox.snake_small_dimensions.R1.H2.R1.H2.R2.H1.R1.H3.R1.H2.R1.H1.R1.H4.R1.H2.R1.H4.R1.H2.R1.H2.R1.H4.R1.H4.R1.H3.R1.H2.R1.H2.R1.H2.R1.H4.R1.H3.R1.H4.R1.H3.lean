import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1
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
private def s21875 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 864785690750451740) (lf 90117) (lf 90117)) (node (lf 66524279136297) (lf 105012756185100) (lf 66524279136297) (lf 66524279136297)) (node (lf 16040911015) (lf 120952453562424) (lf 16040911015) (lf 16040911015)) (lf 3473751)) (node (node (lf 13892706439) (lf 819747496795750440) (lf 13892706439) (lf 13892706439)) (node (lf 4765294601) (lf 1044942872669577284) (lf 4765294601) (lf 4765294601)) (node (lf 7718199347) (lf 972885278900027460) (lf 7718199347) (lf 7718199347)) (lf 107212047613968)) (node (node (lf 1826959) (lf 9150449846254446313516) (lf 1826959) (lf 1826959)) (node (lf 64327672045651) (lf 747672308961034248) (lf 64327672045651) (lf 64327672045651)) (lf 68727732019293) (lf 878304194132918326)) (node (node (lf 102816082649227) (lf 9298276008120105762874) (lf 102816082649227) (lf 102816082649227)) (node (lf 68725718605853) (lf 882782497342455820) (lf 68725718605853) (lf 68725718605853)) (lf 3326211) (lf 6715371526736136437776))) (node (node (node (lf 10134560903) (lf 864791188308672540) (lf 10134560903) (lf 10134560903)) (node (lf 68723570860061) (lf 76973062479884) (lf 68723570860061) (lf 68723570860061)) (node (lf 136905372803241) (lf 108859436351544) (lf 136905372803241) (lf 136905372803241)) (lf 3539297)) (node (node (lf 5838921751) (lf 9298023796645367906344) (lf 5838921751) (lf 5838921751)) (node (lf 12175328519691862294538) (lf 972888583004946506) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 8121147479) (lf 8560280150977884684358) (lf 8121147479) (lf 8121147479)) (lf 107213926793244)) (node (node (lf 417827) (lf 8855446056262632734764) (lf 417827) (lf 417827)) (node (lf 119311441748167) (lf 945830694041878536) (lf 119311441748167) (lf 119311441748167)) (lf 17181941980) (lf 1135014320964337722)) (node (node (lf 59927477723149) (lf 9298239982621621616704) (lf 59927477723149) (lf 59927477723149)) (node (lf 1843423) (lf 945832895347048460) (lf 1843423) (lf 1843423)) (lf 3260711) (lf 8855211853688846254096))) (node (node (node (lf 92368641532038) (lf 117653516222492) (lf 92368641532038) (lf 92368641532038)) (node (lf 8657575993) (lf 1004423674591936554) (lf 8657575993) (lf 8657575993)) (node (lf 68727060930667) (lf 972885277557686332) (lf 68727060930667) (lf 68727060930667)) (lf 3457393)) (node (node (lf 1946378259) (lf 9298239969427482083368) (lf 1946378259) (lf 1946378259)) (node (lf 43435743043599) (lf 1044957723592818776) (lf 43435743043599) (lf 43435743043599)) (node (lf 66528306077753) (lf 972892976018292818) (lf 66528306077753) (lf 66528306077753)) (lf 878304193193394216)) (node (node (lf 127005338427527) (lf 8265006131814288850990) (lf 127005338427527) (lf 127005338427527)) (node (lf 66526963769431) (lf 7969876220142187741192) (lf 66526963769431) (lf 66526963769431)) (lf 2023615) (lf 117653516222531)) (node (node (lf 7583686701) (lf 1135030259721961556) (lf 7583686701) (lf 7583686701)) (node (lf 942187) (lf 7969876236634862157862) (lf 942187) (lf 942187)) (lf 3359035) (lf 7084387473004291375120))) (node (node (node (lf 9887652990688889487364) (lf 7895981175048344272936) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11953940565910645915652) (lf 118760074313788) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16175194319) (lf 127550597431356) (lf 16175194319) (lf 16175194319)) (lf 3219847)) (node (node (lf 270351) (lf 8264961094718503436332) (lf 270351) (lf 270351)) (node (lf 131956429406352) (lf 127550597431391) (lf 131956429406352) (lf 131956429406352)) (lf 8389615707) (lf 107213927120940)) (node (node (lf 57728185999369) (lf 8855401025763917086774) (lf 57728185999369) (lf 57728185999369)) (node (lf 104576584825608357357895706) (lf 972852293551194120) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 17249050865) (lf 1080987068958376032)) (node (node (lf 7583834129) (lf 882810539452432392) (lf 7583834129) (lf 7583834129)) (node (lf 7047258181) (lf 1044928579018129450) (lf 7047258181) (lf 7047258181)) (lf 3375433) (lf 9150666003643397701648)))) (node (node (node (node (lf 155659) (lf 981879282806915100) (lf 155659) (lf 155659)) (node (lf 33539064487979) (lf 891817738975625228) (lf 33539064487979) (lf 33539064487979)) (node (lf 1908841) (lf 891820483057057848) (lf 1908841) (lf 1908841)) (lf 3391835)) (node (node (lf 1140973581) (lf 7084387486198430908456) (lf 1140973581) (lf 1140973581)) (node (lf 7047159877) (lf 107764958265412) (lf 7047159877) (lf 7047159877)) (node (lf 68727597867123) (lf 990899677946413124) (lf 68727597867123) (lf 68727597867123)) (lf 878301992559493136)) (node (node (lf 6509830173) (lf 963864884029325356) (lf 6509830173) (lf 6509830173)) (node (lf 64327403610181) (lf 747672312719130632) (lf 64327403610181) (lf 64327403610181)) (lf 68727329366077) (lf 963877534855512118)) (node (node (lf 1053937981860438154) (lf 1080969471202066496) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 68725718556701) (lf 76973062193164) (lf 68725718556701) (lf 68725718556701)) (lf 3375389) (lf 7895963147455695224848))) (node (node (node (lf 13355835527) (lf 102260219002908) (lf 13355835527) (lf 13355835527)) (node (lf 68723570745373) (lf 105014500982822) (lf 68723570745373) (lf 68723570745373)) (node (lf 1117020816129425576) (lf 1044950569250865208) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3309923)) (node (node (lf 12282159239) (lf 1080956277062533160) (lf 12282159239) (lf 12282159239)) (node (lf 8634058124478159274122) (lf 1044946177043005514) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16712130791) (lf 1044943972986585158) (lf 16712130791) (lf 16712130791)) (lf 107215269134364)) (node (node (lf 15302230184) (lf 9298239971626505338924) (lf 15302230184) (lf 15302230184)) (node (lf 135804116164807) (lf 74774038904840) (lf 135804116164807) (lf 135804116164807)) (lf 974959) (lf 981891934036115520)) (node (node (lf 3154468903) (lf 1135020364117213262) (lf 3154468903) (lf 3154468903)) (node (lf 1843297) (lf 1044912086612508684) (lf 1843297) (lf 1843297)) (lf 3326251) (lf 6862972500923845558288))) (node (node (node (lf 5033517067) (lf 981902372551442460) (lf 5033517067) (lf 5033517067)) (node (lf 140750441922720) (lf 12818284600) (lf 140750441922720) (lf 140750441922720)) (node (lf 13429788193594314407980) (lf 972886377069330492) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3195253)) (node (node (lf 12550627467) (lf 7084333445201925619756) (lf 12550627467) (lf 12550627467)) (node (lf 13893198023) (lf 118760074543192) (lf 13893198023) (lf 13893198023)) (node (lf 113643749955258445950812216) (lf 115456506429522) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 107213658685480)) (node (node (lf 1035927981128999046) (lf 1080959575597416494) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 8120901717) (lf 882780301540491272) (lf 8120901717) (lf 8120901717)) (lf 2105473) (lf 131954482479188)) (node (node (lf 4362461201) (lf 9150593984532266614870) (lf 4362461201) (lf 4362461201)) (node (lf 1990885) (lf 8560262118987189125158) (lf 1990885) (lf 1990885)) (lf 3375425) (lf 7896071233846752313360))) (node (node (node (lf 11610988683) (lf 9297933724652820332584) (lf 11610988683) (lf 11610988683)) (node (lf 6912860231) (lf 127558314950716) (lf 6912860231) (lf 6912860231)) (node (lf 16040714415) (lf 8117459212916736180292) (lf 16040714415) (lf 16040714415)) (lf 3441021)) (node (node (lf 1319067) (lf 7084387488397454164012) (lf 1319067) (lf 1319067)) (node (lf 50033483997203) (lf 127551134302303) (lf 50033483997203) (lf 50033483997203)) (lf 16980599027) (lf 1080971124496269356)) (node (node (lf 15637749897) (lf 9298276005921082507318) (lf 15637749897) (lf 15637749897)) (node (lf 120410684874907) (lf 1044909887589253128) (lf 120410684874907) (lf 120410684874907)) (lf 17249018081) (lf 1135039060579942512)) (node (node (lf 11289920813158002606098) (lf 945830694914506760) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 13134604257418583777348) (lf 882798992701292586) (lf 13134604257418583777348) (lf 13134604257418583777348)) (lf 3244363) (lf 819747494782369820)))) (node (node (node (node (lf 1597579) (lf 1135001672419213340) (lf 1597579) (lf 1597579)) (node (lf 137451705688234) (lf 972882532268441612) (lf 137451705688234) (lf 137451705688234)) (node (lf 66528037642281) (lf 1044942872669356088) (lf 66528037642281) (lf 66528037642281)) (lf 3277149)) (node (node (lf 9731956873) (lf 9297996775047603634216) (lf 9731956873) (lf 9731956873)) (node (lf 1477237858288320580) (lf 972886383981690950) (lf 1477237858288320580) (lf 1477237858288320580)) (node (lf 13724936103172250681444) (lf 7969903275824812474438) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 107212048072720)) (node (node (lf 1319057) (lf 1135001672419541036) (lf 1319057) (lf 1319057)) (node (lf 48934106587159) (lf 74770817630216) (lf 48934106587159) (lf 48934106587159)) (lf 114852675792889672658288700) (lf 1135014320695902262)) (node (node (lf 4094009387) (lf 8855401031261475225664) (lf 4094009387) (lf 4094009387)) (node (lf 139103322218715) (lf 8117450174931155845132) (lf 139103322218715) (lf 139103322218715)) (lf 3359007) (lf 9297915697060171284496))) (node (node (node (lf 7305658333200028598407) (lf 1135009369000722460) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 516143) (lf 1004423674323501094) (lf 516143) (lf 516143)) (node (lf 7315742795) (lf 118754504278072) (lf 7315742795) (lf 7315742795)) (lf 3178861)) (node (node (lf 1777815) (lf 8855401018067335692328) (lf 1777815) (lf 1777815)) (node (lf 14832722061) (lf 111058459811914) (lf 14832722061) (lf 14832722061)) (node (lf 16577880247) (lf 972888577434910794) (lf 16577880247) (lf 16577880247)) (lf 119859854393372)) (node (node (lf 88859811120685952419553314) (lf 7084387489496965791790) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 9076798002144061571222) (lf 909801896486076424) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2105583) (lf 1135014321366990912)) (node (node (lf 131403384971407) (lf 9298167932724164952142) (lf 131403384971407) (lf 131403384971407)) (node (lf 12987084341976450695200) (lf 891803990382542886) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3326257) (lf 7895990169053459496976))) (node (node (node (lf 11476787339) (lf 1135039055815114780) (lf 11476787339) (lf 11476787339)) (node (lf 614467) (lf 122610042732600) (lf 614467) (lf 614467)) (node (lf 7584211047) (lf 972888576092618812) (lf 7584211047) (lf 7584211047)) (lf 3252619)) (node (node (lf 51131384569869) (lf 8264925065921484406828) (lf 51131384569869) (lf 51131384569869)) (node (lf 1974479) (lf 1044957723861254236) (lf 1974479) (lf 1974479)) (node (lf 136905775456473) (lf 1044953868591235160) (lf 136905775456473) (lf 136905775456473)) (lf 1080971124227833896)) (node (node (lf 2751782921) (lf 7084387493895012302902) (lf 2751782921) (lf 2751782921)) (node (lf 16711885015) (lf 891787500258377736) (lf 16711885015) (lf 16711885015)) (lf 8658067521) (lf 1008923977362178134)) (node (node (lf 3020234769) (lf 9150666047623862812768) (lf 3020234769) (lf 3020234769)) (node (lf 1892547) (lf 93462515351594) (lf 1892547) (lf 1892547)) (lf 3522881) (lf 9150449830861283524624))) (node (node (node (lf 5301739535) (lf 783718699776720936) (lf 5301739535) (lf 5301739535)) (node (lf 118211393151111) (lf 891820484734795844) (lf 118211393151111) (lf 118211393151111)) (node (lf 7584211049) (lf 7969903274725300846660) (lf 7584211049) (lf 7584211049)) (lf 3383707)) (node (node (lf 1826977) (lf 9150422824656682041388) (lf 1826977) (lf 1826977)) (node (lf 119861130453186) (lf 630578718649188360) (lf 119861130453186) (lf 119861130453186)) (lf 16846315739) (lf 927848737299611694)) (node (node (lf 58827026571307) (lf 8265006138411358617658) (lf 58827026571307) (lf 58827026571307)) (node (lf 9224371956933029609626) (lf 765688906493804556) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 17248821441) (lf 783705503086903312)) (node (node (lf 93696104730989123407855638) (lf 1044940126038065160) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1892455) (lf 1044928579286925354) (lf 1892455) (lf 1892455)) (lf 3440975) (lf 92364614205468)))) (node (node (node (node (lf 4630618117) (lf 963865983540641820) (lf 4630618117) (lf 4630618117)) (node (lf 35738222026781) (lf 1004423672578670604) (lf 35738222026781) (lf 35738222026781)) (node (lf 136905372803303) (lf 972886377069330488) (lf 136905372803303) (lf 136905372803303)) (lf 3440993)) (node (node (lf 720655664502898824) (lf 8043645199630836695080) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 50033081278475) (lf 1044943978019749958) (lf 50033081278475) (lf 50033081278475)) (node (lf 13724936103172250566740) (lf 8117540278809540624454) (lf 13724936103172250566740) (lf 13724936103172250566740)) (lf 1080971122617221136)) (node (node (lf 15100813457) (lf 9298122878036193493036) (lf 15100813457) (lf 15100813457)) (node (lf 103367511432038939215151174) (lf 74770817679368) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 17181942010) (lf 963877535123947578)) (node (node (lf 59926403964941) (lf 8855446067257749012544) (lf 59926403964941) (lf 59926403964941)) (node (lf 794719) (lf 8117459182130410602508) (lf 794719) (lf 794719)) (lf 3522847) (lf 7600833256674315042832))) (node (node (node (lf 9731907719) (lf 1008911876090232860) (lf 9731907719) (lf 9731907719)) (node (lf 1564847) (lf 91267250511910) (lf 1564847) (lf 1564847)) (node (lf 16846250187) (lf 127550597431352) (lf 16846250187) (lf 16846250187)) (lf 3309933)) (node (node (lf 1777801) (lf 8855446054063609479208) (lf 1777801) (lf 1777801)) (node (lf 14832672909) (lf 115455969452114) (lf 14832672909) (lf 14832672909)) (node (lf 9150697582724241866934) (lf 111058459918410) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 138551552344092)) (node (node (lf 96218610196615) (lf 7600923345159537033262) (lf 96218610196615) (lf 96218610196615)) (node (lf 53332287348821) (lf 1044909887320457224) (lf 53332287348821) (lf 53332287348821)) (lf 2056431) (lf 1008919579315667022)) (node (node (lf 1071961176664227982) (lf 1117010363385823316) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9445746397716005191840) (lf 972868784883204134) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3326259) (lf 9297942718657935556624))) (node (node (node (lf 1155085) (lf 6862963506918730334248) (lf 1155085) (lf 1155085)) (node (lf 1663171) (lf 107764957872188) (lf 1663171) (lf 1663171)) (node (lf 7449927759) (lf 1044953867785797692) (lf 7449927759) (lf 7449927759)) (lf 3449251)) (node (node (lf 10478164998020038606860) (lf 7084369473998944649260) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1974497) (lf 120954064461916) (lf 1974497) (lf 1974497)) (node (lf 136905708339416) (lf 127551134335080) (lf 136905708339416) (lf 136905708339416)) (lf 878301994438541356)) (node (node (lf 57727112241161) (lf 8855301946572114755638) (lf 57727112241161) (lf 57727112241161)) (node (lf 51133398278219) (lf 8117513223126915891208) (lf 51133398278219) (lf 51133398278219)) (lf 8657969249) (lf 1008926176385433690)) (node (node (lf 7583670289) (lf 630578720997998600) (lf 7583670289) (lf 7583670289)) (node (lf 1089999768121016514) (lf 882798990016872490) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3260741) (lf 8265105194513416765456))) (node (node (node (lf 11745239183) (lf 9150368779262130241576) (lf 11745239183) (lf 11745239183)) (node (lf 1035945575395639430) (lf 972885278027612228) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 17248952553) (lf 945863681135755332) (lf 17248952553) (lf 17248952553)) (lf 3506559)) (node (node (lf 1826971) (lf 7896071249239915102252) (lf 1826971) (lf 1826971)) (node (lf 51133264076883) (lf 8559919828922833928200) (lf 51133264076883) (lf 51133264076883)) (lf 16846119099) (lf 1008913530592428078)) (node (node (lf 96218878664843) (lf 1135009369000935482) (lf 96218878664843) (lf 96218878664843)) (node (lf 68725987057755) (lf 891789696731381772) (lf 68725987057755) (lf 68725987057755)) (lf 3219847) (lf 1080943082922541072)) (node (node (lf 135252682399894) (lf 74774576095240) (lf 135252682399894) (lf 135252682399894)) (node (lf 16577798375) (lf 972886377069330482) (lf 16577798375) (lf 16577798375)) (lf 3277139) (lf 1116985074618007580))))) (node (node (node (node (node (lf 155653) (lf 927836086473162780) (lf 155653) (lf 155653)) (node (lf 66524816023593) (lf 76972189777932) (lf 66524816023593) (lf 66524816023593)) (node (lf 16577781959) (lf 127550328635448) (lf 16577781959) (lf 16577781959)) (lf 3490135)) (node (node (lf 13892968591) (lf 8264961092519480180776) (lf 13892968591) (lf 13892968591)) (node (lf 7047159879) (lf 1044957722250641476) (lf 7047159879) (lf 7047159879)) (node (lf 16577880275) (lf 972885279436898372) (lf 16577880275) (lf 16577880275)) (lf 878294295977984016)) (node (node (lf 8191210140627507527822) (lf 9298023798844391161900) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 64327135158341) (lf 7231871349203642138632) (lf 64327135158341) (lf 64327135158341)) (lf 68727732019261) (lf 878307492667850806)) (node (node (lf 129205167055019) (lf 8855365002464456196160) (lf 129205167055019) (lf 129205167055019)) (node (lf 68725987057749) (lf 891789696731414540) (lf 68725987057749) (lf 68725987057749)) (lf 3178765) (lf 6862945479326081286160))) (node (node (node (lf 11208302727) (lf 1116992771199516700) (lf 11208302727) (lf 11208302727)) (node (lf 35738221912093) (lf 76973599350796) (lf 35738221912093) (lf 35738221912093)) (node (lf 1117024664621465828) (lf 972888576092618808) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3162467)) (node (node (lf 1237127) (lf 8855364989270316662824) (lf 1237127) (lf 1237127)) (node (lf 14698537163) (lf 972888576562495562) (lf 14698537163) (lf 14698537163)) (node (lf 8121147447) (lf 990900776921169990) (lf 8121147447) (lf 8121147447)) (lf 107214061027356)) (node (node (lf 1417385) (lf 9150593961442522431532) (lf 1417385) (lf 1417385)) (node (lf 135804250415315) (lf 972852292208754696) (lf 135804250415315) (lf 135804250415315)) (lf 1056887) (lf 927848738507571264)) (node (node (lf 11611234445) (lf 9298276011418640646208) (lf 11611234445) (lf 11611234445)) (node (lf 1827035) (lf 8560262104693537964044) (lf 1827035) (lf 1827035)) (lf 3162411) (lf 9150359758868735950864))) (node (node (node (lf 1138699) (lf 119852807913500) (lf 1138699) (lf 1138699)) (node (lf 96718788228421268288241696) (lf 93466273767466) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 68727060930661) (lf 1044942872669356092) (lf 68727060930661) (lf 68727060930661)) (lf 3482023)) (node (node (lf 3959660571) (lf 9298275998224501112872) (lf 3959660571) (lf 3959660571)) (node (lf 12322848423038629232654) (lf 118760074477656) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 66528305946681) (lf 8560280157574954451026) (lf 66528305946681) (lf 66528305946681)) (lf 864783491928686632)) (node (node (lf 819750800968704134) (lf 8855301942174068244526) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 8120901719) (lf 8117450172732132589576) (lf 8120901719) (lf 8120901719)) (lf 1958111) (lf 117660831105108)) (node (node (lf 4362461225) (lf 1117024657037197396) (lf 4362461225) (lf 4362461225)) (node (lf 106994141370981130044981282) (lf 8560172046994641551398) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3506491) (lf 9297996761853464100880))) (node (node (node (lf 9887652997286160605194) (lf 8264916056523206393896) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 15302435010) (lf 118753631862844) (lf 15302435010) (lf 15302435010)) (node (lf 16175194287) (lf 127551134302268) (lf 16175194287) (lf 16175194287)) (lf 3375485)) (node (node (lf 221207) (lf 8855256905078282829868) (lf 221207) (lf 221207)) (node (lf 1728595) (lf 127558314983528) (lf 1728595) (lf 1728595)) (lf 8389615675) (lf 963877534184423468)) (node (node (lf 11342766217) (lf 9150548930943806783542) (lf 11342766217) (lf 11342766217)) (node (lf 138003542139091) (lf 972852294088065032) (lf 138003542139091) (lf 138003542139091)) (lf 17249050849) (lf 1117015865977405536)) (node (node (lf 11215908652483279650832) (lf 882780300131205128) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 7852630117) (lf 93465736609834) (lf 7852630117) (lf 7852630117)) (lf 3424585) (lf 9298239956233342550032)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008900880973791260) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 94905178124558541550665754) (lf 891789698409218060) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8121032805) (lf 945863679390810168) (lf 8121032805) (lf 8121032805)) (lf 3490139)) (node (node (lf 1140957193) (lf 837761895305265192) (lf 1140957193) (lf 1140957193)) (node (lf 5973254153) (lf 107759924928580) (lf 5973254153) (lf 5973254153)) (node (lf 68727597867109) (lf 1044942872938086468) (lf 68727597867109) (lf 68727597867109)) (lf 864770297789153296)) (node (node (lf 4362346513) (lf 1008900880974118956) (lf 4362346513) (lf 4362346513)) (node (lf 64327672045637) (lf 765686707470549000) (lf 64327672045637) (lf 64327672045637)) (lf 68727329235005) (lf 981891933365026870)) (node (node (lf 1053944578930204810) (lf 1116998268757901376) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 12839492374438441861204) (lf 7305793435686459179020) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 3391773) (lf 8264898028930557345808))) (node (node (node (lf 11208417415) (lf 1008908577555300380) (lf 11208417415) (lf 11208417415)) (node (lf 532543) (lf 105014501015590) (lf 532543) (lf 532543)) (node (lf 1117024664621465768) (lf 115456506216504) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3342691)) (node (node (lf 14429642887) (lf 1116985074618368040) (lf 14429642887) (lf 14429642887)) (node (lf 1663173) (lf 1044946171204460618) (lf 1663173) (lf 1663173)) (node (lf 16712130775) (lf 108859436662854) (lf 16712130775) (lf 16712130775)) (lf 113262784528412)) (node (node (lf 1368103) (lf 6863008546213539004462) (lf 1368103) (lf 1368103)) (node (lf 118211661586583) (lf 74774575775752) (lf 118211661586583) (lf 118211661586583)) (lf 115457138689183988937637950) (lf 1008913531800387648)) (node (node (lf 25841409253391) (lf 8265105228598277226574) (lf 25841409253391) (lf 25841409253391)) (node (lf 12987084341976450695256) (lf 1044912087149379596) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 3178801) (lf 7084333429808762830864))) (node (node (node (lf 9597722763) (lf 1008926169741606940) (lf 9597722763) (lf 9597722763)) (node (lf 1597507) (lf 107764957872184) (lf 1597507) (lf 1597507)) (node (lf 13429788191944845590572) (lf 990900775847247932) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3277173)) (node (node (lf 14698111115) (lf 7600842279266732589100) (lf 14698111115) (lf 14698111115)) (node (lf 16040714439) (lf 118755041206360) (lf 16040714439) (lf 16040714439)) (node (lf 113643491687329514818043960) (lf 8560280160873489334360) (lf 113643491687329514818043960) (lf 113643491687329514818043960)) (lf 963877533915988008)) (node (node (lf 1035927981531652230) (lf 8855446057362144362542) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8120967257) (lf 7969885227341442498568) (lf 8120967257) (lf 8120967257)) (lf 8658067577) (lf 136352529055828)) (node (node (lf 7583834159) (lf 9298167937122211463254) (lf 7583834159) (lf 7583834159)) (node (lf 1876163) (lf 972868786225610790) (lf 1876163) (lf 1876163)) (lf 3408193) (lf 8043645186436697161744))) (node (node (node (lf 11611021453) (lf 6715398561528040243240) (lf 11611021453) (lf 11611021453)) (node (lf 5302181895) (lf 12818677820) (lf 5302181895) (lf 5302181895)) (node (lf 8855513644349823500462) (lf 8560181070686570725444) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3506557)) (node (node (lf 1319063) (lf 837764094328520748) (lf 1319063) (lf 1319063)) (node (lf 102158438020456222141603906) (lf 127558315049064) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 16980599019) (lf 1116999921515298860)) (node (node (lf 127554691580040) (lf 7600923351756606799930) (lf 127554691580040) (lf 127554691580040)) (node (lf 9224371956933029675210) (lf 1044909888126124040) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 17249018049) (lf 1135043458626453624)) (node (node (lf 11289920815357025861650) (lf 990896930509520904) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 15638241477) (lf 7969885246033140170794) (lf 15638241477) (lf 15638241477)) (lf 3260747) (lf 837761893560287260)))) (node (node (node (node (lf 13020250246) (lf 837765192095219740) (lf 13020250246) (lf 13020250246)) (node (lf 137451705688218) (lf 972854491702034444) (lf 137451705688218) (lf 137451705688218)) (node (lf 7584161833) (lf 107759387836472) (lf 7584161833) (lf 7584161833)) (lf 3318163)) (node (node (lf 9731940489) (lf 7600923341861002149928) (lf 9731940489) (lf 9731940489)) (node (lf 1477237858288320520) (lf 990900782491205702) (lf 1477237858288320520) (lf 1477237858288320520)) (node (lf 13724936103172250681428) (lf 7969939304621831503942) (lf 13724936103172250681428) (lf 13724936103172250681428)) (lf 963877532305375248)) (node (node (lf 1581217) (lf 8265105209906579554348) (lf 1581217) (lf 1581217)) (node (lf 48934106488855) (lf 882780298319118344) (lf 48934106488855) (lf 48934106488855)) (lf 114852675792889672121417788) (lf 878307492936286266)) (node (node (lf 3020251149) (lf 9150548936441364922432) (lf 3020251149) (lf 3020251149)) (node (lf 16980353243) (lf 8560172032700990390284) (lf 16980353243) (lf 16980353243)) (lf 3408159) (lf 6420241635954756255760))) (node (node (node (lf 1122313) (lf 927847081589604380) (lf 1122313) (lf 1122313)) (node (lf 1581247) (lf 1044940128051331110) (lf 1581247) (lf 1581247)) (node (lf 7315742763) (lf 118755041148984) (lf 7315742763) (lf 7315742763)) (lf 3195245)) (node (node (lf 14563860617) (lf 9150548923247225389096) (lf 14563860617) (lf 14563860617)) (node (lf 1810629) (lf 990907373118521426) (lf 1810629) (lf 1810629)) (node (lf 16577781975) (lf 972888577971781706) (lf 16577781975) (lf 16577781975)) (lf 123158389325852)) (node (node (lf 88859811084653856798556166) (lf 837765193840148526) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 9076798002144061472918) (lf 945830694041911304) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2105567) (lf 113262784577614)) (node (node (lf 855780147877691534) (lf 981902372551442516) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12987084341976450662432) (lf 972868784883171366) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 3162419) (lf 8264925050528321617936))) (node (node (node (lf 11476885643) (lf 1135043453861691420) (lf 11476885643) (lf 11476885643)) (node (lf 680003) (lf 12818677816) (lf 680003) (lf 680003)) (node (lf 7584211023) (lf 1044946171204288572) (lf 7584211023) (lf 7584211023)) (lf 3375481)) (node (node (lf 10478164982626875817996) (lf 8855220876281263800364) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1695889) (lf 120953527591004) (lf 1695889) (lf 1695889)) (node (lf 141303956185305) (lf 118755041312856) (lf 141303956185305) (lf 141303956185305)) (lf 1116999921246863400)) (node (node (lf 7046766631) (lf 9297996782744185028662) (lf 7046766631) (lf 7046766631)) (node (lf 16711950553) (lf 891787500795248648) (lf 16711950553) (lf 16711950553)) (lf 8658034801) (lf 1080981571400237142)) (node (node (lf 7583670313) (lf 9298240000213807661152) (lf 7583670313) (lf 7583670313)) (node (lf 1990891) (lf 882798990016839722) (lf 1990891) (lf 1990891)) (lf 3547567) (lf 9298023783451228373008))) (node (node (node (lf 5301985295) (lf 8043564134837543878696) (lf 5301985295) (lf 5301985295)) (node (lf 1035945575865442498) (lf 909834889686761540) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7584194665) (lf 7969939303522319876164) (lf 7584194665) (lf 7584194665)) (lf 3408255)) (node (node (lf 1269911) (lf 9297996777246626889772) (lf 1269911) (lf 1269911)) (node (lf 133055269986498) (lf 7231754255613330292744) (lf 133055269986498) (lf 133055269986498)) (lf 16846315707) (lf 107214061338670)) (node (node (lf 90068884478223274941366282) (lf 8855301948771138011194) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 9224371956382669815962) (lf 765688909715030028) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 9482761497348356702400) (lf 837748699420655632)) (node (node (lf 93696104730989123407757334) (lf 105012488142856) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7047274535) (lf 118753161838642) (lf 7047274535) (lf 7047274535)) (lf 3457359) (lf 981877083783626780)))) (node (node (node (node (lf 4764803079) (lf 1080959575597105180) (lf 4764803079) (lf 4764803079)) (node (lf 68723839311931) (lf 1044940126306500620) (lf 68723839311931) (lf 68723839311931)) (node (lf 132506789404841) (lf 990900775847247928) (lf 132506789404841) (lf 132506789404841)) (lf 3473761)) (node (node (lf 5570453523) (lf 8265006128515753967656) (lf 5570453523) (lf 5570453523)) (node (lf 12175328519692063694914) (lf 108858899685446) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 2023543) (lf 8560262136579375169606) (lf 2023543) (lf 2023543)) (lf 1116999919636250640)) (node (node (lf 15101075617) (lf 8265123224305089069100) (lf 15101075617) (lf 15101075617)) (node (lf 103366625961301253300994070) (lf 882780298319167496) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 140754468946140) (lf 1008913531397734458)) (node (node (lf 4094009357) (lf 9150593972437638709312) (lf 4094009357) (lf 4094009357)) (node (lf 778331) (lf 8560181039900245147660) (lf 778331) (lf 778331)) (lf 3162407) (lf 774698306382430224))) (node (node (node (lf 92918464454791) (lf 1080969471201902620) (lf 92918464454791) (lf 92918464454791)) (node (lf 1581121) (lf 882810541734133802) (lf 1581121) (lf 1581121)) (node (lf 16846250155) (lf 127551134302264) (lf 16846250155) (lf 16846250155)) (lf 3342701)) (node (node (lf 14563942537) (lf 9150593959243499175976) (lf 14563942537) (lf 14563942537)) (node (lf 120959836651660) (lf 115456506323026) (lf 120959836651660) (lf 120959836651660)) (node (lf 2039929) (lf 8117540285406610391122) (lf 2039929) (lf 2039929)) (lf 878296496611885096)) (node (node (lf 127005338443943) (lf 864786791604420654) (lf 127005338443943) (lf 127005338443943)) (node (lf 5973401685) (lf 74774038937608) (lf 5973401685) (lf 5973401685)) (lf 2056415) (lf 1080977173353726030)) (node (node (lf 3154485289) (lf 1008926169741606996) (lf 3154485289) (lf 3154485289)) (node (lf 876645) (lf 990883183661121574) (lf 876645) (lf 876645)) (lf 3359031) (lf 7084369458605781860368))) (node (node (node (lf 15944059559947) (lf 7084324435803647606824) (lf 15944059559947) (lf 15944059559947)) (node (lf 1728707) (lf 107758515421244) (lf 1728707) (lf 1728707)) (node (lf 7449731119) (lf 118754504278076) (lf 7449731119) (lf 7449731119)) (lf 3506553)) (node (node (lf 10478164998020239958028) (lf 7600878308063751618604) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1843345) (lf 122610311397468) (lf 1843345) (lf 1843345)) (lf 1153058410315186392) (lf 878304193461829676)) (node (node (lf 3825541129) (lf 9298023804341949300790) (lf 3825541129) (lf 3825541129)) (node (lf 67626072694859) (lf 945830696323792904) (lf 67626072694859) (lf 67626072694859)) (lf 8657969217) (lf 1080983770423492698)) (node (node (lf 4362412049) (lf 860278797419986952) (lf 4362412049) (lf 4362412049)) (node (lf 1876069) (lf 891806189405831210) (lf 1876069) (lf 1876069)) (lf 3293509) (lf 8855401004873196158992))) (node (node (node (lf 11745222795) (lf 9297942731852075089960) (lf 11745222795) (lf 11745222795)) (node (lf 8486466157489704943750) (lf 990899676537126980) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 140753663541480) (lf 945863681672626244) (lf 140753663541480) (lf 140753663541480)) (lf 3539327)) (node (node (lf 1237135) (lf 8043645201829859950636) (lf 1237135) (lf 1237135)) (node (lf 48933972369477) (lf 630578721870413832) (lf 48933972369477) (lf 48933972369477)) (lf 2072701) (lf 1080971124630487086)) (node (node (lf 129204361732267) (lf 9298140900131284402234) (lf 129204361732267) (lf 129204361732267)) (node (lf 53332555816989) (lf 972854491232010252) (lf 53332555816989) (lf 53332555816989)) (lf 3285391) (lf 1134986279256293392)) (node (node (lf 1107989974220062870) (lf 860278797688422412) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15638257863) (lf 107756703416376) (lf 15638257863) (lf 15638257863)) (lf 3359063) (lf 1134999473395925020))))) (node (node (node (node (node (lf 90119) (lf 94563637493788) (lf 90119) (lf 90119)) (node (lf 1405189058262908968) (lf 882810539720867852) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 16577781927) (lf 7248248888) (lf 16577781927) (lf 16577781927)) (lf 3539287)) (node (node (lf 7600842263877932630150) (lf 8855256902879259574312) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 5973270537) (lf 107764958199876) (lf 5973270537) (lf 5973270537)) (node (lf 16846315731) (lf 8560280149878373056580) (lf 16846315731) (lf 16846315731)) (lf 878296495001272336)) (node (node (lf 2214830097) (lf 8265069181109560524844) (lf 2214830097) (lf 2214830097)) (node (lf 51133264076869) (lf 7969741112153366380552) (lf 51133264076869) (lf 51133264076869)) (lf 70926889558077) (lf 927848737836482614)) (node (node (lf 837765199746654346) (lf 9298086860234290741312) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 53332555767837) (lf 972854491232043020) (lf 53332555767837) (lf 53332555767837)) (lf 3326221) (lf 7084306408210998558736))) (node (node (node (lf 13355786375) (lf 1135007169977434140) (lf 13355786375) (lf 13355786375)) (node (lf 68723839311917) (lf 860280998456541222) (lf 68723839311917) (lf 68723839311917)) (node (lf 9150666052579048063144) (lf 972892974139195448) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3228003)) (node (node (lf 1499287) (lf 963862685006069800) (lf 1499287) (lf 1499287)) (node (lf 15772377291) (lf 990902975072010314) (lf 15772377291) (lf 15772377291)) (node (lf 7986667575) (lf 990900777458040902) (lf 7986667575) (lf 7986667575)) (lf 107214597963804)) (node (node (lf 1876137) (lf 9298167914032467279916) (lf 1876137) (lf 1876137)) (node (lf 135804250415303) (lf 990866690986672136) (lf 135804250415303) (lf 135804250415303)) (lf 1056879) (lf 107215269298240)) (node (node (lf 11611226252) (lf 981897974504915022) (lf 11611226252) (lf 11611226252)) (node (lf 1827031) (lf 972854492574449676) (lf 1827031) (lf 1827031)) (lf 3195179) (lf 9297933711458680799248))) (node (node (node (lf 2885787659) (lf 123151745450012) (lf 2885787659) (lf 2885787659)) (node (lf 12953567392) (lf 107764957872178) (lf 12953567392) (lf 12953567392)) (node (lf 68727060930605) (lf 107759387836476) (lf 68727060930605) (lf 68727060930605)) (lf 3506545)) (node (node (lf 6107144219) (lf 6715398563727063498796) (lf 6107144219) (lf 6107144219)) (node (lf 12322920488879339945998) (lf 118754504335448) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 66527500640313) (lf 990907374527807570) (lf 66527500640313) (lf 66527500640313)) (lf 878307491728326696)) (node (node (lf 1035927981531660455) (lf 9150449847353957941294) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 6510288981) (lf 8560172030501967134728) (lf 6510288981) (lf 6510288981)) (lf 1958079) (lf 119859854393428)) (node (node (lf 3154452497) (lf 8265123247394833252438) (lf 3154452497) (lf 3154452497)) (node (lf 1892581) (lf 7969885243834116915238) (lf 1892581) (lf 1892581)) (lf 3522875) (lf 7600923328666862616592))) (node (node (node (lf 9887652997286160605188) (lf 8855211866882985787432) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1630279) (lf 122610311200828) (lf 1630279) (lf 1630279)) (node (lf 16040943791) (lf 7785513020) (lf 16040943791) (lf 16040943791)) (lf 3391869)) (node (node (lf 188431) (lf 9150404810258172526636) (lf 188431) (lf 188431)) (node (lf 50033618231379) (lf 127551134302271) (lf 50033618231379) (lf 50033618231379)) (lf 8255332443) (lf 981891932693938220)) (node (node (lf 15637749927) (lf 9150593966940080570422) (lf 15637749927) (lf 15637749927)) (node (lf 121510733439131) (lf 8560280116893024223240) (lf 121510733439131) (lf 121510733439131)) (lf 17249050817) (lf 1135030264486920288)) (node (node (lf 11216124835161132335144) (lf 891817738707189768) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 7315693637) (lf 93466273480746) (lf 7315693637) (lf 7315693637)) (lf 3457353) (lf 774711497837576220)))) (node (node (node (node (lf 1138823) (lf 1080958476085461020) (lf 1138823) (lf 1138823)) (node (lf 94905178124558541550600218) (lf 909804096918732812) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7047258153) (lf 972885277557686328) (lf 7047258153) (lf 7047258153)) (lf 3178845)) (node (node (lf 10035172900632860393480) (lf 8855274917277769089064) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 7046995977) (lf 909835982755938374) (lf 7046995977) (lf 7046995977)) (node (lf 68727597867093) (lf 1044942873474957380) (lf 68727597867093) (lf 68727597867093)) (lf 878307490117713936)) (node (node (lf 6509830161) (lf 1080958476085788716) (lf 6509830161) (lf 6509830161)) (node (lf 1761367) (lf 765686710691774472) (lf 1761367) (lf 1761367)) (lf 68726792364093) (lf 1008913531129298998)) (node (node (lf 1053944579064422538) (lf 1135012667535818816) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 12839492374438441861148) (lf 7748515293456293724172) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 3490077) (lf 8855193839290336739344))) (node (node (node (lf 13355901063) (lf 1080966172666970140) (lf 13355901063) (lf 13355901063)) (node (lf 516155) (lf 882796792805621798) (lf 516155) (lf 516155)) (node (lf 1117024664621449384) (lf 990910671452045368) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3424613)) (node (node (lf 14429905047) (lf 1134999473396285480) (lf 14429905047) (lf 14429905047)) (node (lf 1810635) (lf 1044957722653294666) (lf 1810635) (lf 1810635)) (node (lf 16712130743) (lf 7969939306820854759498) (lf 16712130743) (lf 16712130743)) (lf 13086916636)) (node (node (lf 30239724216359) (lf 7084369475098456277038) (lf 30239724216359) (lf 30239724216359)) (node (lf 9076798002144061571270) (lf 882780298319200264) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2105595) (lf 1080971125838446656)) (node (node (lf 96218744414351) (lf 8265123242996786741326) (lf 96218744414351) (lf 96218744414351)) (node (lf 12986944728738600517664) (lf 91263492096038) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3211569) (lf 7600842263873569800208))) (node (node (node (lf 10403029131) (lf 1135026961187029020) (lf 10403029131) (lf 10403029131)) (node (lf 565315) (lf 107758515421240) (lf 565315) (lf 565315)) (node (lf 13429788193594314358828) (lf 1044943972181000252) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3309941)) (node (node (lf 14698373275) (lf 783720898799976492) (lf 14698373275) (lf 14698373275)) (node (lf 8781650092016033906830) (lf 1044956072647655516) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 113643749955258445145505848) (lf 990910673062690904) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 981891932425502760)) (node (node (lf 1384489) (lf 9150666020136072118318) (lf 1384489) (lf 1384489)) (node (lf 136904298930391) (lf 8117459179931387346952) (lf 136904298930391) (lf 136904298930391)) (lf 8658067569) (lf 138551552344148)) (node (node (lf 7583686673) (lf 9150666042126304673878) (lf 7583686673) (lf 7583686673)) (node (lf 1925351) (lf 1044926380263669798) (lf 1925351) (lf 1925351)) (lf 3440961) (lf 8265006115321614434320))) (node (node (node (lf 94567664820362) (lf 6862972514117985091624) (lf 94567664820362) (lf 94567664820362)) (node (lf 98531217821735768159698950) (lf 7785406524) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1974385) (lf 891820485607211076) (lf 1974385) (lf 1974385)) (lf 3539325)) (node (node (lf 1319055) (lf 8264979109117012951084) (lf 1319055) (lf 1319055)) (node (lf 102158438020455122562727954) (lf 7785513055) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 16980599003) (lf 878301994572759086)) (node (node (lf 1400875) (lf 864793388674187322) (lf 1400875) (lf 1400875)) (node (lf 8191345281055680184474) (lf 74774576201736) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 17248952545) (lf 756683904920027152)) (node (node (lf 1499191) (lf 990866691188293640) (lf 1499191) (lf 1499191)) (node (lf 1908965) (lf 891806191956049962) (lf 1908965) (lf 1908965)) (lf 3293515) (lf 864783491727163420)))) (node (node (node (node (lf 872488965) (lf 864786790262095900) (lf 872488965) (lf 872488965)) (node (lf 1126004372998013082) (lf 990896930777956364) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 8121032745) (lf 107759924707384) (lf 8121032745) (lf 8121032745)) (lf 3375457)) (node (node (lf 10805715085) (lf 864783493069537320) (lf 10805715085) (lf 10805715085)) (node (lf 1663051) (lf 990900776048754758) (lf 1663051) (lf 1663051)) (node (lf 13724918087124272316500) (lf 8117513257211776352326) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 981891930814890000)) (node (node (lf 1843361) (lf 8855401020266358947884) (lf 1843361) (lf 1843361)) (node (lf 65426781003847) (lf 891787497708077064) (lf 65426781003847) (lf 65426781003847)) (lf 114852675792886373586534460) (lf 927848738104918074)) (node (node (lf 7315234859) (lf 9298122889031309770816) (lf 7315234859) (lf 7315234859)) (node (lf 16980386013) (lf 882782500026875916) (lf 16980386013) (lf 16980386013)) (lf 3440927) (lf 6715389541134645952528))) (node (node (node (lf 2751537157) (lf 105558753935388) (lf 2751537157) (lf 2751537157)) (node (lf 1564859) (lf 105014501408806) (lf 1564859) (lf 1564859)) (node (lf 7181262891) (lf 1044956066809086008) (lf 7181262891) (lf 7181262891)) (lf 3244397)) (node (node (lf 1319049) (lf 8265123222106065813544) (lf 1319049) (lf 1319049)) (node (lf 1613965) (lf 1004423677276291154) (lf 1613965) (lf 1613965)) (node (lf 16577781943) (lf 990902976481296458) (lf 16577781943) (lf 16577781943)) (lf 131954482479132)) (node (node (lf 88859811120682653817520134) (lf 7896044228741662457902) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 9076798001593970114710) (lf 972852292208787464) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2105535) (lf 963883583041880142)) (node (node (lf 1071961176664260774) (lf 1008923970718318676) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 15101305049) (lf 1044926379994841126) (lf 15101305049) (lf 15101305049)) (lf 3195187) (lf 8855220860888101011472))) (node (node (node (lf 13624369291) (lf 6420241649148895789096) (lf 13624369291) (lf 13624369291)) (node (lf 1614019) (lf 12818743352) (lf 1614019) (lf 1614019)) (node (lf 7584210991) (lf 972892974139195452) (lf 7584210991) (lf 7584210991)) (lf 3408249)) (node (node (lf 10478164998020239958042) (lf 9150368781461153497132) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 16175079631) (lf 122610311331932) (lf 16175079631) (lf 16175079631)) (node (lf 140754200477928) (lf 1044956067614490716) (lf 140754200477928) (lf 140754200477928)) (lf 1135014319756378152)) (node (node (lf 31338833174537) (lf 864791189650931766) (lf 31338833174537) (lf 31338833174537)) (node (lf 136354476007638) (lf 909801899304763400) (lf 136354476007638) (lf 136354476007638)) (lf 8658034785) (lf 1117010368419266646)) (node (node (lf 4362444817) (lf 9298276037806919712880) (lf 4362444817) (lf 4362444817)) (node (lf 1925315) (lf 972870983906426922) (lf 1925315) (lf 1925315)) (lf 3178821) (lf 8855364976076177129488))) (node (node (node (lf 9731956875) (lf 8264925063722461151272) (lf 9731956875) (lf 9731956875)) (node (lf 963883583311200390) (lf 909834883244310596) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 13577380161132323242088) (lf 8117513256112264724548) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3441023)) (node (node (lf 1269903) (lf 7600923344060025405484) (lf 1269903) (lf 1269903)) (node (lf 133055538421954) (lf 7305541231908302716936) (lf 133055538421954) (lf 133055538421954)) (lf 16846250203) (lf 963877534318641198)) (node (node (lf 90068884532266470469812234) (lf 9150449853951027707962) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1810525) (lf 76973062111244) (lf 1810525) (lf 1810525)) (lf 3162371) (lf 864770297587531792)) (node (node (lf 104465886920854) (lf 74774039224328) (lf 104465886920854) (lf 104465886920854)) (node (lf 6912794663) (lf 118753161871410) (lf 6912794663) (lf 6912794663)) (lf 3490127) (lf 1008898681950502940)))) (node (node (node (node (lf 4765048839) (lf 1135002771930857500) (lf 4765048839) (lf 4765048839)) (node (lf 33539064438813) (lf 1044912086343999500) (lf 33539064438813) (lf 33539064438813)) (node (lf 136905372803301) (lf 1044943972181000248) (lf 136905372803301) (lf 136905372803301)) (lf 3490145)) (node (node (lf 1237015) (lf 8855301938875533361192) (lf 1237015) (lf 1237015)) (node (lf 12175256455500754599946) (lf 108859436556358) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8121147507) (lf 972886378411655238) (lf 8121147507) (lf 8121147507)) (lf 1135014318145765392)) (node (node (lf 319523) (lf 8855419034664868462636) (lf 319523) (lf 319523)) (node (lf 103367511432038939215151126) (lf 891787497708126216) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 140754468946140) (lf 1080971125435793466)) (node (node (lf 7315365933) (lf 9298167925027583557696) (lf 7315365933) (lf 7315365933)) (node (lf 778327) (lf 891789699281633292) (lf 778327) (lf 778327)) (lf 3211559) (lf 7895981161854204739600))) (node (node (node (lf 11342520455) (lf 1116998268757737500) (lf 11342520455) (lf 11342520455)) (node (lf 4362575929) (lf 882798991828877354) (lf 4362575929) (lf 4362575929)) (node (lf 15772246187) (lf 891820483057057852) (lf 15772246187) (lf 15772246187)) (lf 3285391)) (node (node (lf 118757994446984) (lf 9298167911833444024360) (lf 118757994446984) (lf 118757994446984)) (node (lf 1695823) (lf 990910678095855704) (lf 1695823) (lf 1695823)) (node (lf 66528440393785) (lf 8560262143176444936274) (lf 66528440393785) (lf 66528440393785)) (lf 878297596123529256)) (node (node (lf 100617059360903) (lf 7896071250339426730030) (lf 100617059360903) (lf 100617059360903)) (node (lf 66526426882133) (lf 74774575808520) (lf 66526426882133) (lf 66526426882133)) (lf 2056383) (lf 1117005970372755534)) (node (node (lf 4362461229) (lf 1135026961187029076) (lf 4362461229) (lf 4362461229)) (node (lf 942181) (lf 1044926379994873894) (lf 942181) (lf 942181)) (lf 3424567) (lf 8855256889685120040976))) (node (node (node (lf 15944059559941) (lf 7600833269868454576168) (lf 15944059559941) (lf 15944059559941)) (node (lf 1613893) (lf 108864469516348) (lf 1613893) (lf 1613893)) (node (lf 16175194347) (lf 118755041148988) (lf 16175194347) (lf 16175194347)) (lf 3539321)) (node (node (lf 270363) (lf 819749695819005996) (lf 270363) (lf 270363)) (node (lf 1974417) (lf 127550597431359) (lf 1974417) (lf 1974417)) (lf 140754200363224) (lf 878307491996762156)) (node (node (lf 7046897705) (lf 1080963973643927606) (lf 7046897705) (lf 7046897705)) (node (lf 67626072629275) (lf 8117540244724680163336) (lf 67626072629275) (lf 67626072629275)) (lf 8657838145) (lf 1117012567442522202)) (node (node (lf 7583834153) (lf 105012487716872) (lf 7583834153) (lf 7583834153)) (node (lf 7315726437) (lf 972870983906459690) (lf 7315726437) (lf 7315726437)) (lf 3342661) (lf 8855446040869469945872))) (node (node (node (lf 13892706443) (lf 6863008542915004121128) (lf 13892706443) (lf 13892706443)) (node (lf 5973270597) (lf 1004423676336767044) (lf 5973270597) (lf 5973270597)) (node (lf 7852679251) (lf 8117540277710028996676) (lf 7852679251) (lf 7852679251)) (lf 107215269134371)) (node (node (lf 1564823) (lf 8265006130714777223212) (lf 1564823) (lf 1564823)) (node (lf 64327403610195) (lf 630578722407284744) (lf 64327403610195) (lf 64327403610195)) (lf 68727732084845) (lf 1116999921649516590)) (node (node (lf 102815948431499) (lf 9298167921729048674362) (lf 102815948431499) (lf 102815948431499)) (node (lf 68725718605909) (lf 1044912086343680012) (lf 68725718605909) (lf 68725718605909)) (lf 3293443) (lf 6346436645261274316816)) (node (node (lf 35737953558569) (lf 747674510333100044) (lf 35737953558569) (lf 35737953558569)) (node (lf 15638257831) (lf 108856349261880) (lf 15638257831) (lf 15638257831)) (lf 3408215) (lf 783720896249823260))))) (node (node (node (node (node (lf 155655) (lf 963864884028997660) (lf 155655) (lf 155655)) (node (lf 1531963) (lf 882782499154460684) (lf 1531963) (lf 1531963)) (node (lf 15503777959) (lf 7785119800) (lf 15503777959) (lf 15503777959)) (lf 3359067)) (node (node (lf 1187857) (lf 9297978760649094119464) (lf 1187857) (lf 1187857)) (node (lf 7047012361) (lf 107759388057668) (lf 7047012361) (lf 7047012361)) (node (lf 137455464243410) (lf 990899677409542212) (lf 137455464243410) (lf 137455464243410)) (lf 878297594512916496)) (node (node (lf 4362346525) (lf 8855364991469339918380) (lf 4362346525) (lf 4362346525)) (node (lf 64327672078421) (lf 8560036922513145774088) (lf 64327672078421) (lf 64327672078421)) (lf 68727329366109) (lf 107214598209590)) (node (node (lf 1053944579064430763) (lf 963875879145603136) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 68725987057693) (lf 1044912086343712780) (lf 68725987057693) (lf 68725987057693)) (lf 3457297) (lf 756683907872915472))) (node (node (node (lf 11208351879) (lf 864793387331960860) (lf 11208351879) (lf 11208351879)) (node (lf 68723839311901) (lf 105014500933670) (lf 68723839311901) (lf 68723839311901)) (node (lf 1080992019110461608) (lf 990907372917112888) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3260771)) (node (node (lf 1761431) (lf 1008898681950863400) (lf 1761431) (lf 1761431)) (node (lf 14698504331) (lf 1004423676739420234) (lf 14698504331) (lf 14698504331)) (node (lf 16712130803) (lf 1044943972449714246) (lf 16712130803) (lf 16712130803)) (lf 107214866432028)) (node (node (lf 1876141) (lf 9150666019036560490540) (lf 1876141) (lf 1876141)) (node (lf 119311441649815) (lf 1044909887320424456) (lf 119311441649815) (lf 119311441649815)) (lf 1007735) (lf 963877535526600768)) (node (node (lf 1433647) (lf 1008919572671791182) (lf 1433647) (lf 1433647)) (node (lf 1827023) (lf 972854493111320588) (lf 1827023) (lf 1827023)) (lf 3309867) (lf 6715398548333900709904))) (node (node (node (lf 5033271307) (lf 138546787287068) (lf 5033271307) (lf 5033271307)) (node (lf 140750441922720) (lf 118760074313778) (lf 140750441922720) (lf 140750441922720)) (node (lf 13429734148749317144620) (lf 945864778902454332) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3178869)) (node (node (lf 6107389979) (lf 6862972516317008347180) (lf 6107389979) (lf 6107389979)) (node (lf 12322920488879339913230) (lf 118755041148991) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 113643749955258445950943320) (lf 1044950570056351826) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (lf 927848736896958504)) (node (node (lf 1035923583082487942) (lf 9298023799943902789678) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 66526963769429) (lf 882780301003620360) (lf 66526963769429) (lf 66526963769429)) (lf 9445859000902036996286) (lf 123158389325908)) (node (node (lf 7583686697) (lf 8855446079352376918102) (lf 7583686697) (lf 7583686697)) (node (lf 1925349) (lf 8560181054193896308774) (lf 1925349) (lf 1925349)) (lf 3350935) (lf 864770298930003984))) (node (node (node (lf 9731940491) (lf 9150359772062875484200) (lf 9731940491) (lf 9731940491)) (node (lf 5839118407) (lf 127556167467068) (lf 5839118407) (lf 5839118407)) (node (lf 16040911023) (lf 7969885260326791331908) (lf 16040911023) (lf 16040911023)) (lf 3416479)) (node (node (lf 86441664369572614215221262) (lf 9297978762848117375020) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 63228026200147) (lf 127556167565416) (lf 63228026200147) (lf 63228026200147)) (lf 8255135803) (lf 1008913530458210348)) (node (node (lf 128104447402121) (lf 9150666024534118629430) (lf 128104447402121) (lf 128104447402121)) (node (lf 138003407855819) (lf 990866692597579784) (lf 138003407855819) (lf 138003407855819)) (lf 17249018097) (lf 1117024662070427760)) (node (node (lf 11216124825265393434640) (lf 909801897895477256) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 7852564549) (lf 7969876238833885413418) (lf 7852564549) (lf 7852564549)) (lf 3162443) (lf 783718697226534940)))) (node (node (node (node (lf 1597575) (lf 1116987273641295900) (lf 1597575) (lf 1597575)) (node (lf 104466155389082) (lf 945832893937762316) (lf 104466155389082) (lf 104466155389082)) (node (lf 8121098345) (lf 990899676335603768) (lf 8121098345) (lf 8121098345)) (lf 3244381)) (node (node (lf 9731956877) (lf 9150422822457658785832) (lf 9731956877) (lf 9731956877)) (node (lf 7047159817) (lf 945864779774967878) (lf 7047159817) (lf 7047159817)) (node (lf 66528306045013) (lf 107759925035076) (lf 66528306045013) (lf 66528306045013)) (lf 927848735286345744)) (node (node (lf 6510092321) (lf 1116987273641623596) (lf 6510092321) (lf 6510092321)) (node (lf 65426915254355) (lf 74770549194760) (lf 65426915254355) (lf 65426915254355)) (lf 114852675792889672658419804) (lf 1080971125167358006)) (node (node (lf 1417261) (lf 8265105220901695832128) (lf 1417261) (lf 1417261)) (node (lf 15101305051) (lf 7969876222341210996748) (lf 15101305051) (lf 15101305051)) (lf 3522845) (lf 9150341744470226436112))) (node (node (node (lf 13356032135) (lf 1116994970222805020) (lf 13356032135) (lf 13356032135)) (node (lf 516151) (lf 990883183862710310) (lf 516151) (lf 516151)) (node (lf 8255283307) (lf 1044953867785797688) (lf 8255283307) (lf 8255283307)) (lf 3211625)) (node (node (lf 1237129) (lf 8265105207707556298792) (lf 1237129) (lf 1237129)) (node (lf 1663117) (lf 111057922941002) (lf 1663117) (lf 1663117)) (node (lf 16577880279) (lf 8560262138778398425162) (lf 16577880279) (lf 16577880279)) (lf 117660831105052)) (node (node (lf 56628540203047) (lf 8855256906177794457646) (lf 56628540203047) (lf 56628540203047)) (node (lf 8191327264458147414166) (lf 891787497708158984) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2105591) (lf 1116999922857476160)) (node (node (lf 131403384971431) (lf 9150593980134220103758) (lf 131403384971431) (lf 131403384971431)) (node (lf 106390194929471084095537184) (lf 882796790993584166) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3244337) (lf 783705505637187600))) (node (node (node (lf 11476770955) (lf 1135030259721961500) (lf 11476770955) (lf 11476770955)) (node (lf 581699) (lf 118760074313784) (lf 581699) (lf 581699)) (node (lf 1957999) (lf 108858899480636) (lf 1957999) (lf 1957999)) (lf 3342709)) (node (node (lf 119859250946186) (lf 7895990184446622285868) (lf 119859250946186) (lf 119859250946186)) (node (lf 1843407) (lf 1044956066809110620) (lf 1843407) (lf 1843407)) (node (lf 113643749955257345633878072) (lf 1044953868054364248) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 1008913530189774888)) (node (node (lf 3825541159) (lf 9298239972726016966702) (lf 3825541159) (lf 3825541159)) (node (lf 15101272279) (lf 8560181037701221892104) (lf 15101272279) (lf 15101272279)) (lf 8658067553) (lf 981902379597906006)) (node (node (lf 4362444841) (lf 9298167939321234718810) (lf 4362444841) (lf 4362444841)) (node (lf 1990887) (lf 1044926380800540710) (lf 1990887) (lf 1990887)) (lf 3506497) (lf 8855301925681393827856))) (node (node (node (lf 3154255887) (lf 7084333443002902364200) (lf 3154255887) (lf 3154255887)) (node (lf 127008023109831) (lf 891820491177246788) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129856946281) (lf 891820486144081988) (lf 62129856946281) (lf 62129856946281)) (lf 3359103)) (node (node (lf 1564833) (lf 8855274919476792344620) (lf 1564833) (lf 1564833)) (node (lf 133605361377491) (lf 630578718380752904) (lf 133605361377491) (lf 133605361377491)) (lf 16980598971) (lf 878307492130979886)) (node (node (lf 32438747504683) (lf 7896071256936496496698) (lf 32438747504683) (lf 32438747504683)) (node (lf 9224371956933029675162) (lf 747674511205515276) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 17248952513) (lf 774698303697944592)) (node (node (lf 31339772796967) (lf 1004423672310235144) (lf 31339772796967) (lf 31339772796967)) (node (lf 1876165) (lf 972870985248866346) (lf 1876165) (lf 1876165)) (lf 3359055) (lf 927833887449874460)))) (node (node (node (node (lf 4630585349) (lf 95663149137948) (lf 4630585349) (lf 4630585349)) (node (lf 35738222026797) (lf 990868890211549196) (lf 35738222026797) (lf 35738222026797)) (node (lf 108807751488355205487820840) (lf 945864778902454328) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3408225)) (node (node (lf 10805715081) (lf 7896071247040891846696) (lf 10805715081) (lf 10805715081)) (node (lf 58829979639883) (lf 1004423676470984774) (lf 58829979639883) (lf 58829979639883)) (node (lf 13724936101522781798484) (lf 8560235114981610897478) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 1008913528579162128)) (node (node (lf 12953329809) (lf 9150548925446248644652) (lf 12953329809) (lf 12953329809)) (node (lf 47834326425623) (lf 972852292208705544) (lf 47834326425623) (lf 47834326425623)) (lf 140754468946140) (lf 107214866645050)) (node (node (lf 59927477723179) (lf 8855419045659984740416) (lf 59927477723179) (lf 59927477723179)) (node (lf 138553499295962) (lf 7969885229540465754124) (lf 138553499295962) (lf 138553499295962)) (lf 3490079) (lf 7084324422609508073488))) (node (node (node (lf 2751602697) (lf 963875879145439260) (lf 2751602697) (lf 2751602697)) (node (lf 1564855) (lf 105014501474342) (lf 1564855) (lf 1564855)) (node (lf 16040943787) (lf 120954064437304) (lf 16040943787) (lf 16040943787)) (lf 3260781)) (node (node (lf 1777825) (lf 8855419032465845207080) (lf 1777825) (lf 1777825)) (node (lf 1810573) (lf 1044957723190165586) (lf 1810573) (lf 1810573)) (node (lf 16577650871) (lf 1044946172009840714) (lf 16577650871) (lf 16577650871)) (lf 136352529055772)) (node (node (lf 100617059377319) (lf 9297996778346138517550) (lf 100617059377319) (lf 100617059377319)) (node (lf 1777753) (lf 990866690986704904) (lf 1777753) (lf 1777753)) (lf 2056439) (lf 981897981551394894)) (node (node (lf 1071961176664260750) (lf 1080981565829988436) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 15101272225) (lf 91266713321510) (lf 15101272225) (lf 15101272225)) (lf 3277107) (lf 9150368766067990708240))) (node (node (node (lf 13624500363) (lf 6715389554328785485864) (lf 13624500363) (lf 13624500363)) (node (lf 1630403) (lf 7785406520) (lf 1630403) (lf 1630403)) (node (lf 7449960527) (lf 1044950569250865212) (lf 7449960527) (lf 7449960527)) (lf 3424633)) (node (node (lf 85837127663781805736280076) (lf 9297942734051098345516) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 16174932113) (lf 120954064437311) (lf 16174932113) (lf 16174932113)) (node (lf 140754200477912) (lf 120954064568412) (lf 140754200477912) (lf 140754200477912)) (lf 878297596391964716)) (node (node (lf 57728185999399) (lf 8265006136212335362102) (lf 57728185999399) (lf 57728185999399)) (node (lf 1794139) (lf 7969939270536971042824) (lf 1794139) (lf 1794139)) (lf 8658034753) (lf 1135024766928781398)) (node (node (lf 7583834157) (lf 860264503768612872) (lf 7583834157) (lf 7583834157)) (node (lf 1990851) (lf 93465736577066) (lf 1990851) (lf 1990851)) (lf 3227973) (lf 1080943082922999824))) (node (node (node (lf 9731956871) (lf 8855220874082240544808) (lf 9731956871) (lf 9731956871)) (node (lf 1035941177349128326) (lf 945863680263340100) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175194345) (lf 8560235113882099269700) (lf 16175194345) (lf 16175194345)) (lf 3473791)) (node (node (lf 1564827) (lf 864785692092792876) (lf 1564827) (lf 1564827)) (node (lf 1089990970954113218) (lf 7969624018563054534664) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 16846250171) (lf 981891932828155950)) (node (node (lf 102816082665643) (lf 9298023806540972556346) (lf 102816082665643) (lf 102816082665643)) (node (lf 53332555817045) (lf 76969840934924) (lf 53332555817045) (lf 53332555817045)) (lf 3187075) (lf 1008885487810871312)) (node (node (lf 135252682399910) (lf 105012488208392) (lf 135252682399910) (lf 135252682399910)) (node (lf 16040927463) (lf 127550328635442) (lf 16040927463) (lf 16040927463)) (lf 3227987) (lf 1080956277062172700)))) (node (node (node (node (lf 9597689991) (lf 837769590141796380) (lf 9597689991) (lf 9597689991)) (node (lf 68723570860077) (lf 1044957718492545036) (lf 68723570860077) (lf 68723570860077)) (node (lf 132506789388457) (lf 108858899480632) (lf 132506789388457) (lf 132506789388457)) (lf 3514795)) (node (node (lf 3691175955) (lf 9150449844055423057960) (lf 3691175955) (lf 3691175955)) (node (lf 12175328513094792527882) (lf 945866978798223434) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8121147495) (lf 972886378948526150) (lf 8121147495) (lf 8121147495)) (lf 107213658325020)) (node (node (lf 352291) (lf 9298140892434703007788) (lf 352291) (lf 352291)) (node (lf 103367511432038939215052822) (lf 909801896486043656) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 16980590812) (lf 1116999922454822970)) (node (node (lf 7315234829) (lf 9150666030031676768320) (lf 7315234829) (lf 7315234829)) (node (lf 778319) (lf 7969939272735994298380) (lf 778319) (lf 778319)) (lf 3227943) (lf 8264916043329066860560))) (node (node (node (lf 11342585993) (lf 1135012667535654940) (lf 11342585993) (lf 11342585993)) (node (lf 4362543137) (lf 972882534281707562) (lf 4362543137) (lf 4362543137)) (node (lf 1126030764498567338) (lf 945863679390810172) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3441009)) (node (node (lf 1269787) (lf 9150666016837537234984) (lf 1269787) (lf 1269787)) (node (lf 61028197556295) (lf 990910671653404760) (lf 61028197556295) (lf 61028197556295)) (node (lf 66528306077785) (lf 972892975481421906) (lf 66528306077785) (lf 66528306077785)) (lf 878301994170105896)) (node (node (lf 127005875364007) (lf 8043645202929371578414) (lf 127005875364007) (lf 127005875364007)) (node (lf 6510288983) (lf 7305793433487435923464) (lf 6510288983) (lf 6510288983)) (lf 2023663) (lf 1135020368882270286)) (node (node (lf 3154485265) (lf 1117015860944044116) (lf 3154485265) (lf 3154485265)) (node (lf 942183) (lf 91267250225190) (lf 942183) (lf 942183)) (lf 3178809) (lf 9150404794865009737744))) (node (node (node (lf 24740957921293) (lf 774711500521963560) (lf 24740957921293) (lf 24740957921293)) (node (lf 6778691653) (lf 115455096930364) (lf 6778691653) (lf 6778691653)) (node (lf 16175194343) (lf 1044956066809086012) (lf 16175194343) (lf 16175194343)) (lf 3187075)) (node (node (lf 270359) (lf 7896026213243641315372) (lf 270359) (lf 270359)) (node (lf 16175079569) (lf 127556167499880) (lf 16175079569) (lf 16175079569)) (lf 2056315) (lf 927848737165393964)) (node (node (lf 7046766601) (lf 1116992771199762486) (lf 7046766601) (lf 7046766601)) (node (lf 104576584825608357357961242) (lf 8560262102494514708488) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 17249050873) (lf 1135026965952036954)) (node (node (lf 7583637521) (lf 105012487749640) (lf 7583637521) (lf 7583637521)) (node (lf 7852597349) (lf 990885382684377130) (lf 7852597349) (lf 7852597349)) (lf 3162439) (lf 9150593946049359642640))) (node (node (node (lf 11745222791) (lf 7084369471799921393704) (lf 11745222791) (lf 11745222791)) (node (lf 7047012421) (lf 1044942878508122180) (lf 7047012421) (lf 7047012421)) (node (lf 7852679219) (lf 8560262135479863541828) (lf 7852679219) (lf 7852679219)) (lf 13086916643)) (node (node (lf 1564815) (lf 8855301941074556616748) (lf 1564815) (lf 1564815)) (node (lf 51132995625029) (lf 747672308692598792) (lf 51132995625029) (lf 51132995625029)) (lf 68727732084797) (lf 1135014320159031342)) (node (node (lf 129205167038635) (lf 9298239979323086733370) (lf 129205167038635) (lf 129205167038635)) (node (lf 51133398294557) (lf 76973062160396) (lf 51133398294557) (lf 51133398294557)) (lf 3318163) (lf 6420223621556246741008)) (node (node (lf 66524816023607) (lf 105012756152332) (lf 66524816023607) (lf 66524816023607)) (node (lf 16040911047) (lf 118753161871416) (lf 16040911047) (lf 16040911047)) (lf 3424599) (lf 819749693805658140))))))
set_option maxRecDepth 524288 in
private def p21875 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb122cac5d30b2917462e985d08b8b174c2e240e78c3e039a2c6c61f0b1917d630f85f48b8f187c305400b8b8e002a2d8c5c70b6116162e385848b73171c2dc457d8c2615f2320c6430c8117ce32185f28bcb190c2f243e98cb20fa22ffc6590bfd178e32c85e28c97199c33246098cce1822313c6710c4d160633885808c0f19c430345fb8ce217ea2f7c6710bdd170633885c08b7719c42dd463d8c7a192a308c63d0c21183e328860e8bd319442f445af8ca216ba2d6c6610b5915d632f85748a5719dc295466f8cf614aa316c6730a5518ae33c852a8c5319d429546278cde14aa1f4c62d07d10f0e31383c28c4b18941e145998c560f0a2cbc6290785039e2cb80e68b2b166407345918b2a039a2c0c59101cd002e2c0800a8afb15f400545758aea002a105c22d04150836116820c86bf0e6c1af4319873a0c6218ec39d06390c6e1ce831a863f0e7418f42c3873e0b0a163c39f058d0a76128829c85430944150429b84a20a6a176c25305d90ebe1cc83ae87570e641d543ad87320eb26c2c10f1b0935660b18d589ae708d46b94d41874a35026a8c2351aa1340611c8d0087d70fac13141b5847206d2166c3a705990dae1d1836a8553096415441f7846e07da0fdc23703f5084611a8210841f08d410742f784b60bda178c25b05e109e612b8278866b0e9419a4333874a0cca198c3a5066107d611b81f483f308dc0fc427b84ae09ea13bc25704ed09ce12b827284eb095c13a42f584b60bd2196c3a506590cbe1d2832e848b08cc12243b987420ee21b9c3a306e50dbe1d1836e86db0e8c1b6437187460dc26c7c2571b1d341e1d28d06865708dc1954d97804e051a0dbc143029210040db45938b26039a301c61f0c0516f632c85bc9b2b118c23d4d9382ee083a6c8c0271b1a051a6c7c02f080e09ea6c6c07f00f6004a6c5c3cb025136261e8800f028d361e11b84ad014a07e26c2c3990aba0eba6c1c1d103a61f3a6c0c23900f234026accd591aff0f140944d7d820e08646bdc0c301a935e60658075020517f62aa839d1aea0b9430386090ce2199c30a85fd1af234ea2c4c0c3073a35d417286070c1219c433385890bfa03546bcc0df063935de084862101aa163e2e9858e9aeb031c27382e506bd35ce277821087670e641d94d7187fa10a26b7c45f08ba0f626b6c237014a07d26b5c109070a35a61cc85551a76131c6b3c6190caf196432b4d65873204241c283ae9ac726244c882e5132d35861f781289abf14bc29b851691e323c441e882f042e203a6a9c5610a3123c66a98901043223c26aec3d1001e0522109c235042516a62198045078605cc31585c70b51356e6ab8d59804605226abc4050802151a6aac177042107a609081e89aa7087411189749aa313bc1094d1d8ac23472179c25b05e5353e08880bc9713095c1fd827696e70ff40a242478466044c1234215846a08520dcc23903712dc65b98b71032a2e225b9c19d03222dca5f1c19b17c535360da8d4b88ce11941ec4d49823e01140ba4d479a8e31fc1438c669a8f0a341408c9a9a8b14dc29684da9a8715342884d41814e0cc269fc0191a7b0f9413045db8c26176a5b3c0e901e602f25accb5916ce0c0c5a14ceb880e33aa69dc347075d34e62b8811b049134de2b282489a6b15441214d33822e09222fcc3e30bf134c602481728b67197c2d94d2f838e07743d541f1845e07c2696c3ed025134ae1f68d29834604a2693c6170b17199c2c54d25814e02f2691c4eb09d20f62690c5cf0c3b187c30e4d1f846a13dc68ec45d0a8d188e1e186230895345602983d10025010e0218d149a3710c46114d199a322c8a021c04316460fbc68c44dd89de151a26cc4dd0a5e136268cc28d181915de283844a808715dc1f780429a2f111c1e186238c62197c3114d0f8862111a2bbc5770796004a685c4330332111a31ac27f1819179e2eb857b8ca218d22bbc025183209fc1f78c0c8087010c60643db8af6192c24b432b896e02b40fc40438086343c61140439a2a0f6c19585d50aee179c12683c500860044006827f183209dc15e829f086230c21edca4f14a2006400b8b7b16460134685432b986609341ed8261060630941958d1718310cae00883c905ea032c17983c5001a293c5288277065601f408180b516460a3468a4d1784fe34561f68c2e9a27179c32f85d49a23022c5914d0f878a004400683ed185e09fc60c82c904ed343623984469a17012c684c0b5015e040a683c4b7015a0cc2682c10901ce0ebc2c886710c29340e2f3865f0b05340623181b899ff013c0364cfd8846113626884d30a8d11260158148877711341dd844899f710c42254cf3847206da290c3a708d20b3228fc51f0a5a14822d1ccf30b4533e632f85e68bbf15dc2ef462f8cbe168a2fcc509089516fe0538102840b16fc10245b78af617e22bcc5790c5d169e2bd85b68b3b167433085b48aff15fc2d34cf7889633d62f38cf38cbe18c22f6c6610b3906ce11c81b28aff15fc2f6459b8cbe166a131c25504c533c630d85878c86161a055c0ab002533be054801299db028c009424984660922675c02f029133a62e086710cc52f8e0cf819317c5339e00783d10295339613f828d05122d2a671ccdf0e5a1a34670c1cd0ddd337e66f86fb03921a6266fc1cb03c21a1a66ec0270056040a66dc10f0485) (ReplayFast.packedGroup 6 0x78412489869cc7067c7114e618a8614cc23d4e5f80d636d272ec3a507460bc272dc02504e9210e1bc88429cb313e406682149caf10c44f8c3e513e139561cc8383091a19946b384c889b7159c26d44dd8ac21372729c01d02653946276836a9c47011c030429f808e10c414f4cf78a6e14bc28c45af896e388a2cfc047086233dc14f417d82fa032410741e78266079c2d7859e95cf155c121865d099129fe53f8a3a95bf28cc51d4acd801207aa554c433089519762e8865c92f725ec4be837b10612a6631e863694ff06a44eb4a25844e23ca4a8ca250c99207e11a8237046625444a98227103d29be0d18a32943710cc22349f184c2179c22349e5844225424f0c1a903c91256181849493b710cc2bb49d793b639444f889e513f6275c00b80151409275e4f0801913ad27c64f889e593ca286c4ed82b514dd28ae0df81d51285286e72982b514fd27c64f28e5313b639445158a7f13e22b7c50d808b033e0acc1558acd155210c402380610b0a18ec2bb8ae69457276c4fd8a6e93cb276c72889db1ca628ac54c89e513e12a6672989db14560a341408a989ca708dc4ed823902ca2dca504c28101162822537ca2b14de394414389e093cb09fc14689e4944f08d411b8239030e289c0c24e5182c6050a727c8550392216a4afc1fd12bd28de11a8239146b10f402b818c945708dc11c8a29880e00bc0a54a27879a00340a544358642009413c4049809210d41504a258bb609824edc235046639444ed8a33144a28a45138a2b041206444744a29945208f45154a33846a08e472749fb87de098a4edca2b146e394451485350a82276c51984d50982394a4edce5113f628d451480ff01de08cc696816913b6026411e808b0f2d394e11a823311e128d60d08a349ca328a47288123145608f451a853d0a6a08e41198a370a3214244a388a1038a056c3e9809313b539465158a29024608f47288e53145628a451b853d0a6a08dc2a08233146a1464284895b0402268c05c84d69ca728ac51b81230a7a14d41198a350a3214244504e5193f603fc077823313b60264045815b0f0934361ee8d0c9a9308242198d489c9f013c0c24e4d86420bca725c47f0929050e11b82390046050a724c22d09c6189a723c56f048d39162b3842108f5144e27185129c17004c6c68e0a9c87045405383b90a5e0cca720c4a10686131a71fc52f0a7e11ea292c0710c0217ec2f98615058e14947184e3d8226091271dc0cd09f20dba70ac54f1c2938e62b484d69c6f00e4009420b8186138c1054e35872a158c28e4e338aba38c608683b29c5b129405081f29bab045c716416f845205bc6ea4e2f8452088447748ad870e22b2716c56b049136866d083ae9c57326463e827f199538a66248c411c4f09fc62c4e25822e0912404c809123e0dec408480986f20e1c4044515888a145231acc2f0c6a3062711c0ad066910b625084c883e302840f8442b88560f142164e2180fe04f40dc4e1188d2384270fc4e10a25383670680d49c3b17cc30d4e1b815a0cca70cc0a70665385e0ef81d910cd38561d78d350a21384e6c681b886db096c12c836c9c23020c0dc41f1894a07c2153c2a701960dc26e6cdcd0be1383e6d580d69c1b16342e14e0b82f233ca704c22d0b0202740fc4e05826e06d40d9853f1c09381e15683729c0b03ec0fd4e03880e00bc13c4d6b810635aa700c40902d537fe01080129bfb34d41d74dfb8bfe18626fcc6090c2d37de2c685ce9bb3376c0bb824901d203b46ec4dad8a7236b26fac5fb0c2a0eca6f9c0a7066937c601180129bdf0fb42144dd3818608846e94d37822e34da6f6c5850c7537ae25785469bd315bc1244de78a6206e26f2c5cf0c3a0eca6f1c4ed072214726f0c0c30432035a6dbc2211b6d377e1c3854f05d537762b282469bb705dc2968531042a03d46d64dd99b5a375e29c82149bab030c6e9c4e3041916fe1d285be8b97192c2e54dd1881236526e7c5e50c3537362ff831e9b970d3c6924dc9836606e4232818a9b8f04541dc4dc582f610fa6e1ccef03f5370603982c69b7f13e41b94dbd867e36ee1338db9894a028418f4db781860e1c6bb4db5807e36ce08880989b6302940fc4daf80f236b60bb8cf29b57163c3364da98046051a6d3c4e106c1368e6d182c49b4b01e46794da3852a0aea6d0cd2701ad367e03c8d749b3b34841754d9b8186035a6ccc45304ce0b1a6c9c2670525360e01080409af3031427082e506bd35d62318cf29ad711a46794d6987f610a26aac3ed1ae135362db85d89a7b13841af4d3b81f602f269ac64b0c2d34c631386148b2f160430a4021803e0084081457d8afa165a697c0e70c5534762a78387075d34160dc8d0108ce109266dccff00da01ec0d9467b88c606d233cc5c50c4119de28883e30a2516261bf85888b53047c2d44675873234122fec4a10bf919ce1a38d688ce308e46a64667868e35aa332c5551a7515de1f185768cc308d46c9465f839e360a32cc3a31af119461cd8d748c8713ac68e461f84723552309c1df1a5d182e1158d348ba7093469e43b1886a34c20bac11f02e905ce08f817285d70e641d841f3845e07ca09ac11d026904c608e813082670474099429f84a20a7a0f5c12103d509b61158cda848708ac1214261849a0982127c24f04d9094e12982ea86c30e6c1b042c5873e)) (q (ReplayFast.packedGroup 6 0x3a962aa80089d333a640eb81c103a621ba74cce99113a06f443b4ea3805e051a750c2430cba1332672c4a31ab52d4e5af8ce516812d265a98b6b04fe2d2274fce9f0f1a06ec3da4e9f837e074443b4e9d805a0c9c13c4e9b933206f44a54a2b94561f3c0de87b49d33073c0dd8942979f2f3c32f878c9bc314e42988de09d2f0dd428b4e959d2a071c0ef87929d2b1df40e6885490b3043c42c42cb859600bc13b4e93869e3862748c2671b260c7c2fd85e09d0b3a144804e8f807e06ba744c03f09793a160e588d49d073a0c42e4dcf9b9e0eca741c26710c139ee2e882429cf304240044e1784ce0c7a6f8ce170f4537966f281cb03ba21526f2c85b038e23226f0c3950a2d34c6087834b10b134863cd81e111ed315e20a8864987303ec04c4bcd850e0a346364add9b0a348413648598aba379413644bd920207843d1444189ce34c20d7c1af039a072c3cb41af919207843c94117822e12f42208195033a067c2988247078e14e429f83ed0a3213546018b8717c238dc0278189035e2ef40a7885915ba04946f881ff1bc2221256ec125113921660ce819f170e091c0eb81d9088a2f343e980931cf1110608b8441097900261a58009076513fe09b81f6888314c412385390a7e0fb428c84d5088223fc494892709fe08f42848c3a89ff0fb4601820310b1110629884ff0a6214fc1f684d50882091c2848c3b047a2404092885b040236c446c4441848e110427fc12509fd11061f683ef0792110461c812515b930e6631850718be0adc5c382ad18a6011c62180191c46160c2c28cf90bba0a841d8835706060bd462b484183be1dba032c4a30999018e2518840800301940008062980300945c44bcf83aa074444e4bcd83ae076422281d30f2234cc45044ff90d213fc0ee8d3312052ede56e879703ba1df256ec1df03c2216a282cbcf02a22daa27fc86903be1e9225ec117176e0fb40928c39047a14c412385390a3212f40c88bf11cf62f340a78e84897b30e411e853f0a62135466c8add15c2113c47f89031202141427f84bd0c8214aa5f2c07903652f4630d86418c8211d25dbc3ed18c1045e08b8bb70a7214c428c8125081214fc29884d5032a0674239824717a2057444e88bf03fe13044428be5014a39ec0fd4bd1832a06740cf8473180e2ddc5e88e7b175a054c4608507056e3002632c7a117af07244694bb788e614c4204853f09aa249c239841510b30494432411790b2049463281910a7214c428c8247022e3a240ae8bb71cf62f5a08bc5310a7214640e9811698cb102429f853109aa091c6328c05098205740928df1917e075c44f4859824a102429f853109aa14e428c82471d1e21646f88bb71cff3a0c4324bb782a605745db4df1881214fc29884d51d1e14e428c83cb1cf608540648e7f02ba057c6f88b2890b338bc42c841103ba240242cc85b10d2086c42c4e8f98ca3014260815d10cd3a363fe81cb100139fe07482491cfd3a2e01282769d132304112889c9d0f11a47354e7b878e0f1473d411783ae07647428249022e1e44114876c9d0b228411487ec9d07103c4334e81851a2e5273fc8690fca089c42d4e7d83b623fa73dc1af028e00340c44e678a7214c428c4e2f901a38bc49445a9833216a272ac3d7002534be1bb8d2e9ab7152c72a45158a9a14522fec3410bf9050e0a18d5a9c8704247334d6786f6359a26ec23509b9352600c8260832f065c6a44d7986fe35e2332c3990cc901160cc80449c6b0d3c721420b8442082a6efc4ef1c69372e0848dde9a7f04546e543b1849a34fa08fc11f076109b62ae826c808b011421981729b9337240c24e1b896e386a72ac3471ca939e61f6816a9cef05dc72c4e75809e012c6794e7385d638741634e7182d234b2657ccaf19960d6465e4e6f87a20f2c2114e6d805a09d2735c3ff04ed39a6014810282670fcc0994e6786f60eba216c341085917de30785f69ccb01c4731c453058d046e08d8571077138de027818a8cb3044432c8e369cc315ac1234de1842603cc0fa4d67818a2b8a697c3390ca237e41d64aeb82120352571c10901ad2b460838de09583075c0f0879e885b15542164ab788fe07a2556c16300812a0e204847a94d301ac02049bd809e06223a0c50914c9079e0d481e68bd329a454b42ed898e195c31440099ace1332001c741155a2b8c21889bd150626cc5688e5d156e0d6417f85e915d611f4176800900060a8468985d28bd310c42fb85b70bd2176415080010ba526f61598e5d156e2bac5718741155a14ec29983a315a2145c18083590a0e26f2534c3a5074e396a1edc3db0bb11d063a08e5d156d276e0cc89da943f0f4c17b47418e820abc50f49b787420e8c42389bd06f627023a0cae313662b444db8741074629a428680d1108e0b9442649b3936e26ca2f3c5e70bf126de29d85330a3126ce1d083a3072d0c5e1d183a7062b015c21e82a885830c5c18a82c1057e34ba424c00d00d9210632b84cc8e830e841d283a30e8221045688849138a397455b835905fe2ab41558a8290932b441d283a306ee0e14424484185662a0c3a08e5d156e0bec56082b71cc202e408083a101e20e9c04c82e08e8321043a08a830566210656883a5074626cc1d089b506f621023a0c741055a2ab23a0c3a50e8214cc0788e61136e0adc5718a1f1a7e00642ee85851cc6) (q (ReplayFast.packedGroup 6 0x1384304862c8b63233c0e588f8884b0fdc212452b9206072c46b44cb91d2072c46344bd87ee108a1aec559091a0e0c37384cb0a4e11cc287431b919a072c47b41e381ca14c423682471d8d039678680e503c60d7423186e906350d7623180e51e1a078c08b86e91a9614c429f8927097a245412384ff11fe238c787810f06b912f60f18079022e118c07286e91e1a119c2a281111b6a00fc2df804d084616c21aec55d06820ecc781861883c7118c07287a1121a078c1ae853f097a38e21aec4bd08d2118c072890700e20e7c08b86e91a963c3429c8531089e14fc493824709fe23fc471822b03fe042c2ab84a30a56245419e80a11e060d742e68591048602fc1098e2e8a57045411583b9073e350470c82ef04ca247416385f30a56138473e46eb901a089c49446e78a96123426444bd81ca3c3419b846908c6241c038844f0a7e13fc1a784bc86bb08bc250839f0a72113c78185f10b2218a416280bf06ba0a5475e891c83c7039478685310a7e078c26b8f0d01ca078c2318469120e1e84038844f0a7e0cdc27f8351097b3c0447141e388c624843d0890d124e043429c85310a7e091c27f88ff11c607fc2518d5b0a3224a2072c0e503c614fc1a98e3883c7039416d81e30dce12f41a48d208dcf0394786846308ce11a408b844f0a7e108c0f18799097a103c27f8eb10b3a09cc37387970f3a07fc1338c1c8dcf07840388dcd11f116767498e8b1a7d133e0508e1683c734e4072cf0d022e322c07286e711fa2b040f1831b80f2119c2348db5007e3c5c139806719da004c09c803083c7118c233842300f21b9c78d40e59e1a1674072834506960cfc4878f17121103962ce8c8b1e1a045c0f1853f08d21bac072810f1d8218642ff807908ca119c29c8f170636236c25280a1099d236e08785390a62201c6da8059056e145c48c8227179d0c6e78983d91b7a1b8a072c46708d214fc78b8273021e3b0430a85ef0c3217fc2f180791c9e102427f88db0ffe237c6da8d9904ce2374072831b05220adc1c2830319491bae47a84ff1e2e236447c88011b7a04242fd86151d8113f61cb82ba83c7167403c855919163c34231846508ce045c29f842303c6043c76086190cae13f421786eb1d123c646da44fd884601e427e83d71e3736d401f8f1980ce16c60b58139002513f61ec84ff0db110be2078f0683c7167404385590732069c6458f0d029a113c29f81e3120216c4207863b09fe236411784a3100204247608bd10c32185432b8627098e10bc27e83e308951676234846305c107ae2ce81ea9e2f029c01f83511a9d0cb612d825706593c5637583d89e271b7c1ec4f118dce0f62787c2db12413c3608b81289e1717d46cc4f098a7e36c2783c1ff00c93c161c7836a9e07129405085390a7e17fc2674f019b9a245248bcf0112460cfc48b4f0186960d0c489490992260d144844c5780e23732291c40f18ad02ae0558332899f0c7417184868997133c29184ca9dff09947394df19be2249a77ec1c311993b7e76f886291ab1e8c0e488d49df73b740df89409df30b6447e4ed586863732727c5310a7e13523c9c2651d06029c1a88332822f322c08b84631daa053472782dd0f253b5608b82dd1916045c23181251da93bde10d84e31deb12342884ef3937a3bc60c480511b693bbe30e8d650ee93bb608487749cf3155473c4ecf9d9e0eb2775c05103113ba60398dcd814237326d5c4e1018a14446d580d49dcf089442c41bb9dd206ec7734ee99282073c43a4dfd9bfa144a773c1bd1135373613384a51b993b9677281cf03762512772c879037a227a771c2e30b5d3b8643389010386235276fc8d1038623f276ec7cd037a1eca76dc8d70392240a76cc55507653b5e7278ed50f271e4c0e781bb0f551e4e3cb81c30f253b56727877d0efe06f43c24e4f9c9e07440ed81c51191393e72781d5037e21ba769c0a106393b466bb82ea9d3f37c40e98e9e9d9f349c5714ecd917e07443f04ecb8a9e0e0c1d74dcd9b9a0b1a764c387044e2b72763ca2b035d3b161a882729b37042410e8d9a9d871ef40ea89589b3b15746ce826c9d8315641d94ebf8ab20eaa5e8c40f17a13af61c883709a8f03941634b539a8e2d4a756ca2b035e1e845ebcbd711fd37967568e991bca23fc0e188d297a30d2c5e84ebb83ae0704207894497a315645e883b29d732d7c2398b609d6f23f40e588d09a6b0fd412740ad815a07ea5cec2811739329e5d48d3517291e6647a81e10f31322e298824696d32da46458281194d3ad65f88b0d051a2fa2759c10d06960ecc678ccf10119394e1fa8e529d6323640f087948b7716ec0f94da38c3a17d41d583b306ea03846d14eaf820e089c3054ead9d3237944324e9580f236ca636c5311a65037606d8b6116a209f45a340db81b631b41428c8081b70a041458c9c81b3036406e80da9cfb0e544944d3584fe2e7228ac3871b9634d428a4bcf870e372c69380da90832f3c0e98840979f1db40ec87e4976f2f3c74a88650f420714469465f8cbe2edc4328e7d0f413a1e13b807f0365270e751802f1d0d25764e1898903fe2572755c1d703b21f1a754c1d703b21f42753c89d03fe221274fc78f03b222fa515ca2b03ae07640e087aa95ff3a7c593815315fd3a7e0af815117692f3e74f81d90382074c3bf465f979e197c0eb81d90f09) (ReplayFast.packedGroup 6 0x154c23487c508be119c08b84bd0b3a103c3e482730686099c2678c9b0c0217ec1da85e50ca63aac65082910616131a295c45f0a7e078c05f8531048e039451584ff133e3b0c3e78a2b08d2260c0388467089e14fc2ce8ed513211456111877888bf14c412380e5017e078c515846905c111766e684cf01c239ec30242cb8676262a0f9c9930692261a072c2db08ba045c05f81e301ca075c165876103e50b2e01f807908ce36d425e816b059614fc27f845f03e6170c3b487670e1e07fc773445f866e38641a5833f1399117605f80e503ae078c29882470a7e3a6c6d880bf03ae06f40f1894d125e07fc40d82231a61039629f8db108ba078c2988247022e03944a0872b03e5039622e81e30a62091c05f811708be039429581f3807e01e46da84bd1e3103962e48555007e117422f80791b6a01640f18531048e02fc08b844f097a05ac033812b0272004c39680e50e061aa411483870a2a128c0f945c988ba117c03c8db50b8714e429882b70a2d117e0f18531048e250c4a28815021217240f18531048e02fc08b844f1d7612f45e88195033a2f8222ec53f1b62069c2e48531048e078c05f81c1133e3a6c2aa83990462256473384a3134220ec2e18109070e25cc22e845e8b9310dc779445f8cca262222ec531048e113c30a862709c239644cb41e38a62091c05f846303c611742e48f0908be118c298824708c21e640ea81bd10ba1e9c3d687b109460d0c26785fb0ca637843dc86e70f5d1e662318461089e1e643d5892d127224f40388ed48f33118422781bf0f8a1eec3e480731da9117e22f84610a7e167222ec2df03c50bbe39887230e4e1c9435487130a9612341cf84a10f31078e2318531048e02fc29f82dd0b9236c42318531048e02fc467886105de075442e81e30f52085c69842ef817e14c41238463119e232422e845f022e0f640f1893108c624b4251822f10c21eac230893900e215541cc844f0a7e0d2c71888cb0c2a029c2f78627058e139c132893f05de0cd2467c4630a62091c05f8117037e06f476e87bb03c61f0425184610f8a01cc22f845d0d1a0f642aa83990462113c29f834b1dd21f2405387c71dde18ac27387cb05de1dd419a8109070a3bfa465c7ab127224b462b893c91931bbc0ea868690c31ecc0ea8efa90bb07540ff87a690ab03cc0fc4793851a2bda2e1c38702de1e4c2e1819f0b1a366a3c9c22902de33a42894641801a09da2e4c5c90f6e07544a245c9837e06f43e844418732110472145b197c62dc228ac4450ab208a46e585150c36130432041f382120bac30c86170b7a162c0f980e315c514ae39781d70ecd074e0e9872d039e1b420e9c1d303ae1b12072c73103ae1da2069ce9f1d9902fe05f80d301ca108472740e5817e039473085b101ca02fc73080d308c23b5c22f82df1dbe0444227853f068a361c2e4852b014e0d4470c865d9d1602f22e4c44f0a7e216c42a885d0f26043c2ae865c8a5714ac2e489110386043c2ae84a511960ecc6fd84ce81a702fc06980e50a6214fc4698e611bca2f5c3d0886112420d4c26b48619e2e245473088ff089e043c19f855d0cce0b4c483466784ce19761d98e1d1b8114ae47c88610386233a05fc0bf05b214aa2e4c8c911ea23e477488d88a5702fc06980e51a722f5c16d87a0817f1974645852b1246243c1a280e51dc2132c40789010aba043c01f853f070a359430b858b1b6202fa295cc8b0cba14ac1a4865d1916039408b866711fa202c29f845d08be3c446d888e103fe128c2ab8461120a0e7c46882310a72113c08381e311da086412185cd0b923c0c313891309ce236c48d46678cba322c29580e5022e237c33381ff021e1554072853f1b621ffc46b8911070a359401f86170b1602fe05f847702d5199e32e8c8b0cce14aa479c2dd1dad199e08b80e511be043c29c85311e12199c28c88f2922323140e188569213102478348f390220e1456e821903c623ca46fc53f08be117436e83d91b62236425188c908c223d403982310aaa0e64227880102120e146b286190c2a3c0c31381e311f223a405384e711f60bbc77f833491b70bbc24348d7918a07243ca452b81ca242c1a588f70a7e36c446e81ff11ee14e429888050a5624440f188eb04323a5c56e465d81a603942988927124224341238de517ae1e84406803f0a62091c47f810f068e155429f8d65070a186430b86570b1636c447180bf1c023c1a305c107044e182c32e86e6919b072436b45b18b62217a463cedb0f49078e22e853903c502a60fc81f70152051a333c52b1ab6128c46c8ec90ffd16c677e88f68a5723dc764880483c7078c10880c90311132e46a890086bb07243fe431b81d209220f1c5390425034e0f182db0a620c6c29c8518817f04442a285390a8614c46ab814b004e028c6da810300b202fc069431b81ca235c18d8eb703c611b46f2853f0a560e0c1ae8f170b620cec75f86190bfe36c44668dbd05a6231a1aec0e511ae0c6c2958e851d1a03940f188d708da3794747848d068e0e0c2ac83990222151429c85430a62113c29f8d650c32185430b86570c960d746d888cd045e128c0ff86670f32189c20484cb09c205ac47d8d570296033466e48d798da078a463c8c711e9233646281cb11b1231e0e588ca8f3b10dc4de47999c92138c110862d8cc614422f9c39d1af2)))) (q (q (ReplayFast.packedGroup 6 0x8cc0d780f91c8a31920ccc9d7046e08cc46c810183de291207cc237047223540ff88d681e308e411988f31bc9019622d8ee880130d2c2aa8415040204b403280090ca6037c2dd400393f629f40788003074e17a44f740f193f629f407c80f1154e0c5c1578a4114322b541f283b1033210cc2eb857b08961d0456d40f9952e2b6a078c0f113f629f456d8a6507ce2a5c56a8431033a179c13040f193f629f42a1853b020214cc07880f9002e00644f78a191ce2024c12481a3155a2b6c5328213148233cc5188a970352205a00ec11d003917a613f85e8952f0c0c72e8ab4874f0e941d3828d0502000c7078a96993f327c1818c928adf15bc23d4ec39386020c74d4ebf86fa19426d0c1091b41383e1fd8272935b0e4c4d640cb8196004a3eace0f0a21172e28885cb0fa93af60ff860a9d77033427c82129c9b157c26b4df79bee090a6dfc0cd1b7d13d61c9836a89e313c427a83d894270fe425783d8941f0c2c55f4435941e393450589d9079e10d45094eb185363ac42fb429d873e0e6c14e4e4d941e282c7268a128bef0e6c1cc8eba84a70e6c1ce847d04a50e2e1cd839d08fa0c041c585f704a50e2e1cd83990a0e0c041c54d4d87360e74181847d1a9a174a75dc507071535366a6825285370e7c1cd843105350a76023829c9d6f05a46f94eb199f218320f4c48103d100e601c8d4e854310c41504eab86a23a326cec10f1b392ab60118aac9d5308dc25685469d3700bc74d4ea7883a10641ec4ea58956135266eccdd02953a8e5c78b9704fe2e8a74dc40704ed38362598332962f118c6808e9b03692c561e683c708512c4e58b8b1504fa2c4a6e9c0c31c1a374a750c00d00f605246804483890a120c2a34e9f895e151c24283349d3701ec0c54e978a9633a62718dd319d21442528c4e106fa143a4bec22712f9293e5288a4f02053a4e25484a707b115c66128c330606303208cc1190ae20922681ce231a060a7a747c4ad09fd38c62ac8e3080030eec6f680009d1b12ac1994e899cfa21dc3c681c911393a16201854691a323446104e7d9cfa07840e5877e9cfb21bc0e687849cf7380c0dc84690b9139662b48353077133560098d8d004606e2663c89f0f1e078445f4359996e33541ac8cc69c5f180c2fa84bc9c2f156c2ab87e103aa249a70ac33b0e95380625083431c2d37f61e780289be700940204de18a7214b423d4dcf883a10646914dcd8836107c6914bcf87f6109a3f5c21b0fd525ae419896b04422612428c7ed11420884444482b843621423dec82b0f7922d645a88bd07021fd22bec3850af9252e4a58bce977b053c0ae8bbc9b8321e40e5889e8bfb0ddc2fe47ad8aa61eb2274c4e91aa535ce22d8dc09a8f12c46d840ad896e02b24e1c4071d450b061cf82c0880310044e14d35829e05745e449338ea61d6c17287488c1f183c2eb4817926624ec10c88169293070c0ee8948910307fc440495792ae25960fe820312c934864c78343133534666178cf182a62eca5f1c4010289252e5f181c303ba252a66bcd19185d2f3e5e7889a97af2f5c44e4cd387ee0fb421345fb90b6219c0ff8856884b0fb421245e58bf61792664cc0316320a345fd4957933608044ab4ca99136220c0ff88ba9933043c08487ec991f0a341408ca891d725c447f47f391ee201410c88ea8afb0ddc3f9401d803a15f2645c871112a072c4544c798406080446c4c6d8c7a315e23e84969873393c0724be39332071c4a04bd7911a08643fb4bcf9172072c43a4b7196e22f3c39681c70ddd2f3e0ee81c30df52dc636886bd03961b125adcdf306a92bae75388be88bb11741a1834b115d05665d98c2f02b22c8a571cced01792b0617d830916b526764ce8c81191e0bf463c499d933a0bec1848cc8933b334c1818cbe930f11f4248498198c20a346224437886e11aa430c10910c125c64b8880d042e20b24bec0c506f62baa4b8c223043223ba4b0c4a1063120ae4b0821b044e20aa4b0c97d0432213a49fc1771ae5214e27080c507020d7a33ccdcb0cf2374a417c8530436089c417485390a608644c0492f8ee61f4a48dc281171d2466246834707063852489c3350e4d244600e81348ee71dcc3ba82210f81241e34b86f903921caa3b9c21b044e1dca476ccd3076a335a46fc10f0765234e67882ea91a32cac1408c1490ab215410947a9894607fc3d448cf803a34d2465c10d1d49232646488cf03c2232a464c8c90fb9233e4cc81c91295232e0e6894091931ecc0e587cc90c3030c767485d870e37f23edcdcf05251f562ab82428f7b20e44b88221133909ee1ff827a8f5b15542ab89988f53155c75047a780ee00c23cccc3108e630ba332c4a109462582302cc7d16ba0a0464c40db81b62d82300cbcb03522fba2fdc5fb05120a3c59645fb98860a2c59c45e598b231041468b348b930ffc13945c381d630e2165c9a1107608844b940ab865a02aa0f9c1f306860b2a2cecc8919aa09fc652452b881e2d9428acca105023212267c04d0096040a014c02904ed12f625082671a8e0c7a22fc4151139039608b80e50251117645d833f1165078e029810281cb078c05f84bd03ae03940ea87e10a7e14c41238a2b09fe1ef425181ff0aae11a43ea845f08ce113c28a859d0fb60d0c22e44bd81ca14c412380bf0a563aa429f81e3145613fc0ec87bb0946) (q (ReplayFast.packedGroup 6 0x63c03640c184aa095c6518281190d016e1ba868d056e1b140458abd05b21cac553868d021a29fc39186a9158618642f18375056e1b1402e805b03a2063c23680710cfa069c125825704b62b340a68e4503ca1cbc2d58555133a365420482931b2609ac39385750b5e0304381822f013e19d24ceccf90e5e1cac553825504ae096412d852f0ac21cc4392839716b612341ab899d054232ca566c72b154e2af400783cb04aa0f4412b825b00822b34214847b16a62b562978b5a959b2a9c53f872304b6159c6ca84091b262b26198872695870dd41d68aa7868a1c92362c1d114fe1c8c3468abd05b21cac0868071001e095412b81230d8a010401b8af5011a2bcc2c3827d0c360eb20e8c6a914fe1c8c3468abd05b21cac08680710022095412b825904b61b74036805f03a2391439785551d660bac30b858b1b361c4c6df87291ace06745ce8b9483a31a340e886c495232a445534abd8e5a1a340ec86dd15222a8255ace510e512a9e39681d90dba2a8609186c4952f045472c4a918e5a077c34645138442144a27ac25904b613b427a4a7f88d229fa544c71309c236fc3944a8584ce36f419f852494ff095c12c8083059929f612a825b181e309c1818c3694e729cc0ed81c30d0d29ce34181c90d79299612a825b14b1298612b825908c20b3252cccbb18fa0c0c6664a4f84b60cc2525c25b068a0d2419d876306621d42523c25504ae32145a18a45850e31a2466c8cd0d0a06f434348cd83aa2332520c25704b2113c22982cd0e6518b612b825900de01c4316452181061482383c7070b5e1d0a316c7330a421bca080c3c5079e1064080448589c235e42a5848d0c0e18b217bc48505ed28fe1a58ec8947720040ed876e946f28dc45d8349114d28de1a58345115528ce10d891894330b4474d48b5911222846db87ec81c32864070457d8afa22d250cc0251be601e450c8e111cd606e250cc239004a37cc03c8e7b022216fc12b8e9b1ad6014c00943678a8e0d9c4a1494b9c8e3b5a4a1c48305e9038601280e1008121de51a82ba8cb321d40e4889a8bc30724436400989460022070c2d301c1117e1c28da081c30b7443b8a190066099422f82db0cb238f44a587ad14620d2c20a80e1052617842f78a33128635cc4c14a33838e398c49c494b933e071c4a246599c7a252a22fc02504ee100c72d82dd10ee2864019826504ae117c05c8233014e19641e782f51a81117e4378a371126117c6b985f10bc60a4c1a58a1a90ef0b6c11d8a190066099416e894b021e15745198a3706960ecc3ed8615081e17bc43b8d7305a6228a51bcdc1117d28ce2ae810f03ba070c4a68a31869610543ed4a1994320b4c6004a1b85b6252a50cca1905a6396a50cc35109b128464378d73112527be4f78de4940b3b243b649ef8cbe039449540d381a637c24ccc2230ef526263f181db134125fe0ee87c6905b076c4cc41cf8fa21e3c0e787a2905714b424342cb859620ac416822712fd20ae10c882a8b47286c2d1811e9293331c4a481df03ba1f424a4c7e103b6267a3ebc7d71152076c4c443a783be078444a417398160bf460a4133874e2e7c1818ba6800b06540d48433026600140b9493b929224ec0e389888f5f1ebc0e281c30f8d1ebe49d81db0f5d1ed630987b5038a070c3e747b58f6a076c4a149e187ce0f8461d49698f0a07fc3c04883913607fc4414209834626f20bac209159a05d24a9c9c319d635ac1958d8e925701e40dc4331814e12ac1a8833091e701c419f8d991c3a38c2160c231058235ca473c10d1db1235e2b08d9488bf103c22f4449814a11222d2c17f09ee08521f8c15308e6067c1f983dd07e206a42d285ed0af216b4098841703fe278246ac2c91d35231620e8e92904b05245b9802719e5207e09b81b88a3712b40fb450b8186088406b42b985721e440f088a0857307740ef87d2832f291c0cb80f113ae03f429e80ff0a6a03bc07b82370a8208cc5308ac9149e135c0f7850b057228445618519034214244b488e712b6080c09188868a17275c07780f701fa03fc52781ef0a6a2b24530853d046a08dc1198abd0a36142c40bc95b12a60864412465d861635220cbcac3032e2b221f8c1a90089065e52389d701fa14f407f853501de03dc28c8a61032e28445378a3f0412293c0f7881e832f29842848a4707ca06841f88aa1146e28fc55485a3032d0fc653081a10a12291c23f83e5049a275c08e80fd01de10c42cf8623057a0fc41fa865d15211d066fa8dbc8bd30e946f5450f879e0f24214448b8916110c28745e781e6084a1b0c2eb1bf20d822ddc4f30425078e0c2805103c507a604d81e88a8712344ad43a785f60c245d0431787c20f9c6684251993e319a0ccce1b138602b2097c2390ada118c2a3412d8842136a080cd6f08f503c64eb8235046e08e40788a3b14fe291452c8209125607bc52540f985923002078c0f1150a14f429a823901f2040452c8a890a321424091887a8203275c0a78a4a81f3275c11b823301f207140e181c7025a256416e87ba81f3291407c80f114b208e411a8a3514e62a142188251031e275c08e853d0a6a08dc544851908fe14243118123025e221a07cca8507c62a22078ca8501e2067c0ca8adf140903c607880f91496275c11b82390202231207cca4b033203e407f8a7f146636d207cc5450472) (ReplayFast.packedGroup 6 0xe961f084730b4506a60f683cb04aa2e3c6948c81188211cc0d48d8900b608f460641a984aa2f9c5e0815303521b4433d86bc83db036c008825502d2058c1d28b8f18fe30345e084e500da09540d18c4103da32045f3823d08e606a402d86fa89cb024c06d43a581b605a412a82570c6a0e947138c48891f036c00783cb07a20104235c2dd084d102e12a825704b6094413f8cbd060633421f4c2550976130463f81ed1cdd0e9611e835b9c7a002a187c1e1039a016c36b41ed84aa0c3c62040db81b6095464081ed033a31020f6c25504b2036c638835b04ae2d4c1e88c8108620f2c211846d03da096c6398c67049605945e0811d07ea320c23e83e31a2d0d6e12a80db181a0cbc62041ed84aa036c5a081ed02b630320f6c25504ae036c63383cb07a22d4c213842905a2079417740db84aa095c12c825b03da0a0400b8c9106b611b406d8c49033a094472b435b83da0a0412b825516a639bc60c8c49065f08f4162ce61001507b60f6825704aa2d4c5a5832f029a0594162432f87960f442138b23166a0c3e723823d00150bbe36582670d8d0b16582809f0b42095c12a85a704b62d5c0f48b1283db07b412b825516a60b1412b82ef05022fe460c81ef17890bbe12a825716262c8c0f78b04858b003c1e8816502910a660fb81f50a6e179a096c4ad02590a5e2b48dc684d7308c11e8c5084bf1154229873d14fe1bf20e9c25504b2096c63883031959037e11e8c5a818314dc29684d6813f0fd4488408d8e2216bc3ab4073845e08c4376405d9bba002e02d83cb07aa092c12a83d104ae096c33e86ef0462037c398800b03a61cac1cc8aa70d520424046818f00e62b2416984f500ba0b7403587230e521cb4235837b0ab23b0473986670cea368c30a82690e4e02742f783a5065e0cd4162849b0a6e150425582970c5633f439784e506b62f442078c7707ca188a046c6dd00b61bbc00582dd03821cb202ec0df0e6213d439480c50d51002e02d8ce300b61bbc346806f01be1cc4118867d0496095c12d846d0ac22b2439282ef06ea0e4c1ca86a90e521cac08280c507360c3c16887231586186430a861b0c3a17bc2c08587058e0b1404e826904d6099c14c82970e4e0e942d783350e06126c29b853f0182027c39785550c5613941ad808d00be0174005863b0b320eec205848f04be0fa2046c25504b602341408b8c861f0adc177c72501be1cc4564805b0dde1a34037823104ae096c2d682d90e521cac168839b021a0ddc3918aa70d520eb406286150bde16046af82c7013a099c48941d1861e0d7a06fc6a915ea1cac06f81050c09037e06f8a4f0e5e152c5448ac900b61bbc11881d115ea1cac314866f018601cc12c825b0b2a2e9c39380a10e060bbc394838f06d614dc6d842ef80b61bbc1188a4f0e5e07442a58a8915922bd439586290cde037c06180730b2a1c4c5d3820709f60e04177471395ea0b3c3954629873e2e7a06fcaf50e56037c39382c1814e2b6a06fc2c101be2e84527872f0a962b2402d86ef04622a240e8825b04b21c4c6df8729073618a42ff8e0085832e84544825b04b21c4c6df872907020314527872f0a96074402d86ef04622b241cd862b0b8e0d7c6d385f50cde2bd439580730b2a2e9c1608726974f027456d4ba195ea1cac5cfc2cf0e452a2612c825b09c62a2257acac9149e1cbc2a581d100b61bbc118825904b60e640848387154e0ebc30a861d0c5639245444ac980b61bbc22a845b0e5a0b44391407380b61bbc03780730d1a0b4c3914a4f83a61cac1c381090a9e096412d8725159236fc38980c30442293c39383391aee0eba564c72503a61cac12d872915921b161c381090a9e0ce46bc8df9075d074e16c872d03a6181616d868c83a7338402dc1d300b6389439886050e261aa406186c515ea1cb42a682db0e5604241c38ed08c0b074c02d8e250e622bd4396854d04b609646df87290d520e0436286050dba111470f866b0c3a0b6c6e5872a8c0b181402d46c580b6074c71287310d52088411487130dba18166d781770a7208420e9c05b1a6e016c16d81d287230e442d641d38e4a074c39586a9070a2e7c02d80790d8a1cac12a825704b6024c15b8aa70c0a14746af855f16b5074e5cf86dd00b601e416e8db503a52e7e354872b0212016c03c825504ae096412d8b9d0e2601ac15d837515860e4c30a87290e4a181c32881230e4e399c2d78d5d03712e767338dae95eb0b7402d4adf84ae096c1cc839d073e1ce439a834f06592b6e12b825b069e0cba36dc25904b6031406186e51b7e1b6a566c6c11b7e1b3255ec70d0b5e1d4255ac6890b5e1a4a550c55506960eaa548c25504ae096c6508c6b05fe325a4cec99d0ec615643b3499d8aa615543b0405b9c7a016a469c6a50b5e1aba362c01107aa14e4277818b19e516b612c825b1ca116ae6db8dca8b2f165c1c483870e8d165e35683830d6515d60bb81a480b71a3402d846315210cb6053832e83cb12ac19641d184ae096c25184a10e0616bc39340c19d5212ac3818727067202842cb83ac80b72af4236868d14fe1c8c03881a704aa096416c872b021a016c15d805903a21b7435480c10e62153c1c388d3006e2a82060caa704b2096c27d80c106f62ad2060c10d00e20eb430d8587011a00dc06081e5077616b431941d184b2095402d82bb0022))) (q (ReplayFast.packedGroup 6 0xa5a031c25f04ae096c03187490ec21d6c2fe83770ea616bc387805d01be07fc56e82190d69018e031805d03ae077437281230d99018e4ce822d04be037c12b825b0736139c03183410e8e102c315860300de1ce4220870d0b5e1d44172826712c111061cd899d0816097c1a086270ca6037c170842f0b3102761728ed280df0b4c34b8a7f039a1be2031c99d04be037c037809d05a6110422984550e661bc42fe837700b60ba40ff8d850c3211c40314441933a097c12b825b09ca11042cac4a109461c1a220c22d01be110435644e5933a139c1cd822d01be0ddc1d586150c4e126c189c0df04ae096c5ad80608623189c272409d89ce0e6c116825f0d2217f41bb82970946027431386151541027622984550d1e29fc343406f818e139c1cd822d04be037c0868e310c2a01bc2508d2f013901be037825e813b189c229845506221cca037c39b0626037c71886210c2a043412b825b0b4e179c313849b066a02742ca806f00e216d22f3c45308aa16d61748a7f03a5169e06f8e310c32195c217805c81cf095c12d84a10946039a12fc6010dfa169c3b183990c0a18542f3899d0ece097c30485b50c4e126c06f825704b607042f646018bce1d9c02d81d70b4e1d8c1cc86050c2a179c4ce876704be18242da86270936037c12b825b0bd916d62f387670c36016c2da861b00b618043ae84e70e3e13843b585e70ece0f5c1e583d507a2075c5ce8f148c37179c3b386fd0c36072c005461b8dfa18043ae84e10ed6179c3b381cd1a6e1a6a304c22b0462016c37e46058b4e1d8c3a586010eba0ddc2f3899d01be0eaa300c6b70e96169c3b184f50ed6096c12c8dbf0e3e138c11685e70ece097c4ce839901be095c0848d650442185442e8627088a126c2f6cb5b0039179e1eb83cb07aa0f4416e869b1c8e002c0ea8f150d36076c09186d28bbb126c5ad45a785b2169a2dac1e10d35169e3a58e6f0b6a1dac2d3875d0d6e0e241c785b981be095412d8a6501722d64523828d05022a422dac3910eba169e16785a70e7916b65a18b4d04fe2d922d3c74b01be095c12d82c10eaa099c1728c93076a32541bf86b68b47105410088ca8b43155472145999a6e002a046c25704b61284046459384b2096c3138e4909c2123a2c3c54905a21a3a0dec587037a075c37d45878dd2072c36b458380b6002c37f8e470ab707343b4454988b6199a272c615075510b62518708878729fc16b8b708683095c12d84a109462af218bc2211af50ba612b825b0e0a16bc39a429784ae096c55a41e98aaa037c12b825b099210b4046c4a301190796207870e83a7095c12d86ed0b5e1bd20e8c25704b6128425188d28237037c03040e78e9e16bc38540df83a6037c19b80e703a20a5c3a3833b023507460e8811a81bf046c19c83a901bd046e3a186af01ce0cdc12c825b068a1d4408d81150772002c72c85490a5a158c083875506d61d5c3a78227071212346d541d1868638520b9c1e90df104760b9830905f630aa073c0e7066e0744174811d03c90ba619c83410e9507963a183470ea9074607383a9066e079419f82e881cf160c18b858707860dd41ca838f0e9a1d1427080c506861d2c73084e505b60b64167800b03a21a443a487330456041c2ad80e6862f0c5c1e1458786760f0e19b811d0785160e525874689cb089c1624495845608c402d86f8891f1d646df871a8817114c22a873914fe1be21f4c1e1039a016c0058e610df9039e038845301cd0f0e16c875305b60e96349831383c20734189431786761ab2189c05b0de90c4653f86f285d3292c3a142e789de07b62af851883d3072c3b041d184ae096c1888313188d039e1cd80e70b2618ac30481d083a70cdc08e41318e3236fc3a740d5820e031406a411d84ae096c19640df867e1d1a04fc3e708fe07a42dc864f092901860e981ed00c2037c08e813080c307b40e9806101b600740c78e71062e362c0b1825704b632f464d8bc907ea027a0f6cbf503a600740c7801107aa06740c8823d00b606245f741d381b600740c78e7104aa095c31a417180b61bca098c0db003a063c6c58163177206745e5411d80c20f841f9809f83de027a06fc01d04b631540ce8cbe813f047400e818f1b16053400883d50496095c24081e90b6a169c2f683c3013e04c40b881a703122faa030c01d04aa31040ce8c80803b095400e8c83003a0954620825b18e611f412c8c7119020e9427284310bf218dc31e849107d2303200ec259003a314400e82591966007406f801903a60f9c13083e7003a074c12d8259195a176431e8c570a1232c200ec01d07ca07b200ec0df01b607b4247816902c6007403086390bb6102c6a440619a1e048c187401d8862037c02380190496095c12d80611a06160c2c28cf90bba18ec1508d491a1a32f464d8bc905ce0ba4134801c891f037c023801901b6003c1e583d10082021c03085850bba18ec6a48d0f08da109c20541ed84ae327406d827f199e05a424740df83da003c06d80df14d2362a272cc810a1231021d2c3e707c63202135cc6d0c6d06a60fe86ec81bf037c5d181ed091d037e12a825708123a8c0d483cb03da34a413580db074a139436884730c02037c02d86bc89cb057467843a58126391c33d8a73001509ae1e58d2904b236240d3805b04d6037c1d28bd5047a2f7206fc0df1861) (q (ReplayFast.packedGroup 6 0x144411686630c4e1284216413182de018c133825904b604c2116c1e501be046412f848d041a035c0b781e9057e152c1cf85110cc60234313420d958e0ed456b41e981be095412b825b04a20ed465241e58232097c246854b00e605bc1cf806301be096412d871b092a0d046df875909c2144433486630cae164c373845b0df2016c0ff82030e1a1b3c0b8c1371ad903a608d80e900e605c400582270d6505c612d825702262b5412440e98236046412f848d076a095412b82d91cde1672039c25704b601cc2d783a906aa046a046c49b1b6101ce06f825f023207941c180e90c32195c0318073011a1c02039c0df04be04640f2838301d2186432b8073011b128c0b886e680e7096c12c8dbf01be097c08c81e5070603a430b864b011a155438584e10a2201cc02d82270d4901ce12f855503ca046406f838301d2138408d861d075205bc1cf825704b601cc376845b0bba18aa0f2c08d04be037c08c825b04b2018c3908dbf0ebe0ddc07486190cae07a41d4825702e21c442d781e482e307fc1ad408d84be0464246825b04b2018c3908dbf0ebe0ddc1d4825702e20b7434e81e50b5e1c4404684c1072e29f20f2c16f0232037c12a825704b61d5c1aa826704a1023604688cb03fe160a0b8c0df04be046412d825900c61c846df875f06ee03a430a85ef0c32195c2ff8555075205bc15e82570ed20b8422984bd0eae0c4c2d7852f1a661c44217800a82df046412f816f091a083439f416f82de05c453f81e50df20b4c1688697039a1d820f2c17103ca083653f86ff05a60b442ad869c83cb037c12f8119070603a430c86570aaa05c40b7811b02320b4412f80df04ae096412d8b5b06aa126c297853f0b5e131c37382cd03ca07fc0768249001505c60b7811900c6097c06f825904b61cfc38a87390a9636fc1cc838301d21cdc30c86150c2e187427085ff0cae181c3258a5102e20ba4250820785ca064e18e80e31a7905c62a580df045e128c263862b0dce11bc0ff81d30e7505be08c806304be037c12c825b05b20b3c39d8e6f0e7e1c54207848d1b7e334439b83b506b1046608c82070e65046608c82d905b61d2434881e1039a05c208cc6ad04b6096403187171b7e1d141cd825f0e9a152c06f874706f203a430a84e1032605bc31386170b1604620b7c22b046205c208cc25b04b2018c38b8dbf0e8a116c379897d00b503a62aa83aa81af037c12c8cb5076a32ca037c4a303fe1322031c06300de34e400582db0d02078416c86b480c701bc12f80630d661ab41ad84e3021e28ca031c06f00c61ae2037c06f00c60834005825f02321d9408480df0aaa08b43a680d7075e185431085d102de137c12c825b09ce1d7c1b980e90489083612f806300de04643b2810901be1554116874d01ae0ebc30b858b1af905be2e0855507320234061822d0c4e05bc37f805b043209b40ff820d04061c440b68e050da905be22d84550e7e0b443b4411984be018c037824b0232154c0b7424b84b2096c26f84e71e0a1d7a08cc06300de0464167873e8233018c037811902df0b643b4411980c601bc08c82db0d3904661cf825f00c601bc046822d08a618ac2fa8071058236643ab40d7811a037c12b825904b60dd41bf83850ebe1d941b6836b059e0b64079853709be1cfc3b48335073e114c2a987571c5e18aa037c22d04be095c12c825b09c6152c03783750b2e0e041c482db05b21d140c986910e920db41b582cf01e603d429b87330c5a290419a839f0c563c2c3a1406f80de035c0848107020a1d1c00581190d21035e14b8adf00de1ccc0c9825f0a96035c379831108a6115c22c816f00de1d2402d867f0442097c2a584e301be092c310866d075e144433b85130e8e122431282df0af61a440ea84468623152c271822d0cde05be2c7831681af088427180c3045a037c12a825908b619bc315858f0b8a187406b816f075e016400e8747076a0aea14bc06f040f29fc16982d10de61a440e6874880df138c12f854b04421234288866b0b1a35f41ad406389ea018c16d82d900de1a443a481e100b901be031806f040e0e5416c837f1cde16e2103c20700c6097c1ca82d91cde0a5c35686b50d5e103c1338a90852f0b04031420780c6081c16786aa840f01bc031825f01be095412b825904b6081c399837f072a0b6439d8e6f081e14ac05c8cae840f0b3c03141d185ca1cd20c9c25f04ae096c2ca406f84be01bc3ad874500c60e541678e6f0e6e103c548826705821d3a037c2d900c7097c06f80630ac201bc3ac85550326007416e8695021a0ecc30c865703a2074e723800a83a3097c3ac855501be095c12d8b5b06aa14fc2d7847b12121c2a0c9c19305ba1a520c9c1d500b606fc37b406f80c6081c007801105a20b74037805b00160214119811b019e0d5408985be80df01bc16e86970ac2097c06f825704b6042c35981d5043200741aa8b5b0b5e14fc3868a830f5101be03780df04be1ab42d086170b1618542e0837b018e139c02e821915a22b74106820303261b2409186e080df0ddc12f85fd0aaa0b44273839b0ac208b406f825704b601bc0e886ab0d5e16bc35281d300b61a8c22d831083a715546c286190c2a195c3138f07089e2a0a037c37704be037c2d086170b1601bc6be805a80df0ddc06f825f0bfa3774005821915ba07fc16e81d30392) (ReplayFast.packedGroup 6 0x3c0f081dd02461a0a005c00f00be0774118800a80bf0184074805f01b6003c0e582d30de1036e07180df10b2048c34f8ec904321b545ce86c080bf08ec02f803301b601ac74a40db801e11b40918b7080bf003c0e5823b08da038c030825704b6017c5b88331007e2c7413386f480bf01ac74a80df00ba02e400e405d801e01840eb80e9001e07040ec81d700b61a1a008c2871811003e06d8123001e017437481bd00ba1ba407182570232046c008869900da1ad402f8b7d04fe2de202ec0610232159c723805d001506f6071806101be375416d800b1dce1d8202ec2dd1b2a2332007c1bd023201840e880df001e1bfc3b487110ace074c752873f00ca1d5a007c05d01b604640e8800f07a206f40a588cd007e05aa0e9c2d714c203b46f488cd001506f608d811900c2036c07184bb04b606f40e98c2913c230ec4c381a7029a038c323859b1ca62ed40b181e9164d074e0de827f023506f608d811900c2036c0a680e30976095c12d8c1d182e0f84610847d092219242bc828d163a105c12b80e307e6058c5d841ab8ace365208dc0e304aa095c60481191822046c14380b91635046603080db08421d2412a806101b6038c12d81191816095c604811b182a29340e884210e1e08bc06f800f00220f541e8825906020cc41a9875312661d8435a80a104ce36fc084873b0e3a0eb453f80c30c2a1bec0a5818d0b022ebc0d58bd28233046c08c80b901c6095412b88d1060606f208cc06101b610843a440db83a6074406d8119045a1a6400783d1029201841e5842704622dc403c8e4f037108c66ea8060845b08c4344835b045a29cc34780610ace037c12d83310d2612940508dd11d2108c60308567001e0f440a480df04b60b5c6c08d330016070c37686f105be1be4087855d076618642ff83311b7a1bd20e9c0db001e021c020811907a2038c1e5825504ae2c6c58e827f164e109c0ed81d28233003c0e883d102921b4435f82310d06018412d83310232398436586cf00162a1411686c68463360435e82d70d8e116c03080df04b60cc477486ca81b7003c0e883d10292018406f825b0066036c198835304621b4435f86cb0d9e08fc16b8d810d8e019435e423f8d062a1416886c68463074400783d102920544071825504ae2ec41408bae845b29fc16b8a72841b2c7413f8b2683d3038c12b81e585020a3460e41d19b0e01820b3c167084d06f6071825504ae096c60b8c0b05022c8204ec4a50139046603080df001e0b7c08c41a980c2037c1eb83cb07aa0f4400e83531e2105be08a83951cb1038e03082c503a2037c0d4800f02de010406d81bd14fe2b7c120823f00c2096412d81db0d8e0cc41a9807105de1b2c36786c90a4a2a141d986bf0c2a12b42f782c70a520c7c18c80e305ca382456641d180c2037c0d4800f02de010406d81bd14fe090411f825b0d061a3c198835302ba056c349869704ce1f6a0b7c1a902de0b6403080df03d2063c1a9801c82df06f453f81a9048208fc03084bb04b607940b783e90e760cc474781d082df29fc03080df04b61a3c34b869906623a3c760869302de1a220f4c1e90d0a075c34c41e980c212ec1f481d50dd107960de80610ace10846ca41bd835208ec03080df04b6337c53988cd031e00740de868706620d4c37a89071c6618542f782d10de201c413382c7089e39120dec0df035223340c7801d19be090411f806104b6072419883530d26161c34b41a9848208fc11d806101be096c0de83c303ca2dc419882df03521b2c36386cf0a921af20d4c1bd03ca3624030851b038606a20f2c1e500c207a47278da483d3046c03c8111037a0f2c69480b9013107960de83cb07a211aa0dec061007e048c0f281bd02d6361c67341bd80c210840de41e580c2037c01f80db06a6096c1988123048208fc00883d504b229fc74781e50e721cd439987050dbe0ecc25281d70c321cec2ff8d9f013a062c6df873683cb00fc03c8db500b2018474780df01b60d4c12d83310246090411f832f07ae0f2c1ea83d105ba07440eb8f110dc21a8436d845e83a3037c38787610e821d4a0b7cdfb1b7904c603c8e5e823301041a980da81d3375400540e78abe135206bcdb71d9501ce25681fa80c713bc28c406180c6037c039835500c101ce12b825b014e0cd429b852f0a3201ca031c2c100c6035c039839104be096c167839505b21ccc35587370e7639bc1bf840f1985035e031807307220b3c39981d10e6d018e039839100c6035c16d839505b224cc73780e71bbe1c5a073c25f081e2a4413383a481af01cc03180d704ce377c38c40d784b6095c06f8c93076a3254039839104be0b647378c97081e1d243ad837f0d6901ce031825f04ae096412d811902de01cc06b87210eca36fc3af80e70eae0b9416c87691cde103c1338c9681cf035c03982c10ec9035e08c806301ae0e2407480e701ae04641c486b081cf097c06f8119091a04c41be80e711d904c6073811904be12342a5807302de0e7c031825704b2096c38d8495068236fc3ac8a511956198c2c982bf1971039e039811900c6096412d80d706fa123c06b811906fa14041c4825f091a152c0b7839f00c6037c16c8e6f01d2039c3ad8453081e2b9417640e984b2096c6df86a681af03a406f811904be12340f2820d01ae05bc0f482bf0a960e7c160813109c2))))) (q (q (q (ReplayFast.packedGroup 6 0xa245c244c593f60c9e2d884c5033e29ac6308c45064e1492262ca01064e14ca0dfc5bf0b0206fa193c2751d160c9c68a8102898720ec10e8972897f12fc2628c6309863162262c4c1098a31722c0c03f0a77023c2c0854913f614ea2c0c19d03362bec5d4828d13f62e52047c18f011e165404785bf031e169c71e8a2b0c3a0ad4302861b0042145c2c08599051201b422f80b30329187629a854508f5186e047818f0b4e0ad430280bb19fe16042cc8289032b2f740ca8c5a8c13065462745a7811e18140c782b519fe101a047c0930c0a023c02682b50a8e004c017816a880f16842cc8981051a169a047c605056a023c04a85e50a8e18240818e9d080e05aa309c61318860a0c61e461384fa0a24626460981e2277c1468a668c0b16fc30281bf837e28ac2c385508c0b1814049816a8c0b06742df8163056a179c51486018656380a2f3cb69179a2d1c13f8b50837f377472381be8b7f063c61c85bf062514ce2998b868b7f27ec2df81630bce17b62a4853b9302067c29d8b868bcf27ec2df819d0336058c2eecafb1d022ea22e2c2d10b7516fe09c818f187239d400945bb9d36151a2dcc0b1016e040a2a3c01d0a8e30f22dacba30f262e3a2d7c245048e03b46f345a7832a2f8225fcc07180612fc5ff458197c2065463041bf8b02169c0df894f0452206a2d3c77904521f8a2d1c18f01ca0c4a2d0cb3b032a2c2a2cccbd9032a31122cbc21509ee0f0a2a4cb3b033e2bc20ecc23d0a9207642cb40e783da14dc0734597907608a410e89a105ce25ca2cac04d00d9164e7278e448b1f30e423d45878ac2399c23d45838192004a2a8c54903aa06fc4a38229102915262a885488ab7156c0ce819b16fd16060ec81c10ee208a43dc455b96ee067c602418383060f0e09283c289ab14dc29684d48aa308944cc45498eea08a43e94547989a0a3459745338a662e0a29dc28d170114ce13f8b808a4b09fc62743ff87fe0a2c62d4517809e004a096c4210ace3514096842d0295144605d80b3020514062aa886f1126074444b44f5861e10e2278c7970f2a07fc3d1407380e607ec1fc842289df1ecc0e187cc89cb150429a84d689c310ac730805c89bb1e2c19f87888683003420c8340887310e415444cf8a3610a41fc81f684d70c3c1b8424b87c6141c135824a899307140ed893c897b340476b4495846a038c1f4448f92ca3482244cb3505023122241c237014a040a240c555021a00dc518447d822201e408140ab860a02aa064c1810192375c67943b98ac60e541dc43db87120f6a015c02b004e040a238c4ab06a2135a1b0c0530205000e0018360805b000c01641018006040218cc00306310d9e001836688df000c4a1444d800611320f1c00303c511ae0018e9e88bf000c26744598006120a22bc00319b911560018d82889f000c754444180063422217c00309b90afe00182be8043000c010442d8006355a0a1c0030285102e0018d1e87ff000c67e43e98006151a081c00302050f6e2a58ef48187030c27187d487b3041c10c8df71af90f5e0e181c50f910f56101898e87a3089c6ce43c9879e0f242134381867e26e2001c3811366000a1e5c203105d0f0e2dd825487770ff421343a3943e0aa21d0c20312bd0e06299853b06ea145c1d08381136d0e861d083a300c20eec1bb837d109d0eee1d183a100c221341c1884a87030e841d18381108621121c0c3a107460e1c1c089ba86870d0c4da43af87060ddc48f43ab801a010218fc3471ac907ae25281f102e60c7c24081eb1ca505ce2528ed28233046442a81f90a5a05ca1d3c1c903b621d21d2c3e70616141c1ed85d287230a7c67a8d0e86f312ac26b437384fa2e6a016c02d1cd10db602b843d03110206040801286d7043448c4361842a040c0d68d9686b70314084836086b30ff41fd803100250d0620e80e3061e033a197c4ed0a31019640a88211066019441b431b9c9e11ea18cc2550c86108a0b3c3fd02cd04061ff8e848017002c08043138016384a188c00b11890c3e00584f0860b002c50940cb8016032a17cc00b19a90bbe0058dcc85db002c6e742e980163a4a172c00b1b850b1e0058ae2858b002c70542c18016352a15fc00b1bfd0a5e0058d9084db002c6b7425f801619c212dc00b1a4509660058cee84af002c67640138016004a12ac00b07b109462078e408497141c1dd40df882a39e201dc30701bd003e01d800e8483128c2d1423f8c2639f2118c33f00c908b62ae88de83d3118c40f41e787ce197201cc0a3007104be1d0812e83af002c6c641d3868612f20e8c33f0a91072e2a88ef6837b155c78341a98ac6378a0b9c0eb049104c60538eaa82370d1c76541198a6e14bc18d821281d3006c1fa815103cd038e00584f309ee3a9a06fc30905fa31d206dc307060a0be463d406186fe0e241c289ce80bf042408381050f9901763da8e8880b71f5c1d3897f0f0d007600e8b2d050e310a00ec28104fe2ce2007c1390f4d002e06f806100ba00741a9805d001606a41ad800f03ba016c236817302621b3a02dc35b0016037c02e801d001e01840f083530d2d002e030805f01d20174005805b0dae072c007405b80be0174005800f0ab2018406f825b14fe016c36f88df03ba02fc30c86bb125617fc09b86d91b7a0cc4371405f80ba002c007830f0d09002e03082c50016) (ReplayFast.packedGroup 6 0x642b5ce231bda343a223cc0d16f630c461183e50032111c6f68e228ab7159c18884d68a93053c4eb4343868626fa118c83d040220820e8cc0302be2c62032c96b04620194110854f021224c40e8896e8a77152429d4539975a054c60145338a7214ca2a8c88910fa07fc44745498386089c10c89368a77070c409821b103914e6428822704322242299c7fb0fd61fb2193c26d064d149649a8ad1103111f670787a6831b014c0c640e998962cdc5dd80e917bd0e061a2834b070111262108592828f3a6c1fd80ad04e5025e04b83e88017159c005402b88920444015847d028d14762318be28a2300ac0a344f78176142446844f3844223a2259c4b3068a0d2449144cd84322892262c21910210b3629b82cc897331e448081fd11c9123e247885a885b275c21644b3921e0d2c4854101820206ea247c86310d23b243f2421d92da087441a4467915a1fc2118c98512b62654118894688af0e141c187fa887f123c1a5833f12c607f44c9443786a21722205c7f90fd207fc3f6440786ee2132114c211019d089602a80cb0551087e1148225104e087c41f43ff85be10a21fbcd7f04e50f0e44388a103fe230a1b9c3f90971061e7508186844b085c11288308453088c114821d12ed06160c38185079a19020a5ce0d0295013602681f886e305940dc436d83ae3402193c43f04a90c6e2a984cc810b15542a589d280ef0854279808480eb01d403b8012860b2bdc48d8b9685df14fc29884d685bf0fec70640e58816039216bc54101fa0cca166c43f060909e66098b290502307a13bc067002508262b0847a8383116417941bf8ace0c6a07fc0ef01fe02620ddc02d04f106c60ad814f160906762518ebc8337289c0768eeb079a115a013c239036a33cc01381168323009c0a44189801a0be2092c4630472159c17483e8822f10b40a440e589e6095204bc5e90966095204ac09517160a0c5c9409585120dca042c4f704a901e618788da809b12d4258825480530c3c0658370801f063c0078d2d009a063c0078d61012a187403c85b11c8e3b5c16b82df005206ec04b809102520f1c08b818908f600340298567064e1444772819d03360d2c5d24079812a01340c7800f1ac204a403c81170ade021476b4095809a063c0078bb71c4a3a62014c04d031e003c6b08029080e01e42f64029809a063c0078d610052025403cc209078e04a2026c18f001e34b40c7800f01ca063c007804d04722ab46ac812900f204fc224847d022e33cc02982f8809b01340c7800f1ac2101c2a3802f0a2e17b2026c18f001e0134072c129022e0c4a026c239001e063c02680e5155a35640118d9f027e112423e80f380a6004a072c04d033a063c0078d611432179a026c04d01ca389455640e5809a06740c7800f1ac202542f3812919d63a6c1e381191c6e35aa026c19b033a08e40c7800f1ac2197c0728d5901c204a409f844908fa329c08b804d05f103960ce818f001e35842f3860119d502560ce819b0bb902160428093080d02160c8819d17e22fa41468093161900a60c8819d1d69003e04281651ada0394042800f0836063c04a80291ce215242d88125030a00344fd80f3050207040df412581ca0214007841b031e108404a80291ce216c423c81250362062402983c2836315242d883d30876102c25c81b1064a06fc131828101e506c65b3821280530394014800f1c8e1544042800f033f11e4177851881cb02542d88085001e05940cf8d00812b063c0078085083600a40d880951ce2168415a8599050203940ecc06d001a07061688276836302140078479031e05940148cdb1c8e154415b819585de147204ac029031e33fa014c2dd001f0214092818f001e00a42d880951d5a0db469c8247048a14c42b580ed08460fec16682e0812b021401485b1001e05940c78e71024a38440ca85a3012a15240e0853f0a6206c426b82e1069a098c73d80f3050206fa0e0c08502ca00a42d881b9033f014403f8012832b0fdc1894095810a00a42ad81650b5e003c09285a303b201ce12d81ec8053003c0c780291c7a3ab2014c00f010a05940c78cda801f02140b2818f1ce20494712800f012a16c42ad85c300e6065401483cd1de100a62d882d313f603cc21b8423031e39c42d882d30a920a0414581bf00522e2404c800d01de062421d844d07fe067c5c24195833a066c11e8b6f16ea07bc4ac81c112590256007818f010a39c404a83cd07f608240ca80e50b420a0415a8598832b063c7388191033a2fb45868281056a2fa204ac00f010a04940c7842308ce06543ce8094832b0ad40c78e710b4216641458195031e39c42d082b50b320a0426280e58c122f6a04ac09501c9119e09280850846003c0c78e710322067415a84670f3a1492233c085056a06740c881250846063c73884670a4b2c345f4828b05022fbc5f684c585a63b12233c095010a003c072c18f1ce229bc02789bd08761134163400f810a05940c781251c2224ac5f280790a7e14c429c80e508ce119416084d7001e38dc6da41bf989e067c5c140f3988a067c5c0400f80f2160c0c180f3090e003c190827281772c645fd828117f9023e58c8bfb05162ffa042c5bf011e14ec0df85811c7a02144fd8524810b00f451582d10b6202ec262805101090c9e19385258a4a067c6308c450512316a292cb871702)) (q (ReplayFast.packedGroup 6 0x9e212dc25b0a3109e6216826b04f213dc46343af85ea0e5c1d78b58885b27fc4ee8a5314aa292404585090f49076616e8595001e0762135c27317120c94006831f07d1076620d83ed08f20b7415b81d919fe0b64157826b04f2168c20d80bb032a165c286897b098a240a201c2d11c1d0d861b083ff82b6053c58043d38b0214ec49781c50b5d0f2e6dc889686e714cc10d804f040608042a1436b91ba243c0ff88f686c3013c1e58201046227944ad405180a20d82147c0b108be01b2106c5b5041a2be41448af2841b0a2c1478b9283cb34445bd401180220794106436786460d9a1acc15b029e0574583433f8952182218fc30f09ea13f20d8cb771632160404581b08633277c4fb850913e50c460458b9905022e4216fcb4101162e3a0d8c78510b21e2a0bec7850f1628143c8412f88da04ba0aac281183104be0078b2318622dec5ff808b088e00041568c2c802330440088b1a820300644f840bd825e02f40808a1916a504be05e8de11c7e040409589d716ce04bc723817d017a38fc26d810102aa11746d8843e825f15b408a812f085905f605e81b082ab286470c4101817a0b7471f8de10c3a136c5b380ed1c8e07dc68082df0b6205f40aa8b53080e102c13283d504ae0c442b681151a7e0402188c2dd0b62220c18f86150bde0b445084257839207fc435417d82fa0d2419d8d3f1166095c4c942df817a06c466b4257874207f4101833b12c507ce3f78d730fcd06c60d88c11051e2c6a0d8c28905162c9a0a8c25b1aa502f616c80bc823b04742b840bd805602f41fe815108ee07ca0a8c3ed02a105f62018a3682a335c405ec3eb02fa0b7405e800b083a186c0768d011c8e2d9c015855b07a60bcc0a886250b4a01cc29985b118ba31041818c54813f07bc04f415182a20c442d8815b158105f616e80bd0016107430d80ed1a02391c5b3855b07a60bcc0be81b1181a30942d88303186506c626e833f0cb105f60158151023a1694039821b0b0102f61f58477017a05440768d011c8e03bc16e81b10a1e06dc2058ca900be05f42b08d53065e14dc17a83ed0632350416883fb08d208f4280889e82fb00ac07681b7036202f40a88e4701de0b7423c82df02f906de1f681b682fb143c2058ca907860dcc02f838701920fa430b84df0b160c5c0be8533111e1e0c1b5888a82fb0fb4214817d04ae0d6216fc0a705be37ba0d8c0bd01da340472380ef05ba303461980430b620c0c61284790382029c1ff41518362164a05eca3707da03b46808e47017a10a40a883fb0c010c460a7815b160507ce2b380c109ae113c18881f3028911a62448c4087ab227c0e48878849700bc17241f382f618120a8cb1b02a22eba0dbcd71099d02f651b840303320e040f980bd04060cec4df40bd87aa2722051cb6116ae2d745b183010495013e4178468805714440158115017a028c0768b67090603bc69c865f0bba013c0db44b9897217ea315c413124d144616c802a885b10b428841619d360582015c02b0c53044407686291b6500ae3158e61005518b61478b3e805700ac32f462b805638f4315865f005603bc07680391a9e02940db89ee8c5738f4015804f0cbd00ae1688d2d1c7e136c31582dd01da00ac3168e1908ba003c3be8e83172e022c5a5462d9c8e0b7474d84bc8c5703b416e8cff1aea252a314c067058d189619f88af0676229a19fc33f068a2292077c0ef01fa02f230dc56708e1182629b84a7064d013e0768db31a9e013c12b40ed81da34ea203c9690f1d00ae0158d2d09b105661fd81ba805715245b38d2d025238f41e281590056101c6d88e3f0cbd101e71e8129001e12e4259804282b334b40ac8d6d080e100e1d08345069225944cd41fb9b6e03220b0c0ad04e639b420181fa82b305640aac15502c22c120aac15702aa2d7a0b0c16102aa2f220ecc2dd03b118161fe8824893302a45b9449383da14dc72643bd89320ef42494601851609f458e4407880e0a3c1458d611821101e5938d6105122c6a030c0610706101a234c46912ea08844d1421b8c02086c4c6822112d9180610d8227043225e217ec30905fa30fa234c82f107909ee234827a8bbb0b746f280bf1255130e4b884c311d512f625e865e827f04fc2ee45e98bd218d22f6c0bf1b4a379208bc44f022d17a62f48c1104fa30722f4c2830512302209fc415027e267a2eec13f1139047e0bd811e896b12d46d440018a1a034400045838b0606922aac1df0aa9172e49d8c8a8b0728d475d83148aff0bfc660455583ba1f3210dc829108e086c41a44959a6a34621bdc37b038e077c3dc437b8fc607144a742c18582071c0ef87b6858325340e287e083730b040dc413f8826103c44f411f827e0952024c11f0afe01221adc567092906b61bd835a833706b40cd406f8aae01ba128c55304a106be00781ae8a9315242c14485834633fa042c553010903260848d1c80f701ec064431f8aaa0c7a216c12b08590dfe1bf84848917154c24545c984423a5a2e1c2211ba502fe00780be8b7f23dc42f81db0f350e861d089550402262a2d8c7af112a1e1c0e4887084b309640fc43418ace11dc1a083e88b5f24c44a382211029169e2a585ca8b47303c60d82811649111e2238d1b1861168645588811129166617681ec8b272ecc0a88b228b07275c0a889dc8b032c640a88bac8adf) (q (ReplayFast.packedGroup 6 0x9dc16e82df06aa0cac15b84b901be147c17b8c3484ef1f9442f88670bba0b7443282db056e0b4c4318e9b070a14aa06fc90b100a243c06f88dc847b08f416e83ed08460fec04c816501621e9c13b423d813205ac4fd82b705a63a6c71e851f014700442a380310bce08f400780a28133044403ac07501310bde17b83850706204217bc9250712202a172c4f91c0e38ea06fc4a301bd01de03b833485970b2c5a942df9cfe148c31542d58a12179a02ac05506d20e8a10bc551078600a433c8216859b014c0d242cb801e245a15cc00f099509e605f881f1d5909ae09b8e1084bf02fc756823907d106d66ba81910369078e1cc839d073e26aa077c0ef03c622f211bc1c5128908c61eb87b084371e043c3878b0f0a1e443c784070946043c6ad400582a60012040c3a90101066e07a819a83d702840f54003846e000a07bc0f70681060e0c1859684332ef429c421792ae32a210ac217105107ce05f80851d59076600787fd039a20320dbc1e10edd02a61e784b1015106ce710813d0a7e0b9203bc52f00ed06c62468948835b0434776418596562c6c1818b2082fb080c10087ba828f24bc3b987c304321dea094c2b913122302078c6131c5102f66b580bc80ff39ec03f808304e902f605e8e9b078a3a1a077c45700f103b60a9815f161103a646188bb070e1fe206dc2cb0a660ae40ef8772817b35ac74d825f1bfa06ca05dc1d7036502160eb8cf2810302142a7855913a901f603e8080812f19944b384a5139901a61c083490676272201dc03b01b6025c1858068812f036c2bf8c8280f3119c453403b94b200ec64482fb198901de29b853f0a82025a039c381068501a61808c7280c336c429b821080632d246478c6f050e323200ec01d037e11dc00e8421017a1064034841d02a200c403084d106a60d44723856706b614cc18981a510ee0e5c168830f1c1e01cc1f44061803a16640188059003a108405e84d106a60d4419b80691c8e063c20e84191a5611dc201835b0a660184187844d00e703bc07840618cf60b742d8853308da0e5c2be80e90cb214cc16e8c99035a0eb430b88b50b1603b40e485251a5e21ca018c01d084202f4268835306a2391c20e84190062159c2a4825b07fe11dc1ad83e90f7a086c18782f7072e01840ad8b58806300c40b58147006311dc00e8421006202f41a98e4705ba0db420c841d02a2134419b835b00f206c2034c01d084210740944031806205ac0a38031803a108469680691c8e0074210841d083201cc69580bd00ee0d44058801305a209cc05d80310a6603d4071821480ef007421080bd08320d4416e841d00e6391c695867b016202dc2a4845f00260b44139803101ea01dc1e94147803a02f42b3847b08c210dc0084029836e102a00ec01d0052161a099c3a10b41035e1aa8b66803b00a40b58e4701ae0b740ec8e3f017a0b6416881f7066e04cc1ac83c31952102c06486150bde0e642a78407034a05b433c855102ee02b412b887f11262844437822f0946116c132801d0c4e140c2f34133805205ac0ec80bd066e0b4416c8e4705ba2bfc0088265026619ec0bb8184826705f40568133028d078e1c487f483b30b640148e4703c605ac71f81d883c705ac015833715fe003c24741d983ee07620dbc231040607f441141ad8eda21843c141958fa60e1c3ba41478cb205f206bc0290b0e00a40b580bd1c8e0cdc16e84850cf6378471f81f705b2051c108836101ad051e01482dd02d602f416c84850cf6391c19b8aff00220b740a380ac830b14cc664414784ca0b740be865905a204ce47386150bde28440f981c91d9221ea097c08b1a05037627381ac815b0f543c740298052048c28780bd08f202b46a9851f065e14dc1da82f507da35a45ad40ad85b2391c0148123017a0cdc1b681b701ba0fec05682dd025e14cc05d80d78b62102c1e18ca90aa2017c06b412f86c20f4a077ca5d0502277a056c029024602f41fd83f90a1e3aec17a80ac81bb037401440ed8bc21e0a06ec1231bdd02b616c8b5a80f30f4c2994029825e391c0078029078a106c26784b880530b64007812f1c8e11e40148079017a12e4056835480f3107c12d4029801e12cc03c802906da04bc723847708f20b7406e80b1016e0d5405684b909e20dac13c841f01de11ac076825505760a940308311075d03b61cb82ad061e3aec07640ef81e228244ef8319047a240a076c1e3064d037603c800f005204bc72382dd1ada13c4182846901ba022c11e8b6301471424481407987f60654007812f1c8e051c6b6836b05ba13c423c841f07f6096c014836d08ee09e40518355064a0c8403c82bb059209ac07b853d06de121c03083af0116285203cc325030a0e5c156830f00f20c9a051c00f096604bc72381471ada0dac16e84f108f2107c1fd825b005211dc23680ef16ce03b416f82d11712383c006831f07d2084c1948dc902660b3404582ad0145051e72380bd097202b40a382d506a9065669f82d504e506161cb82d11d760612014c2dd10920b445c4806d00960abc16c8595056e0db40978e4708ee11e400784b31dae107c20d8195005235b413c836b101210b42dc80f115260a044f5442d81de11bc52c427991fa248c0ff88e083b3003c25c412f87da391c696841b06da076416c800f096604bc16e847904b6003c723847705a2) (ReplayFast.packedGroup 6 0x3bc2668074846700c416a854681d301a407440e58a6e0392107c38707a1056e4fd815b029a083c0708233029e2f0c5e3827d017234d2119c15b029a038405c85e8841f054c0ae814d02b603845d8827f13f62eba0adc15b041e2c1c0a78afe841f057457f415b82b62bfa0f9c1a10bf106e61e481b900b90016317859b0009065e708807f069a0b82026c06907da0fec0b280fb08023b0c6b88ceb138635d4026844c8257007402e40fd82ee083c07a82de80d327ec01c82390a8a14d4034840908f60b1a034c53d0a8a14d42a0823300d203f423d819681fb14f429a85190a8a14d4034847b047208d4533823303e603b601c87b480d303b412f89d7025603f42a0823d05b20bec00e80e1066601a212fc039063103b601c89d7025608e411980ed047a3ab20cbc03904bd01a60cb84e500d10a3e1fe849884330864248427b88e6022c2b540df87c6037a12bc2bb05a20c52122c1c5128a24b41208940845b016c1b685b081e337cc07841758a120f8c2198aa90c6218bc2d9847f02e905261e78d47029108661df841683f300e455641f3824614ca0d8c05b036204a20f5c03909c106b61f28d0e8347177425e4191821e00e40d6418983d638b20afc36703810566101825680030684000414b872a147a0a2c32500fd04b600785be81f70fb414740eb80723ab2074c44d005502ee0c4804080db0ab4290404b81f607e40c8403585a600d40af89fb006a01b40748113022a03ac025859505a611040158485109202ec0b284d9028a04b475682d11b1e0b2a096c0850a7e09ec096414590920cac0a280bf01090516514814a817700d403680e90226012c2ca82d30882121405d801d1d5904b626c8e1900d22d4a074c24501d200d4036804b0b2a0b4c2208d25090a04b416c81f2825b121405f80851d5a00ac424801d025a08f416540e9806a01b42ca804b09060b4c2208d250056121405e8a2902b205aa01ac123006902c6232822c806b38f401a81a301620c446698084816303a471e8035016103a65568e3d006a068c05d8310806b068c72381451bc238fc1088123037e354c15a82d9056e00d405c8aad1be6386414b8219097e03a422e8e2a852f14cc02787bd0696125201ac145056a37840918d53037e38fc6d881a30422391c00e89530a8e14cc01a83730021051616d83ed03460c7c1fe82971aea05146c38d70863f0fb40d189fb063e0fe4157833f08510c7e00e80e1017219ec7238e1905ae143c15b803b0b610b5e2b384d685a70b5c01c831905ae0b4a18cc23904660c42163c233058e0c46091805c860b00e402e42d78a8a14d423d82db05f60ad40cb89d70256007427280e105ae0b6403442fb93ae04ac05c82f787d6007216dc2b504790b4e01c82c78a7a14d42a0823304bd0afe15f82c6859b0f9c24b40cb81960bd2026c43b1d3a0132162c5550fb902c632f805d03ae0b7c4fd805b04720b1405880b7059a004c16d82d301b50b7e6d6861e85b7151c017807f1c2234fc17042d3816e08e405882cd03ae0b4c2dc42c580ba197c5b384d90bca19844a480db0692399c5a98313005e0b12169c51f072624fc06741d183a205740ad8b38859b117c02881a4851f05941dd4277885635c400e415f816e00e4147411f824e05e472a811e81db177476b40358062053407689c3017a00c4076802f0a2e00c40768e9b057a2354007815f19b22dac65b8bab006e00d4681415f801e057c206841316da2d541c88afc81db03b4282426b8aca158432f422d89d6371210dc2ed1bc107a65f18b7308f507661678314837b183c130403b85e600ea0dbc0391d6d03be40280ef101606dc16c880c8327196c30185c7032506de40280ef101606dc69c8800836f00e40db4111822a0d3c1dc40ef868a03bc40681111c8e2002088c1d9037a03bc40687ff102200e43b7810d0222203c0ff84a31ab62012088c0390476044405f8e4483b307a440080390ede03bc40681db0fca07641ae41e981de391c40641bd843603bc4068e47100208b430c86570ac200e43b780bf03921ff4224880f1506391c40081bd0ffe07660eb81e881df00e43b780ef03c2076210dc0390ede1f940ed81d99bba2002077c0ef0ffe00e43b7846d04d6201c25b821b09fe0762135c0ef0ffe00e43b781cd11e61ff4401826b043700e442040ef81de203c01c876f021a3b0440886190cae2014246806f1c7a2002077ce6100721dbc0f0880080f303bc03c407385ba01cc0df878e80e70b7416c84bb1c7e391c2c38db10435010601c804080d301a4039423d82ca05a400e41ed8a1a112a09ac28b026904460078110826b09f45a7411194761f9207fc3cb10fd037e28383bd153233ea04cc52f1055024637588fe80eb13cc481406787e604d2029c1f5096a36c201fc349033900e60298039047208cc16e8075007e3792029c053007e00e403382dd032e08e411985cb068a0b7450d4053807201ac07f403981be01d40488067007e00e4009844100a638f404c40df80ea024403380390026024c166844080eb18a4033c0b90222019c035807480cf02e4033409985ba17b2033c0df1cc20d4404c82b500ce34b426a81ed05a60fdc05140678132037c1a8806701320ad406f8e6106a205ac70184d503da028a033c1650162019c169847d0025037e71282db013208f4696800f1ac2)))) (q (q (ReplayFast.packedGroup 6 0x107420c80e30fb60c3c474826511f63afc063835f1dc623e202cc0bf0cbe159c23d403f8cbe003c01f8ef9001e00fc480812d120612343cb885b021a0e0c02c84b902ba36c424d82d280b333946ad808d11b100fe096800f007e219c434848d001e1df4085865f039e01641a383830236186432b806f10ae36c424d8673081238fa0e7c2d90cbd00fe0e781dd025a08f411b800f007e03ba11ec65f001e08940e7820303ba04b4087808d1ab508de007885703b61e52112c2d900b1077600781dd1205073e00781cf03b6240210fc1b71aa9086e176829683cf39c4015405780ae13bc3c541e58ac6371a036c06d05c1078e01c8df31a490766006824a83170b7401a41178ace007416b802f0a6e045a0c3c187031506f60f28b7b186230b40ddc00117fd06de1f5823c833f0f041d2415f8556303207cc2d1087101a67338cf707da158416e842f043e067c2768263003a02d41d580cf00d102de1ea81db046d005e00b8e4880fb005c2c840598f3e076c43140558436113a026c3ed04ed006e01c82e0802f27ec00d8039002e00d45034017802e00e402a801b009a0c2c01a8a16802f015405b807d002e00b402c40b780aa006c0268a07150e03e453d407d80aa006c026807d140e2a1c53d80b701f33ac41578a74816f01f44f1805514f6013418380b914f101f601c8035009a00e402a801b1442285c4ec830b071617dc30685df19f20a6c5068aad13fa078c21a8a0b051203e450e4059809a0f9c00d8a21142e06f42fb40558036013415b82ad14422834218829b19f218c4501800f0bf100b601c80348037013402a83e30036016400c8d4d04c209fc2ec86110bee00b454f82ad156500b600d8059009a01541f1827f073a0e6401682ad00fa2a8c1da81bb136901f61f1827f05122aac145827d13ce06dc546402d80320f8c13085d90c2217dc2ea85df04fe2a940168abf05122b3c03e828b13d901f60db8039155a2a540f18a2e805b00b41568a950502078c4f681f9145d01664fd805914ea006c02a804d073e01f453d85070bee184431b89db147a02dc0ec81a9054626a205bc0b705460e7c1cc89a6816f0e6c1cc89ba80fb057c02cc01b009a01541cf829f0bd618442fb89fb14f60e7c1cd8059071e0b3c4d2405987360e644dd83931382142452d401b809a006c02c807d050627ec53d407d80b20154026807d056602dc0afc2ad14e902de1cf8431053e33e431881f314b501f61f1839f061201f41568aa30b3e1424531407d8342298a02cc04d00aa0f8c4fd805902be01f41cf82ad016e29d203ec05902be0ed4026805507c600646a681e7044a01f45478281017227a2112c39f055a0c8454f859f0342297a0f3c39b073a0e644e583931389078e1cf839d119d01f602c815f076a078c01c82ad076a0e6403e82cb06ca0bc41cb832105a2377429088c883c70e7c1cd8399135a26c20afc9fb0036013402a8a7b00323534559822500320e7c1408a95005a04bc552405993f6006c026805500b2057c53d80191a9a2acc53d82bb005a0a1454a415f82be01320ddc0b90642279c1408a8c82bf057c1da848d073e0e6401c83510fbe26bc16889d11c7a07844cd415f876a0e741cc835503c600e416887d9138e39840f0898e80370134185830102be006c4fd8a7682bf0c1c18589fb14f1006e02a804d06ea016400d89fb14e200b415d401b8a0e0e7c1cd839913f6057c1c6860d0bbe33e400d829f14e9006e00d824682bf034452d401b80360e7c1ce8287049e2a041fa8a2d01f611dc23c815e816f003c2cf405580aa2a1c1f7805504c62a1a02ac04d07ce01545628309051209fc5708aaf04fa2a6c07c828b13e9015602683e7053a2a6c0f38ab9064200b4557827f06160bcc56982f1079e0d9405b81ba805b0c84164827503c601541db802c83cf01341f3830304fe094c55785b7055a17640f38ad2853b0a0405c89f484bf097c0e082f506460d8c10f428585020892141c309141d09fe14e8d131a91091e05c89e2844b02e44f641ed869a15a41bc4057874e226c0e28940809b2bb413f839f00ae06dc4fc804d15160ad41558a231562058600a812e809b09fc02b81b713f20fb41cf825d07ca005c1458acb009a00740078161156210c414d8cf90c6204bc51182b715b207b4536412f801e04ba0b0c3fb0846109c1cf8399059209cc1a681231209015e5748057056a2a2c007847305060b6c14d405795d2288c02b89f9051a0b5202bcae907ba09fc1cf80250082058c52b8a39001e11cc1f88a43050a2a2c1448acb05f62ac416482ad00ae10f472d82a902c22b64112832106de2aec29684d51bc20bfc123895c85f70a7c16dccf503590a161cf82ab07222ac213fca9d050a2ba413f82d4850b2a7414289f905020b564fd8a8a850b2a741f58a8b04fa02e45654283855e2ac209acb5305060a2409a428385aa0a141418b4485ab18b4635405b8072016a111ccf71b61085611d87f304460852169c1910ce50afe05f8cf31d5901a603482be80a301a402841c180d207020afc06902bd045e0348116837701a40dd42cb80d216e2016c06900590b1e034846e852f01a4226425f80d2116211cc06908a900860348020843f01a41f4410380d2040a084c3870212372c693850a80eb087c03a4235854614820eec1db03ba1e9416e892880eb) (q (ReplayFast.packedGroup 6 0x40a048c4d900cd01ee13983cf05e5018e23f85090599010e04e80c50085015603d892100aa34e401f803904f2075c756405591c601ec490803f017e34e447f80ef020e00e4756805503fe249c54b831303ae0dd409c82bf02de24a40b680130b860604477405580f6248469c80391d5a1e844868063072a01ec4908d3900721e84756890d00c6079419b805480c703bc03d89211a7223fc05f892901220e2475785cf0b1a018c06a80d9123a022c1c784f9164a0a9c17c406381de24a41c488ff020e0c5c477405580f6248469c88ff00721e840e480ef11c60154000834f06a6243448a8927012e385c0ce89290ac6024c03184c281270284083824315ce17342ff85bd063a026c18083d880f701ec730803f121a01ec05f88ff0072361c3d08ead11c60d1471986190bfe024c0988351095602f41898e4d027224a40778db711de06040094093868a0ea448a807f013a046c48e407b80f602ec049407b80f6024e71e88fe80f700e4493803f047601ec0ff88e303ae09e203dc07b0126243205dc23b01d502b603f811a81270e14077407b80f60d14486407b84762b7401f897100f6238c14c813701d501ee56e8971021e08ec049892700f6243467280631251026e0f8817301360622049c2e7012101ee4938531047634c44b88039007e3ab403d8092813f157c238409583ae0172049c01302720c4a02ac14d00a9021e0db847a80fb03341724053814a014a038c4c90461019e03888bb1a72019c03882d9117501c603887f9010e223c03e85ab1185021e043809300ce0b740564093810e21e401c878f039a391c45f40879bb205dc03381d71ae901f603e80391bba252203ec0711c8e0b743c78e67041202dc1f58127017609da038c00f10cd01ae01c894880cf22fc44f81e100721e3a032c0951d45008e3c1888903c22232010c039036e0eac02080b50042008c05c855b018210f41528228804700e40db82d90082008c28d80b91be602bc74680b500420fac20e84bb05a211dc73080bb01ee129c174833f05e6079c249817f045a047403381470a661ef41a281db00c9019e03382fd0c4a053c5df406797ea31745dc8c41013e3152023c8b9113a2f5c56e40078b66166c0f78157156e001c0334045814e078c199404380e217fc03e402b81d21fca012c19100be20e2002c13d023d00060158b23000239c461880df0bd200940078013016a02bc6198bf317fe01440ba8bd48003011c0158b23008600040b381691c7a0392000c02b164600045bd8093006900063cc8c2f18620f74023818f000a2f545ff806b010e000461682b3055a30342b78c22800b0f740158b231a1618c43178005008a2ecc0d3816300b300e471e805c808f30c4021826300562c8c0238c2305a20abc5bd805901a6160a023c2d9181a063c23681ad0c6233e4218829505ba00d45bd82bb008e0404150811d06ae0bd4274839681bf010c131406b80562c8c556815b17fe048c71e805d02ee2f5a02ccc31185e11cc1568c2d00b2021c0dd405980562c8c2f481231be500ae0358c0d00b230bc01582af18460adc61680df07f6055206fcc3100d630340078059185e010c07184bb18660c2c06f406b856a00ae6188b7b00b230bc03583eb181a01646178033005606dc00a82811832045c15e82c9025e308a08bcc1907f6010c0718e0f03da006a035c033024601aa02ccc3107ba003c1468117181a308c15a805916f5045e146815e80d701ac6188c2f18660f7c08b8b230556308c0968b7b002a00ac0c7827a80d7045c035812d16f600ac0c7804305660aac6168c23186204942158427095230cc71c83e30a0e0b8415e859e824b045c159812d08da06f208bcb2300863034140828d024a30646178477022e09da096cb23056a30340c5812480d700ac096806b16f504b6043802b031e2c8c00a82b3055630c46168c231c4610c42c2863b0aee30ca092c04305020a3460c8bcf185d046e11a82e082330f341e380e28227099c16140f5852e038a040c081076503a610a821c81cb00e41f681eb03ae06e2037c40702fa01ba071c429036e108a069c1b708c602ea063c1b707da02346b8836c811b023425682d6811b06ac20e8419036e118c0da80c1024a05ec05d80e280df1e3c3e881fd0f7d016600a827a807f38f401f4055807e003c02c8d3912423984493805511c6090401c87a080ab00fc08c800f00aa03ba02cce47007d015601f8e47007200fc730800f01a623bc02c89210696015202ccd39007d015601f8113001e2484124826b03f624a201fc03900b201546aa805900aa2c540d180f50cbe3b5c01f8d51162d016601f865f04d6163a02ac03f04d6197c76b80bf08f6086c17680550056050c189403f825a197c0078059044a0d1402c865f007e159c76b80bf00de0234063803308f6038e2b3841d083203a40da80e50876061a063c55d021e159c05f800f08f610243ed826502620b44741408d9b0e00fa037c0590aba043c1d986210ba200fc00781dd03b601bc6c3879480df07f475780ee80b300fc32f800f1206216c3cb81cf11fa153c086838305d618642ff85bd068a00dc02c88d900de10240ae815302b638b4675813111f101be00787db04ca04c416888f91b7623d202cc00f0f2e216c01b8345021a153c1c182eb0c2a181c32f8567017e113c26f80590812) (ReplayFast.packedGroup 6 0x6a010c08901a2000c011807919d20082013c04b001600fc26a8e4f09b2009c0468179001601a41a8807f06a6035403b4069810601a2046cd6b00d1009e0bb8d871bb6009a034c3530035012e00580fb1cc2002c0724021816a07843f6400b8016062c0df841d0b3211dc0108069011a13441f58297003a0c3c025406980d206fa025c3eb007e012c6ba817901f20aec1da839680d3008403489fb0039010e0858042812f033c063882c807300e404b40238072008a012c039004901b601c806c81ab00e408d40578072015a069c0390361034601c8128819f00e41624071807201c2037c03900dd033601c8194819700e427840c98072051a063c0390aa9031601c837a818700e4160405f8072017a060c0390d1502e601c877e816b00e43b640af80721e12055c0390f2d028601c87c0813b00e43b8409b80721ee204ac0390f55024e01c87b2812300e43e2408780721f1a03ec0390f9d019601c87b680bb00e43c8405b80721eea028c0390ee9010e01c8776808300e43e4403d80721f3201dc0390fa100d601c87d2803f00e43e54013803e004c0918087005301242c3401f803e004e01f803d017e02e471e80b5007202bc0fc831300263ab402882d900f9007e05c8e3d016a00e401a80af03f227ec0fa8123024e37cc1168041075608e400f802901ca0b64010836d034a0464287818d015603341cb803a805300e40ad84d901e217a4032853300ce00a41e180d1019a0b7c246859d072e0b6402e40079676010c00a8473001e0f740038b2d05660aac59b8b311632074468786370c6618f42bc8b3d07ba13042838218800f001c021825d0bc9001e00381231632010c00a8039162202440498b33167a13041858b37076a026c02d80e71cc2159c1cb80950189016e021805a81372c640218015167a130404e805a81270c0c59e409196322cf40168af1008600541f084c11c9619342ed8d4880b707440334007807e2cec0218015029a001c048809a800f2cf458c8b110086005426080071601010e02d8093008611b41f680391c7a08fc1dd80a105de0c4a050c4250625024e0218165024638f405f8039062606ba02dc04308da00e407d805b1c7a024c0d7405b808611b459e81230856334c73084d30142048c02d40a193f62cb41858303166e097c59940439632003c02180550246030a021c3ed05ee06dc01f847707fa0544050818b034a010c1f580f5061e0b641cb8256808706dc06380c10085030e00180fb07fd01a6034828e812309742e240159806030c048801518c103161b282ca802b2ce401c8035170e00540b5800f0116031462f80c918a60aac46a8546819300e401a8b870862388c2c2863b0aee318a062c039006a2e1c06282b31885031659c825d055a314c0b082bd0b75024606181d1018627ec2a38091007200d45c380c31672022c0398035007e069471e805d028a05e412c8ceb032e01ba061cc6313f6310c0618019018a02e45fb8c59097e0c244a88e4a818b0f8c6304091897e0242061c039006a2e1a059c4e307b502b622885a8815306dc46b40a58b5a14541468a44814306dc6b84005800a069204fc40f0826019a003c00703de081204ece4f1d4a070204bc0e1138604aa049c0bf0625022601c80da810f00e46ee83ab00ba399c17c407d80fa00e471e8ead017e021a03ec0391c7a01f42b08eac80fb01f42968e3d007215cc0db821100ea12fc15c407d8a5e00e471e82d71d5901ee2b68dc680ef033c1654069895a2dca024c56108ee166408c804907d601a416c82d1065e00740598c0106aa0b1c1f6807680d3166410f40498b3206dc1f68d7100d1011e71e805b0246025a022c32100f5010e6b88b730ace02a4136844e80071fdc4548039008a22c40218067067a000c446804911720e142fe88b703f623046ee84ed008e2bac02e8393054e06cc00940498006223402288b10086019c25088a9067a34e45eb80490b1222da024c07d008634e4033889d0aae000c5eb888d008a22c401c878d020a22a41ab81a911820e240e580c303aa172433585f503920b3c04480490226228a03ec04300ce22a4246814b1181000e02288b1115201f4460800311721b14065400380fa230402288b10086019c25088a9067a045469c889d0c16089c575837f014a36c40fa88b70a6e1014066800280fb00fc6ee803901a5010e73080390f1a041445480451162010c45c8339070a0eb430a860700fa2234328805d015a22da03ec0390f1a041445480451162010c45c8339070a0eb430c85ff1b0e221404e8173116e0b8c03e4043808a22c4454833b1a7222741158a9700721e340828d87110a02841c782cf116e010c4514045813e04541a7809309560112049c09f1a720d3c08a80a700ce032457580c51a8e12dc0cc8d0703b2075c04940c980721e34082809f1a72227406488c111520e2424682270b4e149c1a48ae68193044404fc0c9118222e445480d5068e027c03340d5819223046ee88a911720e1401c800f10ca027c1958aeb008e034e49f805c819322e401c878d01a604140fd888d11520cac44280c905c60cc40338ce51c7a2baa064c0c90c2a181c42980cb916e38f401c800f01962192069c8b9068a22a2030c17700c1032e73b805c818b0d3c70d40bb8176048c09940bb801e0daa04dc473012f003c02a40938196))) (q (ReplayFast.packedGroup 6 0x60098015024600240eb82cb01fa38f400380030016049c039816d009a05e40bd800d00ee01bc00080051ae200bc0a0800f04aa00ac28f825b06ca0262002c00903ae38f401c80070aae0c4c03a8e6702b600ac002400383b60784001400f98420a1c61d4007801600e400c801700d2003c00b801900c600fc240824104ca008c02a80570012001c030806b0a42013c00e829501b9003e01d8059003200f41a5800f0156005c0128ec10c32185430b86570b16192c03d81c700b6025403082230142014402c8559018200d406680c90101006600b814b0032006c2098037006a021c0288389005a00a401d8349091a008402082510cb6195430185c70c96020c021801f1d760282010c48d004100b600c814b0036005c01b80350a9a01440438033152e361c02d82cf071e024400f845300f234fc020401b8016006a011c1df002d006e009806500522dac0a5802a8033008c00e82cf00ba0e3c02c8017006e052c00c8a9700ae00a4032802d069e006c02382670712328472d8b64805b008c00e838f152e019402980570296006402383890692012a011c0470016052c00c837d06ae014c032854b091a0d24011801b00be39042508192804700a4010c34f19a1005e01188970006005c450814b113602bc0e6886f001e216c003802104e209bc16480b1024e09540a48e108047000c01c80171142052c44d834b015e073443788e70c3217fc186851f00da33dc1328e0303ee03fa00bc0390046005c01688970006019c222885b007212ec0328553015e1fb444a848d0712390432d86550c06171c32580830086073444c88891cee21ba016c003002e02bc01c84bb00ca00a41a782cf112601c41328e650be2178c14982910066022c12e802d041901c61a780a7066638d419684af071e0bd2033c003007212ec03280290aa60b3c449845308ea18fc32285ff0bea074c44b8067069e333a033c03900470d2444a40179136000c01c84bb00ca0d2c057810d09f601c430c86570aa6005c5e885290056131a00bc7ed1136000c01c84bb069602bc0e6886f001e216c08684fb00e2185c325858b0c2a1b0c00b80fd1111005e1c38443002e19e403e81088043008409880668043008c05783a90976008401481cd10de01ac0368899002602145b24023815e0ea4019813100520734437806b004601b444c80a5010b0ddc44a402189760082041c4a1067a081a040c4e3002e142c28986790cee01f624f849d0b51005e2e085590a16138c1058513002e088433c848b1a8611fc056407b89460804208831a80f308bc25285f280ef075c03b4021882a008203ac00b1a0a0022039c02d0349008604f8002800b00140104023800a008a023c005008d000e002800280e30014040406d800a01b2035c00501a900ae002802a80d3001404b4065800a04fa01cc0050071018e00287ac80bf00146b1405d800a260a02cc00500f9015e002883a80ab00144ac4053800a267a027c00512e500760028996803700144c84019800a2682008c0190269001e00d800593f6004c0298007003a3554009801d005a001c0088009000a00fa008c013003a0b4474d8e4700a60b6401680070a3a082400a81a502da00242ba80110466151c10b804f0402205a029c007001501160038008803301fc004400782460052000c00113f62c6a000cb291656003c0008b25061600b4577801900022c942e985d70af6067c2bb4001805a001c58f843100022bbc1d88b2b0bae15ec02b400780020ac45958aef0762176431e8055161d000602983e5049a00b45778b2b00b20c241568001163e10c45878007024211fc0d085090b3e188c15e8269008a2c7202cc02d16562bbc1d885d7055a15ec58f843100af07cc003405580c6001a029c25d0309012e54b807b0856332a021c2210165003600681b28073002c035402b8016034a00ac013007e010c05f8015062604ec029803902e2003c5b3802d13f638f40c1820d0bca00ac03a88f1069202a400080550096032a00ac043017e0214021803f007205c400a813903360132029c043007202fc01f8e45002a04e4029808d00d20132029c03909b1010e71e8039007e004c0b580eb1c7e02fc1048db1145227ec00980a3007338f40218038809b03cc1654043807e06dc0eb80ea807300fc0db80eb017e0dc2015c0bb0056023a012c05f0322010c01240278246002a00ac01302d5002600a8009038a07340018e470092161c0138013007200fc0938262807300e41194049801600a2004c00b001200a600989fb0099002600580290012019c0618e470075002601480091c7a02ba004ce3d02b600a400a80ed0092016c0f4856d0012015a024c04909f603b400981d11c7e378442a80c8809300a4024805301da161c01a40539c8e3774062404980ba37740574029802a08ec0e1807306090056005805300ca00a402c8e47012a01242c3809b082a0054113809c8093002c029802900b2019472380950406012404d82d9012628fc04e405380b2391c02c8053075200a40ed800b016e0b4449c82450902099c195807080a701e402c8e4700ad00a671e87e70052009c437807910ea02e400580670b56083c43681591b620cac29b821300a6035a014c029060901e669c82d90609009e450887b03920172005c00b004e3984182404b81163ae2011c2ab0a42) (q (ReplayFast.packedGroup 1 0x240088003065605b46758d3f000900260098134800f03f40224003817a0112000c013002a38f40918127001200040a58d3f04c600ac024807f0061) (ReplayFast.packedGroup 0 0x2a27ec0918013004e00a40008007024e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21875 : (runProg 6 (evenMask 217) (s21875,get4 s21875 0) p21875).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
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
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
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
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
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
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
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
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6701 := (m.poolC false [51, 53] [30] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h74 h76 h82 h88 h90 h100 h102 h104 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u10 := (R u74 Z459 74)
  have u73 := (R u90 (R u76 (R u74 Z488 74) 76) 90)
  have u78 := (R u90 (R u76 (R u74 Z497 74) 76) 90)
  have u106 := (R u90 (R u76 (R u74 Z501 74) 76) 90)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u89 := (R u90 (R u82 (R u74 Z1322 74) 82) 90)
  have u92 := (R u90 (R u82 (R u74 Z1328 74) 82) 90)
  have u94 := (R u90 (R u82 (R u74 Z1331 74) 82) 90)
  have u122 := (R u90 (R u82 (R u74 Z1334 74) 82) 90)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s21875 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5077 u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1403,(R Z6058 u94 94),Z1403,Z1403⟩,⟨(R u113 Z2633 113),(R (R Z7639 u92 92) u94 94),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3721⟩,⟨⟨(R u79 Z344 79),(R Z5240 u106 106),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u36 Z1822 36),Z6559,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u49 Z2932 49),(R Z7761 u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R Z3980 u78 78)⟩,⟨⟨(R u79 Z755 79),Z5371,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2142,(R Z6768 u94 94),Z2142,Z2142⟩,Z3185,Z4424⟩,⟨⟨Z1063,Z5707,Z1063,Z1063⟩,⟨Z2358,(R Z6982 u94 94),Z2358,Z2358⟩,Z3327,Z4771⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5116 u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1510,(R Z6095 u118 118),Z1510,Z1510⟩,⟨Z2691,(R (R Z7659 u92 92) u122 122),Z2691,Z2691⟩,Z3764⟩,⟨⟨(R u15 Z531 15),Z5267,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1896 u38 38),Z6610,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z3024 63),Z7791,(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4128 u78 78)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5412,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2217,(R Z6823 u92 92),Z2217,Z2217⟩,(R (R (R Z3229 u94 94) u118 118) u122 122),Z4512⟩,⟨⟨Z1096,Z5751,Z1096,Z1096⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7026 u122 122),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3503,Z4796⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),(R (R Z5172 u78 78) u106 106),(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,⟨(R u24 Z1624 24),Z6336,(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨Z2755,(R Z7692 u94 94),Z2755,Z2755⟩,Z3829⟩,⟨⟨(R u15 Z619 15),Z5311,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1990,Z6680,Z1990,Z1990⟩,⟨Z3086,(R Z7836 u122 122),Z3086,Z3086⟩,Z4208⟩,⟨⟨Z962,Z5460,Z962,Z962⟩,⟨Z2248,Z6843,Z2248,Z2248⟩,(R u127 Z3259 127),(R Z4651 u106 106)⟩,⟨⟨(R u24 Z1186 24),(R Z5849 u106 106),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨(R u49 Z2518 49),Z7357,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3589,Z4838⟩⟩,⟨⟨⟨(R Z270 u38 38),Z5202,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1737 u38 38),(R Z6514 u94 94),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u127 Z2840 127),(R (R Z7730 u94 94) u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3868⟩,⟨⟨(R u15 Z728 15),Z5348,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u104 (R Z2081 u100 100) 104),(R Z6703 u118 118),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,(R u63 Z3127 63),(R Z4288 u106 106)⟩,⟨⟨Z990,Z5640,Z990,Z990⟩,⟨Z2319,(R Z6876 u118 118),Z2319,Z2319⟩,(R u127 Z3292 127),Z4712⟩,⟨⟨(R u24 Z1202 24),Z5990,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u49 Z2544 49),(R Z7441 u94 94),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3652,Z4901⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5083 u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1452,Z6066,Z1452,Z1452⟩,⟨Z2647,(R Z7643 u92 92),Z2647,Z2647⟩,Z3735⟩,⟨⟨(R u24 Z356 24),Z5247,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u36 Z1832 36),(R Z6566 u122 122),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2966,(R Z7765 u122 122),Z2966,Z2966⟩,Z4000⟩,⟨⟨(R u15 Z762 15),(R Z5397 u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2150,(R Z6778 u122 122),Z2150,Z2150⟩,Z3195,Z4448⟩,⟨⟨(R Z1072 u81 81),(R Z5735 u106 106),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z2367,(R (R Z6990 u94 94) u118 118),Z2367,Z2367⟩,Z3451,Z4778⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5131 u78 78) u106 106),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1520,(R Z6246 u92 92),Z1520,Z1520⟩,⟨(R Z2697 u100 100),(R Z7675 u92 92),(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3773⟩,⟨⟨(R u79 Z555 79),(R Z5295 u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1923,Z6618,Z1923,Z1923⟩,⟨(R u127 Z3049 127),(R Z7795 u122 122),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z4148 u78 78)⟩,⟨⟨(R u82 (R (R Z913 u66 66) u81 81) 82),Z5416,(R u82 (R (R Z913 u66 66) u81 81) 82),(R u82 (R (R Z913 u66 66) u81 81) 82)⟩,⟨Z2229,(R (R Z6827 u92 92) u118 118),Z2229,Z2229⟩,(R u63 Z3241 63),Z4536⟩,⟨⟨(R u24 Z1130 24),(R Z5822 u106 106),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2454,(R Z7034 u118 118),Z2454,Z2454⟩,Z3525,Z4801⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z5178 u78 78),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1656 u88 88) u94 94),(R (R Z6450 u92 92) u94 94),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R Z2777 u38 38),(R Z7700 u94 94),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3843⟩,⟨⟨(R u79 Z658 79),Z5316,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u104 Z2004 104),(R Z6686 u122 122),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z3094,(R (R Z7842 u118 118) u122 122),Z3094,Z3094⟩,(R Z4228 u106 106)⟩,⟨⟨(R Z967 u81 81),(R Z5491 u106 106),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R u36 Z2256 36),(R Z6847 u122 122),(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3264,(R Z4664 u106 106)⟩,⟨⟨(R u24 Z1190 24),Z5858,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R u113 Z2527 113),Z7389,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3614,Z4853⟩⟩,⟨⟨⟨(R u102 Z283 102),Z5207,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u36 Z1771 36),(R Z6524 u94 94),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u127 Z2852 127),Z7737,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3876⟩,⟨⟨(R u79 Z742 79),Z5352,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2090,(R Z6707 u122 122),Z2090,Z2090⟩,(R u127 Z3151 127),Z4304⟩,⟨⟨(R u82 Z1012 82),Z5652,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z2339,(R Z6881 u118 118),Z2339,Z2339⟩,(R u127 Z3296 127),Z4728⟩,⟨⟨(R Z1259 u26 26),Z6007,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2567 u18 18),(R Z7451 u118 118),(R Z2567 u18 18),(R Z2567 u18 18)⟩,Z3665,(R Z5060 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5087 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1495 u89 89) u94 94),Z6082,(R (R Z1495 u89 89) u94 94),(R (R Z1495 u89 89) u94 94)⟩,⟨Z2665,(R Z7649 u92 92),Z2665,Z2665⟩,Z3746⟩,⟨⟨(R u104 Z386 104),Z5257,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R (R u36 Z1839 36) u40 40),Z6582,(R (R u36 Z1839 36) u40 40),(R (R u36 Z1839 36) u40 40)⟩,⟨(R Z2987 u26 26),Z7771,(R Z2987 u26 26),(R Z2987 u26 26)⟩,(R Z4024 u106 106)⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z5402 u106 106),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z2193,(R (R Z6807 u89 89) u94 94),Z2193,Z2193⟩,Z3200,Z4468⟩,⟨⟨(R u24 Z1078 24),Z5740,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2377,Z6997,Z2377,Z2377⟩,Z3460,Z4783⟩⟩,⟨⟨⟨Z139,(R Z5137 u78 78),Z139,Z139⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6280,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2706 49),(R (R Z7680 u92 92) u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3810⟩,⟨⟨(R u76 (R u74 Z595 74) 76),Z5300,(R u76 (R u74 Z595 74) 76),(R u76 (R u74 Z595 74) 76)⟩,⟨(R u102 Z1959 102),(R Z6627 u122 122),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u127 Z3057 127),(R Z7810 u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4172 u78 78)⟩,⟨⟨Z939,Z5443,Z939,Z939⟩,⟨Z2238,(R Z6831 u94 94),Z2238,Z2238⟩,(R u127 Z3250 127),Z4552⟩,⟨⟨Z1171,Z5834,Z1171,Z1171⟩,⟨(R Z2478 u40 40),(R Z7334 u92 92),(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3551,Z4807⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5191 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6476 u92 92),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u63 Z2811 63),(R Z7707 u94 94),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3854⟩,⟨⟨Z691,Z5323,Z691,Z691⟩,⟨(R u104 (R u102 Z2059 102) 104),Z6692,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨Z3105,(R Z7847 u122 122),Z3105,Z3105⟩,Z4244⟩,⟨⟨(R u24 Z976 24),Z5587,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R u76 Z2278 76),(R Z6854 u118 118),(R u76 Z2278 76),(R u76 Z2278 76)⟩,(R u63 Z3268 63),Z4680⟩,⟨⟨(R u24 Z1194 24),Z5869,(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨(R u113 Z2532 113),(R (R Z7423 u92 92) u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3619,Z4857⟩⟩,⟨⟨⟨(R u15 Z309 15),(R Z5215 u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1809,Z6535,Z1809,Z1809⟩,⟨(R u24 Z2866 24),Z7743,(R u24 Z2866 24),(R u24 Z2866 24)⟩,Z3881⟩,⟨⟨(R u79 Z746 79),Z5361,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z2131 u73 73) u106 106),(R Z6720 u94 94),(R (R Z2131 u73 73) u106 106),(R (R Z2131 u73 73) u106 106)⟩,(R u127 Z3162 127),Z4340⟩,⟨⟨Z1027,Z5659,Z1027,Z1027⟩,⟨Z2345,(R Z6935 u94 94),Z2345,Z2345⟩,(R u127 Z3300 127),(R Z4753 u78 78)⟩,⟨⟨Z1364,Z6018,Z1364,Z1364⟩,⟨Z2594,(R Z7486 u118 118),Z2594,Z2594⟩,Z3683,(R (R Z5066 u78 78) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z5096 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1503,Z6088,Z1503,Z1503⟩,⟨Z2678,(R Z7655 u92 92),Z2678,Z2678⟩,Z3760⟩,⟨⟨(R Z400 u88 88),Z5263,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1886,Z6590,Z1886,Z1886⟩,⟨(R Z2991 u26 26),Z7787,(R Z2991 u26 26),(R Z2991 u26 26)⟩,Z4040⟩,⟨⟨(R u79 Z793 79),Z5407,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2210,(R (R Z6818 u92 92) u94 94),Z2210,Z2210⟩,(R (R (R Z3225 u94 94) u118 118) u122 122),Z4492⟩,⟨⟨Z1086,Z5747,Z1086,Z1086⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7005,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3467,Z4791⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z5144 u78 78),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6291 u122 122),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2743 113),(R (R Z7685 u92 92) u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3816⟩,⟨⟨(R u76 (R u74 Z606 74) 76),Z5307,(R u76 (R u74 Z606 74) 76),(R u76 (R u74 Z606 74) 76)⟩,⟨(R u102 Z1968 102),(R Z6667 u118 118),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z3068,(R (R Z7817 u118 118) u122 122),Z3068,Z3068⟩,(R Z4188 u78 78)⟩,⟨⟨Z949,Z5456,Z949,Z949⟩,⟨Z2243,(R Z6836 u94 94),Z2243,Z2243⟩,(R u127 Z3254 127),Z4636⟩,⟨⟨(R Z1180 u88 88),(R Z5841 u106 106),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2503,(R Z7348 u94 94),Z2503,Z2503⟩,Z3561,Z4812⟩⟩,⟨⟨⟨Z247,Z5196,Z247,Z247⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6494 u94 94),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 Z2823 63),(R Z7724 u94 94),(R u63 Z2823 63),(R u63 Z2823 63)⟩,Z3861⟩,⟨⟨(R Z696 u10 10),Z5341,(R Z696 u10 10),(R Z696 u10 10)⟩,⟨(R u104 (R u102 Z2070 102) 104),(R Z6699 u122 122),(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R (R Z3121 u92 92) u122 122),(R (R Z7852 u118 118) u122 122),(R (R Z3121 u92 92) u122 122),(R (R Z3121 u92 92) u122 122)⟩,Z4264⟩,⟨⟨Z980,Z5605,Z980,Z980⟩,⟨Z2300,Z6870,Z2300,Z2300⟩,(R u63 Z3272 63),Z4696⟩,⟨⟨(R u24 Z1198 24),Z5955,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z7434 u94 94),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3637,Z4890⟩⟩,⟨⟨⟨(R u79 Z334 79),Z5220,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1815 u100 100),Z6551,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u104 Z2902 104),(R Z7757 u118 118),(R u104 Z2902 104),(R u104 Z2902 104)⟩,Z3885⟩,⟨⟨(R u79 Z750 79),Z5367,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2137,Z6728,Z2137,Z2137⟩,(R u127 Z3166 127),Z4356⟩,⟨⟨Z1052,(R Z5692 u106 106),Z1052,Z1052⟩,⟨Z2351,(R Z6973 u92 92),Z2351,Z2351⟩,Z3320,(R Z4765 u78 78)⟩,⟨⟨(R (R Z1390 u89 89) u92 92),(R Z6027 u122 122),(R (R Z1390 u89 89) u92 92),(R (R Z1390 u89 89) u92 92)⟩,⟨(R u113 Z2622 113),(R Z7600 u89 89),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3703,(R Z5071 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5080 u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1412,(R Z6059 u94 94),Z1412,Z1412⟩,⟨(R u113 Z2634 113),(R (R Z7640 u92 92) u94 94),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3722⟩,⟨⟨(R u79 Z346 79),Z5243,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u36 Z1826 36),Z6560,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u113 Z2952 113),(R Z7762 u122 122),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3984⟩,⟨⟨(R u79 Z757 79),Z5372,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2144,Z6769,Z2144,Z2144⟩,Z3186,Z4428⟩,⟨⟨Z1064,Z5729,Z1064,Z1064⟩,⟨Z2360,(R Z6983 u94 94),Z2360,Z2360⟩,Z3372,Z4772⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5125 u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1514,(R Z6099 u122 122),Z1514,Z1514⟩,⟨(R Z2694 u100 100),(R Z7662 u92 92),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3765⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z5289,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u102 Z1899 102),Z6611,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u63 Z3025 63),(R Z7792 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4132 u78 78)⟩,⟨⟨(R u90 (R u82 Z901 82) 90),Z5413,(R u90 (R u82 Z901 82) 90),(R u90 (R u82 Z901 82) 90)⟩,⟨Z2218,(R Z6824 u92 92),Z2218,Z2218⟩,(R u63 Z3233 63),Z4524⟩,⟨⟨(R u82 Z1108 82),Z5752,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7028,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3517,Z4797⟩⟩,⟨⟨⟨Z194,(R (R Z5173 u78 78) u106 106),Z194,Z194⟩,⟨Z1629,(R Z6347 u122 122),Z1629,Z1629⟩,⟨Z2764,(R Z7694 u94 94),Z2764,Z2764⟩,Z3830⟩,⟨⟨(R u15 Z621 15),Z5312,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1999 u40 40),(R Z6682 u118 118),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z3087,Z7837,Z3087,Z3087⟩,Z4211⟩,⟨⟨(R Z964 u81 81),Z5461,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u36 Z2250 36),Z6844,(R u36 Z2250 36),(R u36 Z2250 36)⟩,(R u127 Z3260 127),(R Z4652 u106 106)⟩,⟨⟨(R u24 Z1187 24),(R Z5850 u106 106),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R u49 Z2524 49),Z7359,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3595,Z4848⟩⟩,⟨⟨⟨(R Z271 u38 38),Z5204,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R (R (R Z1762 u66 66) u100 100) u106 106),(R Z6515 u94 94),(R (R (R Z1762 u66 66) u100 100) u106 106),(R (R (R Z1762 u66 66) u100 100) u106 106)⟩,⟨(R u127 Z2841 127),(R (R Z7731 u94 94) u122 122),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3873⟩,⟨⟨(R u15 Z731 15),Z5349,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2083,(R Z6704 u118 118),Z2083,Z2083⟩,(R u63 Z3128 63),Z4292⟩,⟨⟨(R u82 Z999 82),Z5641,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2327,(R Z6877 u122 122),Z2327,Z2327⟩,(R u127 Z3293 127),Z4716⟩,⟨⟨(R u24 Z1203 24),Z5991,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u49 Z2546 49),(R (R Z7442 u94 94) u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3654,Z4902⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5084 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1470,Z6067,Z1470,Z1470⟩,⟨(R u36 Z2661 36),(R Z7646 u92 92),(R u36 Z2661 36),(R u36 Z2661 36)⟩,Z3739⟩,⟨⟨(R u24 Z365 24),(R Z5251 u106 106),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u36 Z1833 36),(R Z6567 u122 122),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2976,(R Z7766 u118 118),Z2976,Z2976⟩,Z4007⟩,⟨⟨(R u15 Z766 15),(R Z5399 u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2153,(R Z6782 u94 94),Z2153,Z2153⟩,Z3196,Z4452⟩,⟨⟨(R Z1074 u81 81),(R Z5736 u106 106),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R Z2369 u38 38),Z6992,(R Z2369 u38 38),(R Z2369 u38 38)⟩,Z3452,Z4780⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5134 u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6250 u94 94),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2698 u100 100),(R (R Z7677 u92 92) u122 122),(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3774⟩,⟨⟨(R u79 Z556 79),(R Z5296 u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6619,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u127 Z3050 127),(R (R Z7796 u118 118) u122 122),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R Z4160 u78 78)⟩,⟨⟨Z917,Z5431,Z917,Z917⟩,⟨Z2230,(R (R Z6828 u92 92) u122 122),Z2230,Z2230⟩,(R u63 Z3247 63),Z4540⟩,⟨⟨Z1141,Z5824,Z1141,Z1141⟩,⟨(R Z2475 u40 40),(R Z7035 u122 122),(R Z2475 u40 40),(R Z2475 u40 40)⟩,Z3545,Z4802⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5183 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1659,(R Z6454 u92 92),Z1659,Z1659⟩,⟨(R Z2778 u38 38),(R Z7701 u94 94),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3847⟩,⟨⟨(R u79 Z659 79),Z5319,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u104 Z2009 104),(R Z6687 u122 122),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z3095,Z7843,Z3095,Z3095⟩,Z4232⟩,⟨⟨(R Z969 u81 81),Z5503,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u36 Z2259 36),Z6851,(R u36 Z2259 36),(R u36 Z2259 36)⟩,(R u63 Z3265 63),(R Z4668 u106 106)⟩,⟨⟨(R u24 Z1191 24),Z5859,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R u113 Z2528 113),(R Z7390 u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3615,Z4854⟩⟩,⟨⟨⟨(R u102 Z289 102),Z5209,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u36 Z1772 36),(R (R Z6526 u94 94) u118 118),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨Z2855,Z7738,Z2855,Z2855⟩,Z3878⟩,⟨⟨(R u79 Z743 79),(R Z5356 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2104,(R Z6708 u122 122),Z2104,Z2104⟩,(R u127 Z3152 127),Z4308⟩,⟨⟨(R (R Z1021 u88 88) u92 92),Z5655,(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z2342,(R Z6882 u122 122),Z2342,Z2342⟩,(R u127 Z3297 127),Z4732⟩,⟨⟨(R Z1260 u26 26),Z6014,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u113 Z2570 113),Z7456,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3666,(R Z5061 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81),(R Z5090 u78 78),(R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81),(R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81)⟩,⟨(R (R Z1496 u89 89) u94 94),Z6083,(R (R Z1496 u89 89) u94 94),(R (R Z1496 u89 89) u94 94)⟩,⟨(R u36 Z2666 36),(R (R Z7650 u92 92) u118 118),(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3756⟩,⟨⟨(R u104 Z392 104),Z5260,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R (R u36 Z1843 36) u40 40),Z6586,(R (R u36 Z1843 36) u40 40),(R (R u36 Z1843 36) u40 40)⟩,⟨(R Z2988 u26 26),Z7782,(R Z2988 u26 26),(R Z2988 u26 26)⟩,Z4028⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z5404,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z2198,(R Z6808 u89 89),Z2198,Z2198⟩,Z3201,Z4472⟩,⟨⟨(R u24 Z1079 24),Z5741,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R u102 Z2382 102),Z6998,(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3462,Z4784⟩⟩,⟨⟨⟨Z141,(R Z5140 u78 78),Z141,Z141⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6282,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2707 49),(R (R Z7681 u92 92) u122 122),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3811⟩,⟨⟨(R u76 Z600 76),Z5301,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z6659,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u127 Z3061 127),(R Z7811 u122 122),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z4176 u78 78)⟩,⟨⟨Z940,(R Z5447 u106 106),Z940,Z940⟩,⟨Z2240,(R Z6833 u94 94),Z2240,Z2240⟩,(R u127 Z3251 127),(R Z4624 u106 106)⟩,⟨⟨(R Z1176 u88 88),(R Z5838 u106 106),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2479 u40 40),(R Z7338 u92 92),(R Z2479 u40 40),(R Z2479 u40 40)⟩,Z3553,Z4809⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z5192 u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6486 u92 92) u118 118),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u63 Z2814 63),(R Z7709 u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3858⟩,⟨⟨(R Z693 u10 10),Z5324,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u104 (R u102 Z2060 102) 104),(R Z6695 u118 118),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨Z3114,(R (R Z7848 u118 118) u122 122),Z3114,Z3114⟩,Z4248⟩,⟨⟨(R u24 Z977 24),Z5597,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R u76 Z2287 76),(R Z6855 u122 122),(R u76 Z2287 76),(R u76 Z2287 76)⟩,(R u63 Z3269 63),Z4684⟩,⟨⟨(R u24 Z1195 24),Z5870,(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨(R u113 Z2534 113),(R Z7424 u92 92),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3620,Z4858⟩⟩,⟨⟨⟨(R u15 Z320 15),Z5217,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1812 u100 100),Z6538,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u24 Z2872 24),Z7754,(R u24 Z2872 24),(R u24 Z2872 24)⟩,Z3882⟩,⟨⟨(R u79 Z747 79),Z5362,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z2133 u73 73) u106 106),Z6721,(R (R Z2133 u73 73) u106 106),(R (R Z2133 u73 73) u106 106)⟩,(R u127 Z3163 127),(R Z4344 u106 106)⟩,⟨⟨Z1046,Z5660,Z1046,Z1046⟩,⟨Z2347,(R Z6944 u118 118),Z2347,Z2347⟩,Z3316,(R Z4756 u78 78)⟩,⟨⟨Z1366,(R Z6022 u118 118),Z1366,Z1366⟩,⟨(R u49 Z2598 49),(R (R Z7573 u89 89) u92 92),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3684,(R Z5068 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R Z5099 u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1504,Z6090,Z1504,Z1504⟩,⟨Z2680,(R Z7656 u92 92),Z2680,Z2680⟩,Z3761⟩,⟨⟨(R u1 Z426 1),Z5264,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1892 u38 38),(R Z6595 u118 118),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z3018,Z7788,Z3018,Z3018⟩,Z4044⟩,⟨⟨(R u79 Z794 79),Z5408,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2211,(R Z6819 u92 92),Z2211,Z2211⟩,(R (R Z3226 u94 94) u122 122),Z4500⟩,⟨⟨(R u24 Z1090 24),Z5748,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7006,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3498,(R Z4792 u106 106)⟩⟩,⟨⟨⟨Z173,(R Z5145 u78 78),Z173,Z173⟩,⟨Z1606,Z6310,Z1606,Z1606⟩,⟨(R u113 Z2744 113),(R (R Z7686 u92 92) u122 122),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3817⟩,⟨⟨(R u76 Z609 76),Z5308,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R (R u102 Z1975 102) u118 118),(R Z6671 u122 122),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨Z3071,Z7833,Z3071,Z3071⟩,Z4192⟩,⟨⟨Z950,(R Z5457 u106 106),Z950,Z950⟩,⟨(R u36 Z2244 36),(R (R Z6837 u94 94) u118 118),(R u36 Z2244 36),(R u36 Z2244 36)⟩,(R u127 Z3255 127),Z4640⟩,⟨⟨(R u24 Z1183 24),(R Z5843 u106 106),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨(R u49 Z2510 49),(R Z7349 u94 94),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3572,Z4827⟩⟩,⟨⟨⟨Z249,Z5197,Z249,Z249⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6495 u94 94),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 Z2826 63),(R (R Z7725 u94 94) u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3863⟩,⟨⟨(R Z697 u10 10),Z5344,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u104 (R u102 Z2071 102) 104),(R Z6700 u122 122),(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,(R Z3122 u92 92),Z4268⟩,⟨⟨(R u24 Z987 24),Z5607,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2312,(R Z6873 u122 122),Z2312,Z2312⟩,(R u63 Z3273 63),Z4700⟩,⟨⟨(R u24 Z1199 24),Z5966,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2541,(R Z7435 u94 94),Z2541,Z2541⟩,Z3639,Z4891⟩⟩,⟨⟨⟨(R u79 Z340 79),Z5221,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1817,Z6555,Z1817,Z1817⟩,⟨(R (R Z2907 u88 88) u118 118),(R Z7758 u122 122),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩,Z3886⟩,⟨⟨(R u79 Z751 79),Z5368,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2138,(R Z6729 u118 118),Z2138,Z2138⟩,Z3177,Z4360⟩,⟨⟨Z1053,Z5701,Z1053,Z1053⟩,⟨Z2352,(R Z6977 u92 92),Z2352,Z2352⟩,Z3324,(R Z4767 u78 78)⟩,⟨⟨(R Z1393 u89 89),Z6038,(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨(R u113 Z2623 113),(R (R Z7633 u92 92) u94 94),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3716,(R Z5072 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5081 u78 78) u106 106),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z1418 u12 12) u26 26),Z6062,(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨(R u113 Z2635 113),(R (R (R Z7641 u92 92) u94 94) u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3724⟩,⟨⟨Z349,Z5244,Z349,Z349⟩,⟨(R u36 Z1827 36),(R Z6562 u118 118),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u113 Z2955 113),Z7763,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3988⟩,⟨⟨(R u15 Z760 15),Z5393,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2147,Z6774,Z2147,Z2147⟩,Z3190,Z4440⟩,⟨⟨(R Z1070 u81 81),Z5731,(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z2361,(R Z6987 u94 94),Z2361,Z2361⟩,Z3380,Z4773⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5126 u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1515,Z6234,Z1515,Z1515⟩,⟨Z2695,(R Z7673 u92 92),Z2695,Z2695⟩,Z3769⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z5292 u106 106),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u102 Z1905 102),Z6615,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u63 Z3037 63),(R Z7793 u122 122),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4140 u78 78)⟩,⟨⟨(R u90 (R u82 Z905 82) 90),Z5414,(R u90 (R u82 Z905 82) 90),(R u90 (R u82 Z905 82) 90)⟩,⟨Z2223,(R Z6825 u92 92),Z2223,Z2223⟩,(R u63 Z3234 63),(R Z4528 u106 106)⟩,⟨⟨(R (R (R Z1126 u88 88) u94 94) u118 118),(R Z5818 u106 106),(R (R (R Z1126 u88 88) u94 94) u118 118),(R (R (R Z1126 u88 88) u94 94) u118 118)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7029 u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3519,Z4798⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5174 u78 78) u106 106),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R (R Z1653 u88 88) u92 92) u94 94),(R Z6410 u89 89),(R (R (R Z1653 u88 88) u92 92) u94 94),(R (R (R Z1653 u88 88) u92 92) u94 94)⟩,⟨Z2768,(R (R Z7695 u94 94) u118 118),Z2768,Z2768⟩,Z3831⟩,⟨⟨(R u15 Z622 15),Z5314,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z2001 u40 40),(R Z6683 u118 118),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z3091,(R Z7839 u122 122),Z3091,Z3091⟩,Z4212⟩,⟨⟨(R Z965 u81 81),Z5462,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R u36 Z2253 36),Z6845,(R u36 Z2253 36),(R u36 Z2253 36)⟩,(R u127 Z3261 127),(R Z4656 u106 106)⟩,⟨⟨(R u24 Z1188 24),Z5853,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨(R u113 Z2525 113),Z7365,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3596,Z4851⟩⟩,⟨⟨⟨(R Z273 u38 38),Z5205,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1765,(R Z6520 u94 94),Z1765,Z1765⟩,⟨(R u127 Z2847 127),(R (R (R Z7732 u94 94) u118 118) u122 122),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3874⟩,⟨⟨(R u15 Z735 15),Z5350,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2084,(R Z6705 u122 122),Z2084,Z2084⟩,(R u63 Z3136 63),Z4296⟩,⟨⟨(R u82 Z1000 82),Z5648,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z2328,Z6878,Z2328,Z2328⟩,(R u127 Z3294 127),Z4720⟩,⟨⟨(R u24 Z1204 24),Z5994,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u49 Z2547 49),(R (R Z7443 u94 94) u122 122),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3656,(R Z5057 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5085 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1471,Z6071,Z1471,Z1471⟩,⟨(R u36 Z2663 36),(R Z7647 u92 92),(R u36 Z2663 36),(R u36 Z2663 36)⟩,Z3742⟩,⟨⟨(R Z375 u40 40),Z5255,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u36 Z1834 36),Z6571,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2977,(R Z7767 u122 122),Z2977,Z2977⟩,Z4008⟩,⟨⟨(R u15 Z767 15),(R Z5400 u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2189,(R Z6791 u118 118),Z2189,Z2189⟩,Z3197,Z4456⟩,⟨⟨(R Z1075 u81 81),(R Z5737 u106 106),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R Z2372 u38 38),Z6995,(R Z2372 u38 38),(R Z2372 u38 38)⟩,Z3456,Z4781⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5135 u78 78),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6255,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2699 u100 100),(R Z7678 u92 92),(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3778⟩,⟨⟨(R u79 Z557 79),(R Z5297 u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z6620,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u127 Z3051 127),Z7803,(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R (R Z4164 u78 78) u106 106)⟩,⟨⟨Z922,Z5432,Z922,Z922⟩,⟨Z2236,(R Z6829 u94 94),Z2236,Z2236⟩,(R u127 Z3248 127),Z4544⟩,⟨⟨Z1167,Z5828,Z1167,Z1167⟩,⟨(R Z2476 u40 40),(R (R Z7332 u92 92) u94 94),(R Z2476 u40 40),(R Z2476 u40 40)⟩,Z3546,Z4805⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z5186 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6455 u92 92),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2779 u38 38),(R Z7702 u94 94),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3848⟩,⟨⟨(R u79 Z660 79),(R Z5320 u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z2029,Z6690,Z2029,Z2029⟩,⟨Z3096,(R Z7845 u122 122),Z3096,Z3096⟩,Z4236⟩,⟨⟨Z970,Z5506,Z970,Z970⟩,⟨Z2274,Z6852,Z2274,Z2274⟩,(R u63 Z3266 63),(R Z4672 u106 106)⟩,⟨⟨(R u24 Z1192 24),Z5860,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R u113 Z2530 113),(R Z7395 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3616,Z4855⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u78 78),Z5210,(R (R Z294 u66 66) u78 78),(R (R Z294 u66 66) u78 78)⟩,⟨Z1791,(R (R Z6531 u94 94) u122 122),Z1791,Z1791⟩,⟨Z2859,(R Z7739 u118 118),Z2859,Z2859⟩,Z3879⟩,⟨⟨(R u79 Z744 79),Z5359,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2108,(R (R Z6711 u118 118) u122 122),Z2108,Z2108⟩,(R u127 Z3153 127),Z4320⟩,⟨⟨Z1023,(R Z5656 u106 106),Z1023,Z1023⟩,⟨Z2343,(R (R Z6883 u118 118) u122 122),Z2343,Z2343⟩,(R u127 Z3298 127),(R Z4751 u78 78)⟩,⟨⟨Z1341,Z6015,Z1341,Z1341⟩,⟨(R u113 (R u82 Z2571 82) 113),(R Z7459 u118 118),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,Z3668,(R Z5062 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5091 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1497 u94 94),Z6086,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u36 Z2667 36),(R (R Z7651 u92 92) u122 122),(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3758⟩,⟨⟨(R u104 Z394 104),(R Z5261 u106 106),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1871,Z6587,Z1871,Z1871⟩,⟨(R Z2989 u26 26),Z7783,(R Z2989 u26 26),(R Z2989 u26 26)⟩,Z4032⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z5405,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z2203,(R Z6809 u89 89),Z2203,Z2203⟩,Z3203,Z4484⟩,⟨⟨(R u24 Z1080 24),Z5742,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R u102 Z2388 102),(R Z6999 u118 118),(R u102 Z2388 102),(R u102 Z2388 102)⟩,Z3463,Z4786⟩⟩,⟨⟨⟨(R u36 Z157 36),(R (R Z5141 u78 78) u106 106),(R u36 Z157 36),(R u36 Z157 36)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6286 u118 118),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2719 49),(R Z7682 u92 92),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3813⟩,⟨⟨(R u76 (R u74 Z602 74) 76),Z5303,(R u76 (R u74 Z602 74) 76),(R u76 (R u74 Z602 74) 76)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6660,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u127 Z3062 127),(R Z7814 u122 122),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4180 u78 78)⟩,⟨⟨Z941,Z5448,Z941,Z941⟩,⟨Z2241,(R Z6834 u94 94),Z2241,Z2241⟩,(R u127 Z3252 127),Z4628⟩,⟨⟨(R Z1177 u88 88),(R Z5839 u106 106),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u104 Z2491 104),(R Z7340 u92 92),(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3555,Z4810⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5193,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6490 u92 92) u122 122),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u63 Z2815 63),(R Z7718 u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3859⟩,⟨⟨(R Z694 u10 10),Z5325,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u104 Z2064 104),(R Z6696 u118 118),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R (R Z3119 u92 92) u122 122),(R Z7850 u122 122),(R (R Z3119 u92 92) u122 122),(R (R Z3119 u92 92) u122 122)⟩,Z4252⟩,⟨⟨Z978,(R Z5601 u106 106),Z978,Z978⟩,⟨(R (R Z2289 u100 100) u106 106),(R Z6862 u122 122),(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,(R u63 Z3270 63),Z4688⟩,⟨⟨(R u24 Z1196 24),Z5872,(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨(R u113 Z2535 113),(R Z7429 u92 92),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3632,Z4880⟩⟩,⟨⟨⟨(R u79 Z328 79),Z5218,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1813 u100 100),Z6539,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2880 u40 40),Z7755,(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3883⟩,⟨⟨(R u79 Z748 79),Z5365,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z2134 u73 73) u106 106),Z6722,(R (R Z2134 u73 73) u106 106),(R (R Z2134 u73 73) u106 106)⟩,(R u127 Z3164 127),Z4348⟩,⟨⟨Z1048,Z5661,Z1048,Z1048⟩,⟨Z2348,(R (R Z6969 u89 89) u118 118),Z2348,Z2348⟩,Z3317,(R Z4757 u78 78)⟩,⟨⟨(R (R Z1388 u89 89) u92 92),(R Z6023 u118 118),(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,⟨(R u49 Z2610 49),(R (R Z7583 u89 89) u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3686,(R Z5069 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R Z5101 u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1508,Z6091,Z1508,Z1508⟩,⟨Z2684,(R Z7657 u92 92),Z2684,Z2684⟩,Z3762⟩,⟨⟨Z512,Z5265,Z512,Z512⟩,⟨(R Z1893 u38 38),(R Z6599 u122 122),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z3019 63),(R Z7789 u118 118),(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z4048⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5409,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2212,(R Z6820 u92 92),Z2212,Z2212⟩,(R (R Z3227 u94 94) u118 118),Z4504⟩,⟨⟨(R u24 Z1091 24),Z5749,(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7007 u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3500,Z4793⟩⟩,⟨⟨⟨(R u76 Z175 76),(R Z5146 u78 78),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u24 Z1617 24),Z6311,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2745 113),(R Z7688 u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3823⟩,⟨⟨(R (R u76 Z616 76) u92 92),Z5309,(R (R u76 Z616 76) u92 92),(R (R u76 Z616 76) u92 92)⟩,⟨Z1977,Z6674,Z1977,Z1977⟩,⟨Z3075,Z7834,Z3075,Z3075⟩,Z4196⟩,⟨⟨Z960,Z5458,Z960,Z960⟩,⟨Z2245,(R (R Z6838 u94 94) u122 122),Z2245,Z2245⟩,(R u127 Z3256 127),Z4644⟩,⟨⟨(R u24 Z1184 24),(R Z5846 u106 106),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨(R u49 Z2511 49),(R Z7350 u94 94),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3575,Z4835⟩⟩,⟨⟨⟨Z258,Z5200,Z258,Z258⟩,⟨Z1712,(R Z6498 u94 94),Z1712,Z1712⟩,⟨(R u127 Z2834 127),(R (R Z7726 u94 94) u122 122),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3864⟩,⟨⟨(R u15 Z726 15),(R Z5345 u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u104 (R u102 Z2072 102) 104),(R Z6701 u118 118),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,(R (R Z3123 u92 92) u122 122),Z4272⟩,⟨⟨(R u24 Z988 24),(R Z5635 u106 106),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2315,Z6874,Z2315,Z2315⟩,(R u63 Z3274 63),Z4704⟩,⟨⟨(R u24 Z1200 24),(R Z5982 u92 92),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R u49 Z2542 49),(R Z7439 u94 94),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3641,Z4898⟩⟩,⟨⟨⟨(R u79 Z341 79),Z5235,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u36 Z1820 36),Z6556,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u49 Z2920 49),Z7759,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3930⟩,⟨⟨(R u79 Z752 79),Z5369,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2139,(R Z6730 u122 122),Z2139,Z2139⟩,Z3182,Z4364⟩,⟨⟨Z1057,Z5704,Z1057,Z1057⟩,⟨Z2354,(R Z6979 u92 92),Z2354,Z2354⟩,Z3325,Z4768⟩,⟨⟨Z1399,Z6039,Z1399,Z1399⟩,⟨(R u113 Z2624 113),(R (R Z7634 u92 92) u94 94),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3718,(R Z5073 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5082 u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1447,Z6063,Z1447,Z1447⟩,⟨(R u113 Z2636 113),(R (R (R Z7642 u92 92) u94 94) u122 122),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3733⟩,⟨⟨Z353,Z5246,Z353,Z353⟩,⟨(R u36 Z1828 36),(R Z6563 u118 118),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R (R Z2961 u89 89) u122 122),(R Z7764 u118 118),(R (R Z2961 u89 89) u122 122),(R (R Z2961 u89 89) u122 122)⟩,Z3992⟩,⟨⟨(R u15 Z761 15),Z5394,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2148,Z6776,Z2148,Z2148⟩,Z3194,(R Z4444 u106 106)⟩,⟨⟨(R Z1071 u81 81),(R Z5732 u106 106),(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨Z2364,(R Z6989 u94 94),Z2364,Z2364⟩,Z3395,(R Z4777 u106 106)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5127 u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1516,(R Z6242 u89 89),Z1516,Z1516⟩,⟨(R Z2696 u100 100),(R Z7674 u92 92),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3771⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z5294 u106 106),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u102 Z1906 102),Z6616,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z3045 127),(R Z7794 u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z4144 u78 78)⟩,⟨⟨(R u90 (R u82 Z908 82) 90),Z5415,(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨Z2224,(R Z6826 u92 92),Z2224,Z2224⟩,(R u63 Z3237 63),Z4532⟩,⟨⟨Z1129,(R Z5819 u106 106),Z1129,Z1129⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7030 u122 122),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3524,Z4800⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5177 u78 78) u106 106),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1655 u92 92) u94 94),(R Z6430 u89 89),(R (R Z1655 u92 92) u94 94),(R (R Z1655 u92 92) u94 94)⟩,⟨(R Z2776 u38 38),(R Z7699 u94 94),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3842⟩,⟨⟨(R u15 Z634 15),Z5315,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z2002 u40 40),(R Z6685 u122 122),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z3092,(R Z7841 u122 122),Z3092,Z3092⟩,Z4224⟩,⟨⟨(R Z966 u81 81),Z5463,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2254,(R Z6846 u118 118),Z2254,Z2254⟩,(R u127 Z3263 127),(R Z4660 u106 106)⟩,⟨⟨(R u24 Z1189 24),Z5857,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R u113 Z2526 113),Z7367,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3613,(R Z4852 u106 106)⟩⟩,⟨⟨⟨(R u102 Z277 102),Z5206,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u36 Z1770 36),(R Z6522 u94 94),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u127 Z2850 127),Z7736,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3875⟩,⟨⟨(R u15 Z741 15),Z5351,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2089,(R Z6706 u122 122),Z2089,Z2089⟩,(R u63 Z3140 63),Z4300⟩,⟨⟨Z1006,Z5650,Z1006,Z1006⟩,⟨Z2338,(R Z6880 u122 122),Z2338,Z2338⟩,(R u127 Z3295 127),Z4724⟩,⟨⟨(R u24 Z1205 24),Z5999,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u49 Z2549 49),Z7448,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3661,(R Z5058 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5086 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1494 u89 89) u94 94),Z6079,(R (R Z1494 u89 89) u94 94),(R (R Z1494 u89 89) u94 94)⟩,⟨(R u36 Z2664 36),(R Z7648 u92 92),(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3745⟩,⟨⟨(R u104 Z383 104),Z5256,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u36 Z1838 36),Z6579,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2979,(R (R Z7768 u118 118) u122 122),Z2979,Z2979⟩,Z4020⟩,⟨⟨(R u15 Z768 15),(R Z5401 u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2192,(R (R Z6806 u89 89) u92 92),Z2192,Z2192⟩,Z3198,Z4460⟩,⟨⟨Z1076,Z5739,Z1076,Z1076⟩,⟨(R u102 Z2376 102),Z6996,(R u102 Z2376 102),(R u102 Z2376 102)⟩,Z3458,Z4782⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5136 u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6279,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2705 49),(R Z7679 u92 92),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3794⟩,⟨⟨(R u76 (R u74 Z593 74) 76),Z5299,(R u76 (R u74 Z593 74) 76),(R u76 (R u74 Z593 74) 76)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z6623 u118 118),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u127 Z3056 127),Z7809,(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4168 u78 78)⟩,⟨⟨Z935,Z5440,Z935,Z935⟩,⟨Z2237,(R Z6830 u94 94),Z2237,Z2237⟩,(R u127 Z3249 127),Z4548⟩,⟨⟨Z1168,Z5833,Z1168,Z1168⟩,⟨Z2477,(R Z7333 u92 92),Z2477,Z2477⟩,Z3547,(R Z4806 u106 106)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z5189 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6474 u92 92),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2806,(R (R Z7703 u94 94) u118 118),Z2806,Z2806⟩,Z3849⟩,⟨⟨(R (R Z669 u73 73) u78 78),Z5321,(R (R Z669 u73 73) u78 78),(R (R Z669 u73 73) u78 78)⟩,⟨(R u104 (R u102 Z2058 102) 104),Z6691,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨Z3097,(R Z7846 u118 118),Z3097,Z3097⟩,Z4240⟩,⟨⟨(R u24 Z975 24),Z5507,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R u76 Z2275 76),Z6853,(R u76 Z2275 76),(R u76 Z2275 76)⟩,(R u63 Z3267 63),Z4676⟩,⟨⟨(R u24 Z1193 24),Z5865,(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨(R u113 Z2531 113),(R Z7396 u122 122),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3618,Z4856⟩⟩,⟨⟨⟨(R u15 Z308 15),Z5211,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1808,Z6534,Z1808,Z1808⟩,⟨Z2860,(R Z7740 u122 122),Z2860,Z2860⟩,Z3880⟩,⟨⟨(R u79 Z745 79),Z5360,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2121,(R Z6719 u92 92),Z2121,Z2121⟩,(R u127 Z3154 127),Z4328⟩,⟨⟨Z1025,Z5657,Z1025,Z1025⟩,⟨Z2344,(R Z6930 u118 118),Z2344,Z2344⟩,(R u127 Z3299 127),(R Z4752 u78 78)⟩,⟨⟨Z1343,Z6016,Z1343,Z1343⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z7481 u118 118),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,Z3680,(R Z5065 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z5095 u78 78) u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1502,Z6087,Z1502,Z1502⟩,⟨Z2669,(R Z7654 u92 92),Z2669,Z2669⟩,Z3759⟩,⟨⟨(R u104 Z397 104),Z5262,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1885,Z6588,Z1885,Z1885⟩,⟨(R Z2990 u26 26),Z7784,(R Z2990 u26 26),(R Z2990 u26 26)⟩,Z4036⟩,⟨⟨(R u79 Z792 79),Z5406,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2204,(R Z6813 u89 89),Z2204,Z2204⟩,(R (R Z3224 u118 118) u122 122),(R Z4488 u106 106)⟩,⟨⟨Z1085,Z5744,Z1085,Z1085⟩,⟨(R (R Z2397 u78 78) u106 106),Z7004,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,Z3465,Z4788⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z5142 u78 78),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6290 u122 122),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2739 113),(R (R Z7684 u92 92) u122 122),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3814⟩,⟨⟨(R u76 (R u74 Z604 74) 76),Z5304,(R u76 (R u74 Z604 74) 76),(R u76 (R u74 Z604 74) 76)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z6664,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u127 Z3063 127),(R Z7816 u122 122),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4184 u78 78)⟩,⟨⟨Z948,Z5453,Z948,Z948⟩,⟨Z2242,(R Z6835 u94 94),Z2242,Z2242⟩,(R u127 Z3253 127),Z4632⟩,⟨⟨(R Z1179 u88 88),(R Z5840 u106 106),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u104 Z2498 104),(R (R Z7341 u92 92) u118 118),(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3559,Z4811⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5195,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6491 u92 92) u122 122),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u63 Z2820 63),(R Z7720 u94 94),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3860⟩,⟨⟨Z695,Z5326,Z695,Z695⟩,⟨(R u104 Z2066 104),(R Z6697 u122 122),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R (R Z3120 u92 92) u122 122),(R (R Z7851 u118 118) u122 122),(R (R Z3120 u92 92) u122 122),(R (R Z3120 u92 92) u122 122)⟩,Z4256⟩,⟨⟨Z979,Z5604,Z979,Z979⟩,⟨Z2295,Z6869,Z2295,Z2295⟩,(R u63 Z3271 63),Z4692⟩,⟨⟨(R u24 Z1197 24),Z5954,(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨(R u113 Z2537 113),(R (R Z7432 u92 92) u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3635,(R Z4886 u106 106)⟩⟩,⟨⟨⟨(R u79 Z331 79),Z5219,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1814 u100 100),Z6547,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u104 Z2891 104),Z7756,(R u104 Z2891 104),(R u104 Z2891 104)⟩,Z3884⟩,⟨⟨(R u79 Z749 79),(R Z5366 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z2135 u73 73),Z6726,(R Z2135 u73 73),(R Z2135 u73 73)⟩,(R u127 Z3165 127),Z4352⟩,⟨⟨Z1051,Z5662,Z1051,Z1051⟩,⟨Z2349,(R (R Z6971 u92 92) u94 94),Z2349,Z2349⟩,Z3318,(R Z4764 u78 78)⟩,⟨⟨(R (R Z1389 u89 89) u92 92),(R Z6026 u122 122),(R (R Z1389 u89 89) u92 92),(R (R Z1389 u89 89) u92 92)⟩,⟨(R u113 Z2621 113),(R (R Z7585 u89 89) u94 94),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3701,(R Z5070 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R Z5115 u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1509,Z6092,Z1509,Z1509⟩,⟨Z2686,(R (R Z7658 u92 92) u118 118),Z2686,Z2686⟩,Z3763⟩,⟨⟨(R u15 Z524 15),Z5266,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1894 u38 38),Z6607,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z3023 63),(R Z7790 u122 122),(R u63 Z3023 63),(R u63 Z3023 63)⟩,(R Z4124 u78 78)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5411,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2214,(R Z6821 u92 92),Z2214,Z2214⟩,(R (R (R Z3228 u94 94) u118 118) u122 122),Z4508⟩,⟨⟨(R u24 Z1092 24),Z5750,(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7022,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3501,Z4795⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z5147 u78 78),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u24 Z1623 24),Z6330,(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R Z2750 u118 118),(R Z7691 u94 94),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3828⟩,⟨⟨Z618,Z5310,Z618,Z618⟩,⟨Z1989,Z6675,Z1989,Z1989⟩,⟨Z3085,(R Z7835 u118 118),Z3085,Z3085⟩,Z4204⟩,⟨⟨Z961,Z5459,Z961,Z961⟩,⟨(R u36 Z2247 36),Z6839,(R u36 Z2247 36),(R u36 Z2247 36)⟩,(R u127 Z3257 127),Z4648⟩,⟨⟨(R u24 Z1185 24),(R Z5848 u106 106),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨(R u49 Z2515 49),(R (R Z7352 u94 94) u122 122),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3581,Z4836⟩⟩,⟨⟨⟨Z261,(R Z5201 u106 106),Z261,Z261⟩,⟨(R u36 Z1726 36),(R Z6511 u94 94),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u127 Z2837 127),(R Z7727 u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3866⟩,⟨⟨(R u15 Z727 15),Z5346,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u104 Z2076 104),(R Z6702 u118 118),(R u104 Z2076 104),(R u104 Z2076 104)⟩,Z3124,Z4284⟩,⟨⟨(R u24 Z989 24),(R Z5636 u106 106),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2318,Z6875,Z2318,Z2318⟩,(R u127 Z3291 127),Z4708⟩,⟨⟨(R u24 Z1201 24),(R Z5986 u94 94),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R u49 Z2543 49),(R Z7440 u94 94),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3642,Z4899⟩⟩,⟨⟨⟨(R u79 Z343 79),Z5236,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u36 Z1821 36),Z6558,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u49 Z2921 49),Z7760,(R u49 Z2921 49),(R u49 Z2921 49)⟩,(R Z3946 u106 106)⟩,⟨⟨(R u79 Z754 79),Z5370,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2141,(R Z6767 u92 92),Z2141,Z2141⟩,Z3184,Z4368⟩,⟨⟨Z1058,Z5706,Z1058,Z1058⟩,⟨Z2355,(R (R Z6980 u92 92) u118 118),Z2355,Z2355⟩,Z3326,Z4769⟩,⟨⟨Z1401,(R Z6054 u92 92),Z1401,Z1401⟩,⟨(R u113 Z2632 113),(R (R Z7638 u92 92) u94 94),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3719,(R Z5075 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21875 ok21875)
