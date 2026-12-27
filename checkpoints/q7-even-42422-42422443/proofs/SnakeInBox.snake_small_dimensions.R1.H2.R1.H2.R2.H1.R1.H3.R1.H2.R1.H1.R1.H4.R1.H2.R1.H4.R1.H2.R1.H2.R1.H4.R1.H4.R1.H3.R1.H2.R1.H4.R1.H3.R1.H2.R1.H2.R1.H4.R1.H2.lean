import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1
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
private def s29822 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3195219) (lf 891820483057057852) (lf 90117)) (node (lf 61026049810471) (lf 1008892084880736284) (lf 61026049810471) (lf 61026049810471)) (node (lf 1728595) (lf 8855401038958056620110) (lf 1728595) (lf 1728595)) (node (lf 13724936103172250681444) (lf 120952655151192) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 13624369291) (lf 3539325) (lf 13624369291) (lf 13624369291)) (node (lf 31339772796967) (lf 963865983540641832) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003407855819) (lf 1004400583371014164) (lf 138003407855819) (lf 138003407855819)) (node (lf 8255332443) (lf 7248248844) (lf 8255332443) (lf 8255332443))) (node (node (lf 188435) (lf 1008913531129298998) (lf 188435) (lf 188435)) (node (lf 68723839311925) (lf 1135030259721961512) (lf 68723839311925) (lf 68723839311925)) (node (lf 1925351) (lf 120959097602090) (lf 1925351) (lf 1925351)) (node (lf 8658067553) (lf 8117450179329202356244) (lf 8658067553) (lf 8658067553))) (node (node (lf 86441664369572614215221262) (lf 7379481334988652527632) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8486466157489704943750) (lf 9150449851752004452406) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943819) (lf 127556167467068) (lf 16040943819) (lf 16040943819)) (node (lf 3457321) (lf 1098986069003108394) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1204363) (lf 3277149) (lf 1044950569250865212) (lf 1204363)) (node (lf 32439284441139) (lf 8855247889082935050268) (lf 32439284441139) (lf 32439284441139)) (node (lf 14832787605) (lf 9298276029010826690656) (lf 14832787605) (lf 14832787605)) (node (lf 9298276040563618513076) (lf 1099000919389798492) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 5301985295) (lf 927848735286345744) (lf 5301985295) (lf 5301985295)) (node (lf 9076653868811560468630) (lf 1135006070465789992) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1567320846287716380) (lf 81370236518420) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 68727732084829) (lf 134148203937804) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 5972959253) (lf 1080973874818842696) (lf 5972959253) (lf 5972959253)) (node (lf 70922862567481) (lf 9298023799943902789678) (lf 70922862567481) (lf 70922862567481)) (node (lf 16443547845) (lf 1004410480989077554) (lf 16443547845) (lf 16443547845)) (node (lf 3162371) (lf 1098959680724369428) (lf 3162371) (lf 3162371))) (node (node (lf 1318945) (lf 8855247882485865283600) (lf 1318945) (lf 1318945)) (node (lf 15638012101) (lf 8855337977568157040698) (lf 15638012101) (lf 15638012101)) (node (lf 7449731119) (lf 107758515585092) (lf 7449731119) (lf 7449731119)) (node (lf 3375413) (lf 882803388063383602) (lf 3375413) (lf 3375413)))) (node (node (node (lf 319495) (lf 3211625) (lf 1044942872669519940) (lf 319495)) (node (lf 1089973376620331187) (lf 8855301932278463594524) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 65426915254355) (lf 105015306240012) (lf 65426915254355) (lf 65426915254355)) (node (lf 16577781975) (lf 81371108376588) (lf 16577781975) (lf 16577781975))) (node (node (lf 1812111379) (lf 105557411561507) (lf 1812111379) (lf 1812111379)) (node (lf 8120639541) (lf 1135009369000722472) (lf 8120639541) (lf 8120639541)) (node (lf 2072797) (lf 105014501015590) (lf 2072797) (lf 2072797)) (node (lf 140754468946164) (lf 1044916484390076436) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 14698127515) (lf 1117015865977405536) (lf 14698127515) (lf 14698127515)) (node (lf 1663171) (lf 8855274923874838855732) (lf 1663171) (lf 1663171)) (node (lf 16040911015) (lf 1004410481391730744) (lf 16040911015) (lf 16040911015)) (node (lf 3244301) (lf 1044926379994873894) (lf 3244301) (lf 3244301))) (node (node (lf 1008911880453062800) (lf 8855301925681393827856) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 129207314768011) (lf 9150512907644345892928) (lf 129207314768011) (lf 129207314768011)) (node (lf 1657395039200723048) (lf 108858027212870) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3350935) (lf 990889781804892210) (lf 3350935) (lf 3350935)))) (node (node (node (lf 335877) (lf 3228021) (lf 1044956067077619804) (lf 335877)) (node (lf 11363716799950966136882) (lf 8855401011470265925660) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 5973401673) (lf 14965997580) (lf 5973401673) (lf 5973401673)) (node (lf 136905775554745) (lf 882803388063301644) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14161436819) (lf 136347495235619) (lf 14161436819) (lf 14161436819)) (node (lf 32439015923739) (lf 963883575726948392) (lf 32439015923739) (lf 32439015923739)) (node (lf 106390194929471084095537184) (lf 105015708942378) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2105583) (lf 828743701202665492) (lf 2105583) (lf 2105583))) (node (node (lf 85837127537679366701088780) (lf 9297861653864642740240) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 56630687948871) (lf 9298086853637220974644) (lf 56630687948871) (lf 56630687948871)) (node (lf 108807751456828358694338600) (lf 107756703440956) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3473693) (lf 101159096746026) (lf 3473693) (lf 3473693))) (node (node (lf 127005875298439) (lf 9298140877041540218896) (lf 127005875298439) (lf 127005875298439)) (node (lf 8781650092016033906830) (lf 9298086864632337252424) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7718199347) (lf 1044946171204460618) (lf 7718199347) (lf 7718199347)) (node (lf 3260743) (lf 891813887195267128) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 90119) (lf 3178841) (lf 1044942872669356092) (lf 90119)) (node (lf 11142328850567594819598) (lf 6862972507520915324956) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12470512453668972421186) (lf 9298167932724164952142) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 13724936101522781798452) (lf 12818677848) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 9887580933094851559428) (lf 3441023) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 93696104730989123407757334) (lf 1116988373152940072) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8191345281055680184474) (lf 105013293056020) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980599027) (lf 107758045659148) (lf 16980599027) (lf 16980599027))) (node (node (lf 3691175955) (lf 1008913531397734458) (lf 3691175955) (lf 3691175955)) (node (lf 11658900734477227950108) (lf 6715425586424339398702) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1990851) (lf 127558314950698) (lf 1990851) (lf 1990851)) (node (lf 8658034753) (lf 891794095985967124) (lf 8658034753) (lf 8658034753))) (node (node (lf 1564833) (lf 8264925050528321617936) (lf 1564833) (lf 1564833)) (node (lf 4899528773) (lf 9298059833138968330294) (lf 4899528773) (lf 4899528773)) (node (lf 68727060930661) (lf 7248535612) (lf 68727060930661) (lf 68727060930661)) (node (lf 3260715) (lf 990902974870536234) (lf 3260715) (lf 3260715)))) (node (node (node (lf 106501) (lf 3440993) (lf 134148203937852) (lf 106501)) (node (lf 63225878437907) (lf 9150404801462079504412) (lf 63225878437907) (lf 63225878437907)) (node (lf 16443482309) (lf 107764958093380) (lf 16443482309) (lf 16443482309)) (node (lf 8121147479) (lf 1099005865245966440) (lf 8121147479) (lf 8121147479))) (node (node (lf 13892706443) (lf 85764591607836) (lf 13892706443) (lf 13892706443)) (node (lf 3825655861) (lf 963870381587218472) (lf 3825655861) (lf 3825655861)) (node (lf 139103322218715) (lf 1044916484390510612) (lf 139103322218715) (lf 139103322218715)) (node (lf 70926889558109) (lf 127550597431308) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 729145) (lf 1117005970372755534) (lf 729145) (lf 729145)) (node (lf 11806492703664705601568) (lf 9298086850338686091310) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7449944167) (lf 122607492595762) (lf 7449944167) (lf 7449944167)) (node (lf 3227907) (lf 909818389160345638) (lf 3227907) (lf 3227907))) (node (node (lf 6509830173) (lf 7600878292670588829712) (lf 6509830173) (lf 6509830173)) (node (lf 50033081278475) (lf 9298167921729048674362) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040943823) (lf 1044942878508122180) (lf 16040943823) (lf 16040943823)) (node (lf 3408183) (lf 990889780730888242) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2617434119) (lf 3260781) (lf 1044942872938086468) (lf 2617434119)) (node (lf 1482805) (lf 7896107269240841109532) (lf 1482805) (lf 1482805)) (node (lf 47834326425623) (lf 12818284556) (lf 47834326425623) (lf 47834326425623)) (node (lf 66528440393833) (lf 91263491948556) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 5570224147) (lf 109955995164712) (lf 5570224147) (lf 5570224147)) (node (lf 8120639529) (lf 981890277923356712) (lf 8120639529) (lf 8120639529)) (node (lf 1826911) (lf 1004410480183771174) (lf 1826911) (lf 1826911)) (node (lf 140754468896988) (lf 801722101559345172) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 14698111115) (lf 1135043458626453624) (lf 14698111115) (lf 14698111115)) (node (lf 1459205866317692932) (lf 8043645206227906461748) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 9076870068535266164902) (lf 105015709204536) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3457297) (lf 882796793678037030) (lf 3457297) (lf 3457297))) (node (node (lf 1482885) (lf 8043681215233716191248) (lf 1482885) (lf 1482885)) (node (lf 14832722117) (lf 9150548936441364922432) (lf 14832722117) (lf 14832722117)) (node (lf 17248952553) (lf 1044943978019749958) (lf 17248952553) (lf 17248952553)) (node (lf 3473729) (lf 882806686598266936) (lf 3473729) (lf 3473729)))) (node (node (node (lf 598033) (lf 3252619) (lf 598033) (lf 598033)) (node (lf 12416622771) (lf 8855446047466539712540) (lf 12416622771) (lf 12416622771)) (node (lf 8120967257) (lf 127558314950668) (lf 8120967257) (lf 8120967257)) (node (lf 136905641238713) (lf 1098976173398310924) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1946329093) (lf 878307492130979886) (lf 1946329093) (lf 1946329093)) (node (lf 138001260109979) (lf 1135020364117164072) (lf 138001260109979) (lf 138001260109979)) (node (lf 843877) (lf 14965768234) (lf 843877) (lf 843877)) (node (lf 2056431) (lf 9002839851673342902292) (lf 2056431) (lf 2056431))) (node (node (lf 121506572230805) (lf 837748699420753936) (lf 121506572230805) (lf 121506572230805)) (node (lf 98531217785703672605851654) (lf 9150566944242804670516) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136905372803273) (lf 108864469516348) (lf 136905372803273) (lf 136905372803273)) (node (lf 3408159) (lf 1044936275599491114) (lf 3408159) (lf 3408159))) (node (node (lf 126456052375686) (lf 9150666003643397701648) (lf 126456052375686) (lf 126456052375686)) (node (lf 1695889) (lf 9150548940839411433544) (lf 1695889) (lf 1695889)) (node (lf 16443662515) (lf 1098989367538212938) (lf 16443662515) (lf 16443662515)) (node (lf 3162443) (lf 909828287046959160) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359067) (lf 108857557303356) (lf 77978150488493595035746308)) (node (lf 1581231) (lf 9297942725255005323292) (lf 1581231) (lf 1581231)) (node (lf 14698602707) (lf 9150593984532266614870) (lf 14698602707) (lf 14698602707)) (node (lf 16980549875) (lf 134148203995224) (lf 16980549875) (lf 16980549875))) (node (node (lf 1206980094371930116) (lf 79167521841168) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 101717107859607) (lf 864790088797028392) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810525) (lf 882786897200971796) (lf 1810525) (lf 1810525)) (node (lf 16846315739) (lf 1098986069003108364) (lf 16846315739) (lf 16846315739))) (node (node (lf 14429642899) (lf 963877535526600768) (lf 14429642899) (lf 14429642899)) (node (lf 516151) (lf 7084369475098456277038) (lf 516151) (lf 516151)) (node (lf 7852597349) (lf 134155384815658) (lf 7852597349) (lf 7852597349)) (node (lf 17249050873) (lf 9002920916466635718676) (lf 17249050873) (lf 17249050873))) (node (node (lf 1564827) (lf 6715425569931664982032) (lf 1564827) (lf 1564827)) (node (lf 57730333745221) (lf 7379562422871689527354) (lf 57730333745221) (lf 57730333745221)) (node (lf 1639378441399517284) (lf 134155384815676) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3457327) (lf 127550328864810) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4630618117) (lf 3539297) (lf 127550597431356) (lf 4630618117)) (node (lf 92487031319405306755432466) (lf 8264979100320919928860) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 134155184259268) (lf 105013292728332) (lf 134155184259268) (lf 134155184259268)) (node (lf 7986798647) (lf 134155384815724) (lf 7986798647) (lf 7986798647))) (node (node (lf 1187857) (lf 981891931620196380) (lf 1187857) (lf 1187857)) (node (lf 3825655849) (lf 1135007169977434152) (lf 3825655849) (lf 3825655849)) (node (lf 14832853149) (lf 81371108990996) (lf 14832853149) (lf 14832853149)) (node (lf 68727329235005) (lf 747678906030800916) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 3959660571) (lf 1117010363385823267) (lf 3959660571) (lf 3959660571)) (node (lf 1153027620231119008) (lf 6863008549512073887796) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7449927719) (lf 1044957721042681906) (lf 7449927719) (lf 7449927719)) (node (lf 3293443) (lf 7231952430489609371686) (lf 3293443) (lf 3293443))) (node (node (lf 4362346513) (lf 7379535378184181071888) (lf 4362346513) (lf 4362346513)) (node (lf 12175328519691862294538) (lf 7896107289032050409536) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040714415) (lf 107759388057668) (lf 16040714415) (lf 16040714415)) (node (lf 3359035) (lf 7453367409167124955186) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11208417415) (lf 3285391) (lf 1044943972181147718) (lf 11208417415)) (node (lf 33538661834773) (lf 9150485866255372320796) (lf 33538661834773) (lf 33538661834773)) (node (lf 999917328870719638) (lf 107758515421196) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 66528305946681) (lf 1044926379994693644) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10134659219) (lf 117653516083240) (lf 10134659219) (lf 10134659219)) (node (lf 136902151184565) (lf 1135012667535654952) (lf 136902151184565) (lf 136902151184565)) (node (lf 778319) (lf 1004423674323501094) (lf 778319) (lf 778319)) (node (lf 1007735) (lf 8117369114535909539860) (lf 1007735) (lf 1007735))) (node (node (lf 15944730714125) (lf 6862891436130552741904) (lf 15944730714125) (lf 15944730714125)) (node (lf 1646789) (lf 7896107282434980642868) (lf 1646789) (lf 1646789)) (node (lf 66528037642341) (lf 1004423675531460664) (lf 66528037642341) (lf 66528037642341)) (node (lf 3227925) (lf 1098969576328855590) (lf 3227925) (lf 3227925))) (node (node (lf 1368103) (lf 9298059812248247402512) (lf 1368103) (lf 1368103)) (node (lf 61028197556295) (lf 9150593972437638709312) (lf 61028197556295) (lf 61028197556295)) (node (lf 7986913395) (lf 1098987168514957382) (lf 7986913395) (lf 7986913395)) (node (lf 3178821) (lf 990893079265771576) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1138699) (lf 3506553) (lf 1138699) (lf 1138699)) (node (lf 16443154611) (lf 9298239962830412316700) (lf 16443154611) (lf 16443154611)) (node (lf 51133398278219) (lf 134153237331980) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153058410315284664) (lf 990893079265738764) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10537312403) (lf 1008913530592428078) (lf 10537312403) (lf 10537312403)) (node (lf 137451705688218) (lf 1117010363385823272) (lf 137451705688218) (lf 137451705688218)) (node (lf 942183) (lf 108864469516330) (lf 942183) (lf 942183)) (node (lf 2023647) (lf 81369766526996) (lf 2023647) (lf 2023647))) (node (node (lf 990879889489084564) (lf 981863889644093456) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 113812943986823) (lf 9298276004821570879540) (lf 113812943986823) (lf 113812943986823)) (node (lf 1117020816129425608) (lf 122609640030268) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3522847) (lf 5906071594) (lf 3522847) (lf 3522847))) (node (node (lf 7046766631) (lf 810733698323644444) (lf 7046766631) (lf 7046766631)) (node (lf 1974473) (lf 8855446071655795523656) (lf 1974473) (lf 1974473)) (node (lf 16846315699) (lf 990907373118521426) (lf 16846315699) (lf 16846315699)) (node (lf 3293515) (lf 101162318233656) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1597573) (lf 3490139) (lf 111056580591676) (lf 1597573)) (node (lf 1974465) (lf 7379508363183486566428) (lf 1974465) (lf 1974465)) (node (lf 133605361377491) (lf 9298239996915272777818) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712114405) (lf 1044957723861254236) (lf 16712114405) (lf 16712114405))) (node (node (lf 3154239499) (lf 864770297587589136) (lf 3154239499) (lf 3154239499)) (node (lf 7010591510958326464662) (lf 981883680853491752) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725987057693) (lf 909808494965243924) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846119099) (lf 1098989367538040844) (lf 16846119099) (lf 16846119099))) (node (node (lf 188437) (lf 1116999922857476160) (lf 188437) (lf 188437)) (node (lf 1564855) (lf 9297996778346138517550) (lf 1564855) (lf 1564855)) (node (lf 7852564549) (lf 105015306321970) (lf 7852564549) (lf 7852564549)) (node (lf 17249018097) (lf 1098959680724205588) (lf 17249018097) (lf 17249018097))) (node (node (lf 1826967) (lf 7600869285471334072336) (lf 1826967) (lf 1826967)) (node (lf 12101532535098123534404) (lf 9150449853951027707962) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 7584211047) (lf 1004413780731969604) (lf 7584211047) (lf 7584211047)) (node (lf 3227955) (lf 828760191998033970) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1613957) (lf 3260771) (lf 8560181070686570725444) (lf 1613957)) (node (lf 102816485367955) (lf 7379562406379015110684) (lf 102816485367955) (lf 102816485367955)) (node (lf 1098999269451923604) (lf 122606686879756) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16712130775) (lf 81367887151116) (lf 16712130775) (lf 16712130775))) (node (node (lf 1187983) (lf 98959536488483) (lf 1187983) (lf 1187983)) (node (lf 4362543157) (lf 963872580610506792) (lf 4362543157) (lf 4362543157)) (node (lf 15101304989) (lf 860285396503117862) (lf 15101304989) (lf 15101304989)) (node (lf 114852675792889672121417788) (lf 828743699055067156) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 6107389979) (lf 1117012562409111587) (lf 6107389979) (lf 6107389979)) (node (lf 614467) (lf 9150404814656219037748) (lf 614467) (lf 614467)) (node (lf 16577798375) (lf 101159298105400) (lf 16577798375) (lf 16577798375)) (node (lf 3178761) (lf 882796790993616934) (lf 3178761) (lf 3178761))) (node (node (lf 12953329821) (lf 7600923328666862616592) (lf 12953329821) (lf 12953329821)) (node (lf 15772377291) (lf 9150485886046581620800) (lf 15772377291) (lf 15772377291)) (node (lf 70926084186217) (lf 1099000917779185732) (lf 70926084186217) (lf 70926084186217)) (node (lf 3522875) (lf 9002893911361545863218) (lf 3522875) (lf 3522875)))) (node (node (node (lf 139271) (lf 3482023) (lf 1098989367538319434) (lf 139271)) (node (lf 64325524332597) (lf 8265069172313467502620) (lf 64325524332597) (lf 64325524332597)) (node (lf 53332287348809) (lf 122609103093772) (lf 53332287348809) (lf 53332287348809)) (node (lf 113643491687329514818043960) (lf 5905924108) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 12013723795) (lf 123158389325864) (lf 12013723795) (lf 12013723795)) (node (lf 136352328261814) (lf 1008916274136809512) (lf 136352328261814) (lf 136352328261814)) (node (lf 1827023) (lf 1098983323579875366) (lf 1827023) (lf 1827023)) (node (lf 909407) (lf 828743699323617300) (lf 909407) (lf 909407))) (node (node (lf 33537050976269) (lf 8043483056850111528976) (lf 33537050976269) (lf 33537050976269)) (node (lf 1613957) (lf 9298059832039456702516) (lf 1613957) (lf 1613957)) (node (lf 62129453998121) (lf 101162318291000) (lf 62129453998121) (lf 62129453998121)) (node (lf 3424537) (lf 97860561813546) (lf 3424537) (lf 3424537))) (node (node (lf 56628003266567) (lf 8855401004873196158992) (lf 56628003266567) (lf 56628003266567)) (node (lf 12322920488879339913230) (lf 9298276011418640646208) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7986896979) (lf 111057050468426) (lf 7986896979) (lf 7986896979)) (node (lf 3293509) (lf 7305793459875714990136) (lf 3293509) (lf 3293509)))) (node (node (node (lf 5033271307) (lf 3375485) (lf 5033271307) (lf 5033271307)) (node (lf 134702591025301) (lf 837765192095219752) (lf 134702591025301) (lf 134702591025301)) (node (lf 138003542139091) (lf 1004393986301149204) (lf 138003542139091) (lf 138003542139091)) (node (lf 2056315) (lf 111055640952844) (lf 2056315) (lf 2056315))) (node (node (lf 12147990677) (lf 963877534721294388) (lf 12147990677) (lf 12147990677)) (node (lf 33539064504349) (lf 1117012562409111592) (lf 33539064504349) (lf 33539064504349)) (node (lf 1892581) (lf 122609103093802) (lf 1892581) (lf 1892581)) (node (lf 9445859000902036996286) (lf 1098959680723976212) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 221207) (lf 1134986279256391696) (lf 221207) (lf 221207)) (node (lf 8486466157489772093634) (lf 9297996782744185028662) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7449976939) (lf 120952453587004) (lf 7449976939) (lf 7449976939)) (node (lf 3260711) (lf 909834881834975274) (lf 3260711) (lf 3260711))) (node (node (lf 10994736874783047434250) (lf 900805692213231644) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16175079625) (lf 9298239987019668127816) (lf 16175079625) (lf 16175079625)) (node (lf 68727597867123) (lf 115455969452114) (lf 68727597867123) (lf 68727597867123)) (node (lf 3457359) (lf 9003002001051137835064) (lf 3457359) (lf 3457359)))))) (node (node (node (node (node (lf 155653) (lf 3227987) (lf 909834881834975292) (lf 155653)) (node (lf 61026049777679) (lf 1080949679992406044) (lf 61026049777679) (lf 61026049777679)) (node (lf 63228026216531) (lf 8265123242996786741326) (lf 63228026216531) (lf 63228026216531)) (node (lf 112434676557187077582389300) (lf 122610311200856) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 111061010333835) (lf 3359103) (lf 111061010333835) (lf 111061010333835)) (node (lf 65424633258023) (lf 981880382318559272) (lf 65424633258023) (lf 65424633258023)) (node (lf 120410684874907) (lf 860288693830090772) (lf 120410684874907) (lf 120410684874907)) (node (lf 8255332411) (lf 134148203708428) (lf 8255332411) (lf 8255332411))) (node (node (lf 188423) (lf 1116999922186387510) (lf 188423) (lf 188423)) (node (lf 68723839311901) (lf 1117024657037197352) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990887) (lf 120952655151146) (lf 1990887) (lf 1990887)) (node (lf 8658067521) (lf 8560172037099036901396) (lf 8658067521) (lf 8658067521))) (node (node (lf 1319067) (lf 7600842263873569800208) (lf 1319067) (lf 1319067)) (node (lf 1646665) (lf 9298023804341949300790) (lf 1646665) (lf 1646665)) (node (lf 16846250187) (lf 127558314950716) (lf 16846250187) (lf 16846250187)) (node (lf 3162411) (lf 909835981346619434) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597587) (lf 3318163) (lf 120952453791804) (lf 1597587)) (node (lf 63225610018867) (lf 9150395794262824747036) (lf 63225610018867) (lf 63225610018867)) (node (lf 16443400389) (lf 9298276037806919712880) (lf 16443400389) (lf 16443400389)) (node (lf 2023543) (lf 127556167499880) (lf 2023543) (lf 2023543))) (node (node (lf 9731956875) (lf 963877532305375248) (lf 9731956875) (lf 9731956875)) (node (lf 1515577) (lf 837769590141796392) (lf 1515577) (lf 1515577)) (node (lf 1567320846489067548) (lf 122605479329812) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 68727732019293) (lf 1044956066809085964) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 466965) (lf 1117002671837872200) (lf 466965) (lf 466965)) (node (lf 11806208975238779568160) (lf 8265042160611307880494) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 2007269) (lf 1004411580500721714) (lf 2007269) (lf 2007269)) (node (lf 3187075) (lf 828753594659717158) (lf 3187075) (lf 3187075))) (node (node (lf 270365) (lf 9150395787665754980368) (lf 270365) (lf 270365)) (node (lf 127556839325892) (lf 9150485882748046737466) (lf 127556839325892) (lf 127556839325892)) (node (lf 110620845065368920025317422) (lf 122608700555332) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3391797) (lf 891810587452342322) (lf 3391797) (lf 3391797)))) (node (node (node (lf 581639) (lf 3342697) (lf 107759388000324) (lf 581639)) (node (lf 1089971177462849682) (lf 9150449837458353291292) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 48934106587159) (lf 122607492284428) (lf 48934106587159) (lf 48934106587159)) (node (lf 16577781943) (lf 1098959680723648524) (lf 16577781943) (lf 16577781943))) (node (node (lf 3422724115) (lf 105557613084712) (lf 3422724115) (lf 3422724115)) (node (lf 4362543145) (lf 900825483422728232) (lf 4362543145) (lf 4362543145)) (node (lf 1810589) (lf 122606687060006) (lf 1810589) (lf 1810589)) (node (lf 1153060609606975708) (lf 81371108556820) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 12550627475) (lf 1135030264486920288) (lf 12550627475) (lf 12550627475)) (node (lf 1728707) (lf 9150422829054728552500) (lf 1728707) (lf 1728707)) (node (lf 16577781959) (lf 1004411580903374904) (lf 16577781959) (lf 16577781959)) (node (lf 3260685) (lf 91266713354278) (lf 3260685) (lf 3260685))) (node (node (lf 319523) (lf 9150449830861283524624) (lf 319523) (lf 319523)) (node (lf 8634058124478159274122) (lf 9298086860234290741312) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1657395039200706664) (lf 122608834773062) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3375425) (lf 1044932977333436466) (lf 3375425) (lf 3375425)))) (node (node (node (lf 598021) (lf 3277173) (lf 9003056064037875679324) (lf 598021)) (node (lf 93091568025198314593337364) (lf 9298122869240100470812) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8120901719) (lf 120952655151116) (lf 8120901719) (lf 8120901719)) (node (lf 136905775456441) (lf 97862440861708) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 7748434236364146507923) (lf 136347495456808) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 67623924949035) (lf 981897974504865832) (lf 67623924949035) (lf 67623924949035)) (node (lf 12987084341976450695200) (lf 122607894986794) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105567) (lf 8117396136133673811988) (lf 2105567) (lf 2105567))) (node (node (lf 85837127663781805736280084) (lf 783705503087001616) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 47834057990151) (lf 8265105214304626065460) (lf 47834057990151) (lf 47834057990151)) (node (lf 136905372803303) (lf 107764957872188) (lf 136905372803303) (lf 136905372803303)) (node (lf 3490077) (lf 909828284765110314) (lf 3490077) (lf 3490077))) (node (node (lf 100067236438150) (lf 8855446040869469945872) (lf 100067236438150) (lf 100067236438150)) (node (lf 1695945) (lf 8043744296414825070664) (lf 1695945) (lf 1695945)) (node (lf 16577896691) (lf 1044957722653294666) (lf 16577896691) (lf 16577896691)) (node (lf 3293511) (lf 8560181064089500958776) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 155655) (lf 3211609) (lf 107759387836476) (lf 155655)) (node (lf 11745419407) (lf 7084333436405832597532) (lf 11745419407) (lf 11745419407)) (node (lf 12470404365078690807826) (lf 8265123247394833252438) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 13724936103172250566708) (lf 7248535640) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 1206973497100812292) (lf 3506559) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 101717107957927) (lf 1135002771930857512) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029675162) (lf 81370236289044) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599019) (lf 990899676335603724) (lf 16980599019) (lf 16980599019))) (node (node (lf 5838659603) (lf 1116999922454822970) (lf 5838659603) (lf 5838659603)) (node (lf 1564735) (lf 7600869301964008489006) (lf 1564735) (lf 1564735)) (node (lf 1089999768121016514) (lf 12818677802) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 8657969249) (lf 891794097328144404) (lf 8657969249) (lf 8657969249))) (node (node (lf 1826977) (lf 8855220860888101011472) (lf 1826977) (lf 1826977)) (node (lf 57730333745223) (lf 8265105215404137693238) (lf 57730333745223) (lf 57730333745223)) (node (lf 13429788193594314408036) (lf 14966161468) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3309867) (lf 1044946171204288554) (lf 3309867) (lf 3309867)))) (node (node (node (lf 172037) (lf 3473761) (lf 1044956066809086012) (lf 172037)) (node (lf 92484965266054652776169490) (lf 9297978754052024352796) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 14832672917) (lf 14965997631) (lf 14832672917) (lf 14832672917)) (node (lf 8121147447) (lf 1099005860212703327) (lf 8121147447) (lf 8121147447))) (node (node (lf 11745222791) (lf 85766403588124) (lf 11745222791) (lf 11745222791)) (node (lf 66524279136309) (lf 1008906378532012072) (lf 66524279136309) (lf 66524279136309)) (node (lf 123709890977949) (lf 1044957719029415956) (lf 123709890977949) (lf 123709890977949)) (node (lf 70926889492541) (lf 1099005860212703244) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 10330573028833030750228) (lf 981902379597906006) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 11806492703664705568800) (lf 8265105211006091182126) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7986815079) (lf 990896933328093234) (lf 7986815079) (lf 7986815079)) (node (lf 3252619) (lf 6789203551122010554406) (lf 3252619) (lf 3252619))) (node (node (lf 270353) (lf 8855256889685120040976) (lf 270353) (lf 270353)) (node (lf 12175328519692063694914) (lf 9298239979323086733370) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040943791) (lf 1044942872669577284) (lf 16040943791) (lf 16040943791)) (node (lf 3424567) (lf 1044932977064640562) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4765048839) (lf 3309933) (lf 9003056050843736145988) (lf 4765048839)) (node (lf 33538930286643) (lf 8043681221830785957916) (lf 33538930286643) (lf 33538930286643)) (node (lf 65426781003799) (lf 6375833612) (lf 65426781003799) (lf 65426781003799)) (node (lf 66528440295513) (lf 882796790993436684) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 3422773267) (lf 109964249595944) (lf 3422773267) (lf 3422773267)) (node (lf 106115288719541) (lf 1008911876090232872) (lf 106115288719541) (lf 106115288719541)) (node (lf 794719) (lf 1004413778718703654) (lf 794719) (lf 794719)) (node (lf 1056891) (lf 7231925398996240449556) (lf 1056891) (lf 1056891))) (node (node (lf 14698373275) (lf 702640709391581200) (lf 14698373275) (lf 14698373275)) (node (lf 11953940559313576148996) (lf 8265006135112823734324) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1908841) (lf 101161445818424) (lf 1908841) (lf 1908841)) (node (lf 3490065) (lf 9002893904764476096550) (lf 3490065) (lf 3490065))) (node (node (lf 1876149) (lf 8265042144118633463824) (lf 1876149) (lf 1876149)) (node (lf 1810629) (lf 9298122889031309770816) (lf 1810629) (lf 1810629)) (node (lf 1974505) (lf 1044943972181205062) (lf 1974505) (lf 1974505)) (node (lf 3506497) (lf 891813885987225656) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4899282961) (lf 3375481) (lf 4899282961) (lf 4899282961)) (node (lf 101716973740181) (lf 9150593952646429409308) (lf 101716973740181) (lf 101716973740181)) (node (lf 8120901705) (lf 12818677772) (lf 8120901705) (lf 8120901705)) (node (lf 141303956185273) (lf 101159096745996) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 3557007381) (lf 900827139535339566) (lf 3557007381) (lf 3557007381)) (node (lf 104466155454618) (lf 981902372551442472) (lf 104466155454618) (lf 104466155454618)) (node (lf 876645) (lf 107764957872170) (lf 876645) (lf 876645)) (node (lf 2056415) (lf 882786895388966932) (lf 2056415) (lf 2056415))) (node (node (lf 121506840682645) (lf 864770297587630096) (lf 121506840682645) (lf 121506840682645)) (node (lf 98531217821732469624815622) (lf 9150593965840568942644) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9150666052579048063176) (lf 122608834625596) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3440927) (lf 1098979471933243434) (lf 3440927) (lf 3440927))) (node (node (lf 1035927981531652230) (lf 9298239956233342550032) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 15101190345) (lf 9298122893429356281928) (lf 15101190345) (lf 15101190345)) (node (lf 16577880275) (lf 1099000918181838922) (lf 16577880275) (lf 16577880275)) (node (lf 3195211) (lf 945857082723811384) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1106053) (lf 3391835) (lf 990900775847247932) (lf 1106053)) (node (lf 1433745) (lf 6715425576528734748700) (lf 1433745) (lf 1433745)) (node (lf 16309215443) (lf 9298167937122211463254) (lf 16309215443) (lf 16309215443)) (node (lf 139104933028069) (lf 134155384815704) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1140973575) (lf 79169333821456) (lf 1140973575) (lf 1140973575)) (node (lf 135802102669479) (lf 900818886352863272) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725987057755) (lf 1004410478975811604) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846315707) (lf 108857557303308) (lf 16846315707) (lf 16846315707))) (node (node (lf 12282159239) (lf 981891934036115520) (lf 12282159239) (lf 12282159239)) (node (lf 516143) (lf 8264961095818015064110) (lf 516143) (lf 516143)) (node (lf 7047258181) (lf 860288695843356722) (lf 7047258181) (lf 7047258181)) (node (lf 17249050865) (lf 945837292856688660) (lf 17249050865) (lf 17249050865))) (node (node (lf 1826971) (lf 6862999522521609830416) (lf 1826971) (lf 1826971)) (node (lf 5973286981) (lf 7600923351756606799930) (lf 5973286981) (lf 5973286981)) (node (lf 1639378441600868452) (lf 891820484734795844) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3506479) (lf 7248478250) (lf 3506479) (lf 3506479)))) (node (node (node (lf 4630683653) (lf 3162467) (lf 1099005860212703292) (lf 4630683653)) (node (lf 102816619602099) (lf 8855274910680699322396) (lf 102816619602099) (lf 102816619602099)) (node (lf 120960373522580) (lf 81370235961356) (lf 120960373522580) (lf 120960373522580)) (node (lf 7986667575) (lf 81366679191564) (lf 7986667575) (lf 7986667575))) (node (node (lf 1140973581) (lf 1008913529384468508) (lf 1140973581) (lf 1140973581)) (node (lf 66524279136297) (lf 864793387331960872) (lf 66524279136297) (lf 66524279136297)) (node (lf 14832853149) (lf 122605479493652) (lf 14832853149) (lf 14832853149)) (node (lf 68726792364093) (lf 747678907909849108) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 6107144219) (lf 1117010368419266646) (lf 6107144219) (lf 6107144219)) (node (lf 1597507) (lf 7084369478396991160372) (lf 1597507) (lf 1597507)) (node (lf 7986798631) (lf 105015306715186) (lf 7986798631) (lf 7986798631)) (node (lf 3318163) (lf 828753596807315494) (lf 3318163) (lf 3318163))) (node (node (lf 6509830161) (lf 8855274904083629555728) (lf 6509830161) (lf 6509830161)) (node (lf 99740291233317385788735498) (lf 8043681241621995257920) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8855513644349823500462) (lf 122608700719172) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3391803) (lf 882803389405626418) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13355901063) (lf 3375473) (lf 108858899628102) (lf 13355901063)) (node (lf 64325524299827) (lf 9298059818845317169180) (lf 64325524299827) (lf 64325524299827)) (node (lf 1108007568553951382) (lf 122608700391436) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 66527500640313) (lf 91266713174028) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10403094675) (lf 117660831105064) (lf 10403094675) (lf 10403094675)) (node (lf 105565532897460) (lf 927851479636181032) (lf 105565532897460) (lf 105565532897460)) (node (lf 1843423) (lf 1044940128051331110) (lf 1843423) (lf 1843423)) (node (lf 1007727) (lf 8560090972305744085012) (lf 1007727) (lf 1007727))) (node (node (lf 33537051025421) (lf 7084252365015470014480) (lf 33537051025421) (lf 33537051025421)) (node (lf 15369576645) (lf 8043681235024925491252) (lf 15369576645) (lf 15369576645)) (node (lf 62129454227497) (lf 1044940129259290680) (lf 62129454227497) (lf 62129454227497)) (node (lf 3277077) (lf 8560280133385698639910) (lf 3277077) (lf 3277077))) (node (node (lf 30239724216359) (lf 8855364976076177129488) (lf 30239724216359) (lf 30239724216359)) (node (lf 43435743043599) (lf 9298167925027583557696) (lf 43435743043599) (lf 43435743043599)) (node (lf 8255348851) (lf 1099000917913403462) (lf 8255348851) (lf 8255348851)) (node (lf 3195205) (lf 1044936275599523896) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1006739467) (lf 3539321) (lf 1006739467) (lf 1006739467)) (node (lf 134702322573461) (lf 9298275991627431346204) (lf 134702322573461) (lf 134702322573461)) (node (lf 104576584825608357357961242) (lf 134148203995148) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1121531563521933496) (lf 1044936275599491084) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12147925139) (lf 1116999921649516590) (lf 12147925139) (lf 12147925139)) (node (lf 35738222026805) (lf 1135024762163740712) (lf 35738222026805) (lf 35738222026805)) (node (lf 942187) (lf 111055640977450) (lf 942187) (lf 942187)) (node (lf 2023615) (lf 990873288056471572) (lf 2023615) (lf 2023615))) (node (node (lf 120957017759898) (lf 1008885487810969616) (lf 120957017759898) (lf 120957017759898)) (node (lf 127008023060679) (lf 7084387493895012302902) (lf 127008023060679) (lf 127008023060679)) (node (lf 1117024664621465800) (lf 5906096188) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3162407) (lf 120952453562410) (lf 3162407) (lf 3162407))) (node (node (lf 7046897705) (lf 819740897712603164) (lf 7046897705) (lf 7046897705)) (node (lf 1646737) (lf 9150593976835685220424) (lf 1646737) (lf 1646737)) (node (lf 16309182643) (lf 1004423677276291154) (lf 16309182643) (lf 16309182643)) (node (lf 3342667) (lf 1098979471933505592) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1138823) (lf 3539291) (lf 990902974870536252) (lf 1138823)) (node (lf 1974417) (lf 7600869292068403839004) (lf 1974417) (lf 1974417)) (node (lf 8929206034056095482002) (lf 9298276025712291807322) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712114357) (lf 120953527591004) (lf 16712114357) (lf 16712114357))) (node (node (lf 5301723147) (lf 864770297789153296) (lf 5301723147) (lf 5301723147)) (node (lf 9076653869361651925158) (lf 1008905279020367912) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1567320846489067610) (lf 1004413777510744084) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 9298289549712696230074) (lf 120952453791756) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5972877333) (lf 1135014321366990912) (lf 5972877333) (lf 5972877333)) (node (lf 1564847) (lf 7379562416274619760686) (lf 1564847) (lf 1564847)) (node (lf 16443580645) (lf 97862910705714) (lf 16443580645) (lf 16443580645)) (node (lf 17249018081) (lf 990873289130475540) (lf 17249018081) (lf 17249018081))) (node (node (lf 1564815) (lf 7896017190651223769104) (lf 1564815) (lf 1564815)) (node (lf 13490512069) (lf 9298023806540972556346) (lf 13490512069) (lf 13490512069)) (node (lf 7584211023) (lf 945863686705791044) (lf 7584211023) (lf 7584211023)) (node (lf 3277107) (lf 8117396152626348228658) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1105927) (lf 3309923) (lf 891820485607211076) (lf 1105927)) (node (lf 133603213615283) (lf 7600923335263932383260) (lf 133603213615283) (lf 133603213615283)) (node (lf 134155184144532) (lf 12818137100) (lf 134155184144532) (lf 134155184144532)) (node (lf 16712130743) (lf 882786895388639244) (lf 16712130743) (lf 16712130743))) (node (node (lf 1319057) (lf 98960543219752) (lf 1319057) (lf 1319057)) (node (lf 66524816023605) (lf 1008908577555300392) (lf 66524816023605) (lf 66524816023605)) (node (lf 16980386013) (lf 1004400584578973734) (lf 16980386013) (lf 16980386013)) (node (lf 139105067245789) (lf 81367887331348) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10537361555) (lf 1117012567442522202) (lf 10537361555) (lf 10537361555)) (node (lf 680003) (lf 9297978767246163886132) (lf 680003) (lf 680003)) (node (lf 15638257863) (lf 105015708975160) (lf 15638257863) (lf 15638257863)) (node (lf 3211529) (lf 891803990382575654) (lf 3211529) (lf 3211529))) (node (node (lf 15100813469) (lf 7896071233846752313360) (lf 15100813469) (lf 15100813469)) (node (lf 14698504331) (lf 9298059838636526469184) (lf 14698504331) (lf 14698504331)) (node (lf 13577380161132323242088) (lf 1004413780866187334) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3277117) (lf 97863783350322) (lf 3277117) (lf 3277117)))) (node (node (node (lf 2751602695) (lf 3506545) (lf 1044956066809086040) (lf 2751602695)) (node (lf 64325255864341) (lf 9298086840443081441308) (lf 64325255864341) (lf 64325255864341)) (node (lf 66526963769431) (lf 115455096930316) (lf 66526963769431) (lf 66526963769431)) (node (lf 113643749955258445145505848) (lf 127550328487948) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14161207443) (lf 131948911853603) (lf 14161207443) (lf 14161207443)) (node (lf 136352328261812) (lf 1080973869248479272) (lf 136352328261812) (lf 136352328261812)) (node (lf 1843297) (lf 1099000915765919782) (lf 1843297) (lf 1843297)) (node (lf 115457138689183988937637950) (lf 7231952420594004721684) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 51129237020685) (lf 8264843985735028801552) (lf 51129237020685) (lf 51129237020685)) (node (lf 1630279) (lf 7896134304032744914996) (lf 1630279) (lf 1630279)) (node (lf 66527500509225) (lf 122607895412792) (lf 66527500509225) (lf 66527500509225)) (node (lf 3490073) (lf 909824986230177834) (lf 3490073) (lf 3490073))) (node (node (lf 88859811084653856798556166) (lf 9150548910053085855760) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13893198023) (lf 7896134315027861192776) (lf 13893198023) (lf 13893198023)) (node (lf 7986896947) (lf 122609103208522) (lf 7986896947) (lf 7986896947)) (node (lf 3342661) (lf 882806687940509752) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2885804043) (lf 3391869) (lf 2885804043) (lf 2885804043)) (node (lf 16443154581) (lf 864786790262095912) (lf 16443154581) (lf 16443154581)) (node (lf 121510733439131) (lf 105013292908564) (lf 121510733439131) (lf 121510733439131)) (node (lf 8389615731) (lf 5906071564) (lf 8389615731) (lf 8389615731))) (node (node (lf 12147925125) (lf 1008913530995081268) (lf 12147925125) (lf 12147925125)) (node (lf 68723570860085) (lf 1135026961187029032) (lf 68723570860085) (lf 68723570860085)) (node (lf 1925349) (lf 122609640030250) (lf 1925349) (lf 1925349)) (node (lf 2105473) (lf 7305793440084505690132) (lf 2105473) (lf 2105473))) (node (node (lf 221199) (lf 6641611572038928285712) (lf 221199) (lf 221199)) (node (lf 7896134315035445444742) (lf 7379562420672666271798) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7315742795) (lf 120952655151164) (lf 7315742795) (lf 7315742795)) (node (lf 3309863) (lf 107758045659178) (lf 3309863) (lf 3309863))) (node (node (lf 10994736881380117200906) (lf 927827290380107804) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 15101141137) (lf 9298276015816687157320) (lf 15101141137) (lf 15101141137)) (node (lf 68727329415221) (lf 122609640243282) (lf 68727329415221) (lf 68727329415221)) (node (lf 3490127) (lf 1044936275868319800) (lf 3490127) (lf 3490127)))))) (node (node (node (node (node (lf 286725) (lf 3277139) (lf 107758045659196) (lf 286725)) (node (lf 11142328850567594852390) (lf 1116978477548240924) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 50033618214931) (lf 8855419053356566134862) (lf 50033618214931) (lf 50033618214931)) (node (lf 13724936103172250681396) (lf 127550328922200) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 15944059559947) (lf 3383707) (lf 15944059559947) (lf 15944059559947)) (node (lf 93694038668630720082395158) (lf 1008901980485435432) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 138003407855771) (lf 1004403881905946644) (lf 138003407855771) (lf 138003407855771)) (node (lf 8255266907) (lf 891820483057057804) (lf 8255266907) (lf 8255266907))) (node (node (lf 450583) (lf 878307492936286266) (lf 450583) (lf 450583)) (node (lf 68723570810909) (lf 1135039055815114792) (lf 68723570810909) (lf 68723570810909)) (node (lf 1892547) (lf 122610311200810) (lf 1892547) (lf 1892547)) (node (lf 8658034801) (lf 882786898073387028) (lf 8658034801) (lf 8658034801))) (node (node (lf 1319063) (lf 7895990169053459496976) (lf 1319063) (lf 1319063)) (node (lf 48933166964805) (lf 8265042165009354391606) (lf 48933166964805) (lf 48933166964805)) (node (lf 137454927306954) (lf 7248273468) (lf 137454927306954) (lf 137454927306954)) (node (lf 3195179) (lf 945866977925742634) (lf 3195179) (lf 3195179)))) (node (node (node (lf 873778601320824964) (lf 3375457) (lf 127550328864828) (lf 873778601320824964)) (node (lf 32439284424723) (lf 9297969746852769595420) (lf 32439284424723) (lf 32439284424723)) (node (lf 14161584277) (lf 12818571276) (lf 14161584277) (lf 14161584277)) (node (lf 8121147507) (lf 127550597431391) (lf 8121147507) (lf 8121147507))) (node (node (lf 9731956871) (lf 1008913528579162128) (lf 9731956871) (lf 9731956871)) (node (lf 35737953558581) (lf 864791188308672552) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101305051) (lf 990873288258060308) (lf 15101305051) (lf 15101305051)) (node (lf 68727732019261) (lf 120953527566348) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 729109) (lf 963883583041880142) (lf 729109) (lf 729109)) (node (lf 11806492703664705601592) (lf 9298059828740921819182) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1876165) (lf 1004418177570586674) (lf 1876165) (lf 1876165)) (node (lf 3195139) (lf 91263491981350) (lf 3195139) (lf 3195139))) (node (node (lf 2214830097) (lf 9297969740255699828752) (lf 2214830097) (lf 2214830097)) (node (lf 1663051) (lf 9298059835337991585850) (lf 1663051) (lf 1663051)) (node (lf 16175194347) (lf 990899676537126980) (lf 16175194347) (lf 16175194347)) (node (lf 3424565) (lf 909824986230259762) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2617368583) (lf 3178861) (lf 1098986069003272260) (lf 2617368583)) (node (lf 1089973376486105234) (lf 9298023790048298139676) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 65426915254295) (lf 105015708942348) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577650871) (lf 91262283989004) (lf 16577650871) (lf 16577650871))) (node (node (lf 5570207763) (lf 107215269134376) (lf 5570207763) (lf 5570207763)) (node (lf 66524816023593) (lf 927847081589604392) (lf 66524816023593) (lf 66524816023593)) (node (lf 16980353181) (lf 882810541465698342) (lf 16980353181) (lf 16980353181)) (node (lf 140754468946140) (lf 1098959680723828756) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 14698111123) (lf 1117024662070427760) (lf 14698111123) (lf 14698111123)) (node (lf 1613893) (lf 9297996781644673400884) (lf 1613893) (lf 1613893)) (node (lf 16577781927) (lf 945860937456959544) (lf 16577781927) (lf 16577781927)) (node (lf 3293453) (lf 1098969576328626214) (lf 3293453) (lf 3293453))) (node (node (lf 352291) (lf 9298023783451228373008) (lf 352291) (lf 352291)) (node (lf 1663173) (lf 8265105220901695832128) (lf 1663173) (lf 1663173)) (node (lf 16175194345) (lf 990900776048754758) (lf 16175194345) (lf 16175194345)) (node (lf 3408193) (lf 9003056040948131495986) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4899282949) (lf 3309941) (lf 1098999263142969436) (lf 4899282949)) (node (lf 11363716799950764785684) (lf 8855419025868775440412) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 66526963769417) (lf 122610311200780) (lf 66526963769417) (lf 66526963769417)) (node (lf 141303956283625) (lf 1044932977064558604) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1220629) (lf 138546786926627) (lf 1220629) (lf 1220629)) (node (lf 94905178124558541550665754) (lf 1008919572671741992) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12987084341976450662432) (lf 4228349994) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 2105535) (lf 8560117993903508357140) (lf 2105535) (lf 2105535))) (node (node (lf 85837127663781805736280076) (lf 810727101253877776) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 98531217821735768226848834) (lf 9150548929844295155764) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 136904835915977) (lf 107758515421244) (lf 136904835915977) (lf 136904835915977)) (node (lf 3522845) (lf 101160975794218) (lf 3522845) (lf 3522845))) (node (node (lf 126456052433063) (lf 9150593946049359642640) (lf 126456052433063) (lf 126456052433063)) (node (lf 1843407) (lf 8265105225299742343240) (lf 1843407) (lf 1843407)) (node (lf 16846332147) (lf 111057922941002) (lf 16846332147) (lf 16846332147)) (node (lf 3342663) (lf 909828285704781880) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 155659) (lf 3227993) (lf 1098986069003108412) (lf 155659)) (node (lf 16040452263) (lf 7600842270470639566876) (lf 16040452263) (lf 16040452263)) (node (lf 12470512451469747699730) (lf 9150566962934502342742) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 139104933028083) (lf 14966161496) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1206980094371930122) (lf 3539327) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 101717107957911) (lf 819754091852234792) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956933029609626) (lf 122605479100436) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980599003) (lf 1044942872669356044) (lf 16980599003) (lf 16980599003))) (node (node (lf 5838921751) (lf 900827140743299136) (lf 5838921751) (lf 5838921751)) (node (lf 532543) (lf 9150395804158429397038) (lf 532543) (lf 532543)) (node (lf 1876069) (lf 14966161450) (lf 1876069) (lf 1876069)) (node (lf 8657969217) (lf 8560199058696801173524) (lf 8657969217) (lf 8657969217))) (node (node (lf 1269911) (lf 9150368766067990708240) (lf 1269911) (lf 1269911)) (node (lf 5973286983) (lf 9298167919530025418806) (lf 5973286983) (lf 5973286983)) (node (lf 1639371844329750628) (lf 134148203733052) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3326251) (lf 111057922768938) (lf 3326251) (lf 3326251)))) (node (node (node (lf 565253) (lf 3490145) (lf 120953527566396) (lf 565253)) (node (lf 92487031319406406334308386) (lf 7084387479601361141788) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 16443482261) (lf 12818571352) (lf 16443482261) (lf 16443482261)) (node (lf 7986896983) (lf 1099005867393450088) (lf 7986896983) (lf 7986896983))) (node (node (lf 13892968591) (lf 878307490923020316) (lf 13892968591) (lf 13892968591)) (node (lf 35737953558569) (lf 1080963973643681832) (lf 35737953558569) (lf 35737953558569)) (node (lf 1810651) (lf 81371108728852) (lf 1810651) (lf 1810651)) (node (lf 68727329366109) (lf 134148204101644) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1269787) (lf 1008923977362178134) (lf 1269787) (lf 1269787)) (node (lf 12953526433) (lf 9150593962542034059310) (lf 12953526433) (lf 12953526433)) (node (lf 7047274567) (lf 1004423675128807474) (lf 7047274567) (lf 7047274567)) (node (lf 3260675) (lf 801731997163995174) (lf 3260675) (lf 3260675))) (node (node (lf 532513) (lf 9150404794865009737744) (lf 532513) (lf 532513)) (node (lf 12175256455500754599946) (lf 9298276008120105762874) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040911055) (lf 1044957722250641476) (lf 16040911055) (lf 16040911055)) (node (lf 3506487) (lf 97863783120946) (lf 3506487) (lf 3506487)))) (node (node (node (lf 11208351879) (lf 3342701) (lf 1098986069003436100) (lf 11208351879)) (node (lf 31339638579221) (lf 8265042150715703230492) (lf 31339638579221) (lf 31339638579221)) (node (lf 103367511432038939215052822) (lf 14965768204) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 66528306077785) (lf 91265370996748) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 5570453523) (lf 113262784528424) (lf 5570453523) (lf 5570453523)) (node (lf 136901614297269) (lf 1080969471201902632) (lf 136901614297269) (lf 136901614297269)) (node (lf 778331) (lf 1004418176765280294) (lf 778331) (lf 778331)) (node (lf 1056887) (lf 7453286327881157722132) (lf 1056887) (lf 1056887))) (node (node (lf 8043618171440365453450) (lf 6420169578360718196752) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11953940559313576148996) (lf 9150449850652492824628) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66528037642343) (lf 122607895248952) (lf 66528037642343) (lf 66528037642343)) (node (lf 3391763) (lf 891803991590617126) (lf 3391763) (lf 3391763))) (node (node (lf 1876101) (lf 8855337954478412857360) (lf 1876101) (lf 1876101)) (node (lf 14765605060) (lf 9298140903429819285568) (lf 14765605060) (lf 14765605060)) (node (lf 2105585) (lf 108858899685446) (lf 2105585) (lf 2105585)) (node (lf 3522881) (lf 945857082320977976) (lf 3522881) (lf 3522881)))) (node (node (node (lf 598057) (lf 3424633) (lf 598057) (lf 598057)) (node (lf 134702591025331) (lf 9298167905236374257692) (lf 134702591025331) (lf 134702591025331)) (node (lf 12691900407449987498056) (lf 7248535564) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 1153058410315284712) (lf 909828284765110284) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10182836931262867980292) (lf 927848737299611694) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 137451705688242) (lf 1008923970718318632) (lf 137451705688242) (lf 137451705688242)) (node (lf 942181) (lf 107758515421226) (lf 942181) (lf 942181)) (node (lf 2056383) (lf 891794094777925652) (lf 2056383) (lf 2056383))) (node (node (lf 87971467575444) (lf 900799095143464976) (lf 87971467575444) (lf 87971467575444)) (node (lf 98531217821735768159698950) (lf 9298167918430513791028) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1117024664621465828) (lf 111057050353724) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3473695) (lf 107756703416362) (lf 3473695) (lf 3473695))) (node (node (lf 3825541159) (lf 9298275985030361579536) (lf 3825541159) (lf 3825541159)) (node (lf 15101190289) (lf 8265123239698251857992) (lf 15101190289) (lf 15101190289)) (node (lf 16577880243) (lf 115461539430482) (lf 16577880243) (lf 16577880243)) (node (lf 3244363) (lf 990893079266000952) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1138821) (lf 3440987) (lf 108858899480636) (lf 1138821)) (node (lf 1974447) (lf 6862999529118679597084) (lf 1974447) (lf 1974447)) (node (lf 14430134419) (lf 8855446081551400173658) (lf 14430134419) (lf 14430134419)) (node (lf 16980582645) (lf 1044956072647655516) (lf 16980582645) (lf 16980582645))) (node (node (lf 3154255887) (lf 810727101253836816) (lf 3154255887) (lf 3154255887)) (node (lf 100617327796375) (lf 927840484519739432) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332555816989) (lf 891794096455729172) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846250203) (lf 1044943972181000204) (lf 16846250203) (lf 16846250203))) (node (node (lf 14429642887) (lf 1008913531800387648) (lf 14429642887) (lf 14429642887)) (node (lf 1581247) (lf 7084387489496965791790) (lf 1581247) (lf 1581247)) (node (lf 7852630117) (lf 1004403883919212594) (lf 7852630117) (lf 7852630117)) (node (lf 17249050849) (lf 990873288056700948) (lf 17249050849) (lf 17249050849))) (node (node (lf 1237135) (lf 7084360451406527102992) (lf 1237135) (lf 1237135)) (node (lf 7047028805) (lf 8265006138411358617658) (lf 7047028805) (lf 7047028805)) (node (lf 1957999) (lf 1004411581708681284) (lf 1957999) (lf 1957999)) (node (lf 3522863) (lf 1098999263142838314) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1220741) (lf 3195235) (lf 134148204101692) (lf 1220741)) (node (lf 100617462112403) (lf 9150422815860589019164) (lf 100617462112403) (lf 100617462112403)) (node (lf 134155184259220) (lf 122605478772748) (lf 134155184259220) (lf 134155184259220)) (node (lf 16712130803) (lf 801722100888010764) (lf 16712130803) (lf 16712130803))) (node (node (lf 2214731789) (lf 1116999920441557020) (lf 2214731789) (lf 2214731789)) (node (lf 8120639543) (lf 900822184887795752) (lf 8120639543) (lf 8120639543)) (node (lf 1843421) (lf 1099000914557960212) (lf 1843421) (lf 1843421)) (node (lf 114852675792889672658419804) (lf 8117315071340380995604) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 3959644179) (lf 1135024766928781398) (lf 3959644179) (lf 3959644179)) (node (lf 565315) (lf 8264961099116549947444) (lf 565315) (lf 565315)) (node (lf 6912794663) (lf 122607492759602) (lf 6912794663) (lf 6912794663)) (node (lf 3326211) (lf 828753598149492774) (lf 3326211) (lf 3326211))) (node (node (lf 6510092321) (lf 9297996761853464100880) (lf 6510092321) (lf 6510092321)) (node (lf 14698537163) (lf 8265042170506912530496) (lf 14698537163) (lf 14698537163)) (node (lf 1974385) (lf 1098986074036666436) (lf 1974385) (lf 1974385)) (node (lf 3440955) (lf 8117450195821876772914) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13356032135) (lf 3441009) (lf 8560280150977884684358) (lf 13356032135)) (node (lf 64324987412501) (lf 7896134290838605381660) (lf 64324987412501) (lf 64324987412501)) (node (lf 1108007568553853078) (lf 122608834625548) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 113643749955258445950943320) (lf 101158828195852) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 12013707411) (lf 123151745089571) (lf 12013707411) (lf 12013707411)) (node (lf 1116998273120780468) (lf 963880277192015912) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1827035) (lf 105014501408806) (lf 1827035) (lf 1827035)) (node (lf 1007679) (lf 801722104780570644) (lf 1007679) (lf 1007679))) (node (node (lf 18143888187405) (lf 7379400270195359711248) (lf 18143888187405) (lf 18143888187405)) (node (lf 13490495621) (lf 8265042163909842763828) (lf 13490495621) (lf 13490495621)) (node (lf 66528037642313) (lf 1044957721445335096) (lf 66528037642313) (lf 66528037642313)) (node (lf 3293461) (lf 1044926380263669798) (lf 3293461) (lf 3293461))) (node (node (lf 56628003282983) (lf 9150512881256066826256) (lf 56628003282983) (lf 56628003282983)) (node (lf 12322920488879339946054) (lf 9150666030031676768320) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 7852679251) (lf 945866978798223434) (lf 7852679251) (lf 7852679251)) (node (lf 3227973) (lf 101162318004280) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1812045835) (lf 3187075) (lf 1812045835) (lf 1812045835)) (node (lf 12416622741) (lf 810743593928343592) (lf 12416622741) (lf 12416622741)) (node (lf 104576584825608357357895706) (lf 134155384815628) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153058410315186360) (lf 101162317971468) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 99516339626117) (lf 837768491234181172) (lf 99516339626117) (lf 99516339626117)) (node (lf 35738222026781) (lf 1008926169741606952) (lf 35738222026781) (lf 35738222026781)) (node (lf 942115) (lf 111063492804650) (lf 942115) (lf 942115)) (node (lf 1958111) (lf 1044916484390223892) (lf 1958111) (lf 1958111))) (node (node (lf 120956816408724) (lf 1080943082922639376) (lf 120956816408724) (lf 120956816408724)) (node (lf 118210990497927) (lf 7379535399074901999670) (lf 118210990497927) (lf 118210990497927)) (node (lf 1117024664621449416) (lf 12818513980) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3211559) (lf 127550328635434) (lf 3211559) (lf 3211559))) (node (node (lf 1333122668064743462) (lf 837755296490520604) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 1974497) (lf 9298167929425630068808) (lf 1974497) (lf 1974497)) (node (lf 9224480056519836713138) (lf 1044950569250971730) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3359055) (lf 8560280143281303289912) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1204359) (lf 3178845) (lf 1044946171204288572) (lf 1204359)) (node (lf 131954281660560) (lf 8043591149838238384156) (lf 131954281660560) (lf 131954281660560)) (node (lf 14832787653) (lf 9150666047623862812768) (lf 14832787653) (lf 14832787653)) (node (lf 16980549861) (lf 122610311331932) (lf 16980549861) (lf 16980549861))) (node (node (lf 3154239495) (lf 878307490117713936) (lf 3154239495) (lf 3154239495)) (node (lf 9076653869361651925142) (lf 1080962874132037672) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1567305453124927516) (lf 1004418175557320724) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 2072701) (lf 127550328864780) (lf 2072701) (lf 2072701))) (node (node (lf 729111) (lf 963880284506996808) (lf 729111) (lf 729111)) (node (lf 1581121) (lf 7896071250339426730030) (lf 1581121) (lf 1581121)) (node (lf 15638241477) (lf 122607492366386) (lf 15638241477) (lf 15638241477)) (node (lf 17249018049) (lf 9003001981259928535060) (lf 17249018049) (lf 17249018049))) (node (node (lf 1826959) (lf 8043591143241168617488) (lf 1826959) (lf 1826959)) (node (lf 128106595147973) (lf 7600959380553625829434) (lf 128106595147973) (lf 128106595147973)) (node (lf 7584210991) (lf 945863680263340100) (lf 7584210991) (lf 7584210991)) (node (lf 3309875) (lf 8560118010396182773810) (lf 3309875) (lf 3309875)))) (node (node (node (lf 122887) (lf 3342691) (lf 909834884116725828) (lf 122887)) (node (lf 102816619585683) (lf 8043645193033766928412) (lf 102816619585683) (lf 102816619585683)) (node (lf 1761367) (lf 6375686156) (lf 1761367) (lf 1761367)) (node (lf 16577880279) (lf 909808493555515404) (lf 16577880279) (lf 16577880279))) (node (node (lf 1204243) (lf 100059182333987) (lf 1204243) (lf 1204243)) (node (lf 3825639465) (lf 1080966172666970152) (lf 3825639465) (lf 3825639465)) (node (lf 15101304989) (lf 860288695038050342) (lf 15101304989) (lf 15101304989)) (node (lf 141304224719069) (lf 882786895388819476) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10537361547) (lf 1135026965952036954) (lf 10537361547) (lf 10537361547)) (node (lf 1614019) (lf 7084387492795500675124) (lf 1614019) (lf 1614019)) (node (lf 15638257831) (lf 122607895019576) (lf 15638257831) (lf 15638257831)) (node (lf 3326217) (lf 91265371176998) (lf 3326217) (lf 3326217))) (node (node (lf 15100813457) (lf 8043645186436697161744) (lf 15100813457) (lf 15100813457)) (node (lf 15772246155) (lf 7896134310629814681664) (lf 15772246155) (lf 15772246155)) (node (lf 1657386792662171752) (lf 945864779774967878) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3309885) (lf 1098976173398622258) (lf 3309885) (lf 3309885)))) (node (node (node (lf 335879) (lf 3539313) (lf 127550597431384) (lf 335879)) (node (lf 64325524299797) (lf 8043744272225569259548) (lf 64325524299797) (lf 64325524299797)) (node (lf 6510288983) (lf 122609640030220) (lf 6510288983) (lf 6510288983)) (node (lf 113643749955257345633878072) (lf 134148203560972) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 12013756563) (lf 131948912074792) (lf 12013756563) (lf 12013756563)) (node (lf 1531963) (lf 1117002666804314152) (lf 1531963) (lf 1531963)) (node (lf 12987084341976450695256) (lf 105015306240042) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 2105595) (lf 7305739396888977145876) (lf 2105595) (lf 2105595))) (node (node (lf 51131384569877) (lf 8855139796094808195088) (lf 51131384569877) (lf 51131384569877)) (node (lf 47834058006599) (lf 8043708256622689763380) (lf 47834058006599) (lf 47834058006599)) (node (lf 108807751488355205487820872) (lf 1098979471933562936) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3375389) (lf 97862440861738) (lf 3375389) (lf 3375389))) (node (node (lf 88859811120682653817520134) (lf 8265123208911926280208) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 16040714439) (lf 8043708267617806041160) (lf 16040714439) (lf 16040714439)) (node (lf 8255332435) (lf 990902975072010314) (lf 8255332435) (lf 8255332435)) (node (lf 3162439) (lf 8117450199120411656248) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2885902347) (lf 3416479) (lf 2885902347) (lf 2885902347)) (node (lf 1098979476296319124) (lf 900815587817930792) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 138003542139083) (lf 122605478952980) (lf 138003542139083) (lf 138003542139083)) (node (lf 8389615707) (lf 120952453562380) (lf 8389615707) (lf 8389615707))) (node (node (lf 810733704834072708) (lf 878307492667850806) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 68723570860061) (lf 1080987063388209192) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990885) (lf 12818513962) (lf 1990885) (lf 1990885)) (node (lf 8658067577) (lf 7453367392674450538516) (lf 8658067577) (lf 8658067577))) (node (node (lf 188431) (lf 6715398548333900709904) (lf 188431) (lf 188431)) (node (lf 8486430125394151096454) (lf 8265006136212335362102) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315742763) (lf 122610311200828) (lf 7315742763) (lf 7315742763)) (node (lf 3326247) (lf 990899676335603754) (lf 3326247) (lf 3326247))) (node (node (lf 1433647) (lf 963856087935942684) (lf 1433647) (lf 1433647)) (node (lf 16175079569) (lf 8043744299713359953998) (lf 16175079569) (lf 16175079569)) (node (lf 68727597867109) (lf 1099000918718709842) (lf 68727597867109) (lf 68727597867109)) (node (lf 3539279) (lf 9003056044246666379320) (lf 3539279) (lf 3539279)))))) (node (node (node (node (node (lf 548869) (lf 3424599) (lf 990899676335603772) (lf 548869)) (node (lf 11142328850567594852366) (lf 1134992876326158364) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 63227757748243) (lf 9150593980134220103758) (lf 63227757748243) (lf 63227757748243)) (node (lf 13724918087124272316468) (lf 127558314950744) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 15944059559941) (lf 3408255) (lf 15944059559941) (lf 15944059559941)) (node (lf 93696104730989123407855638) (lf 1080959575597105192) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029675210) (lf 81368088805396) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8255135803) (lf 909834881834975244) (lf 8255135803) (lf 8255135803))) (node (node (lf 712727) (lf 963877535123947578) (lf 712727) (lf 712727)) (node (lf 11658630518499585720348) (lf 1135043453861691432) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 1990891) (lf 127556167467050) (lf 1990891) (lf 1990891)) (node (lf 8658034785) (lf 9002893894868871446548) (lf 8658034785) (lf 8658034785))) (node (node (lf 1319055) (lf 8043564121643404345360) (lf 1319055) (lf 1319055)) (node (lf 57729259987013) (lf 9150485880549023481910) (lf 57729259987013) (lf 57729259987013)) (node (lf 68727060930667) (lf 12818677820) (lf 68727060930667) (lf 68727060930667)) (node (lf 3244331) (lf 111056580591658) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1089541) (lf 3408225) (lf 7248478268) (lf 1089541)) (node (lf 63225878470707) (lf 6863008536317934354460) (lf 63225878470707) (lf 63225878470707)) (node (lf 16443400341) (lf 122605479125012) (lf 16443400341) (lf 16443400341)) (node (lf 8121147495) (lf 127558314983528) (lf 8121147495) (lf 8121147495))) (node (node (lf 11745222795) (lf 1080971122617221136) (lf 11745222795) (lf 11745222795)) (node (lf 31339772813353) (lf 900819985864507432) (lf 31339772813353) (lf 31339772813353)) (node (lf 15101305051) (lf 1004423673115541524) (lf 15101305051) (lf 15101305051)) (node (lf 70926889558125) (lf 1098999263142838284) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 5973155861) (lf 1008919579315667022) (lf 5973155861) (lf 5973155861)) (node (lf 96718788228421268288241696) (lf 8265069182209072152622) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1892455) (lf 105015306551346) (lf 1892455) (lf 1892455)) (node (lf 3219847) (lf 882796790993469478) (lf 3219847) (lf 3219847))) (node (node (lf 4362346525) (lf 7379517363785671557136) (lf 4362346525) (lf 4362346525)) (node (lf 58829979639883) (lf 9298140900131284402234) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175194343) (lf 1004423676336767044) (lf 16175194343) (lf 16175194343)) (node (lf 3359031) (lf 97862440943666) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4764852231) (lf 3244397) (lf 990899677409542212) (lf 4764852231)) (node (lf 1089973376620322962) (lf 7600959364060951412764) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 65426781003847) (lf 122607894986764) (lf 65426781003847) (lf 65426781003847)) (node (lf 2039929) (lf 828753594659684364) (lf 2039929) (lf 2039929))) (node (node (lf 3422740499) (lf 109955994943523) (lf 3422740499) (lf 3422740499)) (node (lf 8120705081) (lf 963875879145439272) (lf 8120705081) (lf 8120705081)) (node (lf 16980353181) (lf 882796792805621798) (lf 16980353181) (lf 16980353181)) (node (lf 139105000128732) (lf 6789203541226405904404) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 12550627467) (lf 1135043453861691459) (lf 12550627467) (lf 12550627467)) (node (lf 1459221259681833026) (lf 7379562419573154644020) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 15503777959) (lf 1004418177973239864) (lf 15503777959) (lf 15503777959)) (node (lf 3326221) (lf 882796792335859750) (lf 3326221) (lf 3326221))) (node (node (lf 417827) (lf 7896107262643771342864) (lf 417827) (lf 417827)) (node (lf 1810635) (lf 8855401031261475225664) (lf 1810635) (lf 1810635)) (node (lf 1974511) (lf 1004423676470984774) (lf 1974511) (lf 1974511)) (node (lf 3440961) (lf 1098976173398786098) (lf 3440961) (lf 3440961)))) (node (node (node (lf 335889) (lf 3342709) (lf 1099005860212736104) (lf 335889)) (node (lf 11363716799950966136852) (lf 9150566931048665137180) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 6510288969) (lf 127556167467020) (lf 6510288969) (lf 6510288969)) (node (lf 141303956283577) (lf 97863783038988) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1946329107) (lf 138546787147816) (lf 1946329107) (lf 1946329107)) (node (lf 94905178124558541550600218) (lf 1117005965339246632) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1153045214564941984) (lf 12818284586) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2056439) (lf 828743702544842772) (lf 2056439) (lf 2056439))) (node (node (lf 85837127663781805736230924) (lf 819734300642836496) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 98530627489893313900199942) (lf 8265123228703135580212) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136904835899593) (lf 122608700391484) (lf 136904835899593) (lf 136904835899593)) (node (lf 3359007) (lf 990893079265738794) (lf 3359007) (lf 3359007))) (node (node (lf 126455515504774) (lf 9298167898639304491024) (lf 126455515504774) (lf 126455515504774)) (node (lf 1974479) (lf 8855401035659521736776) (lf 1974479) (lf 1974479)) (node (lf 16443662547) (lf 122609103372362) (lf 16443662547) (lf 16443662547)) (node (lf 3424585) (lf 8117477220718175928376) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 286739) (lf 3277145) (lf 909835981346619452) (lf 286739)) (node (lf 1071961176664227982) (lf 7895990175650529263644) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12470512453668770955282) (lf 8855446079352376918102) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16712114419) (lf 134153237332056) (lf 16712114419) (lf 16712114419))) (node (node (lf 1206980094170578948) (lf 109964249595939) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 135802102669491) (lf 837768490630152232) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956382669815962) (lf 882810540257738772) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980598971) (lf 107759387836428) (lf 16980598971) (lf 16980598971))) (node (node (lf 12282159251) (lf 927848738507571264) (lf 12282159251) (lf 12282159251)) (node (lf 516155) (lf 6863008546213539004462) (lf 516155) (lf 516155)) (node (lf 7315726437) (lf 134153237332010) (lf 7315726437) (lf 7315726437)) (node (lf 8657838145) (lf 909808495837659156) (lf 8657838145) (lf 8657838145))) (node (node (lf 1269903) (lf 9297942718657935556624) (lf 1269903) (lf 1269903)) (node (lf 7047028807) (lf 9298276005921082507318) (lf 7047028807) (lf 7047028807)) (node (lf 1639378441600868458) (lf 134148203995196) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3359023) (lf 1098989367538040874) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1409392645) (lf 3514795) (lf 1098999263142838332) (lf 1409392645)) (node (lf 92487031301390908245950482) (lf 7379535384781250838556) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16443285653) (lf 127558314950719) (lf 16443285653) (lf 16443285653)) (node (lf 7986896951) (lf 134148204101727) (lf 7986896951) (lf 7986896951))) (node (node (lf 7600842263877932630150) (lf 963877533110681628) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 4362543159) (lf 1116992771199516712) (lf 4362543159) (lf 4362543159)) (node (lf 16980353243) (lf 105013293449236) (lf 16980353243) (lf 16980353243)) (node (lf 68727329366077) (lf 6567788569145960087572) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1946378259) (lf 1080981571400237142) (lf 1946378259) (lf 1946378259)) (node (lf 17248559289) (lf 9298167915131978907694) (lf 17248559289) (lf 17248559289)) (node (lf 7047274535) (lf 1044940128856637490) (lf 7047274535) (lf 7047274535)) (node (lf 3285391) (lf 828753594928267302) (lf 3285391) (lf 3285391))) (node (node (lf 794657) (lf 7084387473004291375120) (lf 794657) (lf 794657)) (node (lf 12175328513094792527882) (lf 7600959383852160712768) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040911023) (lf 107764958199876) (lf 16040911023) (lf 16040911023)) (node (lf 3522871) (lf 1098976173398392882) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13355835527) (lf 3211631) (lf 990900775847395398) (lf 13355835527)) (node (lf 64325255864371) (lf 8855337961075482624028) (lf 64325255864371) (lf 64325255864371)) (node (lf 1108007568553951430) (lf 107764957872140) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 66528306077753) (lf 990883183660941324) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 82814444134824463330082835) (lf 117653515862051) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 136902151184567) (lf 1116998268757737512) (lf 136902151184567) (lf 136902151184567)) (node (lf 778327) (lf 122606687289382) (lf 778327) (lf 778327)) (node (lf 1056879) (lf 801722103438393364) (lf 1056879) (lf 1056879))) (node (node (lf 1286173) (lf 6641530507245635469328) (lf 1286173) (lf 1286173)) (node (lf 1459221259480481796) (lf 9298023803242437673012) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 62129454243881) (lf 990893079467360312) (lf 62129454243881) (lf 62129454243881)) (node (lf 3178773) (lf 1044926379995103270) (lf 3178773) (lf 3178773))) (node (node (lf 15302295684) (lf 9150485859658302554128) (lf 15302295684) (lf 15302295684)) (node (lf 1695823) (lf 8855446067257749012544) (lf 1695823) (lf 1695823)) (node (lf 1990771) (lf 122608834936902) (lf 1990771) (lf 1990771)) (node (lf 3547567) (lf 101160975827000) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9740205152083120275460) (lf 3449251) (lf 9740205152083120275460) (lf 9740205152083120275460)) (node (lf 12148170901) (lf 9150666010240467468316) (lf 12148170901) (lf 12148170901)) (node (lf 1794139) (lf 14966161420) (lf 1794139) (lf 1794139)) (node (lf 9445854497302812360888) (lf 101160975794188) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 99516339626131) (lf 963877534318641198) (lf 99516339626131) (lf 99516339626131)) (node (lf 1126004372998078618) (lf 1080981565829988392) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 876647) (lf 122608700391466) (lf 876647) (lf 876647)) (node (lf 2023663) (lf 909808493555843092) (lf 2023663) (lf 2023663))) (node (node (lf 990879889489084564) (lf 963849490866176016) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 118211393167559) (lf 9150666023434607001652) (lf 118211393167559) (lf 118211393167559)) (node (lf 1080992019110461640) (lf 122609103093820) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3490079) (lf 111055640952874) (lf 3490079) (lf 3490079))) (node (node (lf 57728185999399) (lf 783712100156768284) (lf 57728185999399) (lf 57728185999399)) (node (lf 1843401) (lf 9298140907827865796680) (lf 1843401) (lf 1843401)) (node (lf 16846315731) (lf 122609640079442) (lf 16846315731) (lf 16846315731)) (node (lf 3260747) (lf 1044936275599753272) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1204357) (lf 3473755) (lf 1098987168514752572) (lf 1204357)) (node (lf 1581201) (lf 7084360458003596869660) (lf 1581201) (lf 1581201)) (node (lf 16309248211) (lf 9150593986731289870426) (lf 16309248211) (lf 16309248211)) (node (lf 139104933028021) (lf 1044956066809110620) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 5301739535) (lf 810727102260609040) (lf 5301739535) (lf 5301739535)) (node (lf 135801968320663) (lf 963869282075574312) (lf 135801968320663) (lf 135801968320663)) (node (lf 68725718605853) (lf 1004411578487455764) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846250171) (lf 1044946171204288524) (lf 16846250171) (lf 16846250171))) (node (node (lf 14429905047) (lf 1080971125838446656) (lf 14429905047) (lf 14429905047)) (node (lf 1564859) (lf 7379535394676855488558) (lf 1564859) (lf 1564859)) (node (lf 7315693637) (lf 97860763222066) (lf 7315693637) (lf 7315693637)) (node (lf 17249050817) (lf 81371108933652) (lf 17249050817) (lf 17249050817))) (node (node (lf 1564823) (lf 7379508356586416799760) (lf 1564823) (lf 1564823)) (node (lf 7047159881) (lf 8855301948771138011194) (lf 7047159881) (lf 7047159881)) (node (lf 7584211051) (lf 909834883244310596) (lf 7584211051) (lf 7584211051)) (node (lf 3162419) (lf 134148204101674) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13221666949) (lf 3228003) (lf 891820484265033796) (lf 13221666949)) (node (lf 133602945179827) (lf 9297996768450533867548) (lf 133602945179827) (lf 133602945179827)) (node (lf 134154513055892) (lf 105014500835340) (lf 134154513055892) (lf 134154513055892)) (node (lf 16712130791) (lf 828743699054886924) (lf 16712130791) (lf 16712130791))) (node (node (lf 1224996691971784716) (lf 1135014318951071772) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 35737953542185) (lf 927843783054671912) (lf 35737953542185) (lf 35737953542185)) (node (lf 16980386013) (lf 105014500868134) (lf 16980386013) (lf 16980386013)) (node (lf 114852675792889672658288700) (lf 747678909252026388) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6107127827) (lf 1008926176385433690) (lf 6107127827) (lf 6107127827)) (node (lf 581699) (lf 8855256909476329340980) (lf 581699) (lf 581699)) (node (lf 16040927463) (lf 1099000916571226162) (lf 16040927463) (lf 16040927463)) (node (lf 3350935) (lf 9002839861568947552294) (lf 3350935) (lf 3350935))) (node (node (lf 10805813393) (lf 7379562399781945344016) (lf 10805813393) (lf 10805813393)) (node (lf 13893197963) (lf 8855337980866691924032) (lf 13893197963) (lf 13893197963)) (node (lf 62129856946281) (lf 1098986069003329604) (lf 62129856946281) (lf 62129856946281)) (node (lf 3506491) (lf 882803390747803698) (lf 3506491) (lf 3506491)))) (node (node (node (lf 891803995751956615) (lf 3457393) (lf 1044946171204403274) (lf 891803995751956615)) (node (lf 33538930286613) (lf 8043708243428550230044) (lf 33538930286613) (lf 33538930286613)) (node (lf 9076798001593970114710) (lf 111057050353676) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113643749955258445950812216) (lf 111055640805388) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14161191059) (lf 123151745310760) (lf 14161191059) (lf 14161191059)) (node (lf 136351858475188) (lf 981894675969933352) (lf 136351858475188) (lf 136351858475188)) (node (lf 1827031) (lf 122606687453222) (lf 1827031) (lf 1827031)) (node (lf 974959) (lf 9002812830075578630164) (lf 974959) (lf 974959))) (node (node (lf 33537319477261) (lf 7600761199080276983824) (lf 33537319477261) (lf 33537319477261)) (node (lf 1876165) (lf 9150485879449511854132) (lf 1876165) (lf 1876165)) (node (lf 66528037642281) (lf 105015709368376) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326229) (lf 9003056034351061729318) (lf 3326229) (lf 3326229))) (node (node (lf 56628540203047) (lf 8265105194513416765456) (lf 56628540203047) (lf 56628540203047)) (node (lf 12322920488879339945998) (lf 9298239982621621616704) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7852679219) (lf 1004418179181199434) (lf 7852679219) (lf 7852679219)) (node (lf 3260741) (lf 1098979471933276216) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2885787659) (lf 3219847) (lf 2885787659) (lf 2885787659)) (node (lf 16443187381) (lf 819750793317302312) (lf 16443187381) (lf 16443187381)) (node (lf 104576584825607806998102042) (lf 860278798225293332) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1153058410180968632) (lf 107756703416332) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 10537312389) (lf 878307492533633076) (lf 10537312389) (lf 10537312389)) (node (lf 68723839311931) (lf 1080983764853276712) (lf 68723839311931) (lf 68723839311931)) (node (lf 106994141370981130044981282) (lf 111057050353706) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1958079) (lf 81371108704276) (lf 1958079) (lf 1958079))) (node (node (lf 120957017759892) (lf 1116971880478474256) (lf 120957017759892) (lf 120957017759892)) (node (lf 127008023109831) (lf 9150422830154240180278) (lf 127008023109831) (lf 127008023109831)) (node (lf 1925227) (lf 14965997628) (lf 1925227) (lf 1925227)) (node (lf 3227943) (lf 134148203708458) (lf 3227943) (lf 3227943))) (node (node (lf 58827831894059) (lf 864776894657396764) (lf 58827831894059) (lf 58827831894059)) (node (lf 1843345) (lf 9150666034429723279432) (lf 1843345) (lf 1843345)) (node (lf 2007157) (lf 1044957723190165586) (lf 2007157) (lf 2007157)) (node (lf 3408207) (lf 990893080339775544) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1597575) (lf 3244381) (lf 1098989367538040892) (lf 1597575)) (node (lf 1466419) (lf 8264952078723155656732) (lf 1466419) (lf 1466419)) (node (lf 16443482323) (lf 9298240000213807661152) (lf 16443482323) (lf 16443482323)) (node (lf 16980549813) (lf 1098999263142862940) (lf 16980549813) (lf 16980549813))) (node (node (lf 5301723143) (lf 900827137522073616) (lf 5301723143) (lf 5301723143)) (node (lf 9076653869361651826838) (lf 1116991671687872552) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12839492374438441861148) (lf 105013293285396) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 68727732084845) (lf 7248478220) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 270357) (lf 1008916280780783688) (lf 270357) (lf 270357)) (node (lf 35738222010401) (lf 9150449847353957941294) (lf 35738222010401) (lf 35738222010401)) (node (lf 1908965) (lf 882810542271004722) (lf 1908965) (lf 1908965)) (node (lf 17248821441) (lf 1044916484659019796) (lf 17248821441) (lf 17248821441))) (node (node (lf 8191210140627507527822) (lf 8264952072126085890064) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15638012103) (lf 8265042167208377647162) (lf 15638012103) (lf 15638012103)) (node (lf 7449927727) (lf 1004418178778546244) (lf 7449927727) (lf 7449927727)) (node (lf 3326259) (lf 9002839868166017318962) (lf 3326259) (lf 3326259)))) (node (node (node (lf 188423) (lf 3178857) (lf 945863681135755332) (lf 188423)) (node (lf 837769598330101906) (lf 8265006121918684200988) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 48934106587207) (lf 14965620748) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577880247) (lf 81369766199308) (lf 16577880247) (lf 16577880247))) (node (node (lf 1543675923) (lf 100060054863912) (lf 1543675923) (lf 1543675923)) (node (lf 66524279119913) (lf 1116994970222805032) (lf 66524279119913) (lf 66524279119913)) (node (lf 139103322218653) (lf 1004403883113906214) (lf 139103322218653) (lf 139103322218653)) (node (lf 1153060609606975708) (lf 909808493555695636) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 12550643867) (lf 1080987068958376032) (lf 12550643867) (lf 12550643867)) (node (lf 1630403) (lf 7379535397975390371892) (lf 1630403) (lf 1630403)) (node (lf 16040911047) (lf 882810542673657912) (lf 16040911047) (lf 16040911047)) (node (lf 3178765) (lf 990883183661121574) (lf 3178765) (lf 3178765))) (node (node (lf 15101075617) (lf 8265006115321614434320) (lf 15101075617) (lf 15101075617)) (node (lf 129207314800843) (lf 8043708263219759530048) (lf 129207314800843) (lf 129207314800843)) (node (lf 1657395039200723052) (lf 108864469663814) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3326269) (lf 8560280139982768406578) (lf 3326269) (lf 3326269)))) (node (node (node (lf 139269) (lf 3178869) (lf 134148204101720) (lf 139269)) (node (lf 11363464596172608782356) (lf 8265105201110486532124) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 66526426882121) (lf 12818513932) (lf 66526426882121) (lf 66526426882121)) (node (lf 136905775554793) (lf 97860561813516) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14161240211) (lf 131954482479144) (lf 14161240211) (lf 14161240211)) (node (lf 33539064487979) (lf 1135017065582231592) (lf 33539064487979) (lf 33539064487979)) (node (lf 12986944728738600517664) (lf 122607492284458) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 2105591) (lf 7453313349478921994260) (lf 2105591) (lf 2105591))) (node (node (lf 51131384569869) (lf 9150287701274697891856) (lf 51131384569869) (lf 51131384569869)) (node (lf 47833655336967) (lf 9150512901047276126260) (lf 47833655336967) (lf 47833655336967)) (node (lf 108807456308923179341512744) (lf 1099000916973879352) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3391773) (lf 1098976173398310954) (lf 3391773) (lf 3391773))) (node (node (lf 100617059360903) (lf 8855419019271705673744) (lf 100617059360903) (lf 100617059360903)) (node (lf 13893165199) (lf 8265069196502723313736) (lf 13893165199) (lf 13893165199)) (node (lf 8255332403) (lf 1004423676739420234) (lf 8255332403) (lf 8255332403)) (node (lf 3211591) (lf 8560172056890246201400) (lf 3211591) (lf 3211591)))) (node (node (node (lf 5033517067) (lf 3506557) (lf 5033517067) (lf 5033517067)) (node (lf 1499191) (lf 927837185984806952) (lf 1499191) (lf 1499191)) (node (lf 138003542139035) (lf 860285395295158292) (lf 138003542139035) (lf 138003542139035)) (node (lf 8389615675) (lf 127550328635404) (lf 8389615675) (lf 8389615675))) (node (node (lf 1237015) (lf 900827140072210486) (lf 1237015) (lf 1237015)) (node (lf 35738221977629) (lf 1117015860944044072) (lf 35738221977629) (lf 35738221977629)) (node (lf 1876163) (lf 14965997610) (lf 1876163) (lf 1876163)) (node (lf 8658067569) (lf 882786896731209748) (lf 8658067569) (lf 8658067569))) (node (node (lf 516111) (lf 6862972500923845558288) (lf 516111) (lf 516111)) (node (lf 8486466154191170060422) (lf 8855301946572114755638) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7181262891) (lf 127550328660028) (lf 7181262891) (lf 7181262891)) (node (lf 3424553) (lf 107759387836458) (lf 3424553) (lf 3424553))) (node (node (lf 25841409253391) (lf 981870486713860124) (lf 25841409253391) (lf 25841409253391)) (node (lf 1080987069697294480) (lf 8265105228598277226574) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 68727597867061) (lf 120959097602136) (lf 68727597867061) (lf 68727597867061)) (node (lf 3162451) (lf 1098979471933669432) (lf 3162451) (lf 3162451)))))))
set_option maxRecDepth 524288 in
private def p29822 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x114e26b845285330c6414c429d86320a721c0c33f07010df619f837c86f30cfc1bc437b867e0dea227c4d7089d114626b845086630c5419844e789a6139a247c4d5091d122e26a848a89131354244448d89aa1232055c33f015544862919120a17f135c85f50cd863243328d3c51b0c414696061822f223e03b28d1c12b234320a43acc86f0eb1467e3c381e90a7a0e8a887c547221d1da63b48180a33b13e428f918503cd466e019834ca33303b483d834ca32f146c2b691958a0618823bfc86f0efd1eae43787aaa32704fc0b6519183c607948c7c01309f2073a8c6c60723170d348c4c7d910c9461e3aa8864a30b01541d140ab80aa151c1c040a78156029c012434d866a0d3200fc505003e079a8c1c4cb0e1e13828c0c4b709cd45fe8bf82c3055e2a9a8bfcb7b05622b0a8bec1a705ea45ee0988162a2f306a441881630ecb1f3c3b25163836a458a8bbc68f05d9139626584e4a2eb14f42b84eb39d663cf40ac8e4c8b4b169c2d2850aa2e720a4436c86f10d945c616482c7056a2a928b7c53d0ad945b636f86e70d7d45ae1a1833d086d45a626b864106e611528b3c067139d45961d183db0701458e265870f09c243dc1944eb59d6a393c0ac8f3ea2c32bfc03389e4a2bf141400f81e885df0c5c177515d8afa01dc27b81f9107a1e363e0878c97032e0416182af155d2e0656782b11701456e1238025028e0bc28acc5450a821be2117c1c7045d455e34782eea2ab15f40e290dca1db1c4c87650a78e2e0cc2466c8cd0586243a3c7c53d03c91cde853878e8a67025410442838a66176c14184f703ba1cdc41e42f1862e0bc28a9c3170d1e0bc28a8c13f02e5453e8a19148a29b144c2b0514b8b5e16ac2855149838a01dc0fd5037a29241041c79036a0e741cc1d15149872a0e24828514788d62f928a2c46308ba11845f95143a1421cfa8a0ceb9024a3d9259cd07522822ccc1638b38a2830abc15a8b4ca27f00d407e513d8dce44ee36e8674a2731bfc35b5099867215fc84c9132a26f00c41a75135862e17942f482eca267071403f81fa869f145c1a747238a2e15f419a81c500ee00c439147d990461f62898c5250072073a897c5230c411d564118754a25b17242e286f8a2570b243035129866a056c86290cb20f71f6c3abc7c10ead20de28085030d351e1e2a3907a8eef0c5438f81bf06611d2638b86c4821306cc38584cb0b3a0c4c04a82dd104a20ac44288590ece1e3c441874910ae449c10480b70b7e1704297804100ee00a42be850f03f61e2c3c3882310d21cc441b8777002213dc0ee81090c5e060436d812d0cf20bc2893c59d0626025410351258e060c9a891c4cb0e16138a890c27b2225437e28a90dea23f1e5c3a7511d8d121c4437c511b867e136426b8380a233198c33586f8a22f01fc0fc479790ea1e5a88ac275222700d40e7511181c2106a143c311050d1cee39d87d2a1e70c34879510f80aa08340f3510d851641ea885c30d0e1643d487d91098f86441e442878ea20b209c881c87d0ebd43c631590f08d131a2c344850aa203146c334856ca1ff04cc23a50fd8b3a170287dc59d03a6082287cc4cb036a43cc27190f78f9620b6417882ca1eb0c4415690f3836a0caa878c31103a61674104817d051143be343813905c943b62d286f8a1d7134c25c84e6a1d3135418b86990df1439e0e78039006a10ea872c6150d8505de2f980e1048505d60ba818302ed437627b90dd0b21432e12a80c301d9431e29a804b06d51cee43b873a8e571cac86548478fa20d3233bc68f0df119ce33b86df0ce51cae2868e6f005214947ed8335072a0d347f887d50e56211c7b285231fe615f486350e38d5a1642870c7dd0fa1431e28690c6868f0cd41a350df8d5e164286ec84510ea20ca86dc6ad0c1143662bd858ca1af0cd41a750d58afa16321a5c34b21a71644868c7d5219f21a442350c98d5e18223c1d0c90f051cbe39788630c111c8e0fd87830e461f441a750cd8c8a045c14e50cb8a3e3fba3f4c7e9219321d43e850c78b221abc7e750c58a3200cc1a750c38be21a6412250c1818a03b285fc645022e114a85ec1a9030213843b38885104942ee19d85d5018a103a3a9c8510ea542e60c0881310fa1da285bc7e910ea1cfa85ac15b012121c63ad882f10e142ce29e82910b2701440f4458f8b2613ac2c750b181a603f2857c57b0b2142b677c82771db142ae34b82ec8efb0014001877c81a7034c068819e8d9313642d883e08d8f1b1c36e86c8a0e309cc838477d8bae08ba39bc7370ef91f8e41187e2a12342443c150a98db6170444190a7910a214a852c8750fd11f7639187dca1471f7443a883ea14321d43c1509b8fbe1faa420c57d2135201639788048e4f1c9c420479b8e5e1e6a3efc7270fbd427e3f68869100542761cf856ea13721142c85099875e425e399878aa12b1644849c7e9212321d4422508f8dfe17023bac8770ee91fc62e5856e8e671ccc3f8508d8e0a195a3b9c8750ee5422e423872b10c21822844c799210f21a43c350858a5e1582841c82b210321643a4507f82220454012507d8226043c012507b80aa07a283cc7b1110a21e2194c30d065141de13580d5048541d616082b905522e02839c37f07c60e02838c0d520df17a4121506d830a06340b9506b830e063c0b94349866a0d22834c1b5064d) (ReplayFast.packedGroup 6 0x48a287ccb6f13462c3410e870b037243e454f923ba44646aa91cc63d0df148de2d083d68bdb17b437c52358b42081a919c1b922a12d968b291db16ca48c63e5922f905a1392916c7330ed948ae018808ea44f1a5c1784b65892241b487c849303062da422e8b652423104424591f98dce114a87cc491092643e40b951ef837e21f638a887ca1cb0c0c8f7459f85fa167a511c9a3153e288c1f791f89447288c54f89a323f6268c54f8b6b244e2dc45b7870b21ca2d3490882f51686454c0a58b69092a48a61618882a43f1bbc10750e596de268c54f922716e21c5c90f870b034a138c91190e4a44f0694380922523f62dbc8fb922321ca2d32912c4990e02138a911c82b10ae2094883859d244343f40f8853289771a3c38a84bb0d8947de18191f6a43f124424a86c50d1a2da2908c9a316de2dac38781a522ca477c24887cb105a1fec90884e4a43b04c490dc67f05cd486642887c4a42f20e4403844ca3cb05048f25215836a4592909d1c70b7d48464d18b6f24222d5c1a883e316be166c04b83d7074a0f32908c46716d5483e07b816ea41b41f414f520b81420f628fbc1a723ed482634c848ea40f0d74902c633021a11322cfc67f02620c3c24c87010352132c41288270f62440c42882e705ca058c0b286b90d6e41a403b857d0bae030c2c6884521421e5c3b881f9045e18c42cf8834a3a7166c8e95203812e0f641c785c0a3bb025419491dd016d48068818768a3ff1ae43b2c765110146d60b291b5016d47f630886bea3f70fc48fcc06b16ad47de24c9164a3eb0d4421851f3827211d28d6d1ad09c547c629e81e6a3df1c0c19451ed8b360f5a8f5c54706fd47a6099849723cf19f423a51e5876a12328ebc1a923ad478e1db80828d9f052c34c848c8b871bbc22a45bd8b861b3c2de51e1834e477e3868328a3870fcc1f491c316ad47763a587caa3b71c3c19451d98c3a1afa8ebd1ab23ab44140b251658e1e45928e9c09707ad474642b85c0a39f1f3442e51cd8e421f428e5c1bd09cd47260de887ca38f46ec27251c58376139a3adc75b0f950ff61fe83ed16de470e5af91c18ab246fe2cd85c0a37b138c8ddc82d10b546e62ac90fca36f168410451b5a1021d828d9c8050fad46c633e8472a35f03b4006808ea35b1ae48c0c851104d45768ae8326a2cb0ca48aec7cb105a138a894c7d90ed944963c6876ea22f00d487fc51f039d43e60a08b68a1eb1cd441250f18e621db2876c181107543961088b0ca1c714648c650db892210ea865c701217b126427050b58f7220c284cc0e10be60912834c6b70a2a1ae2084c3170211211e28c884697030d048b2488d838a4572445c4cb21790d2e19a834a8507070c14142b3856643c2444c02f2169221e28a90da910b14548714883861a43e243ec4d323011a2e34590ec90f701fc84c4533862614ca176c31b05d921de8b88b8090eb0c34892434f866a0d3a437c033225121a62bf911690c7133487f48598e1e43d2417c0332195208e38890e48457071c115432b861a0caa103c313040d07ee0e281fa83f307140fc43b386720eca271c4cb09c50d9619b836486d70cdc1b5428986220a220eec1c303b9076e0e181da84130c4c10443af86720eba142c3110509081618982048463071c118422d838e08b240cc30d20d10c9e1868326864b0c341924323861a0c8a3e7c0330691103619d840c86cf0cdc1b34369866e0da21b6c33706d9102619d840888170cec2054475899a11d21ebc4d107ad1d9e3e787668f9b1f3c3e647b98f9e1ee23d7c7cf0f5d1e563e78794830320bc0c04763905e1d8a3fdc82f0ff51f0641788188e9720bc3a5475b905e1d6a008c7c100211efe3e087be8e8f1f043a3473d8f821cf23cfc7c10f3d1cc641187308e8b208c3a2485790b2215a3fcc8590ff11e4642c87908f0321643c047a590de1e92403c86f100d1f9e43787e6819f21f4067485190fa21ea409c87d10251ece43e87b28f4721f43d14835910a20d239ac8850e69204644288108feb22143fa47b1910a1ec23d3c8850f4d213e428886290432144410480f90a2203a3ddc8510f75207e434881e8fdb21a43f6474190d21d022d1c8770b45202e43b880a8ee321d43b8472190ea1c823ffc8750ffd1b6e44686da907b221c36d483b91161b6a41cc8890db520d644186da8b47213c2d144f7907213da419c83509ed1dc641984f68edf20f427b476d907613da0c0c76f03011dae3b681808ecf1dc40c0474d8ed6060239ac7670301033e3a680ce80231cd400847318e620042396c72d00211ca639480108e4b1c9400847218e4200423afc1a90996138c413887d0ebe04c40b1887b0cfe1adc41288850f620954172c30f05c90b9e18782e688ef133423b4473899a11ca226c4cf08990f5626883d487b313441ec43ad86720eb21d8c33907610eae19c83aa881f0cec20744e18996138226ec4cb09b9137e26584dea30706d48c15177862e45da853c315214d455e18b9156a21b151c88651ab8366448a879c70f21e544ce2bf9132a22317cc88850c5866a4312875c1bb21d543be18790eea18f0cdc86350ab862e42aa107c31b041d0f8626c83e0890f135424343c386820f0a14dc31905350a7e18c829e85430c6415051a9862e0bb2175c31705d5106e1a1841a86ff0cfc1bf445789ae115a22ac4d708a9)) (q (ReplayFast.packedGroup 6 0x44ca983c1f30fa61c9c15a914c8f071e0c1a6517186320c548b85303a60636a428b8e22a60b0c6418d827723214c0e28785131b5d1d363d5874ca60303343904871820e4a2c438812aa5ff186c33752d5a5aa2a3297ec5070c410b5618c831505a94bee18b83190636078c00e82470a06079297cc077011549269248560a5ef15f43b852d7a5ae30da97ac24905a548be91787aca5e711a460552e98a22095497452f1900a1f824f2c45d182d275e231846913ad276e4ed845d13c94bae37283190de60c5497552ef89a202840c052ed8fbe1c92975c2d905a6186c33652e98bae33120f5c3190636151c02a81eaa5af0c6418d878ea2571d1404743658a5a0d9266cc07f0afe0ec266ac079011d3316326860699830c5c18c8cbd81c217cc1234cb986360c5496b4cb790a6170263bc5d701860ac4117879710be44aa61bd2e918ee30dc66286ed062e1b940c4819119aa33040b68cb702b24bb49758cbd04ee09a466c86c119721abc16f8a36a5db330466a8cc50dda0c5c3728315145a0b7c65c827119b21b043578a44a5d7330466286ed062e1b9497682ad13ea0b7c17b8cb925d6281a976ccc1198a1bb418b86e50632289c16f82f7197228ac975c2710d814ba666286ed062e1b9418c831504f609d41378cd9197a32e46608cd50d8232dc35782df16f22b041568b9aa5cf0bd45a252e580ee023a971c2df25c315f48a452df87260d3296ec16d02b2289650b8a1505ee289296cc64d07d94b461c7852d259f010c1b552cd8dca1bcc33a52c9870e14b48a64cd38bc203342064cc5a5920c5c18c92c7197233149678b3119820b7c65b4cc5a58e32e466292c906320c5466c8cd318ee4b649688b330bae08bc3cb885f0c0e0b1c96652d1a58e095465c4cd399b20c5c18c831524d200d46698cb9039e093c28f8cbd05ab4b4416a4cc5a262331428b8cd4a5930c6418a82d325914b6e2eb8606a5b30c5c18c80bd018608fc65c52d78b960872964d2c9062a32f496ac2b1055e2a42969c319062a0b4a669ccd906320c5401a81cf0a3e334c96883ed05aa193c65e52d18dca1bcc33652c98dca0c643798315258e32e49678cd904aa093c63b8cbd222a4b2416a52cfa58e32e418c8315224231dc12692cd85a632f2965c523039d4b1e18b8319258d4b2628f866ca58f090411f84fd258b005c0e752c38b3a16fa960c30f0cfe20d295fc187031e05b22f8c5f1168e0bdc59f45f185f60c045c845ed8be217b295ec67f0d714aee36f8454a46f028491b526f8366025c93784e4a57306dc0b952b7835e04ac3ac882909c94ad60a5869909154ace38886150ce146063809180a5631c6c33840a58146029401252af89724ab638d91c4a55704c433f82e4a553190c15052a78e02124c27152a583660ff2951c1b309c94a86319810d051147fe17e91fea53f1ebc4184235a0fa009411a829ca53b166c2df529b90ae1d828ead1d509c14a6615a81050c560a2294bd2971ff6194483352978c9a194c7ff52958aaa2bf28a3d145228e3042946c467251938fe0ae815f1c7d4a4e2aa8b06a37f155c8df5291822e115a947c67d23594a3622e846917d14a2e3148656827704ec0b640db81be036c0cf52898822113a943c0f902d94a160d683010e060ae41935283862e04fc0cf5281827e0bc293fc1410772123293ed1890c01478e09e80a923c54976086925ca3e70b9c3d987c4a3b706d48ed51578d0e47ca511c13f22ad15d628c83470fae1f5442790cf0c0213cc2e885d30b2220d451145738ae613e42ba527b8b3a1d743b0910710ae4882912c097034a489493cd083016d49de09f9152a4eb104422950f58996117408390f509c9077602081dca4e703ac0d18162a4e306a49125251a4a2058a937c3d724db1fe4415526b82f60b92877c22121dd49960869264a4d3035411f5267822e11528c0c4e123021ada932c4cf061e18cc1109263850e1ebc36d51ad8e0246b2930c2211f51496e92d84110dce122a92fc3430682122292ec633050d496e208848908a60eec83f5259877605242465257803a03f292ac7670ff9494e086863321d949463b187b6a3ff04c433f91ff02c9493e3ac874ca40348040b1524d808214bc878475f89321d7a925c21f053949263938832a45b0f641eb852d245a0ec2923c7550f15491620890bea48704d417252418116470e3a387da96df07ec0208b6b8e621e2a5afc7270fa5110e3e081330cfa0604221847296af12e48a84b4d8e2a4722586c4c10e912a7e409882693471d8c3e543fd812e02da1f6c9a3043649045b791c3169a1c344d18b6b07da2d7c2cd83fb16ae084c5868a9f01420ff4429885d220e1f3410481ed065549068e181ad16991cb60818101045e1e6c396521b8262486a91fc13b027a00928e1c21713452dae5b581af23862daa90dc2fd2435470e5b789a307e62d5c3858a9f2386216c416923d88ce13928fdc14102e5288e42985be8e3f1c7c27349a394460fbc5ab89a300d62a7a511c9a3144647ec54f522986b62dc62a583a296cb04ec0788170968710bc1e64a2396862dc451184c7898e2d9287cc6df0dce1b12861c59116d31d1c4264b6582ea44843634b4396d62dbc38589a30366288c87c8211153e2d34914817516ca0bdc5a1813f05d6035417890c305862da42498882a45308445a68a9f0922) (ReplayFast.packedGroup 6 0x20e26f1c3312651297640a8e07085e04946554a5788e2295c52e835d149520567168de3102a0f146d64e2d902a36b49798e2d1c3210ac40d4e2d88e237dc212881b995604947034815902a00c46344815868a2054200881b01ca10da6aac1af0e0e13845b1d1730cb5206e71684d309ae32ac40d921d1c0e194423184691aaa09d45b1521d903620542008345086238b42ff84d309ae381c23184690982304a40dce2d102a175428c90d70fae213c3008e270d5e360a40ad2f31c5a146486b87d7109e1f443cb87db185e135c26484d51bee0d0c8888d310bae205465584211c0e386440d86010d5a389a40dce191c5a175c37586e309a6135c2318469103617fc35f8c129037134c26b860916c6125c07c8a5e902b175c3ab8519066a095441780c30c12181c0d18133263a08c4117849708e60bf4082881510361eac3dc87672532011490e52f38dc6134c26b86f109aa381c33692f326b3279460652f389a6135c26a846325e54d5e3f4834ea6ab0e4c703472f8e5e1f5a9a9c35108be2fb29a8c5070835111e2f4824487a7112422383d307a243b204dc09b013e1c829a7c4d709aa4c9a9a6c4d709aa13641bc837b0a024d2e00d83c2a693148c88a534785420b5a9a2c61f0d85461e8c38608a6870a7c120534183524cfe99b84e29017202c3e9533d8e1a166c0d8933ba66a0caa99cc70b23564cde8dd85c0a66b47443e45219a4321ada999c45f08ca2bb2998c4d709aa173c2ea8c5d265f035c20d532d88c62d8a995c0d5227d4ca614e8876a64f0d0c8885325842e0b6a964c51309ae13649648c55015630e429783950ac112fe38a84bf23894c8e31481070e120b1c19587c7100e21b4226838f0cb54c8634c814b05e11df628c885f10ca1e5c3ec877d06994c7e2bd8cf18a2e33c298ec5df0cfe08c28f5c05523d5447e38c86748cef1c4c33b49dba23e08c22afcb5f0abd275e4eb89da998b1444662531b8096076a98cc53d25ad30de03c8c36a11308c484492e0a62f13cc20753138a760df23a9c0ed0ea61d0a005c40d00160daa982c07901154c0e1248606875f01e41d750c18a5a0e3c0218368875f15ec1d74c8984ba32240ac88650eaa430297dc38f20a54b5e14581e8a58f1a3c36052918a5e07728b8c52d071e1582885c7750e4943261458242a1371914948509580f215ec84a83ae9c2b051c1754dc988d629aa6dfc231105e0bf43044da98c362cd26b4c0cd0bc2103a6a2c00d046134663e68872974f2e9c5d48495146d343e427884899eb1c241954045838601ec022801099cf1d4c3eb90d68e9f1c843a74c83873e15aa618d2c718d634ac68c8cc1049209a46878c311a7e320c6a28d3b191233d44324c319a56339c6184d01862e0c646804d3384d24b1a695c317063209bc9344d199a1e14646274d0f862e0c646388d018bd209c41204cf58fb24312678d0d721a21632673c12718bd33762be859105fa44ca644c5d5219131fe10d856e9743433c5d04c7b8afa221261bc47107612e861d8808f092e42ba42cc31b062a08722c7c57d1a0d07ae96b81eb0b1e00a4633458f83d62164292802b005230c488a8c4503e631142c792d70dda1b9437991210d8231c43378c490d5e193c583458f8b1e07aa42cc02d0052313a2c7c02918d515d65b490ae83d715d40f54227a1360eba0f5c58f19d60c5c18d8c37063207946738c3b25f633740e381eb19e20cdc96b8d070a4e1bb437281890322342c28783cb078a3404362817319ea057c359857b146e28ac11390dc8b1f21642c78c3703d60e3c1cb8dbe973b4b8c5bac78b162f1d149724859838a30dc18d831903ca149c0f1803b25f607ac2c78ba10b6a086c1fa83f107ce31fc42c82df1b0e35a4624850f0afa0cdc03b858d18f6211242cc31706320c6c18a89b1156a2e445ba8b17173e2e742d085332212216263fc6ed0dca06240c88c88974330dc97d86ed0dca06240c8831b062a087405883f307d20fdc5d08c7f1913347c6208d191a660f2c36281731a56057c3598a5298ff071418d8c370632079429381e3007607ac16f8d871ad23124287857d066e01dc97c873f18f71c84114877097430c5c18c831b062a2ad45c88b75162e2e7c5d08b9d184b0284885458fa5ae36a46338c3725f64b5c6978e231b024b8c3c5874507964b940af8e148aeb4b5c61b81eb068a15d46e4838926060d1c97d87d11a0e34bc7118d8118ce42849714575986e0c6418d83150a260e541a687db0e8e079427c85270b1e16d410e80b118f64be463585b70b724c4c18d834d0fb61d1c18a85b5043a02c497c8c4918d631fc3238c45184a30dc185930518e21abc2ba4c7b8a260d343ed87471876339c048931302b2338488a8c7a8b1f30dc18d831903ca149c2898395069a1f548678c891a16339c989858f19c21abc9828d0e99130c6c61b831903ca149c1ca8513069a1f4c393855d0c8e45c463fcc3706360c640f284f925f60d343e890a1262e4c6463f91151a2634ec9718d5698ff32bc64492e318fd4c66618911518894c5e0e28c3706360c640f1803b25f60d343ed8747066a4c5c061801100ee311418c831505b14c5e6208d19262b056497253138fa61c9c18c831503e64c1c8a682c715494c4616f8ceaa61f179c285473b805a0d3439d806ea61b1f8c3b6530b8fa20d32984c57f224a))) (q (q (ReplayFast.packedGroup 6 0x15f40e2850f066a0d343e887d50ee2433c2a6858c985f143c6dc8d1100620e442be834b16871acc6c849e5823632cc4f285130a2230bc6d949e5800a32cc4f2803118f1279608d8005196627945a1834d18f336cc1e48e1d1a1a1bac37184d30316064c26a9121226238c435f826f05e2362c0b98d3505be1ac45d34c2f885e38c25a1c7d7109e32cc6178dfb18f22d0c8908e310baa181a5a1cccb1c622d0c32782751ab5332e2918e0d0ca644546ad4c79996609245a191211c612d0e3e88c2f1bf60cec68681c513ca2d0c26a84d90baa1dc42bb83c300361f443ff87dd006a073c27c911b1b9e002c21f8e0c985f00d44f28425174236cc2138e0d0b9e13f428980311c6219348c68c2b8492073a5a1c4d709b214bc2968b429833008407e49e587064d346e7838b1c191fde3ed874725f11e5660c8495183d1cce06a80fc82430334118409f96be0d32007c12121ad001e1ca8346800b003c04f842b13ca108408d8733067200146cf842d02361aa42878db90baa359c0038cee800b046c007809f13ca15ec03c80050a1e124426984d9072a0d1c1a587d10fb61f548508773214a1d1c86783af07624c14047858d026602c405a80b30b6a16dc21683ff07460d6c1ec87f70ffa440c3ca81630d5e33746179235184f14bc02081f103b51cce28784211bae1ccc19d91211bd635bc67c85d5000f1abc8aa4005806200142158d98800b00c44f2857b000e001408d850f084210ac3548d9f224236e42ea90dd0d5e359a4f2c9e5184e00c48988db2984f379c03c84211bf6046c215842d184e36cc7188e0d0fb61f5c28985d50c9a1d1c427808f0c0e18041828d8a984f046c2158db30a26435a4f2c27513c92d0e6e780ab19ad279613d86e30de219bc6ad81990dc6062c378826f1bc5206e1ca9306899306d4387832b21ee460a207d1c30699027e0078c9b013e132464980310236144c1c3834d0fa20ce46068cb30af61aac640934f193a00c408d8513070e0d343e890a500f232cc2bd83b1181a0ebc19c881b081e071463e481b8062046c2898387069a1f443ee92ce8d57071c3b885e10bae327420f8cb48993046c37186f1099210a465a8ca30cda193420e8b43087e3272264c38b1945027e007809f0796324a04fcc9b0062046c28990d70fa242943ec8c97072a003c40d84d909ae02ac63c81c30672303461384c9191a32cc2bd83af0eda0d2c98f86810d5616dc0f887d30e4e1f443b985610c4a20ec3fd83d9013e02840ed481b82361b8c26984d70de21354651881b192610a465a866d0c9a4d6240dc11b194601e4289803107220d343e890a5076215ec659400f8316064c40d800f194e05bc4f2843a981b135c26c852f0a5a31e40558c9693cb32d408d86e309a61bc4651866d0c9a24e649c839706a21a86528849517e5003e40d89e5079a34c4007842502361b8c378866d1a121a8249cc4d309ae135460b8c0d06a2116466546a1899213546158e131bde11c449c8df70d41003e4f2881b079a34c4212811b1b0614443268def0baa046c7038cab0a5e003a703c52d001f003c6fbc57b1c19360e26984d709aa384c6fe84711b064d4c6054dad86a22fb26c1c4d709aa116c232835117c535a66b4864f0c9a35326b4ce130ca6357a698c11b1bd635a4698864d1bb535a637186f10cd934c608d8ddb1a130d441cb8ccb89a6135c5f9845d17d11cce26b84d90a5e14b466580ab1b7513be92a83d6801713cc277800a881f10141b18720801f11c419c8c370fde1ccc402876d001e103a354c4d709b214bc2968cc901563652350c4710baa144419c8c370fde1ccc42788050eda1804204840f0a5214ac29686a10d52042c90b4cab89ae136466780ab1b8531a62188ba109fa4452278c51309e214bc2968c2f0062135c26c90d70fae213c30086ad0d62335c0558d6a985f135c26c8cdb0156374a5d0c4d709aa4cba4f2c81b0236135c26a8ddf1c4201e4288802913ca369c5d08df30686444406b8d2d1c06106c2eb83910c9a13f48c6824921cd2e866ef881b00f200a44f284010861279608d8e210a221b8c37884251be619b4701864d072e297419c84d309ae135426c8b43087e371c0558cd1038601040f88561107e1c8420289e49687135c1a88be894bb135c26c852f0a5a218e66880ab1b8d206e5a18ca7193632cc03c811b0a1e15ec40d8c9d0846324c01890d70fa21f6c3ea90a50e8e2e8240dc57b186e4294422811b0a1e42bc3598c8c84e717a406a8273048920560af808e8237218c40d811b14ba36b46348031102a109c2168df71c32381c1c983490fa21f6c3eb87ff0e8e2084047849d001a11742054863823629746d68c69006220540a788631956109c13d913f1bee381c06a83931a620d248d98d6890c7218c634411b98d2205498e8e19085a32ac08d886382b2360a08dca5d1b5a31a401892f302360d243ed874719a9046e9798a5d1b5a31a401888151a1201dc08d8df7084e107c6558e1902b60d24090c7db0e8e023a08dcc691a1201dc0e28a5d1b5a00c419a8815185e132498e8e19085a32ac703812102360314713834f0fa21f6c390874700ee00c4391808f011604e43438863012642e298ecc691a1201dc9798a5d1b5a00c41a487db0e8e389c28b857d011e125c1a552f394ba4d546d6521da5ca470c1a74e2d90da) (ReplayFast.packedGroup 6 0x1d3e3a780eca46b06dc0b652178bae438a907c5d7018608c2901c0dd0485157e2af834ca3cb030c117486b90d6195a123c01d048d211e19a8846a3bb0ce49844c7784b631da438c46310e143d60d790f48697145c1a5432383620c8a8ecc0771029467622f932299131454644518d89264a3a8c1c1b123b91d7e17d875e9a1306cc6844cbb892a32ea33bc3170ced459601890d6a2ab145c857514586264bba89bc4c3241d44a626091d8a23706cc8b250fb862643ea16ac27505a944460f89290a2130bf495550e7896649fa872c1a721c9389e25991e49c330cd489b4869838a21a240cc70f1031001e28980069c0f01dc2be81f89bf7146496f4df78c8a499a6f5c5370a721be26ebc4b11bad379e31582869bc7138c93683d89baf10446cfc1410915014e029837a9b3306340c2816e86470c8c88485329b070b340f242d5a242445428f82d49aa317b41224a5788b6295a69ac81f1005098e11082629a63166c3e587c90ff6215c9014d0d8b52142a684c09524f246aa441c70f11051c7e04b859b07b106fe0df871e99f71b8437486be99f31c443364cdb83720cc266bc61b0ce533362cd9338997704cc65d4cc98352058a65dc1a902c9295e383928a845f175c117440d89a613545f68a4b09322fba002cc350316064c2a5840d084632ec6308def000a0394214816f0a960014701815b09ae135426c8351078a295c6ed4cbb881a10bc2a5812509e110362a5840d001532ae21f8cd298f309b41214795818a030c69245e18bce106a206c0e5081a124421984d709aa179c20d8017024a048c5a88d4c881b103420f81251c05103661a8c790f2a144c019834d0fb61d1c3ab87d1024a37bc0918d4d081a30d419b8b5104ee005c2f085e9219131e66d181250a9600146294c398bd218822f0c7970d5230e468e8d8b19d217844a34c39818a00cc61c85e104a208c407682df02b230fa61cc03318864c5466f4be98bd20bc41224b518a4609dc0e7440d881a333a350c471262e30da206c54b1956103466486a1000a30e2206c54b0016152c63c8513068a32ac61a838b09ae03941a687d10fae1ffc4278cd719a233e45f48ccd087e10342f08cbb086e049c66d8cbf01d609b45a84be989ae13541a19111083e2fa267cc4d709aa03140618ccd264e32ea66dccab186a0e2c26b854b19b6130c5244cdb8dc6134c378843f228a333420f866c99af30d41c580e51956134c26b818b032613542488cd717c62f9424a816f1491335e61a838b1956124407284d30316064c61c816f02b611745264cab986a32761ad854b179131e6019800a97d332ec9748cda8d4330d41c580e50dc6134c26b818b03261bc426a854b17d2334461c816f02b629245268a4b08b6124c3508a530c2a19b25f4cc3507161b8c26b86f10a9610a43368c7917d2107421f8ccc98f3336c3268cce988f0cc443b4c358a96002c0928caa985f0e6c1ff4c11898605ba606c41b086d2f261a883a28d531aa45a1c12516850a2e1458243003a4b5a5d3c27722612d7e019834d0fa21e5c0619299045d2d0e2a5800a94bb039400549e589ae13646a180ab197d1f9639e87e4926311a4996479587160e1c6d1400b8f2a1244002811b0dc6134c26b86f1186a108462e8c6f0a1e24c41518a5d18aa2d0c63a933108562794629866d18c230e41ca864d087e44540058c1117d246742dc888304222f225a1d34912612976637811b09b2135c0558c3913cb143c2108c5d067610ac2168c5318ea0e5499889e50fa20d1a4f2c52f13c924c608d8c6f0842317419d8c47126230e429781ef085a31d432793310856314c964883f13cb251c61f4931988e108462e811b0dc6135c37884d901563154890866f18ea193c2158c5318c20e5421f83a317d1002e296842118ba0cec26b842b18a631841ca843f0aba24c441f87dd0ffe002c3b84947838a143c97b47958dd61b8c36280050f2a319463786b3189924e67188b431c411e562788005006a1bac269818b0326135463282f1187e05cc6268ba705be310c06a826f048a13f40e7475b857204ac3ad83268d571e5453844f1986a00162788ca309e22794002811b0dc6134c0c581930de2251c65a866d0c9a1aac653816f127210ea355ccb50c9a31f42be81c5181a143c1a086ab083a327419d85d50ee2217c98191308d57135c26a8c93086e0cd489b91110fa21aac6404947800a0f1c27889e5000a31f41a084d709aa251c64e91111902108c649872305be32324a3c4f1000a10041e2843289e3279400283c709e11aa6297852d195518065af914c89e30f1408d8c7909e233fc67780311a0a143c1c8834d0fae213c354860122423442300c6ad0c011aa62e78ba119f644842ea86a889e30f1408d84f10b9e2e8466b91210d53384c6178e2089e331e41e2811b0a1e1bac37186f122421afc33686a919f213c452e46a98afa071428786a91b4e36e4356894721b933e619a857d038a33e266bc57d038a143c66b8335199629746f985d519f344a489b4cd78afa07142878d9f0d52335c6d34c79878a31e266bc33b0d5a175486e4c79823631e43268cff1b46380c665c33518f6434489b4c798236332c67f8da31c2600c413d8c7907060e1c9a68dc298f315f4323850f069631e434e85cf225d332e08d8653199638849a48d509997046c8908c2e98f3)) (q (ReplayFast.packedGroup 6 0x1c1c27047f78fee0d32a1ac5370a3a15ba9d6d3ad217d50ce57f846315d916ce29b85b2a8630dbc6fb448b831a122aa17d0d7093650b640f87d4a82f0204241814ca3171464019918b0c155056a0a94168a8315040f24b7d85622df25bfc2b116fd44962bf912510d146f638591bd0b7d50ae0ac8b9ca8532b0c1638adca6e311a49b85177846645daa0dd41b1599509e01890e2a84b14dca11c51f0add3d560f981ed1ea9508628f8f08a79f3cbc0f88fd2a79b4f3c9e65407a80e477a8cec1ad2339501e8e79406a83f012c878541d805a438aa0dcabd05ea280a99fc70b267d4cce56e8ad908b62b52578d33315e1506679981f11fdd505e56e846915b15056233846b15fd504e28785172081504601990e2a18715f403b90c301154e5e30f9396a78706b49e1540f8e164cda99ac70d266a4782a06c1ad058e502a9e1c1af27854f669b38555266d4e9e9d393d8999304cc24a8cc8a8171c341954b8b8c522e2aa04c455228d4e9e16393a6a80f1c342df51bba37616f2918d23121e5484e3859212a80b11a42358bb4a80706d438784e521ee476aa00c1251db14ffe30b8670a7fb473c8ef53fb88d229329fcc33f067a0e8a5d4cba905ee0c0c5184ba997520bd453653f781c210da901c67d0266125c23950b5a4e242d490d4e899d120bdc1818a349d1329cc17a8bac9bcf0bc490191a89a3325444e247b987123a223d7c30f0c560aac11086db0f5e1ee40bccde702f20b9232cc5ff250a346432c53f5938a0c144ca53f3a132426a9f8c0f902e94fbe07c9390a17b1bf423490bc92a325444a982fd135d4f761608469273141e683c921a948b0be417d8a448e131c249ee53ed860a2ea24a8c2f7060625429efc1a301d64f7a51ec49314794fae0da84e4968346a45a053e990a21ad25b1c7070c52116c5b144a989521afa9d9c23327660bba1b6c04b06d94f9e9f383010606253a9f3c96105fe26929f2c57b21b930362568c0ca7c7035c2184273a13209cc2194e9d9d260e3c74e53e1830a0a7a090c5d7024147f637486e123f94f7e1108d0ca7bb1bf45e953db9fc23fbc1c38fdaa7b324641578902a7af0be45c853d584663852135c13f04d60bba193c70d064d2e562239099086d28fe51f8b9505fa2f4a142c10505094f4e17b8a2e8a7f14fc1c04bcf8e0e1c245e74f4d808601047a653d1882a114a5a9cb5916aa124c5a953cf872e0e4c80453cda04a0e5480253cb9bee451a9e4c53f06f14f0627c93c0972f09447cf4a4197ae290417e8b96a78f3f5c76c82551f312f36522849517994a361638bf2a28f4a348a353c5a09e0e3c82d465da71a197251bc2f305fe0c0451b53c3834628fa9d7c5e9275d4f0627d85b2a77f44d48974b8b8c562e2a67dc61d19f54ef628b873aa7770bfc1808a72a7730bfc1808a70a76f17a489753b5802600540574af195fe116457853b3831a0a729d8c43101ae03f29d7d38b086d4eb608b938b05414eae2568486a0f341e495e53a982660602445c4950266222a933c23b24cd105e2588416a74f0ad447e52a183a64a829d2c7fb0f954e861ae93a109c94e8e29b856ea74349b4905539f834e0bfc193539d8a06141c2d9525181d60bfc0d183270f8e1f2c3ac876324a14e6e15c83ec82270a7414d811303cd4e6638080eb09324cb29cbc4c10d7d295e2ff8a56a72b0d4421d539384660bba9c8c4c302e945ce8b98658a65b068c2708829104e1d648819251a65a04aa784c5370ad9343688482fd026249422d6c5ad1a193bfe77f83891e11105e20b8d9ea71f114c227811506f94e361a1833f089d4e2e1a185f30a154e2685f82d2a70f1a1c09c84728d9b17cc21b465da0fe115232cc65d0d9a19629c2c413089d4e0e20990be89bf06bc08284de8ecb19f409986b70eca058a9c0c7b30ed14b2616392c8a6ff1494291904ca6fb0504259848c82cf03ac0b351a38042007405744dfa346137a9bdc23321994de608b82a082cf0c140b353778dc21bbc3365179a2f2138a554c105020e2aa29bac1af035625ca9b9c70716054dc622e8af08fcb1f94037531b81d604aa3f1c7e326354dbe0c1848aa6074c0c5f8846b183949560d792548b771c142dd536b88d6041c9b5536d820a379a8aec70f22b948be383922ea6d70d749b4c629089948be0d7922ea6cf1c2c2725365820a04aa917d29908d248ba9b1c46708d22ee29b0c62b056a196a92ac70b24aa1392927d24f02554d7e06e819ea6bb1acc3578ff8a6b71a7c41a436d8a6a0db29acc117053d4d5623392a2a63714d498d5353834e0c0c43a534d90261f12998d33120760e34821533187120e4c829532f883e42fa996c17902c54ca625a81be82cf1264938910502cd1d7e380875ea647130c1e6531d959a0abc5565317a1320a8298aca9301d627e293fc70724fd4c263568266a60f01540f3528b8bfe4a2a981c46708d22fda979c1af08d218ac082870725e54bde256841108614bce27288290eb21eac4368de70256095432b52ef8dfa4b7e315810521d94b3e38381af08d213923f1c77b0fc6431a40cc1b510314b260d6846910314aae850886890331c3c9188818a523193c82f528f81b6106a93fc46516c72d8c2724091a5f2450c971408d81220004046426b84d605b2933c13f05dd38b6716865a8b7716ec32d886d10a9495641588570b75) (ReplayFast.packedGroup 6 0x135c91c4d9b8416079a6bec7050f8e1f24436885728ae196a35ac311020a1d9a2fec5fd0b121ad26b1c18d05dd34fe2718a9f08e934ce17a91e1026247ca696c1ed03e2196a68fc68f0e91341628983950e7533ae8dd91aa82f30bec0bc448d8e3a1232668c2cb26b108b62eb82df0459323e37486f50dc237ac8804c4f8c2e19ca614c2cf0c7619d25a1c59d0e164cdca2d4b0f8a02141c1228112942b470c04648638a2e144c28c90668f130b0c5ea43218a0213ec2b6431fa17e1e1a16acdf7260e4d62156c319021e4d7c115c63b0539080628e853b073a15c20edd10b03b507fe5878d1f055a30a40f5831706160c6418a82d51a7e0a046278b431ac636bc6758b7304964b8c18f8321040207fc3c4879b045608b406580c70bbe176c87642d5961e347c16a8c8f0186218c12482771b6a175c50a4a2783d60c5c18c89f503a6289a50acb0f1a3e2d0c6d78ceb2112313a431c2d5191e2c3c68f8317031206445a18d6302da313c128815914290ab615688631a66347a431c2ad1ac60b5464783170312064418d8b4310c6313a156c2ad161e347c5a1d3111ac52c3e6188daf1686358a156cd3f062e0c6418d8315161e2c541568a78994f00bc0ac808e98cb1d1c42690de96870c5c18c8cbd1a0234ac6cd8db51912323a431c16d02b228223a8c57d0b2112168e1834888ff12146d38d2d090a369c23f811b0a26002c019834d0fa21f6c3a387d5219e42842428da708fe002c019811b0a2634146328e1d25c2381c0fb92e50b220bf46be4725838a01dc390447f890a369c392802d1a5a218c28f83351a0a319470e81c500ee145c1a387d10e4211fc8898ca68e4b12146d387251a0a319403b8e1d0a2e38642be87510faa329c867827b0b2238843578d7c8ea311fc1248d7d02b203b43a88741011d1c962428da700623192242c3c518ca377c70e833900f215ec5a1811b074200a4a4f8dc70a4a12147108423085e37cc7018ca708fe1c9466891751067186c8984725887e070c02587250fbe529a242d49f1b8e145424294a519a2070c29a941f106611fc3ef8ca7084a380c6f9843f294f0e3486354a58a2a149429e9175226215bc32382490b6a181c687858ca83f070ca0f4b439686380aa51c351228d52861249130a93f135c26c839d029152765d08430a93749041a3486389ae1364020804310c5526621f92d09a5b0e0c26b84d9072a0e2408d81491b8d11fe06280c308fd12162eb85d508ff34b49a78df28557121423f843284c3280c0758a9c82f30aac110867f0bfe05e43d0826082f31e9c3d88178a92f12640d49180a92b516c87b940aa92718e422754918c32183c28551d5835247520a4c53b06f105160a48144a91f50b424e548d949a03ac5aa448d859e336a1dfc6910a160efc2464d9f85961dda2f3c5e50bce367a9c2c14b0d320bba440c8810f9a0ca284fd09f28fd05160a28024964f084c59343c188224e1494484510dce19040c6907f0a160f042474419883218f49c753ab87724eaa904c14b24111a4634886950a1546ce28c91b2a91714e431e850aa903084c9834c0ba90210223f4c03128fe1fa41a643b389a2133403f857f07650dbe26884cd099e132c605836f180504d61d581350935522638c9460a90f0d34405846ca8ff1344266947ea90b108462d51b3869a46cc204c5d5099a133c2044d35899a133c2ea849b1a6a102224dc4cd0996126aa41c4cd099e1754a41834e89371ab424d5483a3661022a40c7ff10110eae26884cd0af60eaa1b2c4d1099e0d92a3fc079075951f60ad840b1a6a1272a3dc15b0939102e26684cf018a102aa3cc3ad026b429440e407da14201f40fd81350e41206e2bd83b083bb14bc3e8881b0ee607729a0c0a1268144960e29124a2bb06d48ae5477863218ec37c547180aa51c2a3ac06912c951ce0338996a8e3151c1be546f8c821152a36c06713f151ae1ae8a5a8bd717bc2f586f888af18f437c85ef08ad51a629e81e8a36f17942f186f881eb03c407b80a681df03bc07a80a69a9b02848db4d499a9a35240cf52318e1e48c2a33c70d246306d491854658c6e18d428554638e3a0b4466d54618c7219b2a2fd305216e0eba9b4c10708c64da2a2ed1c721f951662b29458a8b71c2c95154598ace1a2235fc7110d7d195638292a3105220ac43688570caa515e36b85c0a8ab0b1c87954538c721152250d0c5285a1282a28c3792792150c37c544f8e36139a90fd21f0541178621d85e10865013e027837aa89b06c43868d3106514d062d0923726820822a03c59b280d512e180870324324a12a24c6dd0dce19c2a23c615288b131436353d98e0a4f6298bc1171bee42fc9839316a887191c16b54418c3e1b1aa1fc61519f14d063fd8792800b001408d4bc38e164d025c9c2f713e928ee51d8b9305fa2f0aa1ec9f715a20bf45594ba985ee29c251fcba9147d2f5e385870117ad305660a8c1f092e29a2a1dcb01092e2802a1ccbf5176a0c0c526540f8ab216f2644c02f19111c263838708a76f09c49db4bcf8e0a2f3a995c26f26554db615a936ca70b18f49c2520b8b42482a6fdc02d1bf5105e3488416a4cf1a4c93353598c8a4d62983c547260d439e34a90e687a713441e94443899a110a277c4d109dd496e92f925a8e5b04143965073a7f241ca999d40f26cd2bc65789332a86f)))) (q (q (q (ReplayFast.packedGroup 6 0x4bf4479489d8a2e163486883468f831c449ff444587de0cfc19e83a30b96111449f87c1114e019c46f485da7c20cc23e0c217021a237c224c70f27d620c43e682c321e5111619f833d0746152c2228449042e084c08688d911e21c3487e885d0f9a1b6e0d682c32815112622288a500ce2362222c70b088a06bc27244458e160cfc19e83a30a9620ac42b85c10b36167441887cd07e60f8c45088ed0366231410888cd28150436086891b09824f72221c095016f06cc05b410d821a22b426193dc87a706cc93c84e2821b23dc48a810d034a0fdc44e410d87a6111448c86fd121a22dc46288e906264dc447b8915120a20f43d99109043e1b6c098893d06820d0c3b380ff2172244408688fd0886244c25384870dce007c1504443918a23a4189844512324dc437e890d116e23dc48a89050db60f4c098893d0ece42e4488883b0f820cfc24b84730886112425a904e920b134448743d38346245c4868343068224149048913092e04cc22289190dfa4dc446288e9062622dc266883b0f8211cc8f387fb0db624f43b390b907a6244285cc0ff2769245e47b8915121f0f94487490d86820d0c33f930e91ef22dc22289190dfa4dc446288e906260d041a184cb0352126423484e1104a20b441d92c1261d22de46288e90b3a168448b83e7121d111649e88c511d20c4c45b891509961c040d48499266e244447b8913026619f49f98467088624341f1890f0b4220ec2208445217211ca9f9d337122223144748313020e222a49ec8c511d20254050889d07d2243a47bc8b7122a0cf41a08343241212b447b861b086123de482875f11ed22de0a784b526f122c6458893d116d231610988c4a7bb0cf41a083cca7b30a4c0f453d1836646f2492c46908ba24a499b8924a76b0cfc1a18450a75b060c19853a9a75225043858944a7531c14383893ea6bf142427f833d068610cc9af8430a6f706e485348c58422231249ec93d12854de6011833d00320d0c21984310c3603f249ec495127924262cd92128ecb24dc48482fd0ec922c64588497093224da458c8b3092622c29b8c33f068618ac31488fd213624429afc0f90c41119623293d8a66f18e49c6531185fa4af297ec5b125f94c3e482867d2412244a97ec33f068202b41f048c5913a019c462525f8282497a364c0ad0d914a7e119822aa17b06bc85e929f26d94b9e1818a08946f282451b92e6a5df0b349bd52dd88d611a45aa52c785fa41e2948c3df276949a60d4849522f146b624c81a92359496e04083c28873120421c524194f6482c562523985720aa455251f3895a496a8f0c33f06e64c3c66051bb85822a428ccc30527b92eae1b9864527592ea65678abf05ee2c1a520c7110ce928ce5208ba914660c0c5d54ba985ea2ea2885c4fb25f9424e0888cc0a12318e49e850898dde1b8433a46138c1a184c2854e21a5224172614c71d1851387636f84529c1f2c0c1608a9c97370c145cd4e09940211a45024e03a6e250ca6ffc6390c8a0b5a6f9c717258d37b62a186390701377e70c80312481371e1c08501078536d619f83732706142a6bac46913c53516018855f8a2614bc2af4d2b83fa4c1a693c2df1a8a07ea67ec0332331330631c8452861704cc18543d386260f4c9054c9f835212542714c5f8ab21c2c233945c985b19149bc4c2b872a1806300800696eb2dd4970440780860cec3ee8721080e4b4218fc31f015528b628f91149457172c2b94a278a7a1fc2512c3db06f90f5e04b81a7061a1344a05933d0f964ea43e488570f961fec3a5870d03624a742cd80970a1e0f5c05b857b010a1644849881a8e9b04143a6936c9423164484891328d8704c417e81648a634fcc866430b835212548918a9f08e501166ba830b0dda1b94362804503fe10a4361430b8d8601140ff84290a62327c18583170312064418a8dff02e20574504ca25146e291451646c39c1e1bb437286c10a62327c12e8531193e0c2c18b818903220c5496e8c5e8a6301140ff842b062e0c2c18c92691a4e14c470782530dda1b946ff86c30d622d1416f8cfc8a63011421781fe86172824693830b1a56327a185c30b1412349c66080e51a0210d2185c5311412349c0cb819b0dca06240c883190de60c54134830a941301140ff8a09085607ac0c48191032e066c50482751a920a0437986e504f619c47078d750dda0c6418a8dff0d861ac45c78b83058a2ac2504cd750312064464f8a111bfe05c40ae8cfd062e0c6c16f8a089423327c6ba81890322317c0b681590a62383c6ba81eb0dda1b9418c831b1c121b043578a071456074c5084a09944e282240ac079102914c6022842903fd0c2e6a4867110ed011670480451c1e0c2c6808d268617317c67e8d75045f0b7c3914045808a33f20ecc51f185501160228dc703b237b2022c57d0a2e30b40f5830b193e08bc70c80451b6a349a117cc9f0afa145c1a28c2d03d60c2c6188d27218a011612a80c30bae00cc19a81c30fa21f6c3eb87970ee21d5c022884f045e08c4298882f0c0e182409882e303464bba6e3cc5f199610846ff41d99b6a349c2eb80cd03b2386462f41d98afa145c19a81eb03861f44850877118be01dc70381d900621c826dac57d0a2e0d1419a81eb038634ac6608c31193e37b401880771c3203142ea87d10e4242843b881d91c0d36be1108f989b4f) (ReplayFast.packedGroup 6 0x642854a458986454251bc2fb21dd17be2f784790835222644486ad0e861d1c427884d0c1213cc4424a2389324ce2456c191115924d627e893491e70c0c47948ed8b3a23b2282c31d0a0928460d7923c845b094c11649a38dee323a4a4c1af18bd07760f681dc8833140c20c4945836a52524a1c2cd253d250638793ea927f1c3c5eb40a78032029a49ec31125bd24ee606843a926f06a48bc49358a064eba396c1c70e590c9e22c832692670ae4928492f860a4e620b3c1a302cd24b62339254925707148ee492985e62912493c2c125e5249628b858a924718eca1f4921812a43d2172c49724e50a9617982a483ef0b940fb82e6854b0a946d7491f828212cc95c491d8afe284248dc3f707ea087248cc03125c90a6614d8299122f1b7c48ac1850661244e0dc91fa92231fec90541f783ee0a0a486c5cb0ad9242e2ab85c0920f1304a2049058c365222481c351079924062ac81ad0586229a0d8c1b1281523f61628557114d23ee0ca820e91f306c4a0348f7898603e49ca48f3892e2332478c2190ad923be25a843491d716ac10748df8346442424c87b71a1a20b409387a28efb1b9c36f93ad05dd181e2eb877d0c0d234e0da859b114d232e5fa8a4d092e2fb2192c70324320c92462c499110522d629a941e916700b41a548b185fa2d3a457c1a9034e06944df48a78e1a4cea452c5190699228e38592b691431c448e447f98e3a336a3d4c63b053d1e8e38084e08ecb06b4a0546238aa24372284d0a322e1101631692d086c30d8420290f0891f03ac664444d871e11321a1d1a1286d0d0615e82c907d90cfe24c9162867b167423243278b424e82131c2fd22f504de09b91b0821b0bac8d4818300471b74198401fa7d2209a00cc01f00460cf400c8343064e10c421980e511420d0c193833d021a10cc99b80f926be043499b833f0686426c193850900460cf41218431144617dc13182a326f62ce2131c765067e0d0c0868451030a0c9c9c686df09ce1bbc1a0819507c2123c373848701fe188c99b909b0ff2240c49d83ed121606bc09c8221050e1eb43d491450f4623cc13182f311891fe62348765867e0d0c0868451030a0c9c9c686df09ce1b9c3b286c512851d961938343067a043419f8451030a4e3436f84e7266e2504218909b086641c407285f706821b9c243818d0d3a1bf49af88b11166068c1778764854f0a9c950410d864e1fe4086892d114612fc956935e91470c9c011833d00320d0c2188433114309ec07e410d864e04349bc88f108c611841f78922821b0c9c08688f1097e4d7a086c327067a0d0c95684311146118408688a1123d228e957890711f6118415c891f27f20fcc1f883e30a96229449f933d091d1fe622e84670ff20c9c1a1833d086217dc234893326f2185430d925f126a23e4495849311960434450c1b90e3a0cf419f890c8ff3117448e448f924a249a193c7f908d2123c3fc832708ba24ca193c7f908ba0c9a409c303242915c638886c0864f1fe426d848f114e241c2b8861b06860cf421b82750ce603942488467123a15a4469892f122206a440982c30606237c19348138e16231408688ef042e228c91192708ae32414457448f8ff21424011833f0686426c9c68451266e23ac36f86e7031a06142b884691026090c1f682ef1216088447b848e90270d0c19f8451031a4cdc3fc8469030a4a1c247c48f11691fe625a84c3116612b449b84c112862284496849111fa249c40987f8914312d499b8941091e2282478c463128123b638685c0914311a426188b2891f0cfc9c686ef06820d0c2288195031a1b9c24788eb0622188c99b84c1096a244c48a83f1275223b44a0893b1292251445084cb0cfa240441d48ed83460cfc1a083e1062211a415a8937124e24fc4a184cd0266166c33e92df106a02843e188ed11e1245648f84691245244e99b846708d62502488c4c11269237e4d188de921f0c0c93989a32509243619886690745241e07c861b22d5241622e88b2920320b464f48ff8f86502a47ec46107c6247a409c303034e0c3409984cd020e118448f881303021da43e5910310ea049c0b14813812e0fcc45247f98cfa04cc26688c511e20c4c050810703461da43b588130ff211cc21f920a91ef4cdc19f834308a20d049c6818d0dce123c49d862301fe23ac14387ad105a23dc25e894091ef06bc26292a7129123b667a88c491d70cfc1a193372136240c23484b5120115c6151857091d318ec33848df86820d0c8be88d9120e482449548d9834e04cc0b148cd8cfa1c0c35b48cb925624d433e944a916f41ec1a448ad83261be244fc63b0535223e85287d122c9222e09f82ea8ae30cc49d34505a5ce28da27fc701111511169118108803f111427f833d0a0a0cfc00f87f1206d0cce119829b05321b9c6b1401f888a15c4453802d1196223c199833f068622b400f889f116e3fac7f08e6f1fe23d942968077000e1f442038946916f13fc88a827722d5227e27f833d06863fbc88a8277086d007e19e834103e607b47c8905720ba3d3ca098347003e1f440fe92aa8ae3229c222833d119615c47ed81f3116d15c646584ff067a1414033889f119a0b3449185712082155c10d8920919b232c19e88ff22be3d1c0e9821311d522de82088ad89fe141463f8067113d229e27f8019039d22862ce859b1252)) (q (ReplayFast.packedGroup 6 0x13c468e825d1901325e124851f0496073c009840d250a44c449c8c9704ba35c46b38c4d1ad6494419d80c50a32010c1a687d10e4a33a264bc2490a3e092c0e78013081a4a148988939191a324c64b851907120d343ea90cf19661464357875118f9092e125824920e2357c69e825d190a445c0055071849613c468a85e904921bc40cc9071000a074414f9165048141c612584f11a2a092483891658dd6064c17850718a3632fe962844689e3092c1248cbf04a6094452e84f12242321252eccb520e22972278c4f10a3619a410f81990de20b5c16d82a1043245ba278c17108fe10b42784cbf993632fa669c38d19a541d60099256a0e328b46af4cbf849634f46468a2d0015092e8389121197e09341258c8c997f092465f851f039e005c83886eb03260bc422391211a3a095c6405071849232fc838825b04b2445c6465071997e092488b8cb504ae364265fc00b04b6095c65f80051b2132fe15186f10332074414f86e3031619d4198907482e305c452e8cbe9b9f186c0e74cbf9b9e05c4278812723f52e868a38d488d4342943ff86a0943b459424c8493143924e6016802b1925103626b84d920e105c60b88129197d05c626b840d06a2124426a81710bc202f4904934f197e0e0c6d18d291946093445b815b18c105c690484271742140c37881710dc619c449c840ca4134824206523f8ffe32aa904c49106a210c48eed121086532fe206838302e206740cc818b032635248ee92091a2a48fc65f928719a6351a943c40d02e2373c2138ba10a061bc43718671127324e41f8856ca47f05c49048d1503321bc48ee8dcf081a0d446a08193033a062c6a4838312721b8c1f8802d06921f443ff8cab1a8e109c338916ea413373c20683510922135c26a9327224210c28eec171081a0e7c6a150718a760e026e7c171190a05c40c9819d0332062c0928d48881b05c40ce81990316064c92a91dd1a92350c1c686f102e2135c2698193033a06640c591dd1a92373c8a392b3092210326e7c17124aa47746a18193033a06640c58d491b9e32fc378829f0dc6482491f8671084e41c46a38d1519a710fc8b892f119a548fe0b891dd032606740cc818b1a92134c26b9146a41305c492a91dd1a86064c0ce81990316352437186f1070a350421785cb0ce215ca8eec12923ba47ee0b88c68a3bb05c437881991b9e0a7c371818b224219c462351c98c3619c26e7c53d12721fc26ddc2bd05722b0a634c19d0332062c0c9920894c70e341c48da29273146c24884fd0a3a4722206c16f081915d629e856e88b3376c5fa417189ae13640b880ab092248fc634835106ae4454898817523ba103449c83c50aea298c22c815b02ba313222cc4591945298e26b84d928d6298a2bac9391ba6325c6e78d6b18aa36ec28a802f0aea205249cc49123f624e2634c49118d14a165168a5c98d331a421d523f82e207440028277247d49e69a883c2a4bf19a4515525589ae13640a45251871235aa91ec3971b4527fe24989fe916f00cc45b80eca2e310fc863440d89a61354465840d092a124c529445986a2134c26b84591adf376c609445989a6116422e917088b3134c26c845906ba302267fc5d70e5d333e30484f321bd25664b089590926256a64dc1251aed05c624884d709aa05c452e8c9b0a4609dc5d3923c998715542ac8a04922b24545294c9b8dc612440b88a5d19fe066437884350cda4d3c15082d882e333fc2488a2d247e09dc13491dd0876527c248939508761bac0c982ef031605c426984d7078a326c6c889391c26376c51f4c9b8dd6064c1778491031605c464d8cc31a3a35ac6b78d8b0386175c19b85350a2a1ab49f24c9b89a6135c3588a3f19360ce46ed8ccf1a5238346e181c30bae14542bd853521b9376e22e846717d5326e26b8ddb19361174233815d149148366908db31a4e33ba67fd20d145a33fc91fca2d0a3e124426b84d5226248f60e79219802e1782906ca5d241a33fe12482d104ee09a424884d309ae4e548a38e131aee34a47068d2719fd483652e849109ae1354898843b0bc2148c9624c2b83e230aa904cd490246328a3adc1ad0eb547ee35686b11b15477637586e326894726a4e843aa34301040218c34a2fb0a9c90587fb0f5911f6260861522d910e623e84388cb30b0432c4915a7a628e23bec2cb0efa4ecc14e86dd122945ee38e8915045545e69838df6a2e30d445fa4d278bae1454357857d0c12217c85087971a4d142696881f30a111cbe28c86ad0e5e0d3a31ec63d022211428b5c51b0cd230e28b2ca1f092e2d9a8afc73f25c9456e31c86708eb7041c3ad42e582660b928a5c70b0b8141f624b907c908333648528840a28b1674453511d8ace159428550f182961a649c950ef90621f34a2a50b98f6a1eac14250a389821b1a83fc49315ad41f609991b1269a4d4a820c133035234fa31ec44f1bee18f41214369a61a0da27c8c53d0a76015c0124613894a139c0c29274803300643094f47803252421dfc019077d1a4600c8690878300641e04daf8032522a0a2c019028903d600c80f49ac7006491f4cf58032516266dc01928c903be00c80ee9993006490645ad803216b2052c019014908d600c8234991f00648a545a58032169263fc01922b5317e00c911c8d1300643444c0d803241f25ebc01920fd009600c80248a17) (ReplayFast.packedGroup 6 0x1b9c36e866e98ff2b3c22d8ac68be717cc0708c7e994714bc79d4c9ba29e4be263ac4470482043c63a4c938b364cd2646c42308a1322696e83ec990b020c0124c818d22121a63ec02f0eaa1d148d74c758f520a7c29c856a98df092412147bb8f761d0a5e3c80f08d92c7631c938e94c33d1c1254a0f88c2283c53083031add29865638b1d178e25245e24a0f93fa297c507894914c11d4e0ac802f0ea60232634c5ed0485318637286f30ce1317e2308c1298bb17149d14c598b060f0a62ac1450776020a629c4990926292a623c1471887050c0124c3f8712404261ac467246102a687792ce814702a405183fe985736bc32e477d84661df25f4c41127552ec620884ad25692e866478b71814e083a5adc3db01552b8e028804d033d1ae63269026808f146401885d7066e030c862825513ca1f443eb81a321c605443cb884f23ca08c430481050cfe1bf435c907910a21c94023876894c714448424a5d84aa47924f2c82f20f6229249ccbd701ee3662498c67f05fa525a48cc1b9232523c60cf8d6308fd1e5631c86748df3215c5b8914a855b2b8c2498ae8800b00141564457800a115a37ac0051aa117ae00285ea8de300148db46eb800a5142371c00528ed1aa60028dea8d1700148964677800a19da2f6c0050bd914d6002928281b7001406d44d9800a1a2a26bc00522b11356002911889a7001462f447f800a42c2069c00501a510b600286f8833f00140cf440d800a17ac947424b99b619c2001c00d0006022a0cec0c102a203b20ccc5130699064e28184fd0add062e22e8b5a82e314d43b8411b826649a2071c4fd0ad9002e22e8bb0800b038c002800b02e211fc0ce81990316064c21084d481c7001400580e3049606740cc86e309a6135c0c581930de219c46a48e030dd60fb420689e51a8607c426c811a881b1bc400286e301c6002c338824b07da064c0ce819903163524216838302e211fc354842b08191bae00280e30016135c2698193033a06640c58d49085a0e0c1258d691262046c26c8d4307421aa60c9819d0332062c6a48d471abe350421b802d114a09bc3e8923f1a2913666af824b293e10dc1378d5b1a2a34f46938ce2885b06740cc86e309a6135c0c581930de219c45d0400b8de2001437180e30ce206640c5800b053e311a005c00501c6002c28f86f10dc619c437a400b8246002a071c17108fe10b4002819d0332062c0c980e309ab3524206c1251909038e002817108fe10b40948c68800b4a14621893901c6002c08d817108fe1b8c378840d0c8e19b413b841f000a2d440098015002e246437587950d52314c12584d709aa13641a488b711e21f440ac8dc70fba3154630949918b923c61258513069222dc3e887d502b242848678c6f187e337462c46a98d5230ac6b346eb8dd6064c5f4440d8332038c37581930de2103413b800516a20b5c0e8801717d20a82206d2851886038c00584d7081a24ec28188f0881b046c26984d7017a007448c840d1c06451c1d1835b03e230d248cc11b09ae13641c1891906f640da478cc43250a10dc9a7893901c6002c08d82a309ae1364478893b0b9e2974531838312320de481b4a639936030c1258d211a521934a0848f189a6135c26c80bd003a0e048398a63228e10366bb8c751b45038e206827701c623c4942817108fe134c26b8351083a451c7098d7718c238346518c891bdd313606188b691e3038c206826904ee147c94284d71926313449d850311e13136206928504ee313449c82690546092c05e8a5d193632346408cb31a4e31f264dcc9b18ea314e6908c531b6650ac6774c75849622dc0ac812518c129766c88c7514b9324e0cc86f105b20a8437ad16f07e245d2071c40d04d209dc28f928502e211fc37a86eb033a06640c986f1192600e420e83c90bea038c04185851f22142a649c40d250a09a413b82a3189a324c65a85d7190204946944c939272191c66f8da3024a324a66fc24b21c632d652e81251c2531361c1925514c5103628f928504961bac26b81932262073c49c8013002e10341788c4d0c8e19a4531843712764d3c2e78cdf19d232d48718c9299d3092c63a9411241931d669b8e3118ea50ac6884cdf8496359c8718d90989b313464bd1f1042a45ba626c19909ae1bc426a8c4d05ae0a849938436989b06643788447268d298e5318dc30706246408d925507263652621c171079611fa48cc391247913c6357834a849713c40b8847f189a092c20f934f1a6d092e62684f10492325c69b8d251a3a148c48c811b000a092c8988d2084971bc40cc81d1054207c4354824b0492144c1ca80070fa61c9ca2185609233092c94284f1190200ac062833b049244c40e78d21002610346218d2302b2010c48c8cde992f3134125928504921bac0c98c9705e233a428f9131039e24e40098017081a111c6e98cb51bfa31d46888db9066e010c062815912331c9439f891899d31bac0c982f1189a09246b59131001600bc08d8ce91bfa34446dc833b018a071403b91a1239a001a6b5c6eb03260bc46268c7519d309242918cbe992f31346c8852304921bac0c982f1197d3136125928509ae13546b59327192e002c12e8c4d09aa135c12592851ad64c9c64b800b04ba35c42ea833b02361444354824919d2071483887710fa244c46b38e191b1541c62be8d8a9ad7))) (q (q (ReplayFast.packedGroup 6 0x3da40f88f22978f39cc0f88e468c1732cc37387c08c0b1f5c3268bc689db182c276860481f703ec6b445838582160a599c2bd05860ac4599538fa3e20074587538d884e42fa2c9c7870b26514a9bcc49713b94dc622e89c6a6d742fc3c3844f08a215142c9511f8c76447a9b1c2d503c64c1c0f2811528dd484e2ce9212a6bf14ec2b75351802e106a122c0d904894d3e95a81772709374e9b18dd2975b0be41828bac8f7b4aac3de8306a69b502c1958bcf18394d1e6d191a89487290c5cc82fd17b14cee9ea8c4305d53e467c88bbb060a28e299bcbb90aae2eda94ad29515fd3e4618082ff14a52fae5f28beb09262f8a780ca4d17da41f45fa4b6d95be0c0c4fc4b679f2224ea5a5c66d0bd64472506c59d0b36283250fca1f16ce2d2c83e8b6c9c773c04745815d1c75290e7448a429e03057c0ac8f00a2f706348bd53178c3610ea906c61b11ed356e3778d5aa32b13e48ca4a8d87da0b241f682b515191bd6122939d0de9036606c920ca61f0ac45c74d29a016403435690068b4f34a434445498b4e1522986c2db05a61c6c928c63b0cd9425e84b930c9fb33f649ed5239857a48e2808c99f08ba266a557c6bb0d1a31641e6490f8266243a120d06f0bd2037606e80d9202209022c1c34105522aba2c0c5810b06135419051758e2e45d2677c58119dd46ee2408432993715f464d5193836e464a6ddd2511b760b0c5a34fe386823f8c163939a9fc746ec5674d3d8dc634f206ac0d527ed170e37182d288af170c22b4fd99fb23f7c1c28fe29fb30e2c1c88fd8a12f156c84b8bd4a61b425c566530b8e3619b297ec18707c13c5674d81591e2935066a0855ca38318ec11a47898f124704566478985921e22979c50109f615ba978cac726d62b12366c6cd12754b9e63e92dca5bf1abc86152dd90ca4b6a956c6e70dba19b2955c15918f9038e28180e2a5430bdc55d521d9bd613528fdd439246228e25c8c3031721330e6618a6f0ab6280a8e0c2c7160521be4379428a12f15642aa8ace989b05646264cd990d2425c66c517b830a05b2355c4db0d55410624a90409a4f094c69349e5806627920cec02f033945ae38691c0a19700c490e49358a0e24d2349c69323f5307e3828c1e97d306a486546958d2a2fa263cc5e918f14246167917a84db09b48b541118222424226bc1d109ad4a7e2a2842ca4a7133c92951e1a3c2514a0edc1c303b52276016949a8e9b15f444e44f586221d32203c4f5080d01f60e2807ca37f1c148df4e0f8682383a5d5cbab1bed17f638285fca24b0ce4892528f8c8a4c5a822c14305e13ece8028f7b208a410c6938fb2a50f32f421b5285826249ca941cac706ba2b1292acc0d05392f465e89254a4d31c84985525781d628e25e8c2c305922f4292acacb058e2bfa928cdbb152548fe1c68fd8a47b17ac229520d81ba067a904c045072607fa8fed0ef15b2457456151fb847646a245ac5d7116947964fc8adf06062b0a5c9cb93287a0c0c17a8ac09727281c5c989f682f32aac5808a9b15fe05e455d51cd84720baa5e2c30105fe29b259ecb3d14992e6e54d8b01060a28025aac4611789297e2308a5e967b2fd45c28b5527be2e7a458c8b1167924a64948b9aa36f2f5c22951afa2ba24541818ba585ea2e926d9c5a51b65036e21980db0bc137ae6f5843a96b328645a3830316b1007e380801f09c5468610f91089a6f34dc21651878e261b128bcc35b24150b1615b82c507d945d6346842ca2cb1ba4362514fa20e353267dccfb229d45660e881e509af07ac26b514fa3fa1692896c053260e4aa41bc5119a2f230b2798d00918a707c479c4bef83e23cc2465c8cb18a6294c24a8beea1df2b7c56c849913f142c60c6808318192e0e178814318d246a22aecad105622e0a04fc513013e1572842cacb055e2aaa6d3cda7159541ee579845d160141e60e98d4c88af115ca37850aa0e3142c694c6411a51404618b819e803300643604f9181a6036c21b4f4383e23c9279dc2c90586290a749c375004935562348d5490df0b241618bb8808f21bc0234e3181861c9245ac33711693886561923115b11bae38c866d0de61baa709cad908ba2b52375c7190cda52243754e0d9e8607c481846eb8dce1baa6fec2d5228d37be61694711bed37ae2f784369ba750145e84dc785920ad44b34dc3929601a44fc4db98c7e0a826d9c5850a15369e22e8ac69b471a5c349911c9b2b0d4421b4d918d5244026c5cabb0cfe2c026bbc7050cb5307e38386fd183d0bbe17786931a49299637885eb086d1ee63dc8e928d571aac24c849314c935c637786e10ce135be29d946e9ad71bcc0cb84549ad303cc0124d5b8dce356a6b3ccdb0cd9357e37981972812011251ec4991479356e2c2863e94d303ac5344d518552259a6a4c6f1225d351e57181e29a870abc4b34d41855e2ac269ec4d703d10a4e149842c8c7b05dc31e4bcb97962f4a69bcda70c82142a5e5c45d179534a61b985488a13193c2844d258d2e142a691d2971c41348678f83951e09347626083cc8c7f190c31f850a9a2b16bc2d58f4726ed33be2c1842c8cc31984333842c8017002c5da4cdf8252337a329ccef0ca640cc32890248ca7193c32990289a23461c0764cef9fae3f4c3268fce99d315149ec4ce38252048c78b4cdf82463bc265ad4011f9d32ce30b85708cdf) (ReplayFast.packedGroup 6 0x50e64d69439131950f638084e4979b26f44df8493138928f651e8bcca873074c4bb54379c9239faa19c3b90a1546de7bf80771d1d3d2e0f88f4a882b008420a91b68c7b37dc31e54098a260d1a634d40918d150ae75882551e593abe129825d1d5d4d76260843a9c9307c4724445b88b60fb294fc4cb099e13445ff4e1597ae514a11ac63b053907860f0823498874d7454d499b85d63854621454183ca150441b929e88b7267c22d899aa853019c4a84b7d85862df2530ccdb0cea1594530541f951e2a8417b8a90a8333b1c3d451c1859a47028dcc70b237125863208960983f136c60f52538e361e528bac31522e9283e1c18a0e86c30cec1b046f98b361be20fbc6d103ed11163858444a35f0c748d74c758bd231d28dac1a523690da619b8368a2870c4492946078a32181a00cc7110031348e1518d228b2f165c2cc8770a0e32be424a8afe96ab104c8384a73909e13b231fcb5514d629cc2498a66846f08dc31f829f191e23ea5ebc18d032a2f5a11dd41302be057471b4239847608e20fcc07725ca450c0fc54179ac605ca60cc0151831306e07b80f100492d565aa8499092a306aa09ced91fa2056c735429d9d8e0a7260ecaff056a2aaa5eacc1d24622f5269bc6df1a6d4f1e1cf83e0a5ab0b0c58f44f5812a13d2126c24d278d3466053821c81b3036411f496186e6113a4a8cd1912a226d417a896094bf04f40414a4994be4b5422e8a48a7bf1e1c36493dea5af100483e4c81990212240f081448d9b035436650c9802e432428192d6a8130c5c11f540783722912a02c0e5256d44b6616912ca80310c49f1841aa7ff049477553f7898641b29f1d3e3087503be07792bea7db0b3c9e54c21a7ee40a478c82511f792eb65d68a7305f628d2518ca3105f24fb25aacb5518414fe65838aff093228127a8d1111ea14fde9fb825d04aa3e9a9fbcecf04a63bc29fac4b112254fce00a81cea7d71c1c32b4b5783762d5a8e1d1c3000d4fa621d80d78862035c89f53e582b222da9f0c71b1acd2cfe59f8b4705ea28629eec2f313e92e960338a84972313140ba4a09a65644fc06882a087bf0f7c1d148ad82ee10da174c28d051e0ba4456819e93a32b7c03389d0922b24545d28a0917212f2e18293dc94130b7417e891492530d6c38f48b185f60bcc5e54505916228242828928984b30945f04a5f88ce297a9efd30703c6150402683e0916314144588a08a7bb0bec4fa52a983c61e3c8c24c238b3a20ea60fcc1f0e021c2c611527d85a20872517c2f3145d23c60ba906d20d603dc95481e111e12e3e2ce859b14fd2dde452851924f905ae18c820b052205a60b58169033d28a65148b8f05fa2dda5ebc08317ad32161cf805686e30dc41ef83db19090ba60cf82e90489303660682a09d4705647514d7d9afa1d922d3c6e90b4d4f6e1f78572a7b302b410e53d396e20872949d29316092e965d28bbaa5432c049508aca9743155c87e4b798282122211cc23917412c6606f94168f7b05643de4a6d96322b040e98b78946329b417d8a309a6f1b9c37786f31a6d037606e824297830b0c1648bc09fb33f642c653b5951e27c417a8a90a7530bdca0151fda3ca47f212dc9c50932254a127c38d202d0936126825b049e3b22126cef9049a3eba91fc5e9113d24963568924987f30fc91f8fda815f007405780d885532aac1548a9a86ff18dc1bf535d95960c045804ca38a5a328a7fbd35d1ffe1ac47fb4b7385860ac45b953a192f225ac17b8968a72718dc9d44d439a8625aa492c925069d4a364b5881912e548fe1c48fe09f234f9c9fa895296b33e445ac50b192d6252c1818978a1134a345da4cf18afa33c27ecd0d106993b1e0ca90b09d13281415a89f281eb061c07a816e9bfb094c12e8ec6982f2a4455982fb15a12496868892496ab125c60b49ff893227fa005c00b08ce2d522d8cdfd0b62172c10a8219260e4224744923f206e21ba744c5b1042a4c1c2e585b51fb23a2491fc5cb0b62085484493631bfa0fd48a350898e32422489e86e322b137f62d885cb074635a610a93069a8b48fc7f783951fb516c62d88d690e32172c844913d0dc619cc10c93a08b6335a42e585b51a8a16c41fa87190b9619d431c83f1122d35a61fa8dfc8b6316c491f8d689bfb172c10a821927260fc46fe887710de505481b93af87ce014a6fec5b11bfa21da9c9c5cb0b6a0fc46a2923f282a35a65f78d6927260d1c3ea90cf21aa3cd40f88ffaa47f0e4c1cb8fdea47b2b742318ad49b5f35bc2858daf2479290e1648a42987f0e4c91f4a8d987e40122c1c58315190afe15f8ac315260aec56e53a18c3648e296aca5f149948e6599923925a93a267ed8ff10e9a3d92521ce891485350600e93a08abb15741618d4091f325b45618ad311f22b6a029d47100a54eb625b86c6a757187c7f153a98dce18d46d942c586ea015a15fc2c517720afc5a353a78b3e2fa297dc1f11e693d3e354850a9e6718fc14f4053a6b20de40298543053d16c67999418815b16c4056437f8c720dfa799c1f303da3d3a6a2cfef1fb60e547998fef1cde3f6c0f88d449ca34bec82e40ad815a083a5e3cbc703e607b47284e13898603e421d4bef97de3f7a48bce1308ce11845764451889e245c22853a180360534571539b8c7e0a6a9ccc1130f1d4e4e28985171ff5391e6fb85929ad3)) (q (ReplayFast.packedGroup 6 0x35ac1a3889d0dfe1f4405990a11c0e16742e0885b030202fc01f87249caf424c85f824286770cec72b4d9b8a2e4362254c71509510a3e377828e809b01346cd4f63854645ca320c64127f5050e0a191cc9e4306bca2a48f1a7e223c21b1d1fb29210d861b183609e3b43cc9a64f19a71e1e3a63ac51b18e935ae28b8fd897070c5c5c14c558036315222bcd6b08ad3c4634784c510453c1e9c284ad26563bca0dec1bd094a513a254c68d09512c6658c83cc9df351145688aa105fe281a11dc23b282639c40ac8ee29d8b36ec8fe4e4380a637da30cc6190ace19ca341c6831e0e3c641c98f210a2e3b147218f631df13ba628f857480130e5428980088d073c8472186831dd204a478c468380520a8c8988683215a3b14971878b0e8a0f1478883cb102a3c727b7c3f304393d8e9bd8f5e9eb742840fd4f29878e10ea60ac04325da4b42027d1eb015a013c9e446ab8d56305276bc49926f1395e0e39300853702ac14d4415882a1b9c37785851a6d360e8b78321273533ce6798ab1056a2c1a679c2c9261d334e7e78f991e5e3f346698fca99cf114ca514ba79fee3f5c7e886ad1fa91a0e8988ba704d21cea114c6830452490a007c031001d31a60198ce701d9313e0208f2e91d3086c4744b998a3218222f6d3b126b903762f680dc942b0b0c1648b9891d32b345658ac5035e242243eccd72471210e0fe81e6851f1b7c1478c688ea706e439cc0f7282d1a6e38e82cf11d1193e30b8571189d129e4bb846912e508d6281850110fa139c253869a82473b1c6ad829e807702c401d8f290082048c11a91311ef200b43278f8b0a5e07c4289806f0e721cf43b988432222158413f864705ae160c7b1464f824644c47bc82351ede02c488b8e571d7e05647c68517142a466a11ac3830246086c8988f79072a0e247c58ed71f05048e09182751f0d048e1248f6f1d7e3ef43a98f6280773dbc7dc8f79005a33cc7b1803b02463e2c1ca8fbd049244841378f8f1eb6193c90b4123807607240e58cf3043614f42b681231d7e09bc11a82130f1d048e67981231ec500ee01d8f8b21fe004c7d7403b99e63d8c7de8cf31ec607cc7dc8f79072a144c058911309f2084c01d81e699e7395c7dc8f79016233dc67982a31f1a145c6c182131f164c1c1ca80071f0622743e887db008614b403980750fba1d1c1b5808d020e055c0af8159249e3e2475f949908423e127dec1231d7d3ee67c38525222a3afc89882491ede1d4e1348f5b018602c43a98e569f0f3d8c0948f869f5f084c8f84d838436084c29e81e70026147c87f8d8322dd3e7e29d839d0add3d7e1a687410fa93b5e28f935e8fe314ec3f8473b9cd23e7c0948fbc80131cec004889c9cd3421c73491311f720e4c7de4e69a10e3d7c7e38ed7145a3f14287802d068e1f547d794a71cd13b5e76b8fae9ebf44c47dc4ed79dae3f1c734815929523ee428b840f00ee3d7aa54d0872261529e3a08f5ea94b01ac503508784ea3b5c0928fbc8e8301dc8438741219e4b8404782fd0ea15116a22830506062a42a22c9f1060227da571cae328d146b633f82fd23594dee01980311c8537f61268b979bfa2e5c7744531a6b24c1c2985173a2e64deca2286151fc545ce26294409d274b3c234917299eb197420a8e92865706b41954cb399ea32ca5c8cb91085e51127a7c6bd0d761bc47a7549f8a3a15d2a16d42d21ad52769728b690ea135d605683fe85d335d44f440dd85d20372145c4fd09f20a2a9ebc53527ad514623389409a23175c0618d10a38f0b3c16a4d7d858e35f28dfc70b238e46fa9b9d4510e164dcaa28cafd0e0a2bfa1a1c469035e0d0c09548a388ce228a989c39f26254ff614d85e90a15473e18a831910ed15c667a857083f715f40fd4c618c3631828b2ce910d5e39da207c031081e48aa3ccd3fd11d9180e47691cf23b5162e370916489ef14543cc879b0f2e433c27b885f0b161534301536fa6de28045808aed082251429b7d36f09321254579841115f54dbe4fe8a07082227fa512c53b073e2892309c4a50822184c27386e726dd483e12a920ea7f70ddc22a44c9959a132457e4d0f8d5a13b468790ae94a34fec528549b9e863dd278acec71e2946768ce8aeea25b4c1c8965497a01a0e548194f159ab60a8271fd4971c7e3c52a4bcef11cf6056c81154958dae49fa01dc03b0e753c0678088cb11054f5e12282a0a52b02940b44bd597aa4a547104b3f8dc21ba43604a2f967e4f5c17f8a2ea0e341c4502518f86f6463c1bc53c180f2206a94ad09717aa4a52661ccc313f229442ab8a4e828b051441b405580aa00929d1d3c127453d4e0f981ed1ea55246526940314710a4e1068292a9170954819548990c65224825851520915226287851120994f5e9eb8a388d2742ac34950d18a2a164486890c4a8ef1854851546b895a0eec1e6546595b251645f9447d88fa4acaa2ecccb206550fe23e943ea79347ac10780ad279149e68188f1f04ba419a90ec6692439120e06f8081090649e2a2bc4d50ae52f565ea9231266d1a4e349850aa66f425c99b4bd5a8b2515c5ea54598ab6155c5f848898a2a222279ed02503e23cf294ad231252922d628a857b018622d2a2bc55917e54d6e2db935aa8ab06b40d589bea8a3125c24c8af4a8972a4490a8a9a881b10348d1841aa88740347d082551dd5) (q (ReplayFast.packedGroup 6 0x63401c851f293e15cc2b7942500ae1354623814481033a943578ea6808f172c023801d07064fbc13b90a304d209242b9864705a20f1409e82eb010104f6087813d05da10e406f824e88730e3480a42ed871a404a09ec38d201d043e81190272052406406fc5151a1d02060368b92808f0f2c00ec5cb003a02040e48275246a043c16880df04ee0a8c1f980bb0172064c0238f291c29011e98b90a3086e2d9c2568401008a002c9048f00803b043c16680df04ea216493e84390aca011ca34820d0b26007490e4047821e49f406f8439070609a4323851f000609dc0238c8f0b9e092401581251e9a0bb47d983350692438c3e8873b1c623a82023c10f24fa037c168843907c632cc1c1808104d20bac0e48663000609dc13a824927a6103405e8021257e197494f813d008e049442f413da8522e4a023c54b027a011c09282ed1f6639ec6b980be88733ba46ba440d841e0872087c51f0ada15cca1080e304ee09d4087831507e60f8c0e4832d065e0844354840d28de3ca45eb440d862a10e4206843685db3d747bd8e59189a3dc211ac6b510e64d82087c51f22de0c8413482d91b72043c2b9851f22de50841f981c927a504f60929028808f402c80a8e811b0a3eb46c4804681bf4f6c040826907de0bac77494250a3e15bc1fb866b10b249f4a2b820f030e08d2040c18d0322037c00a801b0042051c040813d079a172c17682d1059a514ca34845707de0fdca1293d288af0b4432385cb092200842a5800304d209dc13a824908ae165459f942507060fcc49d85cf090604947d994112051120e4a88a3f267228ca22bc02104ea487206fc5cb0322063c0c6818304ee09d4176866301be11542838b6685db06440c7818d0306147c13b827501c615b42b9916916cd037e0c6851f04d209dc13a8cdb0cd6115c06f82ed031e063422b819103062d9a176c19114c9037e28f86e90a6e509428583e30bea4e7424180df079a11ec70982ed0299217e45b8fb2908f00bc0ad901b205a3ea479f8079116920060ae81591d4d1fc63578515199d16462c884f321a11efe0ac802f0186175c16f89db01d91eee061802f02b24b8c92380ec8a4f3e5c756905905be4aac3c591328613146406185d71b7d0c1e5c9806b12a10b8ea36895480070c1c166804b000609dc13a868304d2092476a8ef71e3e175c28882e30a4e3904761802905be0c244958f1b07923c3a293c52d0a5e3c2c3c38eb683cb07f40f2430784ea000c72080291dee09a476a82770d0609241838ec305be0c241e58f1a86131ac40af91d90f760c22183c00304ea390413a804b00063484782802904ee1a0c1348ed51dee0924183827f0a4e211a183c6831e0a00a445282d91dee3b5476182df0fa242848998f0f0fb61efc18e830702be0f1c78d45278f2e08b476142e38096000c13b82750d0609a41248f171daa3c7c78285d70c9a0e4487180311c810b861c294268097000c13b82750d0609a41248f171daa175c1718f050096191c170404b809628aa171c2750006149c785804b1dee09a476a8f1704ee1a0c8518043071a28ac78b82490c8e0b8c789841d1e3605d43588a5302be3902293c04b09d3147c3f842e187265072025c3f1070609dc13a8683000609a476a85d70492012c323941d05c10b8e655843f10021ffc3ef885f06d613a496d404b800609d428f916f1d6e15b429d8f0b0096149c1c182770d0609a476a85d71e2e09241d08f051bf650743e887dd08c60daa170c3a11e09000e13b82750d06092400186af05c2031c17185918a2a18248c48e1885c709d413b8683000609a471a8d271c65031e17180c7000609dc13a86831a4e3af2063c3c5018d0b8e063827504d20f1476542e184ee09d434180030d5e1454134824909e6175c71a8591109621243ec884f09da38643238ecb1d9e193476983a11455031e13b82750d06000c357851504d2031c17084f30bae164471a8ecb109600c43ec834e85c309d406382770d06000c35785150492182443288610fb2433c2c8857b1c7a386477e42838a3e2432063c27704ea1a0c00186af0a2a092406385d7050615ec8458590850709dc13a86830006031c6938ebe818f09d413480031c6a3b3413b86830a2a1abc2bd859110961d14014881507963b42024c2df1239000e13a8e3904ee1a0c1348ec90bae071c28a8ebb00063bac02480b1018e15f48508e0703fa0b8477a82831d6214bc3b88339078a3bba170c3a10b9649f4515404984ea000c7758e391d7609dc024868282e30cdc0b840c78afa211444280c68507428470381fd260e3bb419b852d128d012601485150796430c3568ef2800709d471c8ebb005209dc34182691d92175c124872f00060b8c17080770a2a321c64580cb113a02d405980770a2a0cd42be80290bae071c1a3834b081e35ac3e886a702c6165c850875d1c0e441c39a883524f614cc024828281970e4c77840c787963bca001c2751c7200a413b868304d23b242eb8c87191609243978e190fa21f6c3cb8747046200340638003019648ac05980b524013e0e1488d469ef3130468f4cf986e60e8a3d3d2cf105221b42348707245e18ac69642b3a20e1e9c1594439895a10e41e6490b8b3a0822362c7051215099613382650546492a344d16d19f1054634486c4817f01dc28b83350afa05540a880290696) (ReplayFast.packedGroup 6 0xac13b801d291200fc1348249011239840c88e8e8113000c015803f003a09a40aa9049208e3edc0e380c3078e40f419c80790112219c974904282ab000c01f814504ee0074a44802b0d5e09a41248483078e0c8c7d841458af601e486f8b69194d00fe001826904ee1cec0158457007e40348268e9102b210e201fc277003a115ca44800304d21cec0618249007e043c634403f800600ac13482770e7600fc7539065028a11dc817403f84ee000c00e82690e76071c0618457291201cc1c1919b0fb61f4485290a1066a00ac0ae8d8d206a363c74183c7203e01e41d787211036022404d803f008604cc0aa87670ffa482c7038f7682bb092413b8003003a09a439d80c308ae5224039838323361f4485083c709423ab474c815d1cb912861c193e488af0d4403941918d5e34420b2c1251f75057616f807f03f501be00387db0e7a1f443b983950a5e07c40208c272222180427a806e827b0e540f8855e818303040ae81591d490306740815b205902060e390dc80e70074001826904ee0204a4480c100e600ac09e816502b2401c7d0900b201a40241e381c70186175c801833900f215ec9268f3900221fcc3b783af0a5a0f3c22b40118186071c3cf801114ba010c13f87872001059604080c100e63a2c001808100e609dc00e948904d209241e38e911d1e3a347308e8722ca071c2eb83390af613dc52e827f21ba14bc2968e4b09423a1209ec27704d2000c04080c100e605941248191208e3edc1e381c701863a3c81e833900f21d3c09e8041008609fc7a4903b09434f7ca38419184d2020406080730322120e7da90071d162e747be419184ee09a4001801d010201cc0b29489078e06448018fa1201239dc19c80790af6071c06185d701121fcc3b783af0a5e14b41e78f3908af51c48004191878e09dc1348003010201cc0b281911cc23ec403c857b18ca023a0c8c27704d2000c00e808100e6059412494890d5e0c8a0b2c73b201a413401584391d2101ce13b8003003a030403982690e76071c061808102ca06440198457205e3a9c23bcb9d1f29115e124827700060074060807304d21cec0e380c3010205940c89489078e115c755839519f9115e001826904ee1cec06181c70066115c80f8b9d1f1d115e019833500f202243ed834e81131d1c044419180660cd48339065000e0f1c3ed8ead20b21d1c03c808980220164044416582ca40d40ac8eac82cb1cec06181c700660cd4a448145078e0594a4b8e83203e466c03c87d10fb60044852804100860ebc7a29017079e51c20b2c1591d323aac00387d10faa42848678cdd1cb90516400902e80e7000c86287db0eae09a4039882f028a000c86287db0eae092401980ed001a1d1c9154073800643143eb884f0fb61d5c3e8879704ee0074040948904d20924039816506124b6c35c903082cb3eb40ac8e6680e709241348003003a02040608191078e43143ea90cf0fae213c13b948900e605943f88e5e82cb000c86287db0e8e00cc00e826902b23eac7d2839500f2022c019833501ce115c03388c680e743143eb884f0fb61d5c3e887970066071c06185d714ba483c18492db17320c4431581050d4e068c098807302ca312c73f8e790eba4d6c98f407383461d1c19a84570262022c97c930500e6486c6b6938088af021402c8010832343143ea90cf0fae213c3ed87470eae1f443cb8033066a064406183091cfa3dcc97c80590e4906467e087f11f51030613b801d01025224001826904ea092424886c7032200ac0ba83cd074a115c86b8c690fae030c06280c1109e208439d84830d5a221c25084ed0946174c23b8a9f259d120e7d68fc30d620e5452944578056124436394890492115c241900b1f6e1ac46884483805609243568d1114a63984a52888888af1cec8068e91209a10e65ce8f80864700ac688419184ee020400182690492043e0ad815d005639dc7418e8119fe397a040c00304ea0f2c17681910796043c9f7827721460074001826904920c8c1b18cc30c8e0204734902f20ca3a9c3dd8f948103144421c80810d5e31f496e8fc0887339f49738fa886c740ac83186af20c10c8e19190631f7e418401585151a21043e9f7827721460f14087836314a601b45034363800609a413b82490d621acc2938e688647294c5388559140d043e124827704d2000c00e832303224fbc85183cb078a149413a8cc30c8e4ddc21a92ad021e0d8c2c293e086c7292421e841126de1aac2ac88ca864740c48198fab005614543568d1085db049471f424f849e05740ad8e7e849f3a8c81541918432171c0c883f507ce086c9f7827721460f2c1e2800304d20a8c2e68215049e0bb40368a0115ca2a145658b0112e60c0c2d0870323060c8c0ad81d1205e211c80942ed854601b410d8c3500d225aa127c01d27de09dc292803904ea428c151843525d617ac12782ed228e4e4c33642ed9c7e0d8a127cbd708aa51bc3738db2832309a429283e704320f140c8947100723c5416c419184ee149400e871928c20de42808d66803b172c00e4145824a398a09ec5d72349007600e80478a3e14ec84e401d8b9600741a8857305a2191c00e93ef04ee428c09e8047000609a412483c507960bac48a8125021d04f600e82770b960514851813c828b0d4400e4047803a09dc85180470706172c09ec191031e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11421a810b1972086c004851d019a1b940c486f30846139c06786710ad614ec6af410b87960022022c009032e1b940c486f3085e1094022867109ce339a066c6f300120e6c0cb8455008a0e840f5831b062a042c96691cf1aa607c470183fb0199042e00483a125d503361fc821c812318ac9f54009812207fc06680091b02388c6808c671a0e08bc6974009819a07fc68080cf021607ac08780b10011042e0f58317063231246208c3b188a0a0416f81ef154503360668c310dca1bb436081eb062e0c6418d8c49188231ac6388c3b0d5e0b7c53640cd83fe024443186e50dda1b04066810b00620c5c18a810f1a0e163c7148d810d5e52741a5814f060d043e01881eb03a21bdc0cd8315027a16d4206410b90c61b9437686c103d60c5c18a8e231b0e342c1ca81f100ee2e4c0a7840e819b218c0f580b10082033471181f11a09033601881eb0012341c71492df1b0100260f880088123033c0ff80cd008a00c40f581d10dee066c37283190de60c542e5840d0162042c3388d0107e60e4c8bf8d3b1aae33840488d1282171bdc0cd81eb03a20c542e5840d07e615ca067c319062a033a066c319062a31246188c41019a033e00182d2819b30ec16f81eb062e0c64622828103da2a8a060d3c32665026e29e939881031aa433a405d800644c2023c35107fd006600c80471e0900667bf900b003a41240019113224213e427d937f013601749958fb705be00648d486e70dba19b496c90428033402c8248a8f208619341f692ad0032141410b80671325017604d800322264dfc8908f7f038a402c0408fb711160b7c0608e8f236e2a3c47a8421207e0334090879d0052017439840c1a016411c36386b116890206001911309fa3dfc00e9049051641dc7a4827f01023a3a04dc00322264dfc27e8f7f2016007482482531f6e0a2c83b8f4904fe3a3c9958081829e00a48888b170ef501ce4f88067129d007600e800322620204023c125208500760018a2d25a643fc00b9131003a19a42e59421018244048cb90f90a760b6c8ba85e11bee0b5a00ec047019e0204516801d024a3eec610905f0f7e3e4a023c07300064b4c04080470136049482f4047810214640678047024a3e4c03b800e819f0554040409b800643fc00b828f0a3e19a404d844704da4c942c58d1f22a619dc0c7840c80e7000c87f80130102011c898851f00e6049498c8fbb13ca033c64b4073a66235a403940cf8cd2417a040c003145a3904898804721fe009c00b851f019e1a0c76180771dee0204275810b229244ac3c5410b85ba0b7c2238ed4819f000c51691311e0a011c28f85191d8602067208f0500ee172c039840e808f000c87f8027002e44c4516851f0a9602046578f051c820cd477b815302be055c78d810f0166172c76180731e2e030434188a50fa21f740858eb700821c9406780471e15042e516800322620204782851f1c82172c03990ff004e32bc77b815f1e36030434188a50fa21e5c761801328d24c6413f822d1da9033e7618ef7196232b48639171087a042c78985ef03021da442d80cf0b7a087c16f82531681030628f80030cd20302087ca2d01023b0c5168081000639048988f0521fe009c78b8393090a4be2060d19713460c847a7409b851e17a413686bd0d7610b42d28d908103049474f8159204d01ce1c1856f0a764cc2037c3110c5638b2024c33500860e24934403f823e0464876401d824a409a008c5cb2845000e1248003003a01cc1c1803f002209dc431804900de466c3eb884f0faa433c3f8406f8492000c00e8073070600fc008827710c60124040803304d2346c7d58d17013613cc2e985d10baa01bc24886ad124a1b1c8c587050b6e155c326883507e60fbc412897928b62c02037cfab1a360e0c8cd87db0e8e1d5c3e890a5214200cc7d483c71cbe3e940ce8079075e022c40d80b508e601bc40b87911a9a381c7ac409b84d20924001801d00e60e0c01f801104ee218c02480811f56466c3eb884f198a3e9a040d19b0fae213c3ed87570fa242943cb87d30066175c184872f010235ec1d58089878e35b2040c5d717321a7c96d86fd0f2e0c244f281a30f2e483c0988a5d0bae030c0e38033066a049404082e70afa1dc401e82350a5224f201ec03d00f61c82040c62b0622041406181c700660cd43da87b70f661eac4368181107a2d7c9b0809b0a5216dc2bc82030b450126124827704d2000c0088345007e01cc1c180491f5a279419a8033003a218c8cd87d11b1236140618797241e068c08c87d7109e175c5cc92db0dfa043c09892bd23fe4b1c43f8725007a0602024c073003a09dc0088863000600fc13482490706466c3eb884f0fb61d5c3e8879706120592008c07306a2004413b827521b5004600e800301120044127804907964022024c003003a093c01f826902b23a3473280491d510046044800304ea004404083cb05d9020601f80c10d5e000c0ac851104d209d41248e3b1cc2071c2eb83c71d0e0ce42bd808109ee14bc2968a5d1c963a1413f878680230224060800308ae00ac8038e77007e09a47d085d70006030c0e38511078e400c19c857b00f2493479c801110ce4ba480240c1800603040ae83cb20150576001815902ab049474f408980e60d4404440498a2a1abc1e48e970092396a044c27501124ffc80240898006) (ReplayFast.packedGroup 6 0x13a628a856b0b2209746b6414586ca031c0a284e9078a0f2c6ee849b1042212463d8cf689d30d9406384e91b4a126c410884918f633b2274c145075b0f1c6cb4145818e0d9426883af0fde208424d83ad1b4a20142048d9d084232440a28d64875b0f2c26883af0fde208424d8805081237c42128ca5028a35ea1b6c4d1099e0db21bcc07909a21334a3c857886cb0d946d883c51bca01e41b28db1018e134426683ad0fde201441084091bf210946588579083a386a1b2c365018e14640188e0b0a4e15ac7128de506f237341b38df9072646ca1bcc0c7070a13a21b3c4d1099a14ec1ed8379072610445ee436586ca0d9c6d880310b4237341c180c709d322943e887dd0a510d9e06384cf07360e846e68e250a22142402e8d5886cb0e0c06384cf099613a41cd83a10b9a0d9c2d1864d08da202440687dd103e0d9424d85a48b4710942d1436789a2133c2e987e10baa0d9c6e545d5899e132c326836508da302c6de45d3899e132c402880f081211b43268df48b9b14542678dc11c0a142402e8d4a8b4b10746e245a39c0a049465444e989a2133426583ef07c613a460145a18706031c28c87e900620e7c45285a10fae38946f0882109360f1c70b45a1818e14643f48031114a149c3eb8e0b1bb2208424d83c71c01163e208929e86cf010c1b34581899e132c326839108da202ca044527899e132c2934579899a132ca3d456b911e51fa2afc3911c01150687083648a4f0e4430288a48953014c251436f8e36456a063ce2f018e149c6f483c507b612a41f7836f09d34bdc94f44a9818e149c6f483db09d2134426684cb17ba2f7c25483c717c2387c3598d8e8a4f13a42938db70a2e1fa46394527899a132c1e58c730756387c3f78821093a057c6c744e9818e0e0c2748e2b072e3842063cdd10a4e031a29bc0310a6d031e63984d1099e010c1b387dd0fa200a429b8db71c22049409480c71ab914de28b834c8a531344267804307120d9a293c38d1c2113de2e5813c89eb08448c84223844619ec93144f38b3a02542c38589099634248d58029104a441c3d8912712162dd4972804125821cfc03e81f689db0c4c4904005800a085c9f78b32800b4fbc1a09131017218ec48f83e9042606dc15180050986454495c83cd161e496a01dc07700f200ea275c2c31775139e1ad920489b3086c1618b7e89ab06c49d2871e89a71ddc10e44a3a06e0e4c1c683972071128617c92848917430402187e4890b44c430f93ac890703ac025447f959e48c457f400980123e0a040c009010111de0048b6688e700247a7446580124f5a22bc00915c5037600480dc8897002494a429380120a4a06cc00901b110e6004921c886b00242a0442d801223c20b4c00902d10fe60048dae848b002412243c9801235021d8c0090b010c8e0048cee8637002469e431980122d2a06dc00901b50c5e0048a64862b00246a4430980121982183c0091a8d0bb600485ea85cf002437842df80121aa2147c0090d150a2e00484d8850300242694277801211fa069c00901a509d6004842c833f00240cf4235a4ea1044245422fa8ca2b7c56d822f046a25b40d9827705022ad4145827522450a0613b9465046a25b40d9822f15be307c140941528790a0656e9465104e21444129107105a19fc4b681b315b6132c140828b2272007c17d85b715264b04314862b15aa2a9c66881d1042214cc53e428b8922124c4898ad6850319fc56d8649019e084453e4277846a25b41178add15b62b7ca328c1f0996330c8779271104a209c4288275156a0c3c33f82fd257a1adc324935a84eb23244638211088a29f2136c21f04d317dc0728164846b085c117cac315ba02a4a32422d893206a493891050d8502be00486f5004202ba0f0c54503c1080e12882530d0507fe99b9097158507ae0d1936483bb11942aa949483ab18e493a419d845651a20cdc5551d25065e1d18455089e10742128d9883230f2c21a418980060a2c0e74165800609f20aeca8d071a0e4c80041578b96527a025cef700963bac0638cdf1db10556323861b0492037c34140cb8a2e1e0c434404b81963bdc28b8e39068e1f5486787db0e8e1f4485287dd005a321c645804b1dde15ec03c83af260a366c8aa83b1081e025c2cd80b50dfe125c099867d02c61d743b087f510221cd441a88570e3e46c422592d10b81012e77b85171c720d1c3ea90cf0fb61d1c3e887dd214200b41d2804b1d623aec70390d525f21d440fe80950b3a4d0437f930704123bb488390c1196d012e77b85171c720d1c3ea90cf0fa21f748508335190e322c0e181551dea055c0f68ed9009643fc75d80130afa381c86a92e10ea228940ea859d0cfe1bfc7768771215218b4863415782aa010477b85171c720d1c3ea90cf0fa24ef405a80b321423bdc0168517066a321c6458ef11d7604742be8e0721aa01f43a8876b0b3a1bfc8e841559dee145c1a387d30e4e1f443b981f10a5e0774888914d1db209fc323800305ad04f628e8f9e818f031c8984121841a47c208fc0370e65043e18e8ef900da0fcc5ac410b85824a2a067c313184501162828cd28013002437686e522624fbc9cb810f019e01148e7810b1aa5043e0678c608217033c0f58317062a34ec0f88b92819b29442338dc8808b033c65c821b019a0024022803921fe186c2b940458216)) (q (ReplayFast.packedGroup 6 0xc1c0a084348723114c227811526250316062815b083905560aa839107963b6a1c8ce3700620d1429383911dca147c2e5856f0a763b741c48518872300c41c8851882ab055476d8ee70a2e38dc018852882ab3b9c0aa8ee50a1e38dc01485299c6e3b8c76c823b0d66527475c41559dc60e841e28a2b2262055476f4227844e43021c8c3911dc1149e1c18edb005a14667738ed91c6e3ae4289c5171ebd0e0632f832302690a6e86683810a860a6a284cb7d210913a635d86bd04e913460d182c12635133e66b9130889b118408382af0c661d943e388070899133637086ef2391132e597879917a512e61578aa289570fa410d82132745127e0ef91c0893b0b2c947449b872e0e3474a4191832210da236c7090cb50e4e77f8393071a3bea20ec6a10e7e335220cc9591dae278424a89e6851f17942f1828e8817441c3d8926b121510269da840913ee0be4559440985fe4f721dfc66905b50ebe28d82df0add088e841945a806700cc11140cf8066033a037c03300dd00fe019803e817f00cc05f43ad80664d6a1d5c03321510e6e01986b4870f00cc3d74385806624f21bcc03325810dde0198838830300cc0c0436d80661cd21b3c0330ecd0d96019883a869300cc41a419992521be20a4c6951a6d04d628d82e70a15031e29d8b1d0291022628d853b190500ce1a483c7018e04d40cc8ca1072600cc1b3836509a213341cd4033818e066409a8033196238643e887dd011214a464a40898112031c0cc836d1952146c1b3834907b6052429d841928650db609a80c7033232841b3834906ca1344267839106da32540a283db17b506661b28199028a031c1b2819906ee0fd41f28367037e04d401986d909a2133c52a8bdb177a0e14600419986ca0fd41f28367033206fc09a80330db213442668bdd177e30141bc838582b2056c2af933486f304d40198e190fae208426684cb093a432c681436787de0d920ccc367006604d401884cd0996386c7058e250756523c0cc4367869204d426684cb1c36382c1d5849d103a20843ff87d708161f3c6fc838506ce37321b6c1350a2600cc01883870a820d321a4c03306da51fc85287d106f204d4018839306910db61bc836d018e04d401984cd0996377464c815b093a20843eb83930f9d0de66ec836d006651fc3f78821018e00cc700857919410db625a8365899a132c1bc836517da134460183e906d90d9626684cb06ca0de62568135068a0de41e643ab818e0eac0194379876a0de21d5ccb102b6386a1bcc0c7026a0d142c7843286db27740358af486cb13441f18c02828b184c36f83ae826b00cc09a8089085e10a41e2842306da0d940a2436d899a132c6ee8c9928fa37521b2d47f0fde2014410836506f2102c6f84365875632920a2ccb11bca0de470d4135828a00cc1b283ad1b5636942e580890a360e0c2ba8cc71aca36c409a881d0fba0db21d6c3ad1b610ebe36e8234875b0d946d28033075a208409a8d64875b212428783651b4a3594359875119d90d966d8803306ca0f1c2da84d11b2e0ebc2bd90a5108a172c6d5850f0b190d960a28033075a0d946d543ad87060eb47748cc709a20ebc3f587df06db508c1b6853b1b250d961cb8da0828b05141f184090066031c1b28145077e134426684cb180612cc0ba440987de05121dfcc9107de134426583e314b2056c26884cb1b4a13342568c02828b134426784cb028a2f941f28bda86ef12ac0a081bb02dd05160638365192200cc1bb83bf1b4a056c0a243bf896a0ddc0638365192200cc2658a4d02b235921bbc4cd09960ddc25c84b117d90ece1ed83cc86ef031c26884cd06ee06ec0b7814107370f945ee4377818e366404484d1099a132c5f68bdf0bce05042918641077d0d96063808909a2133426784cb0a420d941d98491078a10241cd8bed17be2f942f38141077e16b40b7837725f90e6e2488d9901120e6c64683e3253d10261b28d9909a2133426781bb02de0504204839b07d6471495d8bfc8813022426684cf17c6108c70e90ea8767031c044842906ca053c0198ca5005e0f146ee947f216e33521b2c033078a0f2c1b283b2828b1344265814507de0f8c52c43b387960f146528cb1193251fc3f78821075704d402543658112108c1a8814502b637c46ee909f0815051626884cb148e0f945264135899a132c0af86b3093d00ce0198c33018f4484044403398da05146288033018e318c09a86b3189506661c88198828b02242118c5b0816200c3f683c518ae0ecc61e4135899a132c0198517285d031e1e38c6d06ca315a044c08918da051406383ab18b610746318135078a315a1d5c0c7099a02242048c332176200c3f6808918da05141e283ab18ad10260448c6d028a031c2048c5b085634d46314409884a05160a2808918a200b40638519011231b4631942d09350d969ab83aa828b022406383c718da314462b83ab0fde429440287d1218a30cc20494848113031c1b28515028a00c4a4190d70ad61f5c410849b011237541e38df08113051406383650a2a15ac044846d078e108464c446d8062145486b87d71042126c4078ca5099e132c70085811c2e28b46a78651072611b2044c0c706ca0514018851521ae1f5c410849b0a12031c1b2814509d21abc28a856b011113a6018851521ae1f5c410849b09d20f1c284c1251c01) (ReplayFast.packedGroup 6 0xa2212ad1a7051e465a129c20304aa012a06cc53501b1094612886830096094c769425184a23eac12e873a84a30944a4544b7a52e348c047449b8d2e1612172c30505c90b163828ba0838704541624009831a0022040c637010105c60e18170890f03145cb447f802a3152239c51f22dd1056537895f14d646ac4128811146a455c5334403898217b21d6c01708290d4e19b8c14865316e41d642f584664cea13ac51b08e5091624d8e9c834f1864530419994862e4a0a4c185032a0912084c10901924ca457f410981922bfc1f78acf01922bfc13a84bf140a069c0848b030e1a0524194819915b905260648aff04ea12fc5028715159e0bfc17a83ed157e1a3c9a2814904eb150413a8ba901922d5c57f427595ba2b3c0848b030e1a06b41948199959e0424581870d01922bfc1fb83e512ee34c45734149819212dc57f41098a92032606484db02124fe45838a0502922afc0cc827516060d4c10b897686a719fc09882fd0e021d7c8d583ed126e2094201882684eb08640cccacf0192136c08493f9160e204c50241498192136c08493f9160e28140a48813159d05260a48a890192136c08493f911c6238410b89770a4e086458141498212032410885408213032450284db03320424567932120e2220c90a82ff04ea0fb2084c35312ee066434781491606238c4708211151204248d584910e910d4e0cc8353042e2b3c0a480c9140a06a426d8f1d0f9620b4a2883f315b90d4e10b8fe304eb45dc43b4199957e032450284db02924dcc0cc8acf120e2c3433c868d15f241041d291311a3906660648a0505ea06644bb831d09b6241c7f1847e8333136c0a480c92236500c8ed849120e21f2c3e4868d0ff606641da83e306a6121a0cccb030162136c573804703320ffa0a4c0c9140a136c10d871312ee0864567870f0abe2afc17a84c119f6476c2a187cb20e220b4346912904ea052495183f115e1157e34784c1230d13ce24987a286a7104457840c9829e238c47084c7160e1c042af8b0306a6085c1088977151206cc18980950b3a4fd457c8493254e342499f93d1104a0424014850f09e6441c4088abf224e242c09c938700ee1d04020836d01921ca21a9c55f1606131c58384db159e15ac4bb93ef07da0c048ed921528061f2c3e484930ff62be4a0a8e0307c60d4c573456b89b611fc2b1d3ef1fc511fe23f83f32829157e10c8acf098e2c1c26d84c327e20fb4180940307e250522a4c3f515fd150e57f854311063d8c50282ff120e0fb22a1d21515fd15062a083ef140a2b3c5838aff27f2204a2a0cb07159e2814181854115fe4fe490a45418a820fdc4bb454180d22b7220ec97500d22b6a1e0c41d28e62a4a1a9c71f06b606641aa83530781100e3d8885101ca442489c8003043e17dc13e436188060d821c5c59d035a1d9445387cb07162442294c125011d149e08491aa89732dcc25c8ab28a33166c9d283d48a27287c2718883104a2d245a78a171022480a09ac5c502690e7631b85630a91031e1ce80c68a23172c97944a58a3e0b7c2b644718c7608cc19993b30426026c89e442990ee0a8c43e43e1a28e023a1dbc4610eb50e56381888111990e2628184fd03ce36e2177c06700d22b6483f8ade852f356c14e429587fe0edc1f04259872e298a090c7a924710346222945a818b096412b8682811f3fc47378029018a3fbc04780d11eca3f3c2898fda818b0a547ed8e6f07960f1409080291fda3f947f9842f084605540628fea852b3fc4287802d000e1f547378f650e823f3a0f4c3670ff905b6312867b0bf21bf41a4886a8243144401483cb078a3fb47f28ff10d5a42bc4258745102a3f3a068c08f0e56172c1d083c50ae615bc73783cb1fca14e40148fed1fe215ec0f48ff3289219c495886ad0d7e1c745fa92311775023e14a8ff1011e04842da8fef1fe6144406883c51fca39bc01490d910961d1466a8fcf0796057c7f6408f81a239bc1e28fe500f200a4217842902aa3fb40ad808f0e7e42947f8881b08e205b2090cff11fde3fcc288867301a2048473783c51fca01e401483830af60f2c7f688850d5a212c84a8745079e022c1ff806b090a4a4a14ac0d1024239bc01483830e560f2c1e28fed1fca3fc42bd85cb0ae615bc31b81e91fe64ac428a86ad07fe0f3c84a41e980f210bc0aa815b011e1cfc8528c3702db108c7f540d187063f6c2d880d0824339bc058802907960f147f88fed1fca4c142bd873f0e8e42944268c37110a3fac2118ff281a31cac1c483951fc24d7c7f74051a166048429e805103d2034414a827d02d90486028946900a2048428d8051052e199464b4297852e14f409a83231d8e07240b640d180a247c410a8ee907424484859805123e2085428f916f289214f40f482971dd20e0c9588647222e084c32780d1006a00947638295022e09fc1778185078e1ce45d392592802173c25284190a4e507428c8fda8a4f3fcc28cc06720f512967fc8fdd0c0e3e6a177c24902db01448f8820d0a7a07a414a8297216606140c6854b0a3e445c89882ef02aa084410a8c971dd20a040b683830a0a3f2469c8e6b1faa3d8405fc0bf2195117e12482d6828b12940a2444f835e117c38384e51052201c9b48629071e49fa21ac83705bd011691c8044883b01b4a3a43c9800643fa0c7c3c903d103d60c780f4860f))) (q (q (ReplayFast.packedGroup 6 0x54e06d852882272e3c99f40458a360484087821d02260fcc2b7853b0cca1e3c06d815302ba10d448f861b084631d4022415d8cbe036c95941538242087428d811307e615bc33283af02a60f3435d84ad0869054e33281130242087428d83f30ade0ebc1f483c72242054c30b93f3155d054e33291bb0869044e090821d021e197c33280db0a36044c62e856f075e43a429d86790d1e186c91c8153226230fa0a9c3f7011e0574a299493031a0614213841f18222d64211815282bb17dc20e800b2242464c4658b590649044e0878da3208a46a430d906e821f036c32f8121021e159408985e9223a186c7b7865f01b6199442e865f0cca036c78c83310306489a087c61b1066197c06d851b0aea0a7c0c2856f0a76227c33283af02420b5463a82dd0d1e0cc410e91212326087448d85a316b2283c1c98c3f0f72095c08787bc82a705744658dbb1fa1048632f80db0a36048411581530aea23ec14f422b991e083491f4153824215940a9822b0a3617a488e8c8f093609c465f422b81b608442b281530a36197c13c822b1d8e4d1c0e4803522f614142d141538cbe199406d851b07020c8c10693fc8243084489080db0502054c0ca8121054314a40aa412181b6186c09042818a3651a40098dce82a7036c0a942798c1a323c140427383560ff20a8c00305b504d64f3846913d9036e00183bf0cd2036c8cb86692216465409a40dba4be0d4413c86690a36130438b858b21f21d2468f815122ea09cc29d853d05ae0a846fb8185032a036c60c828b87c62aba13cc28b04f219a42628254851709e41df82790cd2146c216856d0cd204d4145910a885b06e413c866905ae48cc5b28447085909e613c93908993166c26443c387d20f0a145d0f90515132638285c0896b088485c8a36891f45b433844878c560ad49f54483835e119c99944598d961b4c2e0441d88b2376c62f43fb929625cc24c897886ef0cb40e0433f85461ddc3fc833f0dfe0ddc1fd8499082e46ac911821105622c2220bc2b113210fee1588b3486ef0ac4509433f85622cda09ac5c902690986182848283d715648a241bd8e3a15e20cec71d0495054e1fd820e8137067457e8153021211a40ce8afd037a2c1404d8be9105221b43ac826102a6042438088dd11b6466454e93a7157a1df4556862b217a0ad40f5826d0cad098604d81bd160a12d4566409b9406026c0a9819d15fa0cfc1308376867f054c0848acd058e067457e84690abd09860a9810901362b34163819d15fa11a40de8b0504c22af48788af709261322130c2f72591026e04d93ef1539026e0dc809b148a2af204dc153021206f458285ff033a2bf4234809b12ea06cc33f82fb2302124c9fa8af682a706f4582819d15fa105c56681531406130c9fa9463037248cc836906b15ee2a742468abd01b2124c55682fb24c1054e0de8b05033a2bf40a7849924e2209c8818153067e09243af8abd04c2123c7838af6867f06f4582819d15fa49c420b8acd0e3a026c46e88db153a167c1688abd0662060c91381a70839054e0de8b05033a2bf4938882b2102105c5668701013625d41828a9d0422160419f8a8715de054c2764417863a067457e81bd160a1c0404d89750366150c50184c327e22a74180858f10ea457440c87cb092620b457b90e7082e4d5422e8adb15de447492282d3090d163e26193f105722a722a1c1bd160a12d60ce91f715f90fee2d58d710b5e3d1a19fc09b12ea08442218a86837b51dc26081bd2882383a0dec19d15fa0424234808f120e2a742638a03033a2bf4084846926e60b6c5868f790d1a2af457b84950b1d067604d83ef0839026e2f181bd14060c7404d819d07f604243c48adb0b42150c5a68145160a2bdc96b90be813706f45018afd0ba6026c5828303067d026e57e85d3037a280c18e84b522c6125457b809b0f12173204dc68d0136208a2e6c5d3063a241c2af44b594060bfc4838a9c813706f4501831d092212d457e870f0ba613248b1893305461e2498e941b06062a74199863b0466084c582809b148106f62e68b05036e130c1f981bd05ee454455e45cd897e3d8c57e85d3246106f62e68adb08d60fdc0de45d388d217360ce8108837b500c57e419d837a0fec0ce41bd95fa174c2e6808f08ba2bbc31c92b30379174e18e82a305724c7454e863b0f8206f62e98b04833b085c56685d5153a067438d81bc833b175454e8217159a0ae456d8afd08ce067404741bda55e22840de91cb14062c1457b8491121d17562ea85e3842e2b322eac5d507ee2bf22eac19d0ba6182c58245d387e60c7456d8467011e0ae498e8a9d08e24ea455e45a185b2042456d857308d616822e6c3f3033b0fdc56d8afd08ce0a8c9188afc80a301440ce45c58026006c0ef8cc88b73166c385926e8b5b2cec59a8a1312622cc2006d19b0fb61d1c0ac8ca7001a33f225bc4b70b4b19cc08445a399be32d22d0c28910fa023a2c8c21b260506260018189002643222c7c1af09c24414250458d8802039447745818c72186c38e82d10ce107ae15a81ea890f18e489d8dd6849b121c126457999b619d22b5c2c10211157e16d808e8a9311ac6be454384364674566454195b248f40a28ad6840f14cc5b782068a6b18ec30d82cd25610dde084846905110a3e4368376851321dc16c808e824304847f141db83b6) (ReplayFast.packedGroup 6 0x6de1fb82131625056e05283e907ee301c09e8bfe81fb1624386830d011e0e2c07e83490c5e18c40ad86ad036e44941c683d4836f3dac217914082b739c47f38f670672223207ec6a30cfa3f9c66c8f6681b306b418680a501160f2c1e283e907e60fdc10d8bf117be2e14386859b01b211f409e8bf517ca18cc47f837906922e7c33e86cf1b5903661f980a507ee086c5f883e917be166c0d68bf311fa2b62052c08b011e0f2c1e283f307ee0a7c234846706b20d5c0ad914701fa2e1c1d68bd717f6029446280cd036e4fc452280d919120a945d1415b87ee0fcc045808f053e119c1e583c508fa04f420e8281036e4fc452285f1048a2de412b40fd8d3a1c3c045808f000a0f141f983f7228e16441ac8357120e0eb42638c8901fa033417f939f02aa45743e4849502b6215c7368e5519b2210428788ec827b0f1410d813c853f022c04783c507e60fdc10d8dd3001604f61ac8bd71c2a3304211813d0ce50a0604783e1149211f4462841c848b023c2128120834711ac603838b1659030611d80cc8117022c10b8877079648e41fb850907e645fc10983e919ae152c9f893c308ce086c03682810135022e1e2808b0182086c1f9949f00725062060c4cf0117085c1f9821b0ae60fcc1fb83e900a64f2c00283cb078a086c058878917a221bc7f18275048a414482b802928be0f449f880c0800b0fa41f983f70162022c1518005053e0aa416f8217278621dc02993cb20a6417474f8e5100524224245890903450b7e04582a3053e001425b83cb085e05d2154c08b05460a7c339842f19c50a7e2a58217053e0fcc10d8573027a0f141ac8e14853f001410d809b0b7a216c41688550fce0fa41f9834507ee245c474894115b22b94576835d0731001604582a3078a0fcc10d8005042e1474a4f803902460fdc8bf84d90a12503c385885b105a2842002c08b000a0a8c267400587d20fcc0458f5528e200141f483f307ee086c10b878917a22f049e1887727962422045c05d04360fcc0458647053e15cc1fb8ffb042e156ca2c855703450a7e10b808b0c8e0fcc1fb821b282a2f5410d83f30116191c2b9905c8117017473a8029078a3fa403c829f1ffe0f2c058808b22621d0c1248ba714e50a7e217805d05410a2e2cd859d165109e62cd859d164d09d62aa8559021104de2bd852d066e143c3b88043066e42943908407026e206a026c5470099095e90a845d17d5094e10d809a849701dc5b58e06848725ac0348ac2847f474c93691aa8347086c5fb80a9176d00be3a287d9218a39dc801802f260905c620f845282a732f4849823e81131c442474049808a0124044821925e61c7428f824a811301240b8871d008a054c0b28567011235c48ad843705da4b1449d4171808a05c40d1869b1979068e0228153011210da0b8c0490e3a0cc40c18da305e1012610b81a307c60f2400b81a3003a054c12b8089059e0b4410892a9008a15a421d84910ae20e0c2a58275223a090c2bb83b104f20e7c0d38517069a1f443ea90cf0516012c1a581711d061cec80b901f00f2071c061804882e3094c2fd8fa302e23cb2145c20321be1cea0d3d4430406069a13cc27900ce026c54a8ccd07de2a6a13cc9a512ca26844c8897b133209e40e987371a9909e637f908f21fa166c58542758a0e1c742d9831684af009c1e441a385a20b3c0a98045011222b40a9804501121c7410c81a2834f1cec12e8eca834710ec21b92f30a3e0f24a119425002e0b7c21c83f908f20634175935d106d0576036809a82a7011438e851f145a1fe4198932b030a061c2e590910422444c3c794491ae2092c9798585190a0ef407d411380ce2a6a044c05d0e3a147410c808904960e849794045a2420112087c3f3021d011608980db008a04860928154808b022402281211fc504a689085a28227036c0478089008a4eac0894121811209c4090411381b6023c0448045276e0482086c067013502260898217008a172c1908129232e043404480db0eee380c03389d6811301142e580890a360724615410d802a036c0948777008a172c8cb82170a3615b429c8573074208442a583e327de51ac0899121276e360c08681530136380c2538e09171e10f41c8841f26de08ec99c8c1c82a701142e58573232e4fbc1f18067008a146c2e5856d0a7245bc06d89d708320e446b7841f17ae0e940a9841528723ad20a9c2c908d208ec4ad4113808a04a42e5919727de15cc1f180db011e04a43bb82110a3601142e5916f0a9644849db8d83021a054c0d18e3f04f2124404d81131839054e0478e890b460ac41648a288253011428d85cb0ada14e42b983a101c60c8478480db0e2e09d48ba82df214e06146b781290042106c8ee4129808a172c2b983a1051504862e5804501b6146c6c18876821f28ac022c5cb0242054c02280db0eee043c09482b1057a36a2094c0db0eee186c154412181b6197c959854b0a36048406d8045042e1ddc3328331034204a42b781851ade05740a9810f0c360c920aec09b122e4ccc2ce896300d229f2094c1530cca011406d8331030e060c0d0877702421fe410b810f0cbe17dc2a5815d0c36069c191922704ae0c9404d8129053d0c9615882bd067e2cea14fc28105620af42d64281971e4cca13cc1ed22423aca12bc5a9278d08ae03389e682a7036c0a9912102a9)) (q (ReplayFast.packedGroup 6 0x22c10b802f00760b4ca408df7042602ec00480b90016034c0029115006a44fc27e844b123e5002045c217005e00ec16d82d30c7602ec05c800b01a6445489f84fd27ee119201dc02f042e022c0bb80bb0172002c0698213000a0fdc058808f0ce602949b1819b07e650545f78bc7222644fc6ef84fb123e01c41e1803a83373fec97d84b6814b022c339802f042e02940bbc2a30ce63f8a045c02f222e002e1f98217005e05dc16d800b0cd60b4c10980bb017212ac0d180dd2231002e10b802f02ee0b4c16d82a3000a10ec248819b080203041fb92510df60fcc0059099232612b49e1851301164f340368ef881173c045dd82611471002e1f98217005e05dc16982db24a21bec1518005087612440cd8401042603041fb911907d212b4261912d09463c040508b59176a002c04541778336084c10b802f07ee06dc3398fe307e6023c33983e119120b540bb8dfc836f001421d8491033610040608217005e0fdc10d81eb02ee48e40db841107e615cc8ad86fb09864f0c6fe851283d7084c16a81b787e6068e00280b90176086c0c984768337001421b415b8a0614f49a140c98a0a012a050cb59291a02846dd915c818300bc060947726490306851861d005e085ca3b8fe30192023c017821728ee3f8c26383f707e6130406040c9805e444a052c3f707e60f82050d257168d022e9968a38805f241c04581a30e1602949f7800507ee085c9e1802f13ee028410989ef07e60fa44fc89fb08ce128c1939231290227f41519359085102869f780a5005e085c04581a30a96084c4fb89ef0b3a180c24183f316d900be05280a1005e085c56893ef01922e4c0ad40c9805e02949f7821701422b4404580c907ee48c4441846707e643ba064c2a308e21572050c08b0932204c1f9808b014a085c561846724e220a4403883127de0fdc9e183e9158a03245528311020a481c563821314f6028427f839b159204c45d88ab2819300bc10b80a507d22b0c0459271104a1fd43d880c92506084c92040c9859a4bbc86691a1156500be04581a3014a4fbc06481b703d6085c4fb92cf1052201c0f7802f05460fcc56183e900a637dc978402f81924b3c413885113ee126412986d10dae189431385fd07e627dc24c80c908d22304461870b000a086c0588ac30ae607fc0cd892d0bee161c35783630eda4cb41e3802e84a727dc24c821b1aaa0fcc0ff41efa59e20a4436849908d221dc55290bd0c56137c10f826927d507ae10b8ad0836f029404580a90191056e052808b000a0fdc90a9403092a41ec0ad8afa8347094c052c21301164fbc0d181b7014a085c0f5923101520fdc1f98467019a23145fd41eb8e160fdc9e181eb09c620a4415886d10ae0fdc0f78b1f23720fcc5dc41ef88d2155c23686d70d8907ae1fb93c304360fcc1f48dd303d607fc24c828b266502960db81a301164fbc1fb8217278621dc16181ef147a0fcc1f490f11ba607ac4378199093202920f7d3ef0116068c0db821705860fdc9e18f3b05924b545ec8257050228520dbc1b7058606dc9f783f7042e4f0c0d1808b04f20a7c1f983e903d612642ce870b09c64cfc41281ef0ab2441c6a68bae853f25241f984ea8503167416e870b09c64cfc41281ef0ab2441c408890b1a9a08140bd887b2642479c1f98bb284f306dc15193ef07ee085c9e181a30116282c59082b11622095c2388b1484af49c441388512206126417e91ad0cfe237c13191390b1231da0dbc3f327de085c04581a30c3606dc12b870b07ee4f0c2718825220e220c0368b7b163641e41f48bae84af0fdc9e1800504ae126424981eb24620fa45248a0d25ee229c2ac8a4a84af09e45c48bbb164a0fa461241b7a7de0fdc10b81a301160b340db825704f22eec4659231248a107213cc94908ce519c5904257a7de0fdc10b93c309320fa450681eb04ae229a0f5ca0b129228e20dbc08b03461c2c9f783f7042e4f0c27188310f9a502c4158857059a06dc58d825721f906de233808e8347022c9f7821707e601b410d8bf9149e2edc16188c48117085c1fb808b15960fdc1f981b68117084c1fb808b1602068c9f793c305862cbc0f583f317e9022e0d193ef07ee4f0c002808b14020c0c13c93530f961fec1098a850f32152c1f983e915b22b948bc84a284f30fdc28482a327de022c5008303034600141f983e915b2014c5728c930a96128a12bc54b19ad022e1f481a30db61f2442b87c3220e0b0c1fb83f304ae022c5ef425787e6068c9f783f72786166c8b588a704262c8c0f88d4c848b2b2c0dbc06d1769068e1f983f70436026c0368bf082b7186c97b413d8aba0bdc25c40fda386023206cc46f287627fc24a8a06814b156414593330995022e13c8900800b017410b808b011e0f141f483f307ee086c00280531c864f2c005847d083a0294462846708ba29245ed8be71106234c5f5854b227a4df2052c3f307ee022c04783e9000a390c00581ad06ae0d641e2821b014a2fc45ef940b0246084c3e181d1229e2c8a052c08b011e0fcc1f480051c860fdc005821b08c22ffc607838b04262caa002c29f014a022c04783f307ee086c06c8461000a164409e8c0e800b022c04780d908d611840ad81ad014a00141e583c507e60fdca0587cb0f861fec1c581b70346166c07e847d027a10720d1c08b011e0fa41fb82130345) (ReplayFast.packedGroup 6 0x20943d888310e020c3c988910902621b0c33f90b5010a1adc2eb872d06ce0db4049824a8adb0ffc1e286c88a0f0ae4441447b888a138a1c4c6e317050a565d2838084b3193412c40338c5e00ca11bc237273509660f882588447141c1c4403d838a00f2051c0a3052902de11180b6833b186c0ce44638c721972147c14d08f62c62048d2cf105221b43d584690e0e0ad4082936d012209b495b410b8dfa18a4231828f021515a62f28d2486cf0c4c04a8366841b083410e4005800a4f62052c00501490ba600282e884870014121422b800a08aa09ac00502690f0600283c0882f001420b4377800a0dda1fdc00507f5157e0028d188ab700146e14295800a0a522aac0052345134e00284d2808f001402340af800a02ba206c005081901ce002807285c700141714543800a30ba294c00527a5146e0028f208a2b00145e6445b800a116a289c00513a114060028d4289ff0014946425b800a096a276c005216113ae00293a089b300147c844d7800a459a267c00511f1132e0029010898b00144eb44b9800a354225bc0051b8d12ae00288ae894f0014948449b800a4f9a247c00526e9122e0029160843b001410e447d800a225a23cc00511290ffe00283fe838300140e04477800a25fa238c005113511b6002889888cb00144494453800a2242225c005132510d600289a4885b00144ca441b800a265a20cc00513211056002899e880f00144b743fd800a258a1fbc00512c90fce002896687d300144a543d1800a25aa1e1c00513650efe00289ae876300144da43af800a26c21d6c00512d10eae0028986873300144a64395800a25f21c9c00512f50e2e002898e870300144c4437f800a26a21b7c00513a90d8e002898286bb00144e94359800a26e21abc005136d0d36002896c869700144d34345800a272219fc00513010cee00289c6867300144ec4327800a278a192c00513810c760028998862f00144d042ed800a25ca16fc005139d0b76002898485ab00144c642cd800a253a160c00512f10aee0028952855700144ae42a9800a256a152c00512a90a7e00289ac851700144f44287800a26aa140c00513d509e6002898a84d300144dd4257800a26fa129c0051385093e0028956848f00144e24241800a277a10dc0051339085e0028970842700144de40d981b22bec4ff8af483df07cc01841eb864245bc799402f861e00ba044c615011105de0bb836e83cf2fd45da839517d9075631e86cc838f10bc9e641b7848e078a0d2c2b705760422058c219000a02c44db80671585066e002819a834700140d140b1816200141fa81a395b2066e03389ca816302c40cd85cb1245066e0cd92311106124405884db063a451c1f381a283370c74151886f0b96447a058c00513a2136c18e80b110de220c9188493228e491417789c881630c7438c863b01620a8c6dd85cb25fd02c6918800513a2220c24981a509b616d40cd81b70162245a0dbc005246227444418493034a16d4033819a834b00144e891f705c5068e721944105b502c60588883118a0bbc06482e2833704dc10d9371019227220bbc04524a505be160808e826f043409b414b8d1a12bc3a44137800a273205dc0e5023202ea093c2f105d609c433740df820a18bc1a485df050d02d62ec85dd0691016e09b873e80830b245f9403181be4f3473f80df201240c46bf8031017e3dd2018ce7f006201dc7ba40318096037c8048e7f2062016c7a08041024e40ac0188517081e22740d29121084240cc0cd902080b7016c7e98127206239fc06f90090a2e0cd40c48fab038e3dd403b857d0296039489090330bae40949e68dfb11661d34005840f0fa21c8c3538597016a098c94d85c0829739fc7ba80df201240c46bf804b279a02fa093c0df201240c473f814b024e012c02d93491fa5049e8188e7f01be4024248824f02ed037e02d805d1fa5016e0939121206640c4151805b201210ac898902b078a092432980df2039016e818816f1cfe3dd403b912120660394665902b00b61084810405b8052377c05a805b033505be151816e833738643ea90cf0fa2066c7ba807718f6432c391875106763432093c04b024e40920cdc515206105de8658f7482e30494025416fa242051a0a5d45d1ee9051e32985a482531c141d5410f95b22b0c87791e52429040e02288f6819305040ea80c1a3e6061489b40bb816605bc0968180817335a49ac40a5934a267c249899c81430c1408d408ba86a4dda010c021002a2dc201dc10102061cc2017c1310301002e01887f6800b00140058009a2424e42002c009005e085c060803b0a0a052c0a3818d0016043c0028523039e44d4009912f07e62d64251837f07d20df41bd850102e20f0c1e6403b8016043c0608217005e00141fb80b1279a022c052803a81170014005810f279a002410980c1042e00bc1fb94810746148c89081cf0b46012c00982db0cce02840f384d70556232a004c00b021e084c05d80b90182085c0178005033e022ca4080090746128c5ac8128811702ec05c819f0016043c0608217005e001405885232242022c0bb80c90a0a4f3405283f3262905de17582f118720a3489e40a59c1a3cc4a1b8ddf00ee526a045c0bb0172002c08780c1042e00bc00280b105a6090491c82eb0a0a4f347ea8c4f1e5e3f247e981f1277900ee1f98ec48017)))) (q (q (q (ReplayFast.packedGroup 6 0x1cc0a7947700ce0222039c15d28ee10b4143808102261c2c039818b09262a8416181b10f9620b41c68b6107c610520c5c081085a0a1c0898a99058606c43e5838d16ba30d41f18b5280e701cc990842d02ba0324118818b0586507a0c5c42d02ba03241188287022606cca0191df08ce1f2c6dd87fb031508c61438113036248c43e587fb0782062e0408491050e044c1f18903074a474c0c5415d822610b4074c0a907d90226089815d154102061438113235620c43e68211085a06c47f18113050e0844216911b235620c43e6808903620a8c074932101da4a0436d808081db44f4022944881d310b414386db283d02260898287235620c43e68211085a02240d840c3818648ba049d1ab104e440c0d9809301d2098a061c62b062246ac4138851105221b43d588250e1611a415a936d09be121c9b085d70186017c2a88c270ef61de43aa884f0f3603b4304823106524c4225fc54d0b322f0a25dc21108590a1e0868286846b1a3487c823489531ac432a4489891210941e6438d82261c2c0d9882d0ff61394271871f23a612441c683a512062d4a192c2cd064a474c50d44159422144a089c1130829128e1e08485860a0b8a1eec04914550afe1ee853e80a70fbc9d686150c3e47bc16d93ad097612148f786150c3e12fc34e8053145e0afc016cfc91faa3d84016811680a74eb402283e5090a47bc30a861f0946014c59c8d4485631674511429f85620a7a253c0030ce6133402483c2852f019c14b44a583fa0872240c3b5064d11ce3858c9f105642044129107106204cc24a81b30626167404a890b224e110c99c8077010e00ea211d1f707c62b920aeca9123ee27c200fc01f02b9043600f810c841b007c106440d803e15b20f5c01f03d504de00f8136800b007c002408b803e022a174c01f05d1026e00f809a87ff007c2af40a3803e028a1fac01f09490fc600f84d2808f007c023422f803e08ba1f3c01f08e502be00f80ae87c3007c20643db803e150a1e1c01f0a510ee600f937283ff007c0ff439d803e133a0c9c01f03250e5e00f93b881c7007c071437d803e29a2190c01f06410dee00f893e86bb007ca12434f803e508219cc01f179d087600f821c864f007c1ff4325803e288218bc01f07850b9e00f835c8557007c19c4297803e0c9a145c01f06490a1e00f83168503007c1554279803e0a2a120c01f050d086600f8280842b007c13c4201803e0902063c0c70401073e35780308333007c024821c822f15f408b41478c3e4b2a091c6c728824b2a08bc51721a60d3a066c1c104ed02e6001867281630f6c14b401f87e2007a04fc2490c41007e2e581cf27de241c10c80b1003e0fd443b8289019a374c0f3809f118a068a058c0b1042a007c1fa80b907c102c61bd80b127de073a058c123003e02c410c886f0796128a05cc1170c8a115410a80b881630fd40cc80b101b2007c10c886f05ce048e10a93ae816306641f380b1042a014c2518215078a149401c86cf0246320410c8b930846051a0ccc01f07ea0e5c1be80b1073a0f1436781ef043206621cec21507ce12a20f0c1c90396078428543979ea635a400f821905ce21ba1bec2c90c7d027e04f851300d20b021bdc907039d085600181ce83cf01b4a0a85af0485073e0e791310b61073e10c801f05b5020606c8596803f086400f80810b624fbc898409f80da144a040c5cb00ba000c16980b10946172c00f800305a60f9c8c7871928c24e349c8401f810216c42e585c7013e085430a85f706fa02040e783e70612000c5a88679072e004c01384ad083e007c251938906f5007e1fa93c30b6a02c42898b5903ce464400f80311e8633c4798409f8b9650fc2e5867300061c64336863501020f9c37584a305464944956948906fa073c32383f50b6a2d6410a8de7006245647a1858f1c92328c629800b010e027a1bec5cb0922129c04085c707ce0df437585b106120e5e1e68397090247721cbc3cd18b200545a8437d8b96020425180b109220f341fa88cb042a0ee41be861b1e8e46441ce437d8b96085428980b10102073c38c85b50ce64ab48ac800316b234a470680310e9a3d0a173c3972789020602e85cb0b8e0f1438c8080839f172c2e38719039e0f141be80818ce644f41738521010236ca1bec37d0b46073c2e585c707ce1c641fa82a30b3e0b4c2d692ad122e0b9c2118e571bdd129e30a868886fb0fd42d4837d0b55073e2e583f5039e16941fa85b106fb0a8c2d68e20839f16c40e785cb0946168a0e7c5c70e320f9c1fa94710b620b4c8c78c2d042a16cc1be84f92226073c25380dd272207022d9c3e70b961c642d8918f00262d44a3045ad8b5a16be918806905d916b603483d08b57172c66b45a98b960fd42d2c905122d13a66ad84e88b4702c4169458f947246bc5264397872e163c82a45a180da0f422cfc5c305b50bd677c82f51725165e77c944a8b2310d40338aa08b1f0e3482d429b85361e1a2c2c557290d15ee12490748af3172c7744121811e10ac09040b78b52161203ec59d012a0c4c0d9936724262d0c05b88251062016402f9107224e14cc2be8077007601f4097915e80770e6c1b6911100761dea097c095026204bc1034229845207ea2bac23f0ae70e94481456f8a564922216c42d00ce2a42044c2a3098202247f14093893246ac41388512206) (ReplayFast.packedGroup 6 0x479c0bd91ed07c60d62064c09300ce032408d83568193091403582310126094c12682430576146c14584b307c60d642cd93330a9607c41a880c9120639345ad83a284af000c039424d812609340338246849b09141298257244a12641f1814f06f609341e9817b23a9095e0a783e30171094e1f182530126019c05cc24500d6024c14582470576096c1ac859b1786152c0f9892f017201ca129c46f048a0dec1188093029e019c28d847108da0a2c1239321077e0c3c33f83e3011a0d6439f84e50b3624243ee90a5104a4ccc1a485890b0e4f043fa854f0ee210141ea424da64228ea05cc61b0171091611882570487019c049406b812608c40ff824300d6091428d846900ce46fc1ac424580ce095a035c3e300d5090e049806704a508fe2b991d2846b15d4666871f0a960d6c13641ff8126019c145406b80d60a2c034813680d7024c0ff825300d62ee20ffc231048a08c419c851b1ba607fc272933310521b5c4368d77023621ba118c3ef025f024c08d806706ad046e049806b0b41032e2cd908e8127093426d80cb0126046c5688499092627dc56493ef04e6305a08dc093025e131c4fb409381360f441218093074a08fc1184093812627dc11682428127032c0a780931726241c204409381360f4404984bf26422b248d5882b10ae2304461811b0da619f4340868508b2188c9e8411b81360f4404993211592230c4608527235620ac42b908110521eac0d9824307061c14820830b08020f8c56280970b36378c26492a507520e9c1ad8551010e0d8456387e321364a6455240cb81360f440d982430706024c382821d03fa0a7c559932115920acc8d58825104e440c11a89f7023604cc65d8087050e1b546c28d7919ca41041e580cb1ac10b169f7807285670a7c55993211592125424989f724ee2b4214fc23513ee0a7c24c812f15a10a7e04d80930e0a0f4411a89f702620c3c0d991ab126e475c4128287816604641b64235846a131c56842358126191c9f7939100e63f8c16d80f70bfe4b2c7eb412f8486024c32383d101361254564835107c6347456283a50b7204bc63f40938212024c95782430126130c5658109050e2b441e8809b12060f8c1d28ac50aea16e42498da701922b22049c09b07a2230c460823515660a1c56889f71726093409886ff09321d7c0494287a8ee0422139cacb0d320f4404d84b31c4e4df495a8ac5074a16e42088da684db0f2c1d14235a6422b2411a824d95960fbc1214235813608d4562859b07a2025c0d5870b00d22b0c12689f7092a333464e8de2849b026c1e88235158a01a456181091e222b4424984c30ae908d61f1824284630f8c56241db8dae16640ed422d8986240a10dcad304e60d320d4c3b3064d049e1268126831703e4039415d896e0a7a093c16500e5044e03983410ad503a60248cd68047008c17840e7a4e2209c4289103104a1ec424c867f05fa1d7c8848263227209b403940df920e01ca060c1410962030490840b5827e049a052c6490691020604b859b0e1a0c343e587c30f921fec42b83d9253a016429685890b0e49242b0867b107e0d243ee862d06d501ce03983ef078101ce04080df00e6039c16682870226511c0ae8435072602d405293f5019210b426594030d66484a05ac0b501bf06bc08940b580e60fdc08982872246209440880df00e6039c166815d07261674a238435011a1cfc8de85870b124cfc189847d08f21c2c2a7821d0ee2501c9fa80b508964e1c10d40e780e60a1c08980e7085a08441c983f70b3a03a4a3b8435093249c45e188250a961564883841b1852106483c83e3063903a6143807301ce10b410883930b3a0fdc08981a907da0b142ab885326664cfc159845b092a1064922821a81cf044c0748073022647dca3b843481bf044c07380df01d104be257823481cf037c1f68073025e0b3408982870e1610b40c584350296086c64f882b10ae12ec073418b81be0fb40898073025e0b3414392711056215c10880e781ce0e4a06fc11300e604bc16681a908fa11e4143870b28ee10d424c9271045a20a4412882b0f56441c42b818b085a08441c9804907ee0c4c2ce90fd237a143c2a785871852106420b80df03a643ec3b7820501321e340fd418ba3ee044a097c08102ba04bca03821c825f01cc040815d0726511c225812f085a06e438e848d060e4fd420c83f7014a074c2618e4e825f01cca23843502260bdc90a812f280505760399447042210b40c5815d0895062e0398113264202940c5888282bb05740c5c2c307ed05760398113042210b4a23843505ee20648ae812f89960324052408187da044c040821107da01cc143811307264b3c415885701cf0b141fb4081815210b2039c073043a039c040859081cf039ca3b83ed00ce0a1c08988bb117211a403e40e780e6039a040c0730102039e0338a748103044c143808100ce22ec45c84c302ea01a403e845d20da1d4c5498469152e0dd4a2983ec8103039c143859d02261c2c4f8806b01021e4c42d922081cf044c0d982870b3a0254189870b093249c41588d0927a220944189223010e02142c39107117622e4097803b0a65024e04980e7126d02061438113105a1fec8d592710922020450e40898626516c5a18829104a0ca4436908c80e7084403940818102240c50c4081874a0ed4192407382ba)) (q (ReplayFast.packedGroup 6 0x142070c0670551020e13d867280a3020c02840818102032a069c2f72235030e0b780728107019c041408b99ae01ca041c06d067e087406182d526520e040d794770116034c1d593f5010608749948381042a039c990847681a7087406182d50092085499483810e161c74069812508ba0b7431c946106a2160467c80731e8e0284191822d0731034e10e80c305aa4ca41c0849300920854385871d09c220a440380d305ba18e43ca866d05460b44039892f22424e441cc40d386a230a41d184e70729030e03680c3052a019c1f7833e818701b406981af0186019c23491bf07c60d8a069c067067d031e0f981ed1ead030e03382148117019c1c5408380ce0e6202bd1db22361f2c24887fb047d014610e805126522a12028c21d00ae27bc0288109010601cc04591991515022e02b89ef01361c2c0a58a83193e209c8818495010601cc2508f7914f1020e04189071515020e12480510212015c4f783fd0366026c24c80e714f21df40618a7680af06e40288109259e20a443693ef00e6044c4938a7700ae131c545405780e601440848a57150229149474051843a020c02893f500ad0146a3b8a8b00a2020e53e806907f9015e10e8a8307fa06ac02b8a79010651dc545408382721a1c04d870b092634fc1d280e7045a27ba02bd4771516501c028c3fd013627bc24c9271104a1fd411a83e314fd00e61f78049043a031c2b2820b0042011404580390ace07040698051222e00d49958693093e063c22b84ad051e10c2028c0451ae203b4063801b06361b7c01c808b18320924024821d0042467c00a8565073e391c105805b28ee191c995847f00a20a741e394010b9e020c02b82c301b1020e041805a818f00e42b38049008a35c4889803501e60f0a045c03901f2445a041c2c305e9015e8099023205e401c1708e7c807300e40228021024e0724076839f0d9a524c6fb9453022a17ca01cc045024e00841cf81d480430e8402280210072015c0ab83c907ba049c1ae80e10785015e0108190806f14e40a4815a8043055c51584f703321034041842f01160f740cc80210cc600dc02b92af05a6047c60640838a3a10bc1ee84f70a22087466d92b10819015e28e842507ca031c215944f030a061c04180fb144e015a041c3c50856513c0c38183010505fe9e7817f03e23ff47fd8f9d1a4e3da20bfcf351e563c8c6938f3682f70d742bc820e82d3144c09b81690aae08ba0b4cceb039e19520b0c55709ad050600f834c825f474c572411b8ea6244c9a5410d82d206a2037c27b00e5007e06483831456043400f806d04ea0424037805b00da042400f82750a92007a037c01f0e0a01b402982110eee00c46cf82a300d20b041f983fd08d618ac2ce806f0d4a16ea086c0730192014c00f806d04ea0424086805b08d601a432c82c0821b4ca4064c10d0192007c0368211091e01a4176833d07f904361c180c9021a2f440f3410d8152016a081c211151503d607a93ef022503d6064806d00d2026c24781dd05d90326036810881830b0c02d40b981024cf2023d0f300b5003e00780b900b6250441887cd0e1e0a249ac82a30655003e007810300b606d4007854b011a02e47f188a70b2a131c12a804709220d449ca93e301ee0f0a05cc6390172003c023849106a20f8c1e68391073e104c22a911d077a24e205cc11100b648c415193592472186c0e484a6808f016c44182a326b221dc9069238801f016c060842911060874248800f0c7234540648021002633d2007c49109b6053c060842905b202e4002906b02ea4fc45e380470386444c60d8bef0a1a01c400740b981ea004c00d837508c602e207ac4910172032610e8d150042306c0ba40c1843a016c9ac93830546220c24880f527e223ac16d911d1a2a0f82049c21d012614f406094311bee077c98940c18b2602e2049c3e3012602e62348108812718e40498787032d024ea23936b0822016c6fb835b27de08b403983a50e1e0ae4283832b0a320ab2046c08d0136016c38781b509b6043417482c3288e0cac10c87cb105a03049538200811b026c033806b88ba0aaa032c06508ce04da032c06500d6119c22e833a80d7019402d81b508d2119c16f834d288e1b6c28987cb105a0304953834480cb019402d84c709b64fbc03980c105de141a032c05b00ca4fbc03984db228e511c20e830122360c9c0768e2705dd019626d9147288e016c1518883092205d417781410902122202dc24300b60914032845d04d10196035824500b60194109846706ae18e4944837306a24bdc34a8f4680cb016c122806508ce0d5a032c08d05760194123824509260a2c118851b254e20943fa8811098615cc08d408d80b609142338357048a0194123823109564a9c41287f50cfa0dec145830b080220b4249805b00d60f8c1ac859b1786152c10e8d15011a09a4660936b032a0f82046c43f08820f640bf836480b7016c032d47700d5016e121805b057609141bd82312786032451e84e1104a20441098247240610048f4828b1056215c413910300d6024c05c83cf07c60d5ca07806528be023205cc05b017102360998cbb02c21364072861b0321016e097814f019209141bd823103fe090c23682470426145426e882510561fd4408885702360e941f183590b360ea42df914b26460f2c1ed8e9b209e0234014805a8237) (ReplayFast.packedGroup 6 0x39c41383ad2206084402883130b3a4cfc8de805906a201a4039816705ca49cc03a8ddf042e12b480340698efa0fcc048810900cb0b440494059813616242c39271104a119422986ff060a1a9403983490efa14ac1f980910c5e492201fc09b0dfe053c017848f00ae003c016806511ae01e4028859d012a01a403d808115ea19f402c8abb007e2e6c3be8aab070a450c084858115d900fe04d848f11ae19f402c80950b3a0c4c46a86ff070646d4042808701121d74429887902c61704961913920d200fc29585870c9217449244089812a1674189910710220db48938475020215fc103408191ae123c04d93211576362c02cc2fd012a167418986ff00b202043c987b710fe033c104906903ed02063b181810232098a03dc02f026604c40408af480d3026c2ce814f091e124406c83e315ca01a403d813101034c8455d407b812a0c4c2b984ee80d304140838069155501e6108800e80d3491457640658706026c073815724e220ac42b9081104a441c37f859d0562110c04a912725860824287852f25c21e143ba87272222158415a862b08d2022202bc00f2652123c02b800f005a01a403280c880d3026c56c834d0a2627e446388c924e2039c07c8ab480cb01a4007871d091e015c016809b05820bb41f4846701ce0eb4108805107ba1674241806300ca01e4039830504c212e40e3925080f31c741988183244e072c0ce4065801e00b4160846701361bfc5088829100e24bc1c780730efa0fcc9028581080d018e15182d1125e01ca02bc00f013600bc02b82ed069a03d43fc848d05460fcc08288a301ca4e4202bc02f091e003c016809b07ba015c018806915b2144c46388c9045e1c2c323821128c61fe4246805100e60a8c55383130b3a4fd4082803315ae4a9c33e918d105a033c2c385890add015e007802f00ae518c0348073001e06e4016851305f6291455a4057801e0f74016809b0212505400f8ad90a2608bc2548168805f4ca4007c00f00ae4abc0178057001e016c016809b00ca3be45c980d300f2281c558855d020a0f5c031407980ca015c0168ef91726034c017864700b606b404d8303115622a44f982af281601e41c183e3017227ea03cc05b00ca0c0c2ad4065801e0fbc016805b001e015c0178065013606b48ef87c910ae191c1f28079118e23240408ad280f301a4017406581360fbc56f944d00c70f94574402f801e0fbc02b800f255e0d3410e805b001e00b416084ed07d2026c0d6805723be1f2c3b1806500e6186c29a83f30a0200bc10b849720fa163446c402f820a07f404d81ad23be1f2c3e387ab100e11940a29321080e0eb4230925d089a481433f8d33005e018c112933506be01ec0ed406581361c3407582e5042e05141db840680af015c0a083ef001d015e00783ef00ae003c0dd810900b6026ca0687c910ae1f2c3fd874b0f8e1d643e18069058e06b4386830d005a231c56f84bd16ae2ad41f2821b15a6166c8e9871f01960de403c805f0176192c3148353020204aa02bc069001e015c1f789f880af01a4007802d00ae0fbc2894057801e042402d809b00d20b1c1f78057267a0f9456940578136016c007810900d250343e580570b12161c46488c70ff61d2c16384db0e1a0c342db80650a820f940b6821b15a602cc042922c80cb1f1442887c3061a19f405288f280af016c18183e50739003e02d802d0136003c02b8b0105da280487287cb0f921fec42b806915b20d44211871f2452032a02bc05b035a026c03282a305720b1c0398109016a13b402b90f723bd034e1198943031a0baa05ac09300d2043a032c05b035a026ca0587c70f961e94416945100ae25148d580a9021e117424880d926de04248fa92b506a217dc30d8409086601cc072826680af016c04d81ad0e1a0fec271400f80b600b404d8057001e0bb462192a100ca06c43e387ab11164a040a1821f04661ba40e483c3155607441424065827e489c93382a3025e1422007c05b001e019491880b5057201ca05ac00f00b602a4084923101a60a8c05a8143043a07241ff817a801f015c016809b0292034c22e93ef001e01cc4588ab881a700b402b84eb00b602a4084923105460ae409e80730c76087407785c501a5052602d80a9021204fc94082eb0dce1b7437480ed1b46062433683e122424afa069c09b039247048f18a5f07760e942dc82ad15d2034c55b412fa7aa078419940578136016c0d691df0f961fec0a48057280613fc0348e21045a0f8c1d2812e80af015c032816e80af026c02d81ad23be1f2c3fd822d07c60e94097845d001e101c02b8ae0825f026c09782ec82df0bb40348ad88293016c15c82c4812700e466b400f8126003a07dca01012227ca016c9070059030e08482b508d2026c25b8053917e22f403e402d81f651dc08482db005a11a4061402d80e603ec02d82b928ee0b6c02980c9098e1a7450081a305fe0d4401640fb898e014c07d8a0128ee044c08483b900e603ac247809b042201442ce84c11a3e1b1c3a48abb0bee19e417c8871070e2bb4555849d0a6103ee7bc84c7098251dc084811308d203ec16b814902b704540abc21100a10526029858b21f245d436385f701361c2c039848f01d621c4108809b00a21274575840711a2233c239411581360fa445588a900f903ee08484690226023a07cc211088a))) (q (q (ReplayFast.packedGroup 6 0x183c6f3803d0bc101b60df8003146101ae12b8015000a017403586c721f2162c3a49175028e18742d3921880d7003c12481bf0422012c01793bf27d1001600a82570492001416d82d30c762822034c05b04920c0417f93bb072e126c77c8557015a4cf452d400580b6005412b82490546003c16d947700ba00141d1835b00960c0417f83970936135452d404b8096049479e4015802a01a421583a308420f8c18f406980ba0e8c983821100ba0e8c8c28ce90a8e062412b8249002a1244151805b11060544034841f271241ca034d47718424c2c5e28170805f28c40178bac802b01741d19307042201741d187870522443c026854704ae09240a8801500cb448406b401580ba095c12483ef06ee067c21d92cb0a460c2400a80170ad21a440a64063a50e059202fd1850535015e036800e80a73adc12c8f16807b1ba45aa400b81c600e40c940079d82017c786400380c6000c0398053092206bc01d9123104a1ec4883800f00a2167499f854f0aa646f402b89490412353410280610132002c0e2857d078e01a419a80070fa200f43b880070fa24284032822880d3392c7439307044e3a12032c57d000e22cc3e882fb1eb5018e0298491035e00ec00780510b3a07c499f405f80fe1f443ea90a1219e07ec17d915480af1c2c91d4053801e019c017821d00a20f341d280532682015c007803b1292017c151859d0e1606bc001807300c64d9c4129107041205f495b80e501d605d415283e3049d018e10e84db00ca018c727405787ba066402b4063801e0194a1b8e4b1ca639143598061022d017e26d8051001e00ec10e859d0e1606bc029806700c620943d0885326ce448c2df90fd0a96154c02f80651e4e03f40af8f2480cb000c983919107464fb202fc05f001d018e00780510076014c03383cd074a4d04151870b001643f442a877f03e9002e028803b0b3a441c102800f12921c2c2a585530a9e000c005807300320184028859d220e08142be81c5041202748618c9b05f619fc1bc840b1e62176c98383692001017e151800300e6018409290c30d664c22029c03b001e0144017821d03a60f341d289490e16019c0f890fd10b61fec91b805305be015e1f1836e80a70b3c1a583e306fd00fe03982d101d100ee10e803b005e01440d7800f00a609e403582ab28ee00fc10c808f00c60b44167828100e6090415387ad27ea20b4279820080a7019c007403f801e0a8c15e80e900e500ee007803f0076016c1618449011a51dc0338219118a0a0201dc03f0c72014400794770e3a471c029803b00660b440398067043209040cc870103a619b40888c7900ae0a043af80eb01420c5c9c2820080af0b44039947704324fd410084b511160c5a01dc03b001d014e38e8639054600cc1ee8674807f00bc007806704f100ce31c80390cea1c7410e402f805a01440d7800f059211a43d380a9011e016c0338241059601cc01782e700660aaca18803b80da04da019d2cf105221b4403875908d2113c0838b6314ae4da409b84d10a9608641ad828117220e8a017c7a704824b3c41287f5220e20a443684690e0e3534905835b1bee0aac3148d2c805b06bc028859d001e155c2349332801f003c02b802d27de0162016c033001e015c01f802d005e0424234815a805f1c74167863b007219d2016c057001e00bc032802f005a00cc01d803f00ae003c0ab805300b227ca029c07300a611740fe838300b22f2c4fa89fd06a208840a992a90c8e01247968fa10062075c300405989864e4411683e3023613ec889405381361bfc08a87f90546014c08294052721014e04d805307e500be019810908d200bc08982d7011d00be084803f005e4fbc07d402d806600fc007821100a200b408480c308d204540dc91511232124404780e505ae0d0c13580ff155210848fc402d801e015c032800f04220144019809b00761bfc01f802f091e00b402c83e9115222ac23d8491269e036202cd407001d00ce04d803b0dfe00fc0178057001e00b450081b900b2518c38e82110ff20124246807300a20a8c55583130b3a04140198a45013601442ce8aab00e6191c46a88d70dfe0e0c55d8d8b060e0bec110926500622bb40a98fad1e5a161c2c481d724910166007803f005e280401d802d02120164a0382111b164fbc04d80510b3a2aec187807302164a3c5764059805e00b4007803f140206e49f78a4502f100ee016800f005e2c0401f8a0700b201d4160809b23562094883883111ca239c247806915820c3c03c80510b3a025468491270a664cfc03b805f007501d604d82c111ca239c0348ac102724fd457d40698a4e055a02cc00f007e00b450381b9092248cc560830f00b204b40b94059805a00bc580800f00d201640844069805a00bc01f8a07091e015c0078049091a2ac408283510582026c1d183e306b62ba404b81e90e3d016604d82c111ca239c234807d020500fe0178057005a053c01f805915820c3c0988069005e00b401f8b010582026c8d5883100b22b0409888e511ce123c007810300fa04741b3406986a2026c1608b010e16123c06c83e315d2025c87a8af326de4bdc34a90bf12c22ac47a3839b021220c49674059805a00fc01782c101362c0447288e7001e084402880d108e641ec5d88afa807f053c017848f00ae0e0c007802d013600fc17683fb24e2) (ReplayFast.packedGroup 6 0x1401c83e6800f0004022800500720084093804d007a0f9c19084a500f601f40314005800a00040248001000a095c0ec801707ce0cbc1fa851f145a0c8406d802108be2eac6f54005800228b400080db0706001c12b8151257e45ec97a866b094a002400280608013095c25281510cd6191c0ec8027002e4bd4007801d01b60a8c010854b03a2062403f81f51842069c3c085170f92011ca43843d1bd5001e0008151012e095c06d85710cd60014610934700ee05c2002c0010ace008449a80d5013202246d180928003001400080070002062c0064001801a00240008024801300040068009000a004c007932b22420a6403a817e802700040068009000a055c03c857b1a5600ac42183a30c860d540429254801300340378001000a002400680530532004c06f805080270034000800f0012014c0bf400da7220014000800d0012015404a80130a4652840ab83a3005e1c7433a81bd01da00cc31b8ded170202da017c00d000a00040048055012a005c0ab808d005e429c0c1915300b20a6403a82a0805f003c291809f00ba44d414c802f00ea4f3a02ac00f00022f1ca50805502aa2fbc9e7815904ba3ffc8658f6a80ab03140f7400d800a0004006805f0012015414c405f8002022c00782a10037019c0ae400d800201b40068005001201941a886cc801300246958bc8801b037c000808b001e006c5e3805106a252240064051801e3d540f78cf30d5e031a006c38302aa2fbc00693ce80370004004803d00da00ac0f2801b0a06151467a809126424c9c6ca403b801e00ec14b400982ae00160048005000600968908672801300940018009054100560f78014800b00142b18003004a00142638383011e0fbc001800f00b61294a508019060200d60338134800b0094002802500060e0ca5084a50032017c02882a1224200d4040405f8746000c1f1805f26560a82012c02500e501460348050805f07f4017406380c601ca01dc1fd007500de1248036813705ec028403383fa00ca016c1fd0059020e0418072813309245ca409783fa066204ac2492595024e1248388812307f40db408d83fa0fc2044cc8f00a1021e12484f4810b092408f40818492100a027c04f00a101fe149805080fb01cc11c805080f7014411b807280f3092460c40778492141203ac2490b0501c6124911680db09f4039406b814e0142032ccd100e5018690f805080bb092461c40598492111a02ac27100e5014e1378072809b072c039404b81e601ca01ec1c900e500ae0fe81e2804b003c02d82c30392072c001800f06a2009413d826f02fe0e8c8c2919f0162017a00cce6b00520062012c003054100667358f6100623f547e48e070a1e1e0a00ac00302aa00ac7358f611faa04842be823b03f1002602d82b7001d00160d2805a8007015c00184c704ae0014001805d065e005400482490cda37fc31a93f50986500200ac0050422095c124800100060cbc16b90eb002a4b2c890912f276e004c8bd8222802b092419682d700ba4fd400a911509fa130c919849d280100561248919027612745ca91471841000e12b82490006017400a9121006a100a00ac0050422095c124800328ee0b5c02e84c11a3e1b1c09184330296184424e93508007095c1248005002a0b3c994800100ba084400c9075265644fc890803527c6266c24880031679006600282570492005416784f50002144c2518018802b0004289813704ae003c24281610061001612b8249000200140a8821d255e345426182d3043a0174835817520da0f8407880f7021a077c0518024800b015c0a8825704920b4c31d821d000a448401a8a09261a082c066400580020544a3b825705c609842894001800a000412b800784920162002c00106a20e8c00280f101ee001c0a8821d1a2a0f0a003c0f701e203940a7838304ae0924151820d230a1e1c026910d260e015402d82db001e131c6748d63052205ac1b8807114be191c17580ab063e0ef46da84270632143437d832b0f8e1e940308067002a001c740840f2015005618082f30761001e0a7826504be175c0038e771cfa1ab45bb4007881e3db4694949c800b4e44000c25704920014196805d000200d4108913f04ee0f7c2aa400180ba0e8c1ad82570492001400a800126520b3ca3b800f000e4b2c2918211002e0144837801907c6000c51882eb215603840c691e1060a304c5c6917d18110066025800e800f09244568064800301741d18005065e00f412b824905ae00049658013000e4cbc15f40078a460c541e384e88003095c00a803d000a003c02e8249065e0cb4032806b00da000459f8df301ba0f7c057400184920b5c146827f001e01741d1838300ea08f49908437264e10f48b4837507de0f1c0018007000201c401281cd271615dc00c868301d6038200cc25d00ee0064a0487d30faa1c9c86790df00a501de93c84f100ed001ea448007003250243e887d30ee61c9c03c868326f63d442c2837c80f3097403c8052803300647a580798d5e08aa003d48924f201dc1a387db000e1d1c12e8ca71d5501de781825d209501d6124802f07d602ba036c00f002a012a035c21100090196128806504061cec0f88eae80cb07c4a158f44807b095c124805d00ca017412b8249000a0054007806b059e51dc108804b08764b2c291801700da41bc855934f0866)) (q (ReplayFast.packedGroup 4 0x39cc7b48009011a00b40cd40098052381c3c587450fb214dc7ef83cb23b23fd2002c03d0006001c02b800f000251dc01f851300b612940048177009e00147358fd51ec23f2c01481c51c0e0cdc021878b04961f6405e853700d63f2404d80830029001602b800f06060bdc1718b5700090026000800700ae00fc02d81a328ee144c09b86ff06561f2c4169271058a0b8a003c00f057a003c00180070eee0302003c009001e00040038157007e010409b800f005a135a004c00f057a007c01f80078182003a002c067075d000e000800300420f7451584a5145a0f241ae80110136005c29d819528a610e2000c001008a00240028071000100160058005000e00240008039001e0f9c02982990035002e003800902ae0014003800100720f9c02982990eee00ec2ce800f06260a0c1a7804d0642152c047800d0016429c38b86c7034206141fa83f909224cfc33c848b171604a2006c08f0a7600e45d3842108a2019c262400b806a003a004c009000a000400580070072049c28f81d90506005c01b8c6f03d606340c2802280130014000803d00720a0c093802108761b341e38bd71add001e003800100e200040228007000a00e4093851f07ce002c0ec834f002e0f84637819503d5001e00080050072001c004803d069e012c1e140098002) (q (ReplayFast.packedGroup 1 0x144c00583dd0ff212149e78c29010d002ea50805b094a0c341808e6b1faa3d8400c8fc90a9601c405f81548013015c09b800f1456135c2ab80311ff6) (ReplayFast.packedGroup 0 0xc0038001001e015c0049477000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29822 : (runProg 6 (evenMask 217) (s29822,get4 s29822 0) p29822).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4201 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4203 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4375 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6305 := (m.poolC false [20, 29] [30] 0 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6317 := (m.poolC false [20, 36] [30] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6405 := (m.poolC false [24, 29] [30] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6449 := (m.poolC false [27, 29] [30] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [30] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 43] [30] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6517 := (m.poolC false [29, 45] [30] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6529 := (m.poolC false [29, 57] [30] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h4 h12 h76 h82 h84 h86 h88 h102 h104 h106 h108
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u88 (R u86 (R u82 Z1103 82) 86) 88)
  have u94 := (R u88 (R u86 (R u82 Z1113 82) 86) 88)
  have u70 := (R u88 (R u86 (R u82 Z1114 82) 86) 88)
  have u118 := (R u88 (R u86 (R u82 Z1115 82) 86) 88)
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s29822 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3699,(R Z7688 u94 94),(R u1 Z4 1)⟩,⟨Z1142,(R Z5069 u84 84),Z1142,Z1142⟩,⟨Z2083,Z5825,Z2083,Z2083⟩,⟨(R Z2986 u42 42),(R Z6675 u108 108),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u65 Z238 65),Z3879,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1343,(R Z5216 u84 84),Z1343,Z1343⟩,⟨Z2338,Z6120,Z2338,Z2338⟩,⟨(R u63 Z3136 63),(R (R (R Z6990 u70 70) u94 94) u118 118),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z4456,(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨Z1513,(R Z5309 u84 84),Z1513,Z1513⟩,⟨(R u113 Z2530 113),(R Z6334 u85 85),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3267 63),Z7133,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4803,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1817,Z5606,Z1817,Z1817⟩,⟨(R u113 Z2738 113),(R Z6522 u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3512,(R Z7452 u85 85),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3746,(R Z7720 u94 94),(R u65 Z28 65)⟩,⟨Z1236,Z5112,Z1236,Z1236⟩,⟨(R u106 Z2169 106),Z5871,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3013,Z6700,Z3013,Z3013⟩⟩,⟨⟨(R u15 Z320 15),Z4020,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1393,(R Z5234 u84 84),Z1393,Z1393⟩,⟨(R (R Z2373 u38 38) u42 42),(R Z6151 u108 108),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3183,(R (R Z7030 u70 70) u108 108),Z3183,Z3183⟩⟩,⟨⟨(R u12 Z578 12),Z4580,(R u12 Z578 12),(R u12 Z578 12)⟩,⟨Z1619,Z5463,Z1619,Z1619⟩,⟨(R u113 Z2575 113),Z6412,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3317,(R Z7172 u118 118),Z3317,Z3317⟩⟩,⟨⟨Z758,Z4823,Z758,Z758⟩,⟨(R u104 Z1856 104),Z5669,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u63 Z2826 63),(R Z6551 u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3563,(R Z7578 u94 94),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3794,(R Z7760 u108 108),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1283 u81 81),Z5145,(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z2192,(R Z6050 u70 70),Z2192,Z2192⟩,⟨(R u127 Z3061 127),(R (R Z6899 u70 70) u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4209 u84 84),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u12 Z1410 12),(R Z5257 u84 84),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R u106 (R u102 Z2391 102) 106),(R Z6250 u94 94),(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨(R (R Z3225 u94 94) u118 118),(R Z7079 u85 85),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z648 79),Z4716,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5529,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2633 113),Z6456,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3375,(R Z7350 u94 94),Z3375,Z3375⟩⟩,⟨⟨(R Z810 u76 76),Z4856,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1917,Z5730,Z1917,Z1917⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6583 u108 108),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3613,(R Z7628 u118 118),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u12 (R u4 Z155 4) 12),Z3845,(R Z7849 u118 118),(R u12 (R u4 Z155 4) 12)⟩,⟨(R Z1310 u18 18),Z5180,(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨(R u12 Z2251 12),(R (R Z6084 u70 70) u108 108),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3101,(R Z6961 u70 70),Z3101,Z3101⟩⟩,⟨⟨(R u65 Z452 65),(R Z4245 u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1464,(R Z5286 u84 84),Z1464,Z1464⟩,⟨Z2477,(R Z6302 u85 85),Z2477,Z2477⟩,⟨(R u127 Z3250 127),(R Z7113 u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z693,Z4767,Z693,Z693⟩,⟨Z1782,Z5565,Z1782,Z1782⟩,⟨Z2671,(R Z6493 u94 94),Z2671,Z2671⟩,⟨Z3455,(R (R Z7423 u85 85) u94 94),Z3455,Z3455⟩⟩,⟨⟨Z963,Z4897,Z963,Z963⟩,⟨Z2029,Z5767,Z2029,Z2029⟩,⟨(R u49 Z2932 49),Z6619,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3647,(R Z7655 u108 108),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3725,(R Z7694 u94 94),(R u1 Z8 1)⟩,⟨(R Z1154 u24 24),Z5090,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2104 u42 42),Z5834,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R Z2990 u42 42),(R (R Z6682 u108 108) u118 118),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R Z269 u38 38),Z3883,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1366,(R Z5220 u84 84),Z1366,Z1366⟩,⟨Z2343,(R Z6126 u94 94),Z2343,Z2343⟩,⟨(R u127 Z3151 127),(R (R Z6996 u70 70) u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4500,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1525 u22 22),Z5418,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u113 Z2537 113),(R Z6340 u85 85),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3271 63),(R Z7140 u108 108),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4809,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u4 Z1822 4),Z5616,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2764,(R (R Z6527 u94 94) u118 118),Z2764,Z2764⟩,⟨Z3522,(R Z7464 u85 85),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3760,(R (R Z7726 u94 94) u108 108),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1254,Z5125,Z1254,Z1254⟩,⟨(R u106 Z2179 106),Z5915,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u63 Z3024 63),Z6706,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4121 u84 84),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u12 Z1397 12),(R Z5241 u84 84),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨Z2377,Z6159,Z2377,Z2377⟩,⟨Z3189,(R (R Z7034 u70 70) u118 118),Z3189,Z3189⟩⟩,⟨⟨(R u12 (R u4 Z585 4) 12),Z4644,(R u12 (R u4 Z585 4) 12),(R u12 (R u4 Z585 4) 12)⟩,⟨(R Z1630 u24 24),Z5487,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2595 49),(R Z6432 u108 108),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3321,(R Z7299 u85 85),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z762 15),Z4830,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1886,Z5704,Z1886,Z1886⟩,⟨(R u127 Z2846 127),Z6558,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3574,(R Z7584 u94 94),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3814,(R Z7766 u118 118),(R u1 Z102 1)⟩,⟨Z1288,Z5151,Z1288,Z1288⟩,⟨Z2204,(R (R Z6058 u70 70) u94 94),Z2204,Z2204⟩,⟨Z3073,(R (R Z6921 u70 70) u94 94),Z3073,Z3073⟩⟩,⟨⟨(R u1 Z421 1),(R Z4215 u84 84),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u12 Z1414 12),(R Z5263 u84 84),(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨Z2401,Z6256,Z2401,Z2401⟩,⟨(R (R Z3229 u94 94) u118 118),(R Z7096 u94 94),(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z659 79),Z4732,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1734 u38 38) u42 42),Z5537,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2645,(R Z6474 u108 108),Z2645,Z2645⟩,⟨Z3395,(R Z7360 u118 118),Z3395,Z3395⟩⟩,⟨⟨(R u86 (R u82 Z907 82) 86),Z4863,(R u86 (R u82 Z907 82) 86),(R u86 (R u82 Z907 82) 86)⟩,⟨(R u102 Z1955 102),Z5741,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u88 Z2903 88),Z6590,(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3617,(R Z7633 u94 94),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u12 (R u4 Z159 4) 12),Z3854,(R u12 (R u4 Z159 4) 12),(R u12 (R u4 Z159 4) 12)⟩,⟨(R u82 Z1316 82),Z5187,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R u12 Z2261 12),(R Z6092 u70 70),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3112,(R Z6970 u70 70),Z3112,Z3112⟩⟩,⟨⟨(R u12 Z470 12),Z4328,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨Z1492,(R Z5291 u84 84),Z1492,Z1492⟩,⟨(R u49 Z2509 49),(R (R Z6308 u85 85) u94 94),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3254 127),Z7117,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z704,(R Z4772 u84 84),Z704,Z704⟩,⟨Z1788,Z5579,Z1788,Z1788⟩,⟨Z2690,(R Z6498 u94 94),Z2690,Z2690⟩,⟨Z3462,(R Z7431 u85 85),Z3462,Z3462⟩⟩,⟨⟨(R (R Z967 u81 81) u84 84),Z4901,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R u104 (R u102 Z2060 102) 104),Z5777,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u113 Z2947 113),Z6627,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3661,(R Z7665 u118 118),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3733,(R (R Z7700 u94 94) u108 108),(R u1 Z18 1)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z5101,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R u106 Z2110 106),Z5858,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u106 Z2997 106),(R Z6687 u108 108),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z3981 u84 84),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1375,(R Z5224 u84 84),Z1375,Z1375⟩,⟨Z2348,Z6131,Z2348,Z2348⟩,⟨(R u127 Z3162 127),(R Z7000 u70 70),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4532,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5432,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2543 49),(R Z6348 u85 85),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3291 127),Z7151,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4813,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1832,Z5653,Z1832,Z1832⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6532 u94 94),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3540,(R (R Z7480 u85 85) u108 108),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3764,(R (R Z7730 u94 94) u118 118),(R u1 Z42 1)⟩,⟨Z1260,Z5134,Z1260,Z1260⟩,⟨(R (R u106 Z2183 106) u108 108),(R Z6030 u70 70),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u63 Z3036 63),(R Z6712 u118 118),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z353,Z4172,Z353,Z353⟩,⟨(R u12 Z1402 12),(R Z5246 u84 84),(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨(R u106 Z2381 106),(R Z6163 u118 118),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3196,(R Z7057 u94 94),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z621 15),Z4685,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1655 u94 94),Z5509,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2607 49),Z6440,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3325,Z7333,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z766 15),Z4839,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1896 u38 38),Z5711,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2852 127),(R Z6563 u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3589,Z7589,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3823,(R Z7788 u108 108),(R u65 Z128 65)⟩,⟨Z1294,Z5155,Z1294,Z1294⟩,⟨(R Z2237 u108 108),(R Z6063 u70 70),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3087,(R Z6929 u70 70),Z3087,Z3087⟩⟩,⟨⟨(R u65 Z434 65),(R Z4231 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1433,(R Z5267 u84 84),Z1433,Z1433⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6280,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3237 63),Z7103,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z676,Z4756,Z676,Z676⟩,⟨(R u106 (R u102 Z1749 102) 106),Z5545,(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨Z2658,Z6480,Z2658,Z2658⟩,⟨Z3415,(R Z7391 u108 108),Z3415,Z3415⟩⟩,⟨⟨Z917,Z4867,Z917,Z917⟩,⟨Z1989,Z5748,Z1989,Z1989⟩,⟨(R u49 Z2914 49),Z6599,(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3632,(R Z7639 u94 94),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z194,Z3863,Z194,Z194⟩,⟨(R u82 Z1323 82),Z5191,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z2300,(R Z6098 u70 70),Z2300,Z2300⟩,⟨(R Z3120 u108 108),(R Z6978 u70 70),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u106 Z492 106),Z4356,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R (R Z1497 u85 85) u94 94),(R Z5301 u84 84),(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨(R u49 Z2515 49),(R Z6314 u85 85),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3258 127),(R (R Z7123 u94 94) u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z720 u94 94),(R Z4779 u84 84),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1798,Z5586,Z1798,Z1798⟩,⟨(R Z2697 u84 84),(R Z6512 u94 94),(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3467,(R (R (R Z7439 u85 85) u94 94) u108 108),Z3467,Z3467⟩⟩,⟨⟨(R u4 Z980 4),(R Z5059 u84 84),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u104 (R u102 Z2068 102) 104),Z5783,(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R u113 Z2956 113),Z6659,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3668,(R (R Z7680 u108 108) u118 118),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3739,(R (R Z7707 u94 94) u108 108),(R u65 Z23 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z5105,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2121,Z5867,Z2121,Z2121⟩,⟨(R u106 Z3005 106),Z6692,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u15 Z314 15),Z4005,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1388,(R Z5230 u84 84),Z1388,Z1388⟩,⟨Z2364,Z6139,Z2364,Z2364⟩,⟨(R u127 Z3166 127),(R Z7015 u70 70),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u12 (R u4 Z567 4) 12),Z4548,(R u12 (R u4 Z567 4) 12),(R u12 (R u4 Z567 4) 12)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5453,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2549 49),(R Z6406 u94 94),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3295 127),(R Z7166 u108 108),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4818,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1839 u40 40),Z5661,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u63 Z2811 63),Z6540,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3557,(R Z7567 u94 94),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3771,Z7738,(R u82 (R u65 Z71 65) 82)⟩,⟨Z1267,Z5138,Z1267,Z1267⟩,⟨(R u106 Z2187 106),(R Z6040 u70 70),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u127 Z3050 127),(R (R Z6890 u70 70) u94 94),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z4197 u84 84),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R u12 Z1406 12),(R Z5252 u84 84),(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨(R u106 Z2387 106),Z6242,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3201,(R Z7070 u85 85),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z634 15),Z4701,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5519,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2622 113),(R Z6449 u94 94),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3351,(R Z7343 u94 94),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z787 79),Z4851,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z1905 102),Z5715,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2870,Z6568,Z2870,Z2870⟩,⟨Z3596,Z7596,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u12 (R u4 Z146 4) 12),Z3830,(R Z7817 u118 118),(R u12 (R u4 Z146 4) 12)⟩,⟨Z1301,Z5168,Z1301,Z1301⟩,⟨Z2247,(R Z6072 u70 70),Z2247,Z2247⟩,⟨Z3095,(R (R (R Z6941 u70 70) u85 85) u108 108),Z3095,Z3095⟩⟩,⟨⟨(R u65 Z446 65),(R Z4240 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5273 u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6290,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3244 63),(R Z7107 u94 94),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z688,Z4763,Z688,Z688⟩,⟨(R u106 (R u102 Z1756 102) 106),Z5550,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨Z2666,(R Z6487 u118 118),Z2666,Z2666⟩,⟨Z3434,(R (R Z7412 u85 85) u94 94),Z3434,Z3434⟩⟩,⟨⟨Z936,Z4891,Z936,Z936⟩,⟨(R Z2002 u40 40),Z5752,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u49 Z2926 49),(R Z6611 u108 108),(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3639,Z7643,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3873,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1330,(R Z5210 u84 84),Z1330,Z1330⟩,⟨Z2327,Z6108,Z2327,Z2327⟩,⟨Z3124,(R (R Z6984 u70 70) u94 94),Z3124,Z3124⟩⟩,⟨⟨(R u106 Z504 106),Z4400,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1506,(R Z5305 u84 84),Z1506,Z1506⟩,⟨(R u113 Z2525 113),(R Z6320 u85 85),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3263 127),(R Z7127 u94 94),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4783 u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1812,Z5597,Z1812,Z1812⟩,⟨(R u49 Z2701 49),(R Z6517 u94 94),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3503,(R Z7445 u85 85),Z3503,Z3503⟩⟩,⟨⟨(R Z1046 u22 22),(R Z5063 u84 84),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u104 Z2073 104),Z5787,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z2966,(R Z6667 u118 118),Z2966,Z2966⟩,⟨Z3684,Z7684,Z3684,Z3684⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3701,(R Z7689 u94 94),(R u1 Z5 1)⟩,⟨Z1148,(R Z5070 u84 84),Z1148,Z1148⟩,⟨Z2095,Z5828,Z2095,Z2095⟩,⟨Z2987,(R Z6676 u108 108),Z2987,Z2987⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),Z3880,(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨Z1356,(R Z5217 u84 84),Z1356,Z1356⟩,⟨Z2339,Z6122,Z2339,Z2339⟩,⟨(R u63 Z3137 63),(R (R Z6991 u70 70) u94 94),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),Z4464,(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,⟨Z1516,(R Z5310 u84 84),Z1516,Z1516⟩,⟨(R u113 Z2531 113),(R Z6335 u85 85),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3268 63),Z7134,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4805,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1818,Z5607,Z1818,Z1818⟩,⟨(R u113 Z2743 113),(R Z6524 u94 94),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3517,(R Z7453 u85 85),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3756,(R (R Z7723 u94 94) u108 108),(R u65 Z32 65)⟩,⟨Z1239,Z5113,Z1239,Z1239⟩,⟨(R u106 Z2170 106),Z5872,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3018,(R Z6702 u118 118),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z328 79),Z4028,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1394,(R Z5235 u84 84),Z1394,Z1394⟩,⟨(R (R Z2374 u38 38) u42 42),(R Z6152 u108 108),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨Z3185,(R Z7031 u70 70),Z3185,Z3185⟩⟩,⟨⟨(R u12 (R u4 Z579 4) 12),Z4584,(R u12 (R u4 Z579 4) 12),(R u12 (R u4 Z579 4) 12)⟩,⟨(R Z1627 u24 24),Z5469,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6416,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3318,(R Z7295 u85 85),Z3318,Z3318⟩⟩,⟨⟨(R u15 (R u12 Z759 12) 15),Z4824,(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨(R (R Z1868 u68 68) u108 108),Z5670,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨Z2829,(R Z6552 u108 108),Z2829,Z2829⟩,⟨Z3564,(R Z7579 u94 94),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3800,(R (R Z7761 u108 108) u118 118),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1285 u81 81),Z5146,(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z2193,(R Z6052 u70 70),Z2193,Z2193⟩,⟨(R u127 Z3062 127),(R Z6900 u70 70),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4211 u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u12 Z1411 12),(R Z5258 u84 84),(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨(R u106 (R u102 Z2392 102) 106),(R Z6252 u94 94),(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨(R Z3226 u94 94),(R (R Z7080 u85 85) u118 118),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z656 79),Z4720,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5530,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2634 113),Z6460,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3376,(R (R Z7351 u94 94) u118 118),Z3376,Z3376⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4857,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1923,Z5731,Z1923,Z1923⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6584 u108 108),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3614,(R Z7630 u118 118),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u12 (R u4 Z156 4) 12),Z3847,Z7850,(R u12 (R u4 Z156 4) 12)⟩,⟨Z1311,Z5182,Z1311,Z1311⟩,⟨(R u12 Z2252 12),(R Z6087 u70 70),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3106,(R (R Z6966 u70 70) u108 108),Z3106,Z3106⟩⟩,⟨⟨Z455,(R Z4247 u84 84),Z455,Z455⟩,⟨Z1465,(R Z5287 u84 84),Z1465,Z1465⟩,⟨(R Z2478 u40 40),(R Z6304 u85 85),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3251 127),Z7114,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z694,(R Z4769 u84 84),Z694,Z694⟩,⟨Z1783,Z5573,Z1783,Z1783⟩,⟨Z2678,(R Z6494 u94 94),Z2678,Z2678⟩,⟨Z3456,(R Z7426 u85 85),Z3456,Z3456⟩⟩,⟨⟨(R (R Z964 u81 81) u84 84),Z4898,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R u104 (R u102 Z2057 102) 104),Z5774,(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R u113 Z2940 113),Z6620,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3649,Z7657,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3726,(R (R Z7695 u94 94) u118 118),(R u1 Z9 1)⟩,⟨(R u88 Z1161 88),Z5091,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2105 u42 42),Z5853,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R Z2991 u42 42),(R (R Z6683 u108 108) u118 118),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3885,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1369,(R Z5221 u84 84),Z1369,Z1369⟩,⟨Z2344,(R Z6127 u94 94),Z2344,Z2344⟩,⟨(R u127 Z3152 127),(R Z6997 u70 70),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4508,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1553,Z5423,Z1553,Z1553⟩,⟨(R u113 (R Z2540 u81 81) 113),(R (R Z6342 u85 85) u118 118),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R u63 Z3272 63),(R Z7143 u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4810,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1826,Z5639,Z1826,Z1826⟩,⟨(R Z2774 u38 38),(R (R Z6528 u94 94) u118 118),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3524,(R Z7465 u85 85),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3761,(R Z7727 u94 94),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1256,Z5126,Z1256,Z1256⟩,⟨(R u106 Z2180 106),(R Z5934 u108 108),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u63 Z3025 63),Z6707,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4123 u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1398,(R Z5243 u84 84),Z1398,Z1398⟩,⟨Z2378,Z6160,Z2378,Z2378⟩,⟨Z3192,(R Z7035 u70 70),Z3192,Z3192⟩⟩,⟨⟨(R u12 Z588 12),Z4676,(R u12 Z588 12),(R u12 Z588 12)⟩,⟨(R Z1631 u24 24),Z5495,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2596 49),Z6434,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3322,Z7320,Z3322,Z3322⟩⟩,⟨⟨(R u15 (R u12 Z763 12) 15),Z4835,(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨(R Z1892 u38 38),Z5706,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z2847 127),Z6559,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3575,(R Z7585 u94 94),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3816,Z7767,(R u1 Z104 1)⟩,⟨Z1289,Z5152,Z1289,Z1289⟩,⟨Z2205,(R (R Z6059 u70 70) u94 94),Z2205,Z2205⟩,⟨Z3079,(R Z6922 u70 70),Z3079,Z3079⟩⟩,⟨⟨(R u1 Z423 1),(R Z4216 u84 84),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1421,(R Z5264 u84 84),Z1421,Z1421⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6264,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3232 63),Z7097,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4751 u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1735 u38 38),Z5538,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2647,(R Z6475 u108 108),Z2647,Z2647⟩,⟨Z3397,Z7361,Z3397,Z3397⟩⟩,⟨⟨(R u86 (R u82 Z908 82) 86),Z4864,(R u86 (R u82 Z908 82) 86),(R u86 (R u82 Z908 82) 86)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5742,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6591,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,⟨Z3618,(R Z7634 u94 94),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u4 Z160 4),Z3858,(R u4 Z160 4),(R u4 Z160 4)⟩,⟨Z1317,Z5188,Z1317,Z1317⟩,⟨(R u12 Z2262 12),(R (R Z6094 u70 70) u118 118),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3115,(R (R Z6971 u70 70) u94 94),Z3115,Z3115⟩⟩,⟨⟨(R u12 Z471 12),Z4332,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R (R Z1494 u85 85) u94 94),(R Z5298 u84 84),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R u49 Z2510 49),(R Z6310 u85 85),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3255 127),(R Z7118 u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z710,(R Z4773 u84 84),Z710,Z710⟩,⟨Z1789,Z5582,Z1789,Z1789⟩,⟨Z2694,(R Z6500 u94 94),Z2694,Z2694⟩,⟨Z3463,(R Z7433 u85 85),Z3463,Z3463⟩⟩,⟨⟨(R Z969 u81 81),Z4902,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u104 Z2061 104),Z5778,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u113 Z2952 113),Z6628,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3663,(R Z7673 u108 108),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3735,(R Z7701 u94 94),(R u65 Z19 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z5102,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R u106 Z2112 106),Z5859,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3002,(R Z6688 u108 108),Z3002,Z3002⟩⟩,⟨⟨(R u15 Z305 15),(R Z3983 u84 84),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1376,(R Z5225 u84 84),Z1376,Z1376⟩,⟨Z2351,Z6132,Z2351,Z2351⟩,⟨(R u127 Z3163 127),(R (R Z7004 u70 70) u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4536,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5439,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2544 49),Z6402,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3292 127),(R Z7161 u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4814,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u4 Z1833 4),Z5655,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6535,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3542,(R (R (R Z7481 u85 85) u108 108) u118 118),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3765,(R Z7731 u94 94),(R u1 Z44 1)⟩,⟨Z1262,Z5135,Z1262,Z1262⟩,⟨(R (R u106 Z2184 106) u108 108),(R Z6031 u70 70),(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨(R u63 Z3037 63),(R (R Z6886 u70 70) u85 85),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u4 Z354 4),Z4176,(R u4 Z354 4),(R u4 Z354 4)⟩,⟨Z1403,(R Z5247 u84 84),Z1403,Z1403⟩,⟨(R u102 Z2383 102),(R Z6164 u118 118),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3197,(R Z7063 u108 108),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z622 15),Z4688,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1659,Z5510,Z1659,Z1659⟩,⟨(R u49 Z2609 49),(R Z6442 u118 118),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3326,(R Z7338 u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z767 15),Z4846,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1897,Z5712,Z1897,Z1897⟩,⟨Z2855,(R Z6564 u118 118),Z2855,Z2855⟩,⟨Z3591,(R Z7592 u108 108),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3826,(R (R Z7789 u108 108) u118 118),(R u65 Z129 65)⟩,⟨Z1295,Z5156,Z1295,Z1295⟩,⟨(R Z2238 u108 108),(R Z6064 u70 70),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3091,(R (R Z6930 u70 70) u118 118),Z3091,Z3091⟩⟩,⟨⟨(R u65 Z437 65),(R Z4232 u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5269 u84 84),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6282,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3238 63),Z7104,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z679,Z4757,Z679,Z679⟩,⟨(R u106 Z1752 106),Z5546,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2660,Z6482,Z2660,Z2660⟩,⟨Z3417,Z7392,Z3417,Z3417⟩⟩,⟨⟨Z922,Z4880,Z922,Z922⟩,⟨Z1990,Z5749,Z1990,Z1990⟩,⟨(R u49 Z2917 49),Z6600,(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3633,(R Z7640 u94 94),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3864,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1324,Z5192,Z1324,Z1324⟩,⟨Z2318,(R Z6099 u70 70),Z2318,Z2318⟩,⟨(R Z3121 u108 108),(R Z6979 u70 70),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u106 Z495 106),Z4364,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1501,(R Z5302 u84 84),Z1501,Z1501⟩,⟨(R u49 Z2518 49),(R Z6317 u85 85),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3259 127),(R Z7124 u94 94),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R Z4780 u84 84),(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨Z1799,Z5587,Z1799,Z1799⟩,⟨(R Z2698 u84 84),(R (R Z6513 u94 94) u108 108),(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3498,(R (R Z7440 u85 85) u94 94),Z3498,Z3498⟩⟩,⟨⟨(R u4 Z990 4),(R Z5060 u84 84),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u104 (R u102 Z2069 102) 104),Z5784,(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨(R u113 Z2958 113),Z6660,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3670,(R Z7681 u108 108),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3741,(R Z7708 u94 94),(R u65 Z24 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z5107,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2135,Z5868,Z2135,Z2135⟩,⟨(R u106 Z3007 106),(R Z6695 u118 118),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u15 Z315 15),Z4007,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1389,(R Z5231 u84 84),Z1389,Z1389⟩,⟨(R (R Z2369 u38 38) u42 42),Z6140,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3175,(R (R Z7027 u70 70) u108 108),Z3175,Z3175⟩⟩,⟨⟨(R u12 Z569 12),Z4552,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5454,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2569 113),(R Z6407 u94 94),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3296 127),(R Z7168 u118 118),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4820,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u104 Z1845 104),Z5662,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u63 Z2814 63),Z6546,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3559,Z7574,Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z88,Z3773,(R Z7739 u118 118),Z88⟩,⟨Z1268,Z5140,Z1268,Z1268⟩,⟨(R (R u106 Z2188 106) u108 108),(R (R Z6042 u70 70) u85 85),(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨(R u127 Z3051 127),(R Z6891 u70 70),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z4199 u84 84),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1407,(R Z5254 u84 84),Z1407,Z1407⟩,⟨(R u102 Z2388 102),Z6244,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3209,(R (R Z7071 u85 85) u94 94),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z645 79),Z4704,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5520,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2623 113),(R Z6450 u94 94),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3352,(R Z7344 u94 94),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z788 79),Z4853,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u102 Z1906 102),Z5716,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R Z2880 u40 40),Z6572,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3602,(R (R Z7625 u108 108) u118 118),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3831,(R Z7843 u108 108),(R u4 Z147 4)⟩,⟨Z1304,Z5171,Z1304,Z1304⟩,⟨Z2248,(R Z6079 u70 70),Z2248,Z2248⟩,⟨Z3096,(R (R Z6943 u70 70) u85 85),Z3096,Z3096⟩⟩,⟨⟨(R u65 Z447 65),(R Z4241 u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1446 u76 76) u84 84),(R Z5274 u84 84),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨Z2454,Z6292,Z2454,Z2454⟩,⟨(R u63 Z3247 63),Z7108,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z689,Z4764,Z689,Z689⟩,⟨Z1765,Z5560,Z1765,Z1765⟩,⟨Z2667,(R Z6488 u118 118),Z2667,Z2667⟩,⟨Z3437,(R Z7415 u85 85),Z3437,Z3437⟩⟩,⟨⟨Z940,Z4892,Z940,Z940⟩,⟨(R u104 Z2004 104),Z5762,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u49 Z2927 49),(R Z6612 u108 108),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3641,(R Z7647 u108 108),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3874,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u82 Z1334 82),(R Z5211 u84 84),(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨Z2328,(R Z6110 u85 85),Z2328,Z2328⟩,⟨(R u63 Z3125 63),(R (R (R Z6987 u70 70) u94 94) u108 108),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u106 Z505 106),Z4408,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1507,(R Z5306 u84 84),Z1507,Z1507⟩,⟨(R u113 Z2526 113),(R Z6328 u85 85),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3264,Z7128,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z732 15),Z4799,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1813,Z5598,Z1813,Z1813⟩,⟨(R u49 Z2706 49),(R Z6519 u94 94),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3505,(R (R Z7448 u85 85) u108 108),Z3505,Z3505⟩⟩,⟨⟨(R Z1048 u22 22),(R Z5065 u84 84),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u104 Z2074 104),Z5788,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z2972,(R Z6668 u118 118),Z2972,Z2972⟩,⟨Z3686,(R Z7685 u118 118),Z3686,Z3686⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3703,(R (R Z7692 u94 94) u108 108),(R u1 Z6 1)⟩,⟨(R Z1151 u24 24),(R Z5071 u84 84),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2096,Z5829,Z2096,Z2096⟩,⟨(R Z2988 u42 42),(R Z6679 u108 108),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨Z249,Z3881,Z249,Z249⟩,⟨Z1362,(R Z5218 u84 84),Z1362,Z1362⟩,⟨Z2340,Z6124,Z2340,Z2340⟩,⟨(R u63 Z3138 63),(R Z6992 u70 70),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z4472,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨Z1519,(R Z5311 u84 84),Z1519,Z1519⟩,⟨(R u113 Z2532 113),(R Z6336 u85 85),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3269 63),(R Z7135 u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4807,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1820,Z5613,Z1820,Z1820⟩,⟨(R (R Z2750 u85 85) u118 118),(R (R Z6525 u94 94) u118 118),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3519,(R Z7462 u85 85),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3758,(R (R Z7724 u94 94) u108 108),(R (R u65 Z34 65) u81 81)⟩,⟨Z1247,Z5114,Z1247,Z1247⟩,⟨(R u106 Z2171 106),(R Z5879 u70 70),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u63 Z3019 63),(R Z6703 u118 118),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z331 79),Z4036,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1395,(R Z5236 u84 84),Z1395,Z1395⟩,⟨(R u106 Z2375 106),Z6155,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3186,(R (R Z7032 u70 70) u118 118),Z3186,Z3186⟩⟩,⟨⟨(R u12 (R u4 Z580 4) 12),Z4628,(R u12 (R u4 Z580 4) 12),(R u12 (R u4 Z580 4) 12)⟩,⟨(R Z1628 u24 24),Z5472,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6428,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3319,(R (R Z7296 u85 85) u94 94),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z760 15),Z4825,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1871,Z5671,Z1871,Z1871⟩,⟨(R u127 Z2834 127),Z6555,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3566,(R Z7580 u94 94),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3810,(R Z7762 u108 108),(R u1 Z100 1)⟩,⟨(R Z1286 u81 81),Z5147,(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2199,(R Z6054 u70 70),Z2199,Z2199⟩,⟨(R u127 Z3063 127),(R (R Z6917 u70 70) u85 85),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4212 u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1412,(R Z5260 u84 84),Z1412,Z1412⟩,⟨(R u106 Z2393 106),Z6254,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R (R Z3227 u94 94) u118 118),(R Z7081 u85 85),(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z657 79),Z4724,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1712,Z5531,Z1712,Z1712⟩,⟨(R u113 Z2635 113),Z6470,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3378,(R Z7352 u94 94),Z3378,Z3378⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4858,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5739,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u88 Z2892 88),Z6587,(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3615,Z7631,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3848,(R Z7851 u118 118),(R u4 Z157 4)⟩,⟨(R Z1313 u18 18),Z5184,(R Z1313 u18 18),(R Z1313 u18 18)⟩,⟨Z2259,(R Z6088 u70 70),Z2259,Z2259⟩,⟨Z3108,(R Z6968 u70 70),Z3108,Z3108⟩⟩,⟨⟨Z459,(R Z4249 u84 84),Z459,Z459⟩,⟨Z1470,(R Z5288 u84 84),Z1470,Z1470⟩,⟨(R Z2479 u40 40),(R (R Z6305 u85 85) u94 94),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3252 127),Z7115,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z695,(R Z4770 u84 84),Z695,Z695⟩,⟨Z1786,Z5575,Z1786,Z1786⟩,⟨Z2681,(R Z6495 u94 94),Z2681,Z2681⟩,⟨Z3458,(R (R Z7429 u85 85) u108 108),Z3458,Z3458⟩⟩,⟨⟨(R (R Z965 u81 81) u84 84),Z4899,(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨(R u104 (R u102 Z2058 102) 104),Z5775,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u113 Z2943 113),(R Z6623 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3651,(R Z7662 u108 108),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3727,(R Z7696 u94 94),(R u1 Z12 1)⟩,⟨(R u88 Z1162 88),Z5094,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2107 u42 42),Z5855,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2992,(R (R Z6684 u108 108) u118 118),Z2992,Z2992⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3886,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1370,(R Z5222 u84 84),Z1370,Z1370⟩,⟨Z2345,(R Z6128 u94 94),Z2345,Z2345⟩,⟨(R u127 Z3153 127),(R Z6998 u70 70),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4516,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5429,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2541,(R (R Z6344 u85 85) u118 118),Z2541,Z2541⟩,⟨(R u63 Z3273 63),Z7149,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4811,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u4 Z1827 4),Z5649,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6529 u94 94),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3525,(R (R Z7466 u85 85) u118 118),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3762,(R (R Z7728 u94 94) u118 118),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1257,Z5127,Z1257,Z1257⟩,⟨(R u106 Z2181 106),(R Z5935 u108 108),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u63 Z3030 63),Z6708,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4148,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1399,(R Z5244 u84 84),Z1399,Z1399⟩,⟨(R u106 (R u102 Z2379 102) 106),(R Z6161 u118 118),(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨Z3194,(R (R Z7036 u70 70) u118 118),Z3194,Z3194⟩⟩,⟨⟨Z618,Z4680,Z618,Z618⟩,⟨(R u88 Z1649 88),Z5504,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2597 49),Z6436,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3323,(R Z7321 u94 94),Z3323,Z3323⟩⟩,⟨⟨(R u15 (R u12 Z764 12) 15),Z4836,(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,⟨(R Z1893 u38 38),Z5707,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2849 127),Z6560,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3578,(R (R Z7586 u94 94) u118 118),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3817,(R Z7768 u118 118),(R u65 Z126 65)⟩,⟨Z1291,Z5153,Z1291,Z1291⟩,⟨Z2214,(R (R Z6060 u70 70) u94 94),Z2214,Z2214⟩,⟨Z3085,(R (R Z6927 u70 70) u108 108),Z3085,Z3085⟩⟩,⟨⟨(R u1 Z426 1),(R Z4224 u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1424,(R Z5265 u84 84),Z1424,Z1424⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6272,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3233 63),Z7099,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z669,Z4753,Z669,Z669⟩,⟨(R Z1736 u42 42),Z5540,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2652,(R Z6476 u108 108),Z2652,Z2652⟩,⟨Z3403,(R Z7365 u108 108),Z3403,Z3403⟩⟩,⟨⟨(R u86 (R u82 Z909 82) 86),Z4865,(R u86 (R u82 Z909 82) 86),(R u86 (R u82 Z909 82) 86)⟩,⟨(R (R u102 (R Z1975 u70 70) 102) u118 118),Z5746,(R (R u102 (R Z1975 u70 70) 102) u118 118),(R (R u102 (R Z1975 u70 70) 102) u118 118)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6595 u118 118),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,⟨Z3619,(R Z7637 u94 94),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u12 (R u4 Z161 4) 12),Z3860,(R u12 (R u4 Z161 4) 12),(R u12 (R u4 Z161 4) 12)⟩,⟨Z1318,Z5189,Z1318,Z1318⟩,⟨(R Z2263 u42 42),(R (R Z6095 u70 70) u118 118),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R Z3118 u108 108),(R Z6974 u70 70),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R Z484 u42 42),Z4340,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R (R Z1495 u85 85) u94 94),(R Z5299 u84 84),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u49 Z2511 49),(R Z6311 u85 85),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3256 127),(R Z7119 u94 94),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R Z4774 u84 84),(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨Z1791,Z5583,Z1791,Z1791⟩,⟨(R Z2695 u84 84),(R Z6503 u94 94),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3464,(R (R Z7434 u85 85) u94 94),Z3464,Z3464⟩⟩,⟨⟨(R u4 Z978 4),Z4903,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u104 Z2065 104),Z5779,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u113 Z2953 113),(R Z6654 u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3665,(R Z7678 u108 108),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3737,(R (R Z7703 u94 94) u118 118),(R u65 Z20 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z5103,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u106 Z2113 106),Z5863,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u106 Z3003 106),Z6690,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u15 Z308 15),Z3993,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1381,(R Z5227 u84 84),Z1381,Z1381⟩,⟨Z2352,Z6135,Z2352,Z2352⟩,⟨(R u127 Z3164 127),(R Z7006 u70 70),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4540,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5443,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2546 49),Z6404,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3293 127),(R Z7163 u108 108),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4815,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u4 Z1834 4),Z5659,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2806,Z6536,Z2806,Z2806⟩,⟨Z3543,(R Z7485 u85 85),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3767,(R (R Z7732 u94 94) u118 118),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1264,Z5136,Z1264,Z1264⟩,⟨(R (R u106 Z2185 106) u108 108),(R Z6032 u70 70),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u127 Z3045 127),(R Z6888 u70 70),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u4 Z364 4),Z4184,(R u4 Z364 4),(R u4 Z364 4)⟩,⟨(R u12 Z1404 12),(R Z5248 u84 84),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R u106 (R u102 Z2385 102) 106),Z6168,(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨Z3198,Z7064,Z3198,Z3198⟩⟩,⟨⟨(R u15 Z630 15),Z4692,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5517,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2610 49),(R Z6444 u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3327,(R Z7341 u118 118),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z768 15),Z4848,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u102 Z1899 102),Z5713,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2859,Z6566,Z2859,Z2859⟩,⟨Z3593,Z7593,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3828,Z7791,(R u65 Z130 65)⟩,⟨Z1298,Z5166,Z1298,Z1298⟩,⟨(R Z2240 u108 108),(R Z6068 u70 70),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3092,(R (R Z6934 u70 70) u85 85),Z3092,Z3092⟩⟩,⟨⟨(R u65 Z440 65),(R Z4237 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1442 u84 84),(R Z5271 u84 84),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6286 u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3240 63),(R Z7105 u118 118),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨Z682,Z4758,Z682,Z682⟩,⟨(R u106 Z1753 106),Z5547,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2664,Z6484,Z2664,Z2664⟩,⟨Z3418,(R Z7395 u118 118),Z3418,Z3418⟩⟩,⟨⟨Z924,Z4881,Z924,Z924⟩,⟨(R Z1998 u40 40),Z5750,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u49 Z2920 49),Z6607,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3635,(R (R Z7641 u94 94) u118 118),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3866,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u82 Z1328 82),(R Z5208 u84 84),(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨Z2319,(R Z6100 u70 70),Z2319,Z2319⟩,⟨(R Z3122 u108 108),(R (R Z6980 u70 70) u118 118),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z502,Z4375,Z502,Z502⟩,⟨Z1503,(R Z5303 u84 84),Z1503,Z1503⟩,⟨(R u49 Z2522 49),(R Z6318 u85 85),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3260 127),(R Z7125 u94 94),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),(R Z4781 u84 84),(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨Z1800,Z5588,Z1800,Z1800⟩,⟨(R Z2699 u84 84),(R (R Z6514 u94 94) u108 108),(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3500,(R (R Z7441 u85 85) u94 94),Z3500,Z3500⟩⟩,⟨⟨(R (R Z992 u18 18) u24 24),(R Z5061 u84 84),(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨(R u104 (R u102 Z2070 102) 104),Z5785,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨Z2961,Z6663,Z2961,Z2961⟩,⟨Z3680,Z7682,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3742,(R Z7709 u94 94),(R u65 Z25 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5110,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u106 Z2167 106),Z5869,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u106 Z3008 106),(R Z6696 u118 118),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u15 Z317 15),Z4008,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1390,(R Z5232 u84 84),Z1390,Z1390⟩,⟨(R (R Z2370 u38 38) u42 42),Z6148,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3177,(R (R Z7028 u70 70) u108 108),Z3177,Z3177⟩⟩,⟨⟨(R u12 (R u4 Z574 4) 12),Z4568,(R u12 (R u4 Z574 4) 12),(R u12 (R u4 Z574 4) 12)⟩,⟨Z1606,Z5458,Z1606,Z1606⟩,⟨(R u113 Z2570 113),(R Z6408 u94 94),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3297 127),Z7169,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4821,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1847,Z5664,Z1847,Z1847⟩,⟨(R u63 Z2815 63),Z6547,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3560,Z7575,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3774,(R Z7746 u118 118),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1273,Z5143,Z1273,Z1273⟩,⟨Z2189,(R (R Z6043 u70 70) u85 85),Z2189,Z2189⟩,⟨(R u127 Z3056 127),(R Z6893 u70 70),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z406,(R Z4201 u84 84),Z406,Z406⟩,⟨(R u12 Z1408 12),(R Z5255 u84 84),(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨(R u102 Z2389 102),Z6246,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3215,(R Z7072 u85 85),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z646 79),Z4708,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5521,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2624 113),(R Z6452 u94 94),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3359,(R (R Z7348 u94 94) u108 108),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z793 79),Z4854,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u102 Z1907 102),Z5726,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6579,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3603,(R Z7626 u108 108),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u12 (R u4 Z149 4) 12),Z3832,(R (R Z7846 u108 108) u118 118),(R u12 (R u4 Z149 4) 12)⟩,⟨Z1307,Z5178,Z1307,Z1307⟩,⟨(R u12 Z2249 12),(R Z6080 u70 70),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3097,(R (R Z6945 u70 70) u85 85),Z3097,Z3097⟩⟩,⟨⟨(R u65 Z449 65),(R Z4243 u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1447,(R Z5275 u84 84),Z1447,Z1447⟩,⟨(R Z2475 u40 40),(R Z6298 u85 85),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3248 127),Z7109,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z690,Z4765,Z690,Z690⟩,⟨Z1770,Z5561,Z1770,Z1770⟩,⟨Z2668,Z6491,Z2668,Z2668⟩,⟨Z3451,(R (R Z7418 u85 85) u108 108),Z3451,Z3451⟩⟩,⟨⟨Z941,Z4894,Z941,Z941⟩,⟨(R u104 Z2009 104),Z5763,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u49 Z2929 49),Z6615,(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3642,Z7648,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3875,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1337 u94 94),(R Z5212 u84 84),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2329,(R Z6112 u85 85),Z2329,Z2329⟩,⟨(R u63 Z3127 63),(R (R Z6988 u70 70) u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z506 u76 76),Z4428,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1510,(R Z5307 u84 84),Z1510,Z1510⟩,⟨(R u113 Z2527 113),(R (R Z6330 u85 85) u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3265 63),Z7129,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4800,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1814,Z5604,Z1814,Z1814⟩,⟨(R u49 Z2707 49),(R Z6520 u94 94),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3506,(R Z7449 u85 85),Z3506,Z3506⟩⟩,⟨⟨Z1129,(R Z5067 u84 84),Z1129,Z1129⟩,⟨(R u104 Z2076 104),Z5823,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2976,Z6672,Z2976,Z2976⟩,⟨Z3688,Z7686,Z3688,Z3688⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3719,(R Z7693 u94 94),(R u1 Z7 1)⟩,⟨(R Z1153 u24 24),(R Z5072 u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2099,Z5833,Z2099,Z2099⟩,⟨(R Z2989 u42 42),(R Z6680 u108 108),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z258,Z3882,Z258,Z258⟩,⟨Z1364,(R Z5219 u84 84),Z1364,Z1364⟩,⟨Z2342,(R Z6125 u94 94),Z2342,Z2342⟩,⟨(R u63 Z3140 63),(R Z6993 u70 70),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z4492,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R Z1521 u22 22),(R Z5312 u84 84),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u113 Z2534 113),(R Z6338 u85 85),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3270 63),Z7136,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4808,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1821,Z5615,Z1821,Z1821⟩,⟨Z2755,(R (R Z6526 u94 94) u118 118),Z2755,Z2755⟩,⟨Z3521,(R (R Z7463 u85 85) u108 108),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z35,Z3759,(R (R (R Z7725 u94 94) u108 108) u118 118),Z35⟩,⟨Z1248,Z5115,Z1248,Z1248⟩,⟨(R u106 Z2172 106),Z5882,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u63 Z3023 63),(R Z6704 u118 118),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z340 79),Z4040,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1396,(R Z5237 u84 84),Z1396,Z1396⟩,⟨(R u102 Z2376 102),Z6156,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3188,(R Z7033 u70 70),Z3188,Z3188⟩⟩,⟨⟨(R u12 Z581 12),Z4636,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨Z1629,Z5484,Z1629,Z1629⟩,⟨Z2594,(R Z6430 u108 108),Z2594,Z2594⟩,⟨Z3320,(R Z7297 u85 85),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z761 15),Z4828,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1885,Z5701,Z1885,Z1885⟩,⟨(R u127 Z2837 127),Z6556,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3572,(R (R Z7583 u94 94) u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3813,(R Z7764 u118 118),(R u1 Z101 1)⟩,⟨(R Z1287 u81 81),Z5149,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2203,(R Z6056 u70 70),Z2203,Z2203⟩,⟨Z3071,(R Z6920 u70 70),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z420 1),(R Z4213 u84 84),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u12 Z1413 12),(R Z5262 u84 84),(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨(R u102 Z2394 102),Z6255,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R (R Z3228 u94 94) u118 118),Z7095,(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z658 79),Z4731,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1733 u38 38) u42 42),Z5532,(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u113 Z2636 113),Z6472,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3380,(R Z7357 u108 108),Z3380,Z3380⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4862,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z5740,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6588,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,⟨Z3616,(R Z7632 u118 118),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u12 (R u4 Z158 4) 12),Z3849,(R Z7852 u118 118),(R u12 (R u4 Z158 4) 12)⟩,⟨(R Z1314 u18 18),Z5185,(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨(R u12 Z2260 12),(R Z6090 u70 70),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3110,(R (R Z6969 u70 70) u118 118),Z3110,Z3110⟩⟩,⟨⟨(R u12 Z460 12),(R Z4251 u84 84),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1471,(R Z5290 u84 84),Z1471,Z1471⟩,⟨(R Z2503 u108 108),(R (R Z6306 u85 85) u94 94),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3253 127),(R Z7116 u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z697,(R Z4771 u84 84),Z697,Z697⟩,⟨Z1787,Z5577,Z1787,Z1787⟩,⟨Z2687,(R Z6496 u94 94),Z2687,Z2687⟩,⟨Z3460,(R Z7430 u85 85),Z3460,Z3460⟩⟩,⟨⟨(R (R Z966 u81 81) u84 84),Z4900,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z5776,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u113 Z2946 113),(R Z6624 u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3654,Z7663,Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3729,(R Z7697 u94 94),(R u1 Z15 1)⟩,⟨(R Z1181 u85 85),Z5096,(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨(R Z2108 u42 42),Z5857,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u106 Z2994 106),(R Z6686 u108 108),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3934,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1371,(R Z5223 u84 84),Z1371,Z1371⟩,⟨Z2347,Z6130,Z2347,Z2347⟩,⟨(R u127 Z3154 127),(R (R Z6999 u70 70) u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4524,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5431,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2542 49),(R Z6346 u85 85),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3274 63),(R Z7150 u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4812,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u4 Z1828 4),Z5652,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6531 u94 94),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3536,(R Z7467 u85 85),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3763,(R Z7729 u94 94),(R u1 Z40 1)⟩,⟨Z1259,Z5128,Z1259,Z1259⟩,⟨(R u106 Z2182 106),Z5942,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u63 Z3031 63),(R Z6711 u118 118),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z349,Z4168,Z349,Z349⟩,⟨(R u12 Z1400 12),(R Z5245 u84 84),(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨(R u106 Z2380 106),(R Z6162 u118 118),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3195,Z7055,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z619 15),Z4684,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u88 Z1650 88),Z5505,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2598 49),Z6438,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3324,(R Z7332 u94 94),Z3324,Z3324⟩⟩,⟨⟨(R u15 (R u12 Z765 12) 15),Z4838,(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨(R Z1894 u38 38),Z5709,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2850 127),(R Z6562 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3579,(R Z7587 u94 94),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3820,(R Z7787 u108 108),(R u65 Z127 65)⟩,⟨Z1292,Z5154,Z1292,Z1292⟩,⟨(R Z2236 u108 108),(R Z6062 u70 70),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3086,(R Z6928 u70 70),Z3086,Z3086⟩⟩,⟨⟨Z429,(R Z4229 u84 84),Z429,Z429⟩,⟨Z1427,(R Z5266 u84 84),Z1427,Z1427⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6276 u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3234 63),(R Z7102 u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z671,Z4754,Z671,Z671⟩,⟨(R (R Z1737 u38 38) u42 42),Z5541,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2654,Z6479,Z2654,Z2654⟩,⟨Z3412,(R Z7389 u108 108),Z3412,Z3412⟩⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u84 84),Z4866,(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R u82 (R Z914 u81 81) 82) u84 84)⟩,⟨Z1977,Z5747,Z1977,Z1977⟩,⟨Z2912,(R Z6596 u118 118),Z2912,Z2912⟩,⟨Z3620,(R (R Z7638 u94 94) u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 Z164 4),Z3861,(R u4 Z164 4),(R u4 Z164 4)⟩,⟨(R u82 Z1322 82),Z5190,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2295,(R (R Z6096 u70 70) u118 118),Z2295,Z2295⟩,⟨Z3119,(R (R Z6977 u70 70) u108 108),Z3119,Z3119⟩⟩,⟨⟨Z491,Z4348,Z491,Z491⟩,⟨(R Z1496 u94 94),(R Z5300 u84 84),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2514 49),(R Z6312 u85 85),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3257 127),(R Z7120 u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z719 u70 70),(R Z4778 u84 84),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1796,Z5584,Z1796,Z1796⟩,⟨(R Z2696 u84 84),(R Z6504 u94 94),(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3465,(R (R Z7436 u85 85) u94 94),Z3465,Z3465⟩⟩,⟨⟨Z979,(R Z5058 u84 84),Z979,Z979⟩,⟨(R u104 (R u102 Z2067 102) 104),Z5782,(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨(R u113 Z2955 113),(R Z6656 u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3666,(R Z7679 u108 108),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3738,(R Z7704 u94 94),(R u65 Z21 65)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z5104,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R u106 Z2115 106),Z5864,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3004,Z6691,Z3004,Z3004⟩⟩,⟨⟨(R u15 Z309 15),Z3995,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1387,(R Z5229 u84 84),Z1387,Z1387⟩,⟨Z2358,Z6136,Z2358,Z2358⟩,⟨(R u127 Z3165 127),(R Z7013 u70 70),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4544,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5444,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2547 49),(R Z6405 u94 94),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3294 127),(R (R Z7165 u108 108) u118 118),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4816,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u4 Z1838 4),Z5660,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u63 Z2808 63),Z6539,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3553,(R (R Z7488 u85 85) u118 118),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3769,(R Z7736 u108 108),(R u65 Z70 65)⟩,⟨Z1265,Z5137,Z1265,Z1265⟩,⟨(R (R u106 Z2186 106) u108 108),(R Z6038 u70 70),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u127 Z3049 127),(R Z6889 u70 70),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4188,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1405,(R Z5250 u84 84),Z1405,Z1405⟩,⟨(R u106 Z2386 106),(R Z6234 u85 85),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3200,(R Z7066 u118 118),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z631 15),Z4696,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5518,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2621 113),Z6448,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3328,Z7342,Z3328,Z3328⟩⟩,⟨⟨(R u79 Z786 79),Z4849,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z1901 102),Z5714,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2860,Z6567,Z2860,Z2860⟩,⟨Z3595,(R Z7595 u118 118),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3829,(R Z7809 u108 108),(R Z139 u68 68)⟩,⟨Z1300,Z5167,Z1300,Z1300⟩,⟨Z2241,(R Z6071 u70 70),Z2241,Z2241⟩,⟨Z3094,(R (R Z6938 u70 70) u85 85),Z3094,Z3094⟩⟩,⟨⟨(R u65 Z441 65),(R Z4239 u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5272 u84 84),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6288 u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3241 63),Z7106,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z685,Z4760,Z685,Z685⟩,⟨(R u106 (R u102 Z1755 102) 106),Z5549,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨Z2665,(R Z6486 u118 118),Z2665,Z2665⟩,⟨Z3420,Z7396,Z3420,Z3420⟩⟩,⟨⟨Z935,Z4890,Z935,Z935⟩,⟨(R Z2001 u40 40),Z5751,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u49 Z2921 49),Z6608,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3637,(R Z7642 u94 94),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3868,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u82 Z1329 82),(R Z5209 u84 84),(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨Z2321,Z6106,Z2321,Z2321⟩,⟨(R Z3123 u108 108),(R (R Z6982 u70 70) u94 94),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u106 Z503 106),Z4380,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1504,(R Z5304 u84 84),Z1504,Z1504⟩,⟨(R u49 Z2524 49),(R Z6319 u85 85),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3261 127),(R (R Z7126 u94 94) u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),(R Z4782 u84 84),(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨Z1808,Z5596,Z1808,Z1808⟩,⟨Z2700,(R (R Z6516 u94 94) u108 108),Z2700,Z2700⟩,⟨Z3501,(R (R Z7443 u85 85) u94 94),Z3501,Z3501⟩⟩,⟨⟨Z1038,(R Z5062 u84 84),Z1038,Z1038⟩,⟨(R u104 (R u102 Z2071 102) 104),Z5786,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨Z2965,Z6664,Z2965,Z2965⟩,⟨Z3682,(R Z7683 u118 118),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3745,(R Z7711 u94 94),(R u65 Z27 65)⟩,⟨Z1235,Z5111,Z1235,Z1235⟩,⟨(R u106 Z2168 106),Z5870,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u106 Z3010 106),Z6699,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u15 Z318 15),Z4012,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1392,(R Z5233 u84 84),Z1392,Z1392⟩,⟨(R Z2372 u38 38),(R Z6150 u108 108),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3182,(R (R (R Z7029 u70 70) u108 108) u118 118),Z3182,Z3182⟩⟩,⟨⟨(R u12 (R u4 Z576 4) 12),Z4576,(R u12 (R u4 Z576 4) 12),(R u12 (R u4 Z576 4) 12)⟩,⟨Z1618,Z5462,Z1618,Z1618⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6410,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨(R u127 Z3300 127),(R Z7170 u118 118),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4822,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 Z1850 104),Z5668,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u63 Z2824 63),Z6548,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3561,Z7577,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3793,(R Z7757 u118 118),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1282 u81 81),Z5144,(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z2191,(R (R Z6044 u70 70) u85 85),Z2191,Z2191⟩,⟨(R u127 Z3057 127),(R (R Z6896 u70 70) u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4203 u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1409,(R Z5256 u84 84),Z1409,Z1409⟩,⟨Z2390,Z6248,Z2390,Z2390⟩,⟨(R Z3224 u118 118),(R Z7074 u85 85),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z647 79),Z4712,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5522,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2632 113),Z6454,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3372,(R Z7349 u94 94),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z794 79),Z4855,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1911,Z5727,Z1911,Z1911⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6582 u108 108),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3604,Z7627,Z3604,Z3604⟩⟩⟩,⟨⟨⟨(R u12 (R u4 Z152 4) 12),Z3842,(R (R Z7848 u108 108) u118 118),(R u12 (R u4 Z152 4) 12)⟩,⟨(R Z1309 u18 18),Z5179,(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨Z2250,(R (R Z6082 u70 70) u108 108),Z2250,Z2250⟩,⟨Z3099,(R (R Z6960 u70 70) u94 94),Z3099,Z3099⟩⟩,⟨⟨(R u65 Z450 65),(R Z4244 u84 84),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1452,(R Z5276 u84 84),Z1452,Z1452⟩,⟨(R Z2476 u40 40),(R Z6300 u85 85),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u127 Z3249 127),Z7110,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z691,Z4766,Z691,Z691⟩,⟨Z1774,Z5564,Z1774,Z1774⟩,⟨Z2670,Z6492,Z2670,Z2670⟩,⟨Z3452,(R Z7422 u85 85),Z3452,Z3452⟩⟩,⟨⟨Z960,Z4895,Z960,Z960⟩,⟨(R u104 Z2010 104),Z5764,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u49 Z2930 49),Z6616,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3644,Z7649,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3878,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1341,(R Z5214 u84 84),Z1341,Z1341⟩,⟨Z2331,Z6118,Z2331,Z2331⟩,⟨(R u63 Z3128 63),(R (R Z6989 u70 70) u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z512,Z4432,Z512,Z512⟩,⟨Z1512,(R Z5308 u84 84),Z1512,Z1512⟩,⟨(R u113 Z2528 113),(R (R Z6332 u85 85) u108 108),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3266 63),(R Z7132 u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z738 15),Z4801,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1815,Z5605,Z1815,Z1815⟩,⟨(R u49 Z2719 49),(R Z6521 u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3510,(R (R Z7451 u85 85) u118 118),Z3510,Z3510⟩⟩,⟨⟨Z1141,(R Z5068 u84 84),Z1141,Z1141⟩,⟨(R u104 Z2081 104),Z5824,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨Z2978,(R Z6674 u108 108),Z2978,Z2978⟩,⟨Z3697,(R Z7687 u118 118),Z3697,Z3697⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29822 ok29822)
