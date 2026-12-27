import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s42035 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178765) (lf 1098953083654209544) (lf 57349)) (node (lf 51131384569869) (lf 98966985670700) (lf 51131384569869) (lf 51131384569869)) (node (lf 15772278987) (lf 9298086838244058185752) (lf 15772278987) (lf 15772278987)) (node (lf 7047274567) (lf 747672311309844488) (lf 7047274567) (lf 7047274567))) (node (node (lf 1677795333) (lf 3506487) (lf 9003074034455920082956) (lf 1677795333)) (node (lf 7046750217) (lf 1116999922052169780) (lf 7046750217) (lf 7046750217)) (node (lf 133605361377491) (lf 9150566931048665137180) (lf 133605361377491) (lf 133605361377491)) (node (lf 16175177957) (lf 1004411578487455764) (lf 16175177957) (lf 16175177957))) (node (node (lf 7600842263877932630150) (lf 3514795) (lf 8117369126630537445418) (lf 7600842263877932630150)) (node (lf 1482805) (lf 1135024766928781398) (lf 1482805) (lf 1482805)) (node (lf 66526426767385) (lf 9297969756748374245422) (lf 66526426767385) (lf 66526426767385)) (node (lf 13724936103172250681444) (lf 120952655151164) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 3691192343) (lf 878301992559493136) (lf 1044956066809086012) (lf 3691192343)) (node (lf 68723570745373) (lf 8265123208911926280208) (lf 68723570745373) (lf 68723570745373)) (node (lf 1826911) (lf 9298140900131284402234) (lf 1826911) (lf 1826911)) (node (lf 16846315707) (lf 1062970465587028060) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1335431) (lf 3375385) (lf 8117513223126915891208) (lf 1335431)) (node (lf 270351) (lf 123156241842220) (lf 270351) (lf 270351)) (node (lf 1941701) (lf 783712100156801052) (lf 1941701) (lf 1941701)) (node (lf 7047274569) (lf 1004418174752014344) (lf 7047274569) (lf 7047274569))) (node (node (lf 2885787659) (lf 3342661) (lf 882786895388966932) (lf 2885787659)) (node (lf 1053937981793255562) (lf 1116999922186387510) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 16443449541) (lf 98960878764076) (lf 16443449541) (lf 16443449541)) (node (lf 16040943823) (lf 882796792805621798) (lf 16040943823) (lf 16040943823))) (node (node (lf 1187977) (lf 3408241) (lf 9002956957358282653738) (lf 1187977)) (node (lf 134152566751380) (lf 5756068777307456864272) (lf 134152566751380) (lf 134152566751380)) (node (lf 51133398278219) (lf 7896026217641687826484) (lf 51133398278219) (lf 51133398278219)) (node (lf 2023543) (lf 990899676537126980) (lf 2023543) (lf 2023543))) (node (node (lf 13745439023113) (lf 89620398571544) (lf 9002983993249698086980) (lf 13745439023113)) (node (lf 1728707) (lf 9150287705672744402968) (lf 1728707) (lf 1728707)) (node (lf 12987084341976450695200) (lf 1080983764853276744) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 114852675792889672658419772) (lf 7453115184498247565320) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 172037) (lf 3490079) (lf 7231871351402665394188) (lf 172037)) (node (lf 122056126677134) (lf 95668450951214) (lf 122056126677134) (lf 122056126677134)) (node (lf 13893198023) (lf 7600869292068403839004) (lf 13893198023) (lf 13893198023)) (node (lf 136355549880548) (lf 801717705861644300) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 15944059559947) (lf 3457359) (lf 9002902902068126203924) (lf 15944059559947)) (node (lf 11142112669538808283150) (lf 1116999922454822970) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 48934106587159) (lf 1080966172666970156) (lf 48934106587159) (lf 48934106587159)) (node (lf 16175194349) (lf 1004400584847409194) (lf 16175194349) (lf 16175194349))) (node (node (lf 14161436819) (lf 3449251) (lf 8560181060790966075442) (lf 14161436819)) (node (lf 2039991) (lf 8043483056850111528976) (lf 2039991) (lf 2039991)) (node (lf 9224371956933029609626) (lf 8855364995867386429492) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9150697582724241866934) (lf 1044957722384859206) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14563877015) (lf 1008913529116033048) (lf 8560280157574954451026) (lf 14563877015)) (node (lf 98530627489893313900199942) (lf 8264925054926368129048) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1876131) (lf 9150666037728258162766) (lf 1876131) (lf 1876131)) (node (lf 1056879) (lf 6272640657369000624136) (lf 1056879) (lf 1056879)))) (node (node (node (lf 4764917767) (lf 3408175) (lf 990868890009960460) (lf 4764917767)) (node (lf 1368103) (lf 819754099167117364) (lf 1368103) (lf 1368103)) (node (lf 1843345) (lf 1008892084880998428) (lf 1843345) (lf 1843345)) (node (lf 15772246187) (lf 1044912086343999500) (lf 15772246187) (lf 15772246187))) (node (node (lf 1171471) (lf 3359067) (lf 882796790993616934) (lf 1171471)) (node (lf 1974417) (lf 963883583041880142) (lf 1974417) (lf 1974417)) (node (lf 135804116164759) (lf 1117010363385823276) (lf 135804116164759) (lf 135804116164759)) (node (lf 111830139851395719213236274) (lf 1004413779524010034) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10268876947) (lf 3441023) (lf 1062957271447273532) (lf 10268876947)) (node (lf 138001260109979) (lf 810727102596153360) (lf 138001260109979) (lf 138001260109979)) (node (lf 1810651) (lf 9298276004821570879540) (lf 1810651) (lf 1810651)) (node (lf 136905641238745) (lf 1004421478253002834) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 14698127515) (lf 878304192388087836) (lf 14698127515) (lf 14698127515)) (node (lf 57729259986953) (lf 837753098406936600) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852630117) (lf 9298240000213807661152) (lf 7852630117) (lf 7852630117)) (node (lf 8658067577) (lf 801715504489578504) (lf 8658067577) (lf 8658067577))))) (node (node (node (node (lf 90119) (lf 3326221) (lf 8560172030501967134728) (lf 90119)) (node (lf 85837127663781805736280076) (lf 107214597963820) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8634058124478159274122) (lf 9150548914451132366872) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577798375) (lf 801715506838388744) (lf 16577798375) (lf 16577798375))) (node (node (lf 4899151881) (lf 3440955) (lf 7969741118750436147220) (lf 4899151881)) (node (lf 32438747504683) (lf 837769597188259894) (lf 32438747504683) (lf 32438747504683)) (node (lf 14564352197) (lf 9150666010240467468316) (lf 14564352197) (lf 14564352197)) (node (lf 1957999) (lf 1004418175557320724) (lf 1957999) (lf 1957999))) (node (node (lf 10035172900632860393480) (lf 3309923) (lf 891806189405831210) (lf 10035172900632860393480)) (node (lf 3557187605) (lf 1117012567442522202) (lf 3557187605) (lf 3557187605)) (node (lf 15101272279) (lf 1080959575597318190) (lf 15101272279) (lf 15101272279)) (node (lf 13724936103172250566708) (lf 129749620613180) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 5838921751) (lf 107212047974416) (lf 1099005860212703292) (lf 5838921751)) (node (lf 11658900734476825231388) (lf 9298275985030361579536) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 778319) (lf 963883575726948424) (lf 778319) (lf 778319)) (node (lf 9298289549712696230074) (lf 1062977062656868447) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 1597579) (lf 3490073) (lf 9002983960264349253640) (lf 1597579)) (node (lf 221199) (lf 131954482479148) (lf 221199) (lf 221199)) (node (lf 1941645) (lf 85766739165212) (lf 1941645) (lf 1941645)) (node (lf 66528037642313) (lf 1044909887320743944) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 5033385995) (lf 3260743) (lf 972858889278554132) (lf 5033385995)) (node (lf 3020251149) (lf 107214866546746) (lf 3020251149) (lf 3020251149)) (node (lf 14832672917) (lf 1008905279020367916) (lf 14832672917) (lf 14832672917)) (node (lf 16040714415) (lf 1004413778718703654) (lf 16040714415) (lf 16040714415))) (node (node (lf 5570224147) (lf 3506545) (lf 9003001993354556440618) (lf 5570224147)) (node (lf 11437512784544503578646) (lf 6862873421732043227152) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 50033349713947) (lf 837768491569725492) (lf 50033349713947) (lf 50033349713947)) (node (lf 7986896951) (lf 1062957271447494724) (lf 7986896951) (lf 7986896951))) (node (node (lf 48929945329673) (lf 810737553325326360) (lf 9003056050843736145988) (lf 48929945329673)) (node (lf 11953940559313576148996) (lf 819738698689380376) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 843877) (lf 1117015860944044104) (lf 843877) (lf 843877)) (node (lf 114852675792886373586534460) (lf 8559919828922833928200) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 10000343173) (lf 3260709) (lf 765688906493804556) (lf 10000343173)) (node (lf 2214797329) (lf 963865988708352046) (lf 2214797329) (lf 2214797329)) (node (lf 13893165199) (lf 8855247889082935050268) (lf 13893165199) (lf 13893165199)) (node (lf 7449960523) (lf 882782499154460684) (lf 7449960523) (lf 7449960523))) (node (node (lf 80999653353768227677749252) (lf 3195219) (lf 8560280123490093989908) (lf 80999653353768227677749252)) (node (lf 11745452199) (lf 113262784528456) (lf 11745452199) (lf 11745452199)) (node (lf 47834326425623) (lf 123151745351724) (lf 47834326425623) (lf 47834326425623)) (node (lf 16175177961) (lf 1004413778987139114) (lf 16175177961) (lf 16175177961))) (node (node (lf 29138736029715) (lf 3187075) (lf 8560262125584258891826) (lf 29138736029715)) (node (lf 16711590041) (lf 819734300642869264) (lf 16711590041) (lf 16711590041)) (node (lf 53332555816989) (lf 8855401024664405458996) (lf 53332555816989) (lf 53332555816989)) (node (lf 66528306077785) (lf 1099000917913403462) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14563877001) (lf 1116999920173121560) (lf 8707908156658962727000) (lf 14563877001)) (node (lf 127008023109831) (lf 7600869289869380583448) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892515) (lf 8855446079352376918102) (lf 1892515) (lf 1892515)) (node (lf 1007711) (lf 7305658325498614562824) (lf 1007711) (lf 1007711)))) (node (node (node (lf 10134560903) (lf 3522863) (lf 7305793435686459179020) (lf 10134560903)) (node (lf 6912663591) (lf 98966985834548) (lf 6912663591) (lf 6912663591)) (node (lf 1728595) (lf 7896134290838605381660) (lf 1728595) (lf 1728595)) (node (lf 68727060930661) (lf 1098955282677751820) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 5301739535) (lf 3539291) (lf 1062940778772791334) (lf 5301739535)) (node (lf 32439150206995) (lf 1080977173353726030) (lf 32439150206995) (lf 32439150206995)) (node (lf 9076798002144061472918) (lf 1117012562409111596) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16443662515) (lf 1044932977064927282) (lf 16443662515) (lf 16443662515))) (node (node (lf 99516339658901) (lf 95668450910254) (lf 1044943972181000252) (lf 99516339658901)) (node (lf 137451504287898) (lf 8264952072126085890064) (lf 137451504287898) (lf 137451504287898)) (node (lf 14832853149) (lf 1135007169977581622) (lf 14832853149) (lf 14832853149)) (node (lf 1121531563521933528) (lf 1044957723190165586) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 14698111115) (lf 963877533110681628) (lf 14698111115) (lf 14698111115)) (node (lf 57730333745161) (lf 9150422813661565763608) (lf 57730333745161) (lf 57730333745161)) (node (lf 958565) (lf 122605479125012) (lf 958565) (lf 958565)) (node (lf 8658034785) (lf 8117369107938839773192) (lf 8658034785) (lf 8658034785))))) (node (node (node (node (lf 9518817189505810874372) (lf 3457297) (lf 7748524298456525225992) (lf 9518817189505810874372)) (node (lf 121506572181645) (lf 4832387116) (lf 121506572181645) (lf 121506572181645)) (node (lf 1663117) (lf 9150566928849641881624) (lf 1663117) (lf 1663117)) (node (lf 16040911015) (lf 122604673794056) (lf 16040911015) (lf 16040911015))) (node (node (lf 684626317392527492) (lf 3326269) (lf 8117333085738890510356) (lf 684626317392527492)) (node (lf 58827831894059) (lf 927848737836482614) (lf 58827831894059) (lf 58827831894059)) (node (lf 16443482323) (lf 95662343831596) (lf 16443482323) (lf 16443482323)) (node (lf 7584210991) (lf 1044916484390510612) (lf 7584210991) (lf 7584210991))) (node (node (lf 1224996691971768328) (lf 3506539) (lf 1062942977796046890) (lf 1224996691971768328)) (node (lf 7852236853) (lf 1117015865977405536) (lf 7852236853) (lf 7852236853)) (node (lf 123709622509721) (lf 8855364992568851546158) (lf 123709622509721) (lf 123709622509721)) (node (lf 16980582645) (lf 891820484734795844) (lf 16980582645) (lf 16980582645))) (node (node (lf 14429659287) (lf 1008913528579162128) (lf 7969885260326791331908) (lf 14429659287)) (node (lf 1597507) (lf 6715317487938654404632) (lf 1597507) (lf 1597507)) (node (lf 1827023) (lf 1117005965339246664) (lf 1827023) (lf 1827023)) (node (lf 70926889558125) (lf 1099008059235991647) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 1089541) (lf 3440925) (lf 9003074032256896827400) (lf 1089541)) (node (lf 778255) (lf 138549404860460) (lf 778255) (lf 778255)) (node (lf 15906611341) (lf 1008892084880769052) (lf 15906611341) (lf 15906611341)) (node (lf 108807751488355205487820872) (lf 1098953083654496264) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 11476770955) (lf 3162443) (lf 1098959680723976212) (lf 11476770955)) (node (lf 59926403964941) (lf 963877535123947578) (lf 59926403964941) (lf 59926403964941)) (node (lf 990910679371776148) (lf 100060390408236) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 70926084186217) (lf 1004421475300212774) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10134659219) (lf 3228021) (lf 990889780730888242) (lf 10134659219)) (node (lf 16577388723) (lf 8043465042451602014224) (lf 16577388723) (lf 16577388723)) (node (lf 138003542139091) (lf 963869282075738164) (lf 138003542139091) (lf 138003542139091)) (node (lf 16712130791) (lf 909835982755938374) (lf 16712130791) (lf 16712130791))) (node (node (lf 10330573011789929414664) (lf 837759151089598488) (lf 8560262136579375169606) (lf 10330573011789929414664)) (node (lf 1613957) (lf 981868287690637336) (lf 1613957) (lf 1613957)) (node (lf 942183) (lf 1135043453861691464) (lf 942183) (lf 942183)) (node (lf 139104664527069) (lf 666607515668217864) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 13221666949) (lf 3424553) (lf 8707628891700623392780) (lf 13221666949)) (node (lf 1400995) (lf 1008901984982138926) (lf 1400995) (lf 1400995)) (node (lf 8781650092016033906830) (lf 837755297430192156) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040960235) (lf 909804096918732812) (lf 16040960235) (lf 16040960235))) (node (node (lf 9887652997285959254020) (lf 3359063) (lf 9003074038853966594068) (lf 9887652997285959254020)) (node (lf 16040452263) (lf 123156241842248) (lf 16040452263) (lf 16040452263)) (node (lf 103367511432038939215052822) (lf 963883575726948396) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8255348851) (lf 1044957720505810986) (lf 8255348851) (lf 8255348851))) (node (node (lf 29138736029701) (lf 3416479) (lf 8707908135768241799218) (lf 29138736029701)) (node (lf 33539064487979) (lf 981863889644126224) (lf 33539064487979) (lf 33539064487979)) (node (lf 1567305453124927516) (lf 8855419039062914973748) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 13872528070710259515480) (lf 1004421477716131914) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 3959660571) (lf 107212853051420) (lf 9003074085033454960744) (lf 3959660571)) (node (lf 1035941177349128326) (lf 8855247886883911794712) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1990851) (lf 9298276023513268551766) (lf 1990851) (lf 1990851)) (node (lf 115457138689183988937637950) (lf 8707610875103090622472) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 13355835527) (lf 3309875) (lf 7969885229540465754124) (lf 13355835527)) (node (lf 127005875298439) (lf 963877534721294388) (lf 127005875298439) (lf 127005875298439)) (node (lf 12470404365078690807826) (lf 9298086840443081441308) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 13429734148749317144620) (lf 1004396185324437524) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 9731956875) (lf 3293533) (lf 8560181054193896308774) (lf 9731956875)) (node (lf 11289920813158069854226) (lf 981902372551442499) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 66526963769431) (lf 1135030259721961516) (lf 66526963769431) (lf 66526963769431)) (node (lf 16846315699) (lf 1099000916571226162) (lf 16846315699) (lf 16846315699))) (node (node (lf 99516339626117) (lf 878287698908119056) (lf 1098989367538040892) (lf 99516339626117)) (node (lf 33539064504349) (lf 819734301850910736) (lf 33539064504349) (lf 33539064504349)) (node (lf 15101304989) (lf 9150666024534118629430) (lf 15101304989) (lf 15101304989)) (node (lf 8389615675) (lf 1004423677678944344) (lf 8389615675) (lf 8389615675))) (node (node (lf 51129237069845) (lf 1080953531236483100) (lf 51129237069845) (lf 51129237069845)) (node (lf 58829979639883) (lf 1008889885857742872) (lf 58829979639883) (lf 58829979639883)) (node (lf 15638241477) (lf 122608834625599) (lf 15638241477) (lf 15638241477)) (node (lf 3219847) (lf 882780298319200264) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1335429) (lf 3227925) (lf 8707754990291166740488) (lf 1335429)) (node (lf 120956816408716) (lf 117658683621420) (lf 120956816408716) (lf 120956816408716)) (node (lf 15906611403) (lf 9298167903037351002136) (lf 15906611403) (lf 15906611403)) (node (lf 9076870068535266164902) (lf 1004411577682149384) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 83572548509830) (lf 3195205) (lf 7305712375291212873748) (lf 83572548509830)) (node (lf 102816082649227) (lf 1008906383028650038) (lf 102816082649227) (lf 102816082649227)) (node (lf 16443400341) (lf 1080959575597105196) (lf 16443400341) (lf 16443400341)) (node (lf 16175194347) (lf 1099000914557960212) (lf 16175194347) (lf 16175194347))) (node (node (lf 1187983) (lf 3309933) (lf 8707746001783609655338) (lf 1187983)) (node (lf 12148170901) (lf 1117024662070427760) (lf 12148170901) (lf 12148170901)) (node (lf 16711884953) (lf 8855446057362144362542) (lf 16711884953) (lf 16711884953)) (node (lf 16980549861) (lf 945863680263340100) (lf 16980549861) (lf 16980549861))) (node (node (lf 14429642887) (lf 1134996725959720976) (lf 9002902928456405270596) (lf 14429642887)) (node (lf 680003) (lf 7895909108658213191704) (lf 680003) (lf 680003)) (node (lf 70925010313249) (lf 1080981565829988424) (lf 70925010313249) (lf 70925010313249)) (node (lf 68727329366077) (lf 6272523563778688778248) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 4630585349) (lf 3359007) (lf 8707529812508821061644) (lf 4630585349)) (node (lf 1826971) (lf 819750800632234030) (lf 1826971) (lf 1826971)) (node (lf 43435743043599) (lf 7895990175650529263644) (lf 43435743043599) (lf 43435743043599)) (node (lf 1117024664621465828) (lf 747674510333100044) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 13624369291) (lf 3293515) (lf 8560172037099036901396) (lf 13624369291)) (node (lf 59927477723149) (lf 1008913531397734458) (lf 59927477723149) (lf 59927477723149)) (node (lf 1098999269854576788) (lf 1116992771199516716) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 1657395039200723052) (lf 1062940778773078054) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 12013723795) (lf 3252619) (lf 7305793456577180106802) (lf 12013723795)) (node (lf 1499317) (lf 9297843639466133225488) (lf 1499317) (lf 1499317)) (node (lf 138003407790235) (lf 1116991671688036404) (lf 138003407790235) (lf 138003407790235)) (node (lf 16577880247) (lf 972886377539240006) (lf 16577880247) (lf 16577880247))) (node (node (lf 10268893333) (lf 927848735823216664) (lf 9003056051943247773766) (lf 10268893333)) (node (lf 56630687948871) (lf 1134990677302935576) (lf 56630687948871) (lf 56630687948871)) (node (lf 1892581) (lf 8265123242996786741326) (lf 1892581) (lf 1892581)) (node (lf 139105000063196) (lf 8117233999950018412552) (lf 139105000063196) (lf 139105000063196)))) (node (node (node (lf 2617319431) (lf 3244331) (lf 882782497342455820) (lf 2617319431)) (node (lf 827437) (lf 1116988376039227438) (lf 827437) (lf 827437)) (node (lf 16175079631) (lf 9297996768450533867548) (lf 16175079631) (lf 16175079631)) (node (lf 16040943819) (lf 972854491702034444) (lf 16040943819) (lf 16040943819))) (node (node (lf 10537246859) (lf 3539287) (lf 801731997163995174) (lf 10537246859)) (node (lf 1071952929991475342) (lf 136350381572168) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 119311441649815) (lf 1135020364117164076) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986896947) (lf 122607492366386) (lf 7986896947) (lf 7986896947))) (node (node (lf 10182836929063844724740) (lf 3539325) (lf 945863679390810172) (lf 10182836929063844724740)) (node (lf 94905178124558541550665754) (lf 1134986279256424464) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1567320846489067548) (lf 9150593965840568942644) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 136905775554777) (lf 1062960569982378058) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 6107389979) (lf 878300893853155356) (lf 6107389979) (lf 6107389979)) (node (lf 57729259987013) (lf 819738699897421848) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315726437) (lf 9150666044325327929434) (lf 7315726437) (lf 7315726437)) (node (lf 2023663) (lf 7305676339897124077576) (lf 2023663) (lf 2023663)))) (node (node (node (lf 7305658333200028598407) (lf 3359031) (lf 8707836057283482812428) (lf 7305658333200028598407)) (node (lf 1035927981061849222) (lf 1008913530995081268) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16309215443) (lf 9150548916650155622428) (lf 16309215443) (lf 16309215443)) (node (lf 139104396091627) (lf 122605479100436) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13892706443) (lf 3408225) (lf 8707908129171172032550) (lf 13892706443)) (node (lf 8929061901273753084066) (lf 1080981571400237142) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 66526426882073) (lf 6715425586424339398702) (lf 66526426882073) (lf 66526426882073)) (node (lf 68727597867123) (lf 122608834625596) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 6641530511650192507012) (lf 878297594512916496) (lf 990910671452045372) (lf 6641530511650192507012)) (node (lf 68723570860061) (lf 1116971880478736400) (lf 68723570860061) (lf 68723570860061)) (node (lf 2072797) (lf 1116994970222919738) (lf 2072797) (lf 2072797)) (node (lf 16980599019) (lf 1062972122102333528) (lf 16980599019) (lf 16980599019))) (node (node (lf 51129505521677) (lf 1134996726765027356) (lf 51129505521677) (lf 51129505521677)) (node (lf 12175328513094792527882) (lf 8043708241229526974488) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1099008067021611204) (lf 630578720997998600) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3318163) (lf 972852292208787464) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 90117) (lf 3244301) (lf 7305793433487435923464) (lf 90117)) (node (lf 85835946946058649289785356) (lf 98960543219756) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 13893197963) (lf 8043744270026546003992) (lf 13893197963) (lf 13893197963)) (node (lf 7047274535) (lf 1004393985495842824) (lf 7047274535) (lf 7047274535))) (node (node (lf 1677860873) (lf 3522871) (lf 6567788569145960087572) (lf 1677860873)) (node (lf 860169) (lf 1135006073083625524) (lf 860169) (lf 860169)) (node (lf 133605092909203) (lf 8855446047466539712540) (lf 133605092909203) (lf 133605092909203)) (node (lf 16980517101) (lf 909808494965243924) (lf 16980517101) (lf 16980517101))) (node (node (lf 1187857) (lf 3539297) (lf 8560090984400371990570) (lf 1187857)) (node (lf 4094074931) (lf 1008926174237950042) (lf 4094074931) (lf 4094074931)) (node (lf 12691900407449987498056) (lf 8264961095818015064110) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 13724936103172250681396) (lf 122610311200828) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 5838675991) (lf 837759150552727568) (lf 1062970465587003452) (lf 5838675991)) (node (lf 11658617006051033448476) (lf 9298140877041540218896) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 794719) (lf 9298167921729048674362) (lf 794719) (lf 794719)) (node (lf 16846250203) (lf 1062972122370768988) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 1597575) (lf 3408153) (lf 8560235080896750436360) (lf 1597575)) (node (lf 516129) (lf 123151745310764) (lf 516129) (lf 516129)) (node (lf 1613965) (lf 810733698323677212) (lf 1613965) (lf 1613965)) (node (lf 7584161893) (lf 972852292678778888) (lf 7584161893) (lf 7584161893))) (node (node (lf 5033271307) (lf 3162439) (lf 891794094777925652) (lf 5033271307)) (node (lf 1053944578863022218) (lf 1135007172595253302) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 14564237461) (lf 927840484519739436) (lf 14564237461) (lf 14564237461)) (node (lf 16040943791) (lf 1004410480183771174) (lf 16040943791) (lf 16040943791))) (node (node (lf 1204243) (lf 3441009) (lf 8560262121186212380714) (lf 1204243)) (node (lf 1499191) (lf 684626311150501904) (lf 1499191) (lf 1499191)) (node (lf 51133398278171) (lf 8264961099116549947444) (lf 51133398278171) (lf 51133398278171)) (node (lf 8121147495) (lf 1004423676336767044) (lf 8121147495) (lf 8121147495))) (node (node (lf 48929945346069) (lf 107212584615960) (lf 8560280149878373056580) (lf 48929945346069)) (node (lf 1613893) (lf 9297861658262689251352) (lf 1613893) (lf 1613893)) (node (lf 12987084341976450662432) (lf 1117012562409111624) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 114852675792889672658288700) (lf 7748263089678137262088) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 4630683653) (lf 3522847) (lf 7969741114352389636108) (lf 4630683653)) (node (lf 2214830105) (lf 107214061240366) (lf 2214830105) (lf 2214830105)) (node (lf 16040714443) (lf 7896017197248293535772) (lf 16040714443) (lf 16040714443)) (node (lf 1925227) (lf 1004400582834143244) (lf 1925227) (lf 1925227))) (node (node (lf 24740957888523) (lf 3490127) (lf 8117540251321749930004) (lf 24740957888523)) (node (lf 11142328850567594852390) (lf 1135009371618508858) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 65426915254343) (lf 113254932742188) (lf 65426915254343) (lf 65426915254343)) (node (lf 16175194345) (lf 122606955495466) (lf 16175194345) (lf 16175194345))) (node (node (lf 7748434236364146507923) (lf 3473785) (lf 9002902918560800620594) (lf 7748434236364146507923)) (node (lf 16711606425) (lf 8264843985735028801552) (lf 16711606425) (lf 16711606425)) (node (lf 9224371956382669815962) (lf 9150512901047276126260) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2039929) (lf 1062958370959122502) (lf 2039929) (lf 2039929))) (node (node (lf 10268876937) (lf 1080953530968047640) (lf 8560280160873489334360) (lf 10268876937)) (node (lf 98531217785703672605851654) (lf 8855220865286147522584) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925351) (lf 8265123247394833252438) (lf 1925351) (lf 1925351)) (node (lf 1056863) (lf 6567788562548890320904) (lf 1056863) (lf 1056863)))) (node (node (node (lf 4765048839) (lf 3440943) (lf 1044912086343712780) (lf 4765048839)) (node (lf 3691372583) (lf 878301994975412276) (lf 3691372583) (lf 3691372583)) (node (lf 1974417) (lf 1080949679992668188) (lf 1974417) (lf 1974417)) (node (lf 9224444023324234301610) (lf 1044957718492545036) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1140973579) (lf 3391835) (lf 972868784883204134) (lf 1140973579)) (node (lf 16107552912) (lf 981897981551394894) (lf 16107552912) (lf 16107552912)) (node (lf 9076798002144061571270) (lf 1135024762163740716) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577896691) (lf 1004418177570586674) (lf 16577896691) (lf 16577896691))) (node (node (lf 99516339626131) (lf 3506559) (lf 1098986069003108412) (lf 99516339626131)) (node (lf 138001260044443) (lf 7600869285471334072336) (lf 138001260044443) (lf 138001260044443)) (node (lf 16980353243) (lf 1008906378532159542) (lf 16980353243) (lf 16980353243)) (node (lf 16712114409) (lf 990907373118521426) (lf 16712114409) (lf 16712114409))) (node (node (lf 12550627475) (lf 89620667236380) (lf 12550627475) (lf 12550627475)) (node (lf 57730333745221) (lf 7600896311467144855576) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315693637) (lf 9298276029010826690656) (lf 7315693637) (lf 7315693637)) (node (lf 8658067569) (lf 7231925392399170682888) (lf 8658067569) (lf 8658067569))))) (node (node (node (node (lf 155655) (lf 3375377) (lf 8707745983091911983112) (lf 155655)) (node (lf 86322065875085) (lf 102265520603180) (lf 86322065875085) (lf 86322065875085)) (node (lf 1663173) (lf 9298122867041077215256) (lf 1663173) (lf 1663173)) (node (lf 15638257863) (lf 1004400582565707784) (lf 15638257863) (lf 15638257863))) (node (node (lf 79791760533807327459983364) (lf 3506491) (lf 8560036929110215540756) (lf 79791760533807327459983364)) (node (lf 32438613270539) (lf 878304194132918326) (lf 32438613270539) (lf 32438613270539)) (node (lf 16443449555) (lf 9298239962830412316700) (lf 16443449555) (lf 16443449555)) (node (lf 7584211051) (lf 1004421474092253204) (lf 7584211051) (lf 7584211051))) (node (node (lf 1224988445433233416) (lf 3342691) (lf 972870983906459690) (lf 1224988445433233416)) (node (lf 7852171315) (lf 1135026965952036954) (lf 7852171315) (lf 7852171315)) (node (lf 16711885015) (lf 1116988373153153070) (lf 16711885015) (lf 16711885015)) (node (lf 16712114419) (lf 129757338239036) (lf 16712114419) (lf 16712114419))) (node (node (lf 10268893331) (lf 927848735286345744) (lf 1099008059235991612) (lf 10268893331)) (node (lf 516155) (lf 702645107706527768) (lf 516155) (lf 516155)) (node (lf 1843423) (lf 981897974504865864) (lf 1843423) (lf 1843423)) (node (lf 2072701) (lf 1062977070374420584) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1335443) (lf 3522841) (lf 8560280116893024223240) (lf 1335443)) (node (lf 778267) (lf 136350381572140) (lf 778267) (lf 778267)) (node (lf 15906611397) (lf 927827290380140572) (lf 15906611397) (lf 15906611397)) (node (lf 8121098345) (lf 1044957718224109576) (lf 8121098345) (lf 8121098345))) (node (node (lf 5033517067) (lf 3375433) (lf 990873288056471572) (lf 5033517067)) (node (lf 7315234859) (lf 927843788759089210) (lf 7315234859) (lf 7315234859)) (node (lf 16443482261) (lf 1080962874132037676) (lf 16443482261) (lf 16443482261)) (node (lf 8855513644349823500462) (lf 945847187588923430) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3422773267) (lf 3539313) (lf 8707908131370195288106) (lf 3422773267)) (node (lf 11437512784544503480342) (lf 684626313029550096) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 104575551798932480008470554) (lf 9150422829054728552500) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 7986798647) (lf 1062972120760156228) (lf 7986798647) (lf 7986798647))) (node (node (lf 10330320810210796666888) (lf 878300893584719896) (lf 9003074065242245660740) (lf 10330320810210796666888)) (node (lf 11953940559313576148996) (lf 83567715909656) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 876645) (lf 1135030259721961544) (lf 876645) (lf 876645)) (node (lf 139105067245805) (lf 8707493781512778776584) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 13221568645) (lf 3309861) (lf 7969759128750899150860) (lf 13221568645)) (node (lf 6509830169) (lf 963877534318641198) (lf 6509830169) (lf 6509830169)) (node (lf 16040714383) (lf 9150395794262824747036) (lf 16040714383) (lf 16040714383)) (node (lf 8255266891) (lf 1004410478438940684) (lf 8255266891) (lf 8255266891))) (node (node (lf 9887580933094851559428) (lf 3227987) (lf 8707854076080038838292) (lf 9887580933094851559428)) (node (lf 11745452175) (lf 117658683621448) (lf 11745452175) (lf 11745452175)) (node (lf 103367511432038939215151174) (lf 131948912115756) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1974509) (lf 1004418177033715754) (lf 1974509) (lf 1974509))) (node (node (lf 29139004465171) (lf 3219847) (lf 9002983983354093436978) (lf 29139004465171)) (node (lf 2039961) (lf 837748699420786704) (lf 2039961) (lf 2039961)) (node (lf 68725718605853) (lf 9150548929844295155764) (lf 68725718605853) (lf 68725718605853)) (node (lf 70926621024345) (lf 945866978798223434) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 972861642219094152) (lf 1134990677303123992) (lf 9003056061838852423768) (lf 972861642219094152)) (node (lf 118211393151111) (lf 7896017195049270280216) (lf 118211393151111) (lf 118211393151111)) (node (lf 1990891) (lf 9150593984532266614870) (lf 1990891) (lf 1990891)) (node (lf 974959) (lf 7969741112153366380552) (lf 974959) (lf 974959)))) (node (node (node (lf 11208302727) (lf 3162419) (lf 7969876222341210996748) (lf 11208302727)) (node (lf 100617059360903) (lf 107214463893556) (lf 100617059360903) (lf 100617059360903)) (node (lf 63228026216531) (lf 8043708243428550230044) (lf 63228026216531) (lf 63228026216531)) (node (lf 68727060930605) (lf 1099000914021089292) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5301723147) (lf 3178845) (lf 1098969576328626214) (lf 5301723147)) (node (lf 63225878454323) (lf 1117005970372755534) (lf 63225878454323) (lf 63225878454323)) (node (lf 9076798001593970114710) (lf 1135026961187029036) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577880275) (lf 1044957721042681906) (lf 16577880275) (lf 16577880275))) (node (node (lf 10537345173) (lf 734170311808974864) (lf 1098987168514752572) (lf 10537345173)) (node (lf 137451504222362) (lf 8855247882485865283600) (lf 137451504222362) (lf 137451504222362)) (node (lf 139103053766813) (lf 8265069186607118663734) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056315) (lf 1062964968028889170) (lf 2056315) (lf 2056315))) (node (node (lf 14698373275) (lf 981891931620196380) (lf 14698373275) (lf 14698373275)) (node (lf 12101532535098123534344) (lf 927825091357114392) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 827461) (lf 122606687084582) (lf 827461) (lf 827461)) (node (lf 8657969249) (lf 8560090965708674318344) (lf 8657969249) (lf 8657969249))))) (node (node (node (node (lf 1106053) (lf 3490065) (lf 7969885227341442498568) (lf 1106053)) (node (lf 86321998758028) (lf 13086818348) (lf 86321998758028) (lf 86321998758028)) (node (lf 14832722117) (lf 9298140881439586730008) (lf 14832722117) (lf 14832722117)) (node (lf 16577781959) (lf 882780300131205128) (lf 16577781959) (lf 16577781959))) (node (node (lf 684626317392527492) (lf 3350935) (lf 8707628896098669903892) (lf 684626317392527492)) (node (lf 10994736881380318609451) (lf 963877534855512118) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 14832787605) (lf 927837185984806956) (lf 14832787605) (lf 14832787605)) (node (lf 7449960527) (lf 1044957719029415956) (lf 7449960527) (lf 7449960527))) (node (node (lf 9731956877) (lf 3178861) (lf 1098971775351881770) (lf 9731956877)) (node (lf 64325524299797) (lf 1135030262339436640) (lf 64325524299797) (lf 64325524299797)) (node (lf 136903762043033) (lf 9150512897748741242926) (lf 136903762043033) (lf 136903762043033)) (node (lf 139104933028021) (lf 1004411581708681284) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 12282159251) (lf 1080953530431176720) (lf 8117459212916736180292) (lf 12282159251)) (node (lf 565315) (lf 6862891440528599253016) (lf 565315) (lf 565315)) (node (lf 1843297) (lf 1135020364117164104) (lf 1843297) (lf 1843297)) (node (lf 70926889558109) (lf 1099008066416705644) (lf 70926889558109) (lf 70926889558109)))) (node (node (node (lf 872488965) (lf 3473693) (lf 6272559594774731063308) (lf 872488965)) (node (lf 86441664369572614215221262) (lf 138551552344108) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1062970471896088716) (lf 1080949679992438812) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 136905372803303) (lf 1099000913752653832) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13624254603) (lf 3195211) (lf 7305793440084505690132) (lf 13624254603)) (node (lf 4094009357) (lf 981886984287633466) (lf 4094009357) (lf 4094009357)) (node (lf 1098999269854691476) (lf 963870381587218476) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 13577380161132323242088) (lf 1004423674323501094) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10403094675) (lf 3277173) (lf 1044932977064640562) (lf 10403094675)) (node (lf 12282290327) (lf 8264825971336519286800) (lf 12282290327) (lf 12282290327)) (node (lf 138003542139035) (lf 981883680853655604) (lf 138003542139035) (lf 138003542139035)) (node (lf 16712130775) (lf 1004413780866187334) (lf 16712130775) (lf 16712130775))) (node (node (lf 10330573015638421454856) (lf 878304192119652376) (lf 9002983994349209714758) (lf 10330573015638421454856)) (node (lf 1630279) (lf 1008889885857513496) (lf 1630279) (lf 1630279)) (node (lf 843843) (lf 8043744299713359953998) (lf 843843) (lf 843843)) (node (lf 1139548161054703836) (lf 7231790284410349322248) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 882786900221427845) (lf 3457321) (lf 801717703512834060) (lf 882786900221427845)) (node (lf 1466531) (lf 1008913530592428078) (lf 1466531) (lf 1466531)) (node (lf 1843407) (lf 8264979100320919928860) (lf 1843407) (lf 1843407)) (node (lf 16846266603) (lf 1004413776973873164) (lf 16846266603) (lf 16846266603))) (node (node (lf 9887652997286160605188) (lf 3424599) (lf 765703200144965670) (lf 9887652997286160605188)) (node (lf 16040452239) (lf 123158389325896) (lf 16040452239) (lf 16040452239)) (node (lf 119311441748167) (lf 1008919572671741996) (lf 119311441748167) (lf 119311441748167)) (node (lf 7852679251) (lf 1062972119015325738) (lf 7852679251) (lf 7852679251))) (node (node (lf 29139004465157) (lf 3441021) (lf 9003056040948131495986) (lf 29139004465157)) (node (lf 67624059232299) (lf 1008885487811002384) (lf 67624059232299) (lf 67624059232299)) (node (lf 12839492374438441861148) (lf 9150566944242804670516) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 13872496543863466164312) (lf 990902975072010314) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 6107144219) (lf 783715955829489692) (lf 6107144219) (lf 6107144219)) (node (lf 1035945575395639430) (lf 9150395792063801491480) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1990819) (lf 8855446081551400173658) (lf 1990819) (lf 1990819)) (node (lf 2056439) (lf 9002758780282980319240) (lf 2056439) (lf 2056439)))) (node (node (node (lf 11208417415) (lf 3375413) (lf 8560181039900245147660) (lf 11208417415)) (node (lf 819750800901554310) (lf 981883685752750132) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12470512451469747699730) (lf 8043744272225569259548) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 13429788193594314407980) (lf 801722103908155412) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 9731956871) (lf 3342685) (lf 8707755006783841157158) (lf 9731956871)) (node (lf 11289920815357093109778) (lf 981902379597906006) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 53332287348761) (lf 1117024657037197356) (lf 53332287348761) (lf 53332287348761)) (node (lf 16309182643) (lf 107758515421244) (lf 16309182643) (lf 16309182643))) (node (node (lf 10537312389) (lf 89619861700624) (lf 990907372917112892) (lf 10537312389)) (node (lf 68723570860085) (lf 837748700360425488) (lf 68723570860085) (lf 68723570860085)) (node (lf 16980386013) (lf 927843783054786618) (lf 16980386013) (lf 16980386013)) (node (lf 8255266907) (lf 1044953867785855064) (lf 8255266907) (lf 8255266907))) (node (node (lf 33537051025421) (lf 1080971123422527516) (lf 33537051025421) (lf 33537051025421)) (node (lf 50033081278475) (lf 1080947480969412632) (lf 50033081278475) (lf 50033081278475)) (node (lf 16443613413) (lf 122609640030271) (lf 16443613413) (lf 16443613413)) (node (lf 3260675) (lf 891787497708158984) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1597573) (lf 3277077) (lf 9002902895471056437256) (lf 1597573)) (node (lf 120956816359564) (lf 117660831105068) (lf 120956816359564) (lf 120956816359564)) (node (lf 14832722061) (lf 9150666008041444212760) (lf 14832722061) (lf 14832722061)) (node (lf 1908841) (lf 909801897895477256) (lf 1908841) (lf 1908841))) (node (node (lf 83572548509828) (lf 3227973) (lf 7969795161945964691476) (lf 83572548509828)) (node (lf 129205167055019) (lf 1008913531129298998) (lf 129205167055019) (lf 129205167055019)) (node (lf 14832836805) (lf 1135002771930857516) (lf 14832836805) (lf 14832836805)) (node (lf 16175194343) (lf 1004396186532397094) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731940489) (lf 3342701) (lf 8560181056392919564330) (lf 9731940489)) (node (lf 16443154611) (lf 1135039058432458864) (lf 16443154611) (lf 16443154611)) (node (lf 136904298930329) (lf 9150593962542034059310) (lf 136904298930329) (lf 136904298930329)) (node (lf 16980549813) (lf 1004418178778546244) (lf 16980549813) (lf 16980549813))) (node (node (lf 14429905047) (lf 1135014318145765392) (lf 8560199085085080240196) (lf 14429905047)) (node (lf 1614019) (lf 8043483061248158040088) (lf 1614019) (lf 1614019)) (node (lf 12987084341976450695256) (lf 1117010363385823304) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 68727329235005) (lf 630578718649188360) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 1409392645) (lf 3408159) (lf 9002677717688710758412) (lf 1409392645)) (node (lf 1237135) (lf 878301994572759086) (lf 1237135) (lf 1237135)) (node (lf 61028197556239) (lf 6715425576528734748700) (lf 61028197556239) (lf 61028197556239)) (node (lf 131957033582820) (lf 1004393985764278284) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 13624500363) (lf 3342667) (lf 9002893894868871446548) (lf 13624500363)) (node (lf 1433647) (lf 1080966176089964602) (lf 1433647) (lf 1433647)) (node (lf 1761367) (lf 1135007169977434156) (lf 1761367) (lf 1761367)) (node (lf 1657395039200723048) (lf 1062972118746890278) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 14161207443) (lf 3375481) (lf 8560172053591711318066) (lf 14161207443)) (node (lf 12282405017) (lf 702640709660016656) (lf 12282405017) (lf 12282405017)) (node (lf 9224371956933029675210) (lf 1135006070465953844) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16577781975) (lf 1004421477447696454) (lf 16577781975) (lf 16577781975))) (node (node (lf 119307280507029) (lf 963859940656201752) (lf 8560262138778398425162) (lf 119307280507029)) (node (lf 47834057990151) (lf 6641611576436974796824) (lf 47834057990151) (lf 47834057990151)) (node (lf 1925349) (lf 9298140911126400680014) (lf 1925349) (lf 1925349)) (node (lf 139104597410012) (lf 8559955857719852957704) (lf 139104597410012) (lf 139104597410012)))) (node (node (node (lf 4764803079) (lf 3309867) (lf 891789696731414540) (lf 4764803079)) (node (lf 434181) (lf 1116999921649516590) (lf 434181) (lf 434181)) (node (lf 15101190289) (lf 927827290380369948) (lf 15101190289) (lf 15101190289)) (node (lf 16040943787) (lf 1004421473555382284) (lf 16040943787) (lf 16040943787))) (node (node (lf 10537279629) (lf 3178841) (lf 7231925408891845099558) (lf 10537279629)) (node (lf 1433745) (lf 136352529055816) (lf 1433745) (lf 1433745)) (node (lf 135804250415255) (lf 981902372551442476) (lf 135804250415255) (lf 135804250415255)) (node (lf 8255332435) (lf 882803389875388466) (lf 8255332435) (lf 8255332435))) (node (node (lf 10182836931262867980292) (lf 3359103) (lf 972885277557686332) (lf 10182836931262867980292)) (node (lf 94905178124558541550600218) (lf 6641611572038928285712) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101305051) (lf 9298167918430513791028) (lf 15101305051) (lf 15101305051)) (node (lf 16712130805) (lf 1062972121162809418) (lf 16712130805) (lf 16712130805))) (node (node (lf 10537361555) (lf 819744752848519196) (lf 10537361555) (lf 10537361555)) (node (lf 40136939708425) (lf 8264961083723387158552) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852597349) (lf 9298239996915272777818) (lf 7852597349) (lf 7852597349)) (node (lf 2023647) (lf 8117333079141820743688) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1122313) (lf 3408183) (lf 8707854071681992327180) (lf 1122313)) (node (lf 8486322024707295297670) (lf 1080962877555081268) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14430134419) (lf 9298122869240100470812) (lf 14430134419) (lf 14430134419)) (node (lf 16175177963) (lf 882786897200971796) (lf 16175177963) (lf 16175177963))) (node (node (lf 11745222791) (lf 3440993) (lf 9003056034351061729318) (lf 11745222791)) (node (lf 8929043885775664726162) (lf 1117010366271782998) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 66526963769417) (lf 810743595270570030) (lf 66526963769417) (lf 66526963769417)) (node (lf 68727329415221) (lf 122609103093820) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1237015) (lf 810737552788455440) (lf 1044953867785797692) (lf 1237015)) (node (lf 33538661785629) (lf 1134986279256653840) (lf 33538661785629) (lf 33538661785629)) (node (lf 1810589) (lf 1135009369000837178) (lf 1810589) (lf 1810589)) (node (lf 16980599003) (lf 1098997064119607384) (lf 16980599003) (lf 16980599003))) (node (node (lf 33537050976269) (lf 1135014318951071772) (lf 33537050976269) (lf 33537050976269)) (node (lf 12175328519691862294538) (lf 8265069170114444247064) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1892455) (lf 1004379691844468744) (lf 1892455) (lf 1892455)) (node (lf 3326211) (lf 990866690986704904) (lf 3326211) (lf 3326211)))))) (node (node (node (node (node (lf 155653) (lf 3260685) (lf 7969876220142187741192) (lf 155653)) (node (lf 85837127537679366701088780) (lf 107214463729708) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 15772377291) (lf 8265105198911463276568) (lf 15772377291) (lf 15772377291)) (node (lf 6912794663) (lf 765686709819359240) (lf 6912794663) (lf 6912794663))) (node (node (lf 40133852274697) (lf 3359035) (lf 747678906030800916) (lf 40133852274697)) (node (lf 162734700544008) (lf 1135006070465912884) (lf 162734700544008) (lf 162734700544008)) (node (lf 8929206034056095482002) (lf 9150593952646429409308) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980484325) (lf 1004413777510744084) (lf 16980484325) (lf 16980484325))) (node (node (lf 18143082815497) (lf 3162467) (lf 9002812842170206535722) (lf 18143082815497)) (node (lf 33538661834773) (lf 1008926176385433690) (lf 33538661834773) (lf 33538661834773)) (node (lf 12691792317210438467608) (lf 927837185985019950) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 13724918087124272316468) (lf 127550328660028) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 5838659603) (lf 878304191582781456) (lf 1098999263142838332) (lf 5838659603)) (node (lf 11658900734477227950124) (lf 8855446040869469945872) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 778331) (lf 9150666026733141884986) (lf 778331) (lf 778331)) (node (lf 16846250171) (lf 1098999263142862940) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1204363) (lf 3424537) (lf 8560262102494514708488) (lf 1204363)) (node (lf 778273) (lf 123158389325868) (lf 778273) (lf 778273)) (node (lf 1941725) (lf 819740897712635932) (lf 1941725) (lf 1941725)) (node (lf 66527500738633) (lf 1004421473286946824) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 2885804043) (lf 3211591) (lf 909808493555843092) (lf 2885804043)) (node (lf 8633913991695749628042) (lf 1135014320695902262) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16443449493) (lf 963869282075574316) (lf 16443449493) (lf 16443449493)) (node (lf 16040911055) (lf 1004411579695415334) (lf 16040911055) (lf 16040911055))) (node (node (lf 3422724115) (lf 3457393) (lf 8707836073776157229098) (lf 3422724115)) (node (lf 30239992635415) (lf 6641512492847125954576) (lf 30239992635415) (lf 30239992635415)) (node (lf 67626206978123) (lf 9150404814656219037748) (lf 67626206978123) (lf 67626206978123)) (node (lf 8121147479) (lf 1044942872669577284) (lf 8121147479) (lf 8121147479))) (node (node (lf 18143619751945) (lf 783715955561054232) (lf 8707854102468317904964) (lf 18143619751945)) (node (lf 1459221259681833026) (lf 783709901133545496) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 15101305049) (lf 1135026961187029064) (lf 15101305049) (lf 15101305049)) (node (lf 114852675792889672121417788) (lf 7969624018563054534664) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 565253) (lf 3178789) (lf 8560036924712169029644) (lf 565253)) (node (lf 2214830097) (lf 927837191689322542) (lf 2214830097) (lf 2214830097)) (node (lf 13893197967) (lf 8043591149838238384156) (lf 13893197967) (lf 13893197967)) (node (lf 7315742795) (lf 76972189777932) (lf 7315742795) (lf 7315742795))) (node (node (lf 15944059559941) (lf 3539279) (lf 8560262109091584475156) (lf 15944059559941)) (node (lf 11142328850567594852366) (lf 1135014320964337722) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 48934106488855) (lf 117653516124204) (lf 48934106488855) (lf 48934106488855)) (node (lf 1974511) (lf 1004410480452206634) (lf 1974511) (lf 1974511))) (node (node (lf 1220629) (lf 3506553) (lf 9002920932959310135346) (lf 1220629)) (node (lf 1482905) (lf 9297861653864642740240) (lf 1482905) (lf 1482905)) (node (lf 1810525) (lf 9298086853637220974644) (lf 1810525) (lf 1810525)) (node (lf 66528440393833) (lf 1062972120894373958) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 119307280490633) (lf 1080971123154092056) (lf 8707854113463434182744) (lf 119307280490633)) (node (lf 98531217821732469624815622) (lf 9150368770466037219352) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990887) (lf 9150566962934502342742) (lf 1990887) (lf 1990887)) (node (lf 1007735) (lf 747672308961034248) (lf 1007735) (lf 1007735)))) (node (node (node (lf 79187223900077411688054791) (lf 3457327) (lf 1062926485121630220) (lf 79187223900077411688054791)) (node (lf 6912598055) (lf 837768497676632116) (lf 6912598055) (lf 6912598055)) (node (lf 16175079569) (lf 1116978477548503068) (lf 16175079569) (lf 16175079569)) (node (lf 1941613) (lf 1062926485121916940) (lf 1941613) (lf 1941613))) (node (node (lf 1140973575) (lf 3440987) (lf 990883183661121574) (lf 1140973575)) (node (lf 1466419) (lf 1008919579315667022) (lf 1466419) (lf 1466419)) (node (lf 8191327264458147414166) (lf 1008926169741606956) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16846332147) (lf 1004421476105519154) (lf 16846332147) (lf 16846332147))) (node (node (lf 10537312403) (lf 3539327) (lf 972886377069330492) (lf 10537312403)) (node (lf 102816283967642) (lf 7896017190651223769104) (lf 102816283967642) (lf 102816283967642)) (node (lf 14832853149) (lf 1080963973643829302) (lf 14832853149) (lf 14832853149)) (node (lf 16712114393) (lf 1004423677276291154) (lf 16712114393) (lf 16712114393))) (node (node (lf 14698111123) (lf 107212853280796) (lf 14698111123) (lf 14698111123)) (node (lf 48933166948361) (lf 7896044216647034552344) (lf 48933166948361) (lf 48933166948361)) (node (lf 893029) (lf 9298276037806919712880) (lf 893029) (lf 893029)) (node (lf 8658067553) (lf 7305712368694143107080) (lf 8658067553) (lf 8658067553))))) (node (node (node (node (lf 155659) (lf 3408145) (lf 9002893888271801679880) (lf 155659)) (node (lf 121506572230805) (lf 107214866432044) (lf 121506572230805) (lf 121506572230805)) (node (lf 1810635) (lf 8265123213309972791320) (lf 1810635) (lf 1810635)) (node (lf 15638257831) (lf 74771019038728) (lf 15638257831) (lf 15638257831))) (node (node (lf 84122371432583) (lf 3522875) (lf 9002758786880050085908) (lf 84122371432583)) (node (lf 58827831877675) (lf 100066497462326) (lf 58827831877675) (lf 58827831877675)) (node (lf 14564352149) (lf 9298275991627431346204) (lf 14564352149) (lf 14564352149)) (node (lf 7584211047) (lf 990873288258060308) (lf 7584211047) (lf 7584211047))) (node (node (lf 1224996691971784716) (lf 3211625) (lf 990885382684377130) (lf 1224996691971784716)) (node (lf 64324987412501) (lf 1080987068958376032) (lf 64324987412501) (lf 64324987412501)) (node (lf 14564384921) (lf 1135002771931070510) (lf 14564384921) (lf 14564384921)) (node (lf 16980549875) (lf 134148203995196) (lf 16980549875) (lf 16980549875))) (node (node (lf 10268893319) (lf 963877532305375248) (lf 7453376426261984362564) (lf 10268893319)) (node (lf 516151) (lf 6420169582758764707864) (lf 516151) (lf 516151)) (node (lf 1827035) (lf 1008919572671742024) (lf 1827035) (lf 1827035)) (node (lf 68727732084845) (lf 1099005860212703327) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 1597587) (lf 3375389) (lf 8707908112678497615880) (lf 1597587)) (node (lf 188431) (lf 136347495456812) (lf 188431) (lf 188431)) (node (lf 14832672909) (lf 963856087935975452) (lf 14832672909) (lf 14832672909)) (node (lf 7584161865) (lf 1062924286098661384) (lf 7584161865) (lf 7584161865))) (node (node (lf 9597722763) (lf 3424585) (lf 1044916484390223892) (lf 9597722763)) (node (lf 33538124898317) (lf 927848738104918074) (lf 33538124898317) (lf 33538124898317)) (node (lf 16443285653) (lf 1116991671687872556) (lf 16443285653) (lf 16443285653)) (node (lf 1974385) (lf 1004418176765280294) (lf 1974385) (lf 1974385))) (node (node (lf 5570256915) (lf 3539315) (lf 882803388063383602) (lf 5570256915)) (node (lf 12282388647) (lf 7600743184681767469072) (lf 12282388647) (lf 12282388647)) (node (lf 104576584825608357357961242) (lf 9297996781644673400884) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 7986667575) (lf 1098986069003329604) (lf 7986667575) (lf 7986667575))) (node (node (lf 84628054144109948558278664) (lf 819744752580083736) (lf 8560199086184591867974) (lf 84628054144109948558278664)) (node (lf 1459221259480481796) (lf 927825091356885016) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 942181) (lf 1117024657037197384) (lf 942181) (lf 942181)) (node (lf 139105067245789) (lf 6124985639985762959368) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 10000375941) (lf 3326245) (lf 8117333081340843999244) (lf 10000375941)) (node (lf 6509830161) (lf 981880387217866798) (lf 6509830161) (lf 6509830161)) (node (lf 131405532717255) (lf 9297969746852769595420) (lf 131405532717255) (lf 131405532717255)) (node (lf 7181262891) (lf 891789698409218060) (lf 7181262891) (lf 7181262891))) (node (node (lf 9887652990688889487364) (lf 3277139) (lf 8707908119275567382548) (lf 9887652990688889487364)) (node (lf 16040452267) (lf 117660831105096) (lf 16040452267) (lf 16040452267)) (node (lf 103366625961301253300994070) (lf 136347495497772) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1974505) (lf 1004421475568648234) (lf 1974505) (lf 1974505))) (node (node (lf 15944596496389) (lf 3375485) (lf 8560280139982768406578) (lf 15944596496389)) (node (lf 136351657132184) (lf 79169669398544) (lf 136351657132184) (lf 136351657132184)) (node (lf 68725987057693) (lf 9298122882434240004148) (lf 68725987057693) (lf 68725987057693)) (node (lf 113643749955258445950943320) (lf 1004418179181199434) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1269787) (lf 1135014318682636312) (lf 8707908158857985982556) (lf 1269787)) (node (lf 1035945575865442498) (lf 8043591147639215128600) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1925315) (lf 9298167937122211463254) (lf 1925315) (lf 1925315)) (node (lf 909407) (lf 8117315064743311228936) (lf 909407) (lf 909407)))) (node (node (node (lf 13355786375) (lf 3227955) (lf 8560172032700990390284) (lf 13355786375)) (node (lf 127005875364007) (lf 927848737702264884) (lf 127005875364007) (lf 127005875364007)) (node (lf 50033618214931) (lf 8265069172313467502620) (lf 50033618214931) (lf 50033618214931)) (node (lf 13429788193594314408036) (lf 747678908379611156) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 5301723143) (lf 3244381) (lf 7305793449980110340134) (lf 5301723143)) (node (lf 32439284424723) (lf 1135020366734786638) (lf 32439284424723) (lf 32439284424723)) (node (lf 1777753) (lf 1080987063388209196) (lf 1777753) (lf 1777753)) (node (lf 16577880243) (lf 1062947375842844722) (lf 16577880243) (lf 16577880243))) (node (node (lf 10268876933) (lf 878285499884830736) (lf 990902974870536252) (lf 10268876933)) (node (lf 1126002723126591642) (lf 9150395787665754980368) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1843421) (lf 8265123229802647207990) (lf 1843421) (lf 1843421)) (node (lf 8389615731) (lf 1062972121699680338) (lf 8389615731) (lf 8389615731))) (node (node (lf 8043618171440365453450) (lf 1008895937198424092) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12101532535098123517960) (lf 963853888912949272) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 15906709733) (lf 14965792828) (lf 15906709733) (lf 15906709733)) (node (lf 3162371) (lf 8707664918298619166728) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1138821) (lf 3522833) (lf 8117459179931387346952) (lf 1138821)) (node (lf 990878240020267148) (lf 113260637044780) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15906463941) (lf 8855446045267516456984) (lf 15906463941) (lf 15906463941)) (node (lf 16577781927) (lf 1004410478170505224) (lf 16577781927) (lf 16577781927))) (node (node (lf 79174032212100) (lf 3547567) (lf 9002776801278559600660) (lf 79174032212100)) (node (lf 10994736874783114616842) (lf 981884785264377910) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 16443400389) (lf 963865983540641836) (lf 16443400389) (lf 16443400389)) (node (lf 7449927727) (lf 1062930883168428052) (lf 7449927727) (lf 7449927727))) (node (node (lf 9731956873) (lf 3244397) (lf 7305793452179133595690) (lf 9731956873)) (node (lf 7852171285) (lf 1135030259721961539) (lf 7852171285) (lf 7852171285)) (node (lf 16711950553) (lf 8265105211006091182126) (lf 16711950553) (lf 16711950553)) (node (lf 16712114405) (lf 909834883244310596) (lf 16712114405) (lf 16712114405))) (node (node (lf 14429642899) (lf 1080971122617221136) (lf 8560181070686570725444) (lf 14429642899)) (node (lf 581699) (lf 702645109585575960) (lf 581699) (lf 581699)) (node (lf 70925010313305) (lf 981902372551442504) (lf 70925010313305) (lf 70925010313305)) (node (lf 70926889492573) (lf 5460866824533992112136) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 1409359877) (lf 3490077) (lf 666609714691473420) (lf 1409359877)) (node (lf 1269911) (lf 810743601377476654) (lf 1269911) (lf 1269911)) (node (lf 1695823) (lf 1116978477548273692) (lf 1695823) (lf 1695823)) (node (lf 136905372803301) (lf 666609717040283660) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 11476787339) (lf 3244363) (lf 7969876226739257507860) (lf 11476787339)) (node (lf 7315365933) (lf 981891933633462330) (lf 7315365933) (lf 7315365933)) (node (lf 1098997070428668052) (lf 1008906378532012076) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 13577380161132323242088) (lf 1044926379995160614) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 12013707411) (lf 3309941) (lf 1062947375842558002) (lf 12013707411)) (node (lf 16577388711) (lf 8855121781696298680336) (lf 16577388711) (lf 16577388711)) (node (lf 120410684874907) (lf 1008905279020531764) (lf 120410684874907) (lf 120410684874907)) (node (lf 16712130743) (lf 945864779774967878) (lf 16712130743) (lf 16712130743))) (node (node (lf 10330573015638421438472) (lf 89620398800920) (lf 8560280150977884684358) (lf 10330573015638421438472)) (node (lf 47834058006599) (lf 1080947480969183256) (lf 47834058006599) (lf 47834058006599)) (node (lf 942187) (lf 8265105228598277226574) (lf 942187) (lf 942187)) (node (lf 139105000128748) (lf 7305577260705321746440) (lf 139105000128748) (lf 139105000128748)))) (node (node (node (lf 1105927) (lf 3522857) (lf 8560090967907697573900) (lf 1105927)) (node (lf 434221) (lf 1080959579020197934) (lf 434221) (lf 434221)) (node (lf 1974479) (lf 8855274910680699322396) (lf 1974479) (lf 1974479)) (node (lf 15906726091) (lf 945832893937762316) (lf 15906726091) (lf 15906726091))) (node (node (lf 86321394720907) (lf 3473751) (lf 8560054953404329705510) (lf 86321394720907)) (node (lf 96218744414351) (lf 131948912115779) (lf 96218744414351) (lf 96218744414351)) (node (lf 135804250415315) (lf 1080977167783411756) (lf 135804250415315) (lf 135804250415315)) (node (lf 7852679219) (lf 1098971775352168490) (lf 7852679219) (lf 7852679219))) (node (node (lf 10182728842672787832836) (lf 3473789) (lf 9003074055346641010738) (lf 10182728842672787832836)) (node (lf 67623924949035) (lf 1080943082922672144) (lf 67623924949035) (lf 67623924949035)) (node (lf 12839492374438441861148) (lf 9298140896832749518900) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 13872528070710259417176) (lf 1044946171204460618) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 3959644179) (lf 878297595318222876) (lf 3959644179) (lf 3959644179)) (node (lf 8486466157489704943750) (lf 9297969744653746339864) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1597603) (lf 9150593986731289870426) (lf 1597603) (lf 1597603)) (node (lf 2056431) (lf 765686707470549000) (lf 2056431) (lf 2056431)))) (node (node (node (lf 13355901063) (lf 3391797) (lf 8117540246923703418892) (lf 13355901063)) (node (lf 1035927981531652258) (lf 981891933230809140) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12470512453668770955282) (lf 8265105201110486532124) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 13429788191944845590572) (lf 1004400583371014164) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 13892722831) (lf 3318163) (lf 8560262118987189125158) (lf 13892722831)) (node (lf 102816619602099) (lf 1008923975214694486) (lf 102816619602099) (lf 102816619602099)) (node (lf 66526426882121) (lf 1135039055815114796) (lf 66526426882121) (lf 66526426882121)) (node (lf 9224480056519836713138) (lf 122608700391484) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12147990677) (lf 107212047745040) (lf 1044950569250865212) (lf 12147990677)) (node (lf 33539064438813) (lf 1008885487811231760) (lf 33539064438813) (lf 33539064438813)) (node (lf 15101304989) (lf 1008908577555415098) (lf 15101304989) (lf 15101304989)) (node (lf 8255135803) (lf 1044957723592818776) (lf 8255135803) (lf 8255135803))) (node (node (lf 18143888187405) (lf 1116982328255512604) (lf 18143888187405) (lf 18143888187405)) (node (lf 12175328519692063694914) (lf 1116976278525247512) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 15906676933) (lf 122610042732607) (lf 15906676933) (lf 15906676933)) (node (lf 3285391) (lf 909801896486076424) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138823) (lf 3293461) (lf 8117477194329896861704) (lf 1138823)) (node (lf 270363) (lf 119857706909740) (lf 270363) (lf 270363)) (node (lf 15906463885) (lf 9298239960631389061144) (lf 15906463885) (lf 15906463885)) (node (lf 7584161895) (lf 1004413776705437704) (lf 7584161895) (lf 7584161895))) (node (node (lf 1138699) (lf 3260741) (lf 8560090972305744085012) (lf 1138699)) (node (lf 837765199679471754) (lf 1080963977066709046) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 16443482329) (lf 819754091852234796) (lf 16443482329) (lf 16443482329)) (node (lf 16175194319) (lf 1004400584578973734) (lf 16175194319) (lf 16175194319))) (node (node (lf 9731940489) (lf 3285391) (lf 8707755008982864412714) (lf 9731940489)) (node (lf 134702322573461) (lf 1135039060579942512) (lf 134702322573461) (lf 134702322573461)) (node (lf 1117015867454570648) (lf 9150666020136072118318) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 16443547829) (lf 972885278027612228) (lf 16443547829) (lf 16443547829))) (node (node (lf 7896026202252887867526) (lf 734172511369134104) (lf 8560235113882099269700) (lf 7896026202252887867526)) (node (lf 1630403) (lf 8264843990133075312664) (lf 1630403) (lf 1630403)) (node (lf 12986944728738600517664) (lf 1135024762163740744) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 68726792364093) (lf 7231754255613330292744) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 106501) (lf 3440927) (lf 6272640659568023879692) (lf 106501)) (node (lf 1826967) (lf 837765199141748782) (lf 1826967) (lf 1826967)) (node (lf 12322920488879339945998) (lf 6862999529118679597084) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 136355080093924) (lf 765688908842614796) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 7453250302387237781643) (lf 3359055) (lf 7969885233938512265236) (lf 7453250302387237781643)) (node (lf 61026049810471) (lf 1080971125435793466) (lf 61026049810471) (lf 61026049810471)) (node (lf 48934106587207) (lf 102259413696556) (lf 48934106587207) (lf 48934106587207)) (node (lf 1657395039200706664) (lf 1098969576328912934) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 12013756563) (lf 3408249) (lf 9002893911361545863218) (lf 12013756563)) (node (lf 16711606453) (lf 6641530507245635469328) (lf 16711606453) (lf 16711606453)) (node (lf 8191345281055680184474) (lf 7896134304032744914996) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16577781943) (lf 1004423676470984774) (lf 16577781943) (lf 16577781943))) (node (node (lf 10268893321) (lf 963877532842246168) (lf 8707854105766852788298) (lf 10268893321)) (node (lf 56630687883271) (lf 783709902878392344) (lf 56630687883271) (lf 56630687883271)) (node (lf 1990885) (lf 9150593980134220103758) (lf 1990885) (lf 1990885)) (node (lf 1056891) (lf 8707529810309797806088) (lf 1056891) (lf 1056891)))) (node (node (node (lf 2617368583) (lf 3326251) (lf 945832893065166860) (lf 2617368583)) (node (lf 827445) (lf 1135002774548742190) (lf 827445) (lf 827445)) (node (lf 16174932113) (lf 963856087936204828) (lf 16174932113) (lf 16174932113)) (node (lf 16846250187) (lf 990868890211549196) (lf 16846250187) (lf 16846250187))) (node (node (lf 10537246853) (lf 3211609) (lf 8560090982201348735014) (lf 10537246853)) (node (lf 1974447) (lf 138549404860488) (lf 1974447) (lf 1974447)) (node (lf 135804116164807) (lf 1008923970718318636) (lf 135804116164807) (lf 135804116164807)) (node (lf 8255332403) (lf 1004410480989077554) (lf 8255332403) (lf 8255332403))) (node (node (lf 10182836931263069331460) (lf 3383707) (lf 990899676335603772) (lf 10182836931263069331460)) (node (lf 102816351084699) (lf 7895990169053459496976) (lf 102816351084699) (lf 102816351084699)) (node (lf 139103322218715) (lf 9150666023434607001652) (lf 139103322218715) (lf 139103322218715)) (node (lf 16712130793) (lf 1098989367538212938) (lf 16712130793) (lf 16712130793))) (node (node (lf 10537361547) (lf 878301993364799516) (lf 10537361547) (lf 10537361547)) (node (lf 57730333745223) (lf 8855256894083166552088) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047258181) (lf 9298276025712291807322) (lf 7047258181) (lf 7047258181)) (node (lf 1958111) (lf 8560054936911655288840) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1140924423) (lf 3424567) (lf 9003001976861882023948) (lf 1140924423)) (node (lf 319497) (lf 1080971125033140276) (lf 319497) (lf 319497)) (node (lf 16309248211) (lf 8265123215508996046876) (lf 16309248211) (lf 16309248211)) (node (lf 16980484331) (lf 1004410478975811604) (lf 16980484331) (lf 16980484331))) (node (node (lf 13892706439) (lf 3473761) (lf 7453286339975785627690) (lf 13892706439)) (node (lf 8929061900174174208146) (lf 1117010368419266646) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 53332287234073) (lf 8264952088618760306734) (lf 53332287234073) (lf 53332287234073)) (node (lf 68727597867109) (lf 122609640030268) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1677910035) (lf 878300893047848976) (lf 1062968266563715132) (lf 1677910035)) (node (lf 68723570810925) (lf 8265069165716397735952) (lf 68723570810925) (lf 68723570810925)) (node (lf 16980353181) (lf 8265069188806141919290) (lf 16980353181) (lf 16980353181)) (node (lf 16980598971) (lf 1099000919121363032) (lf 16980598971) (lf 16980598971))) (node (node (lf 51129237020685) (lf 95668450738220) (lf 51129237020685) (lf 51129237020685)) (node (lf 99740291233317385788735498) (lf 8855364980474223640600) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449944167) (lf 666607518017028104) (lf 7449944167) (lf 7449944167)) (node (lf 3457287) (lf 1044909887320457224) (lf 3457287) (lf 3457287)))))) (node (node (node (node (node (lf 548869) (lf 3293453) (lf 8117450172732132589576) (lf 548869)) (node (lf 85837127663781805736280084) (lf 100066497314860) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 14698504331) (lf 8855401009271242670104) (lf 14698504331) (lf 14698504331)) (node (lf 16040927463) (lf 1004396184519131144) (lf 16040927463) (lf 16040927463))) (node (node (lf 4899086345) (lf 3391803) (lf 7231871355800711905300) (lf 4899086345)) (node (lf 1400875) (lf 1135014320561684532) (lf 1400875) (lf 1400875)) (node (lf 14832836819) (lf 9298167905236374257692) (lf 14832836819) (lf 14832836819)) (node (lf 1135039063399416036) (lf 945837291984273428) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 10035172900632860393480) (lf 3195235) (lf 882798990016872490) (lf 10035172900632860393480)) (node (lf 64325524299827) (lf 1080983770423492698) (lf 64325524299827) (lf 64325524299827)) (node (lf 12691900403601495359512) (lf 1008901980485648430) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 13724936101522781798452) (lf 127558314950716) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 5838659591) (lf 89619861930000) (lf 1062977062656868412) (lf 5838659591)) (node (lf 11658900734477227884572) (lf 9298167898639304491024) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 778327) (lf 9298276008120105762874) (lf 778327) (lf 778327)) (node (lf 16846119099) (lf 1099000919389798492) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1335435) (lf 3473689) (lf 8707836055084459556872) (lf 1335435)) (node (lf 221207) (lf 131952334995500) (lf 221207) (lf 221207)) (node (lf 1810573) (lf 837755296490553372) (lf 1810573) (lf 1810573)) (node (lf 8121032805) (lf 1004423672310235144) (lf 8121032805) (lf 8121032805))) (node (node (lf 5033287691) (lf 3227975) (lf 945837291111677972) (lf 5033287691)) (node (lf 4094009387) (lf 102265520717882) (lf 4094009387) (lf 4094009387)) (node (lf 16443482309) (lf 981883680853491756) (lf 16443482309) (lf 16443482309)) (node (lf 16040911023) (lf 909818390569893926) (lf 16040911023) (lf 16040911023))) (node (node (lf 5570207763) (lf 3482023) (lf 8707854088174666743850) (lf 5570207763)) (node (lf 11437512784544503578662) (lf 6715299469142098378768) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 51133398212635) (lf 9297978767246163886132) (lf 51133398212635) (lf 51133398212635)) (node (lf 8121147447) (lf 1044957722250641476) (lf 8121147447) (lf 8121147447))) (node (node (lf 48930482233365) (lf 878297595049787416) (lf 8707908145663846449220) (lf 48930482233365)) (node (lf 1459205866317692932) (lf 810731499300421656) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 123709958095064) (lf 1080987063388209224) (lf 123709958095064) (lf 123709958095064)) (node (lf 114852565098911132447113276) (lf 8117197971152999383048) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 9463472261) (lf 3227941) (lf 8707610877302113878028) (lf 9463472261)) (node (lf 6509830173) (lf 927848737299611694) (lf 6509830173) (lf 6509830173)) (node (lf 16040714439) (lf 8264952078723155656732) (lf 16040714439) (lf 16040714439)) (node (lf 7315742763) (lf 122604942229516) (lf 7315742763) (lf 7315742763))) (node (node (lf 24740957921293) (lf 3162451) (lf 9002983966861419020308) (lf 24740957921293)) (node (lf 11142328850567594819598) (lf 113260637044808) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 65426781003847) (lf 119852807815212) (lf 65426781003847) (lf 65426781003847)) (node (lf 16175177961) (lf 1004411579963850794) (lf 16175177961) (lf 16175177961))) (node (node (lf 15944596496403) (lf 3539321) (lf 8117540267814424346674) (lf 15944596496403)) (node (lf 2039989) (lf 810727101253910544) (lf 2039989) (lf 2039989)) (node (lf 68725987057755) (lf 8265105214304626065460) (lf 68725987057755) (lf 68725987057755)) (node (lf 70926621122665) (lf 1098987168514957382) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 14563877013) (lf 1116982327987077144) (lf 9003002018643323879512) (lf 14563877013)) (node (lf 98531217821735768159698950) (lf 810731500642664472) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892547) (lf 9298140915524447191126) (lf 1892547) (lf 1892547)) (node (lf 1007727) (lf 7231871349203642138632) (lf 1007727) (lf 1007727)))) (node (node (node (lf 9597689991) (lf 3506479) (lf 1098955282677465100) (lf 9597689991)) (node (lf 3691307015) (lf 878304193998700596) (lf 3691307015) (lf 3691307015)) (node (lf 131956429406352) (lf 1134992876326420508) (lf 131956429406352) (lf 131956429406352)) (node (lf 68727060930667) (lf 1062972117002059788) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 3154255887) (lf 3490139) (lf 1044926379994873894) (lf 3154255887)) (node (lf 32439284441139) (lf 1080977171206242382) (lf 32439284441139) (lf 32439284441139)) (node (lf 9076798002144061571222) (lf 1080983764853276716) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16443662547) (lf 1004423675128807474) (lf 16443662547) (lf 16443662547))) (node (node (lf 12147925139) (lf 10939293740) (lf 990900775847247932) (lf 12147925139)) (node (lf 137451504287914) (lf 8043591143241168617488) (lf 137451504287914) (lf 137451504287914)) (node (lf 16980353243) (lf 1116992771199664182) (lf 16980353243) (lf 16980353243)) (node (lf 16712016089) (lf 1044950569250971730) (lf 16712016089) (lf 16712016089))) (node (node (lf 12550627467) (lf 927848736091652124) (lf 12550627467) (lf 12550627467)) (node (lf 57729259970569) (lf 8855274908481676066840) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852564549) (lf 122604673818632) (lf 7852564549) (lf 7852564549)) (node (lf 8658034801) (lf 7969795155348894924808) (lf 8658034801) (lf 8658034801))))) (node (node (node (node (lf 548883) (lf 3440913) (lf 7453376393276635529224) (lf 548883)) (node (lf 121506572230797) (lf 10939334700) (lf 121506572230797) (lf 121506572230797)) (node (lf 1941707) (lf 8855419023669752184856) (lf 1941707) (lf 1941707)) (node (lf 16040911047) (lf 74773166522376) (lf 16040911047) (lf 16040911047))) (node (node (lf 84122371432581) (lf 3277117) (lf 765693304540315668) (lf 84122371432581)) (node (lf 32438747488267) (lf 107214598111286) (lf 32438747488267) (lf 32438747488267)) (node (lf 14832787653) (lf 810743593928343596) (lf 14832787653) (lf 14832787653)) (node (lf 7584211023) (lf 1004423673115541524) (lf 7584211023) (lf 7584211023))) (node (node (lf 1224996691971784712) (lf 3309929) (lf 1044928579018129450) (lf 1224996691971784712)) (node (lf 4094074901) (lf 1117015863829921888) (lf 4094074901) (lf 4094074901)) (node (lf 136904298930391) (lf 8265069182209072152622) (lf 136904298930391) (lf 136904298930391)) (node (lf 16443662517) (lf 134155384815676) (lf 16443662517) (lf 16443662517))) (node (node (lf 12282175639) (lf 981891930814890000) (lf 7748524331441874059332) (lf 12282175639)) (node (lf 516143) (lf 6641530511643681980440) (lf 516143) (lf 516143)) (node (lf 1827031) (lf 1080977167783411784) (lf 1827031) (lf 1827031)) (node (lf 68727732084829) (lf 1099005867393450088) (lf 68727732084829) (lf 68727732084829)))) (node (node (node (lf 7158066364012550996100) (lf 3391773) (lf 9003056017858387312648) (lf 7158066364012550996100)) (node (lf 516119) (lf 136352529055788) (lf 516119) (lf 516119)) (node (lf 15906414733) (lf 981870486713892892) (lf 15906414733) (lf 15906414733)) (node (lf 8121032777) (lf 1062972116733624328) (lf 8121032777) (lf 8121032777))) (node (node (lf 10403029131) (lf 3457353) (lf 1062930883168141332) (lf 10403029131)) (node (lf 59927477723179) (lf 963872585778118714) (lf 59927477723179) (lf 59927477723179)) (node (lf 1098999269854691524) (lf 1135006070465789996) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 62129856946281) (lf 972868785353195558) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5570453523) (lf 3178869) (lf 972875381952970802) (lf 5570453523)) (node (lf 12282388631) (lf 7895891089861657165840) (lf 12282388631) (lf 12282388631)) (node (lf 104576584825608357357895706) (lf 927840484519903284) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16712130803) (lf 1099000917779185732) (lf 16712130803) (lf 16712130803))) (node (node (lf 10330573015638421454868) (lf 878301993096364056) (lf 8560235114981610897478) (lf 10330573015638421454868)) (node (lf 1876165) (lf 963853888912719896) (lf 1876165) (lf 1876165)) (node (lf 876647) (lf 1135039055815114824) (lf 876647) (lf 876647)) (node (lf 139105067180253) (lf 6567707497755597504520) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 13221601413) (lf 3375401) (lf 8560054939110678544396) (lf 13221601413)) (node (lf 1368227) (lf 981891932828155950) (lf 1368227) (lf 1368227)) (node (lf 113813078204559) (lf 8264961085922410414108) (lf 113813078204559) (lf 113813078204559)) (node (lf 109412288176133265261412394) (lf 1004411577950584844) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 9887652997286160605194) (lf 3342675) (lf 9003056024455457079316) (lf 9887652997286160605194)) (node (lf 11745419407) (lf 119859854393416) (lf 11745419407) (lf 11745419407)) (node (lf 103367511432038939215151126) (lf 138546787188780) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1990771) (lf 1004423674591936554) (lf 1990771) (lf 1990771))) (node (node (lf 29139004497941) (lf 3391869) (lf 9003001997752602951730) (lf 29139004497941)) (node (lf 1531963) (lf 963849490866208784) (lf 1531963) (lf 1531963)) (node (lf 1567320846489067610) (lf 8265123228703135580212) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 13872528070710259515496) (lf 972888576562495562) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1946378259) (lf 89620667007004) (lf 9003056064037875679324) (lf 1946378259)) (node (lf 963883583311200390) (lf 8264952076524132401176) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1925283) (lf 9150666042126304673878) (lf 1925283) (lf 1925283)) (node (lf 909375) (lf 8560036922513145774088) (lf 909375) (lf 909375)))) (node (node (node (lf 11208351879) (lf 3277107) (lf 8707745985290935238668) (lf 11208351879)) (node (lf 127005338427527) (lf 963869287243235380) (lf 127005338427527) (lf 127005338427527)) (node (lf 12470512453668972421186) (lf 9150512887853136592924) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 110016824881924623630630956) (lf 1004393986301149204) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 5301985295) (lf 3277149) (lf 8560172046994641551398) (lf 5301985295)) (node (lf 63225878470707) (lf 1135020368882270286) (lf 63225878470707) (lf 63225878470707)) (node (lf 53332287348809) (lf 1117015860944044076) (lf 53332287348809) (lf 53332287348809)) (node (lf 16846315731) (lf 1062972119552196658) (lf 16846315731) (lf 16846315731))) (node (node (lf 12147957909) (lf 734172510832263184) (lf 1044946171204288572) (lf 12147957909)) (node (lf 33539064504365) (lf 9297969740255699828752) (lf 33539064504365) (lf 33539064504365)) (node (lf 16980386013) (lf 9298167919530025418806) (lf 16980386013) (lf 16980386013)) (node (lf 8389615707) (lf 1099000918718709842) (lf 8389615707) (lf 8389615707))) (node (node (lf 1286173) (lf 1008913529384468508) (lf 1286173) (lf 1286173)) (node (lf 1663051) (lf 981868287690866712) (lf 1663051) (lf 1663051)) (node (lf 16443580645) (lf 122608700391487) (lf 16443580645) (lf 16443580645)) (node (lf 3187075) (lf 9002812823478508863496) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204357) (lf 3178773) (lf 8560181037701221892104) (lf 1204357)) (node (lf 120956816408724) (lf 113262784528428) (lf 120956816408724) (lf 120956816408724)) (node (lf 13624713357) (lf 9150593950447406153752) (lf 13624713357) (lf 13624713357)) (node (lf 15503777959) (lf 891787499385962504) (lf 15503777959) (lf 15503777959))) (node (node (lf 83572078723204) (lf 3178821) (lf 801722101559345172) (lf 83572078723204)) (node (lf 10994736881380184383498) (lf 981891933365026870) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 14161584277) (lf 1008901980485435436) (lf 14161584277) (lf 14161584277)) (node (lf 7449731119) (lf 1062972117538930708) (lf 7449731119) (lf 7449731119))) (node (node (lf 9731956873) (lf 3260781) (lf 8560172049193664806954) (lf 9731956873)) (node (lf 11363716799950764785684) (lf 1135030264486920288) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 15101272217) (lf 8855401021365870575662) (lf 15101272217) (lf 15101272217)) (node (lf 16712114357) (lf 1004413780731969604) (lf 16712114357) (lf 16712114357))) (node (node (lf 12282159239) (lf 1116999919636250640) (lf 8707755023276515573828) (lf 12282159239)) (node (lf 614467) (lf 7600761203478323494936) (lf 614467) (lf 614467)) (node (lf 53332555800609) (lf 1008923970718318664) (lf 53332555800609) (lf 53332555800609)) (node (lf 68727329366109) (lf 6124949611188743929864) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 73733) (lf 3522845) (lf 7969660049559096819724) (lf 73733)) (node (lf 1269903) (lf 878300895061114926) (lf 1269903) (lf 1269903)) (node (lf 61028197556295) (lf 1134992876326191132) (lf 61028197556295) (lf 61028197556295)) (node (lf 1117024664621465828) (lf 1004384090159480844) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 11476885643) (lf 3260747) (lf 8117450179329202356244) (lf 11476885643)) (node (lf 7315234829) (lf 1008908582051905594) (lf 7315234829) (lf 7315234829)) (node (lf 1098999269451923604) (lf 1080963973643681836) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 1657386792662171752) (lf 1044957720237375526) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 14161191059) (lf 3342709) (lf 1098976173398392882) (lf 14161191059)) (node (lf 1107986125593821334) (lf 9150269686876188377104) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 138003407855771) (lf 1080962874132201524) (lf 138003407855771) (lf 138003407855771)) (node (lf 16577880279) (lf 1004418178912763974) (lf 16577880279) (lf 16577880279))) (node (node (lf 84122774184073) (lf 107212584845336) (lf 8707908146763358076998) (lf 84122774184073)) (node (lf 47833655336967) (lf 1116976278525018136) (lf 47833655336967) (lf 47833655336967)) (node (lf 13060808272824844976194) (lf 9150548944137946316878) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 139105000128732) (lf 7969660047360073564168) (lf 139105000128732) (lf 139105000128732)))) (node (node (node (lf 1006706695) (lf 3162411) (lf 9002812825677532119052) (lf 1006706695)) (node (lf 368645) (lf 1080971124630487086) (lf 368645) (lf 368645)) (node (lf 1695889) (lf 9150422815860589019164) (lf 1695889) (lf 1695889)) (node (lf 15906726059) (lf 1004418175020449804) (lf 15906726059) (lf 15906726059))) (node (node (lf 9731940491) (lf 3490135) (lf 8707628905994274553894) (lf 9731940491)) (node (lf 131403384971407) (lf 131954482479176) (lf 131403384971407) (lf 131403384971407)) (node (lf 135804250415303) (lf 1117005965339246636) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986896979) (lf 1099000916034355242) (lf 7986896979) (lf 7986896979))) (node (node (lf 10182836931263069331474) (lf 3506557) (lf 891820483057057852) (lf 10182836931263069331474)) (node (lf 94905178124558541550665770) (lf 1116971880478507024) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1567320846287716380) (lf 8855446060660679245876) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 13872528070710125199448) (lf 1044957722653294666) (lf 13872528070710125199448) (lf 13872528070710125199448))) (node (node (lf 3959644171) (lf 810737553593761820) (lf 3959644171) (lf 3959644171)) (node (lf 48933166964805) (lf 6863008534118911098904) (lf 48933166964805) (lf 48933166964805)) (node (lf 8929278100447367282850) (lf 9298167939321234718810) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2056415) (lf 7231889363602151653384) (lf 2056415) (lf 2056415)))) (node (node (node (lf 13356032135) (lf 3424565) (lf 8560262104693537964044) (lf 13356032135)) (node (lf 1035923583015338118) (lf 1008905283517022260) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14698602707) (lf 8855401011470265925660) (lf 14698602707) (lf 14698602707)) (node (lf 13429788193594314358828) (lf 81368088805396) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 11745222795) (lf 3375457) (lf 8560280133385698639910) (lf 11745222795)) (node (lf 6863008549520194945170) (lf 1008923977362178134) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 48934106505241) (lf 1135043453861691436) (lf 48934106505241) (lf 48934106505241)) (node (lf 2007157) (lf 108858027065404) (lf 2007157) (lf 2007157))) (node (node (lf 12147925125) (lf 783715955024183312) (lf 1098993765584617532) (lf 12147925125)) (node (lf 68723570860077) (lf 1080943082922901520) (lf 68723570860077) (lf 68723570860077)) (node (lf 139103322218653) (lf 1080966172667084858) (lf 139103322218653) (lf 139103322218653)) (node (lf 16980599027) (lf 1062968266563772504) (lf 16980599027) (lf 16980599027))) (node (node (lf 51129505521685) (lf 1116999920441557020) (lf 51129505521685) (lf 51129505521685)) (node (lf 12175256455500754599946) (lf 1134990677303164952) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16443547845) (lf 127558314950719) (lf 16443547845) (lf 16443547845)) (node (lf 3293443) (lf 945830694041911304) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204359) (lf 3326229) (lf 8560199052099731406856) (lf 1204359)) (node (lf 270359) (lf 119859854393388) (lf 270359) (lf 270359)) (node (lf 1810629) (lf 9298275989428408090648) (lf 1810629) (lf 1810629)) (node (lf 8121032807) (lf 945830694914506760) (lf 8121032807) (lf 8121032807))) (node (node (lf 1006739467) (lf 3293509) (lf 9002812830075578630164) (lf 1006739467)) (node (lf 1053944579064422562) (lf 1116992774085738550) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 14832836757) (lf 837768490630152236) (lf 14832836757) (lf 14832836757)) (node (lf 16175194287) (lf 122606687060006) (lf 16175194287) (lf 16175194287))) (node (node (lf 1187981) (lf 3375473) (lf 9002920928561263624234) (lf 1187981)) (node (lf 16443154581) (lf 1135043458626453624) (lf 16443154581) (lf 16443154581)) (node (lf 1794139) (lf 819754093060210740) (lf 1794139) (lf 1794139)) (node (lf 9298276040563618513076) (lf 1004421477313478724) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1253401) (lf 878287699444989976) (lf 8560262135479863541828) (lf 1253401)) (node (lf 1663171) (lf 8855139800492854706200) (lf 1663171) (lf 1663171)) (node (lf 106390194929471084095537184) (lf 1008926169741606984) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 114852675792889672658419804) (lf 7305541231908302716936) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 4630618117) (lf 3473695) (lf 747674507984289804) (lf 4630618117)) (node (lf 1826959) (lf 878304193596047406) (lf 1826959) (lf 1826959)) (node (lf 12322920488879339913230) (lf 810733699665920028) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 136355549880550) (lf 1004396184787566604) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 1155085) (lf 3440975) (lf 8560181044298291658772) (lf 1155085)) (node (lf 61026049810447) (lf 1116994973108994106) (lf 61026049810447) (lf 61026049810447)) (node (lf 65426915254355) (lf 1008908577555300396) (lf 65426915254355) (lf 65426915254355)) (node (lf 132507192107241) (lf 1099000915765919782) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14161240211) (lf 3424633) (lf 7969885250431186681906) (lf 14161240211)) (node (lf 1499289) (lf 702640711539064848) (lf 1499289) (lf 1499289)) (node (lf 9224371956933029675162) (lf 8265069185507607035956) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16577650871) (lf 1044943972181205062) (lf 16577650871) (lf 16577650871))) (node (node (lf 119307280507017) (lf 981891931351760920) (lf 8560262143176444936274) (lf 119307280507017)) (node (lf 98531217821735768226848834) (lf 7600842268271616311320) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1876163) (lf 9298167932724164952142) (lf 1876163) (lf 1876163)) (node (lf 1056887) (lf 9002677715489687502856) (lf 1056887) (lf 1056887)))) (node (node (node (lf 4764852231) (lf 3359023) (lf 972854491232043020) (lf 4764852231)) (node (lf 1315106070263595012) (lf 1135014320159031342) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 1974497) (lf 981870486714122268) (lf 1974497) (lf 1974497)) (node (lf 16846250155) (lf 1004423672578670604) (lf 16846250155) (lf 16846250155))) (node (node (lf 702640716170477700) (lf 3277145) (lf 9002812839971183280166) (lf 702640716170477700)) (node (lf 16174669969) (lf 138551552344136) (lf 16174669969) (lf 16174669969)) (node (lf 118211661586583) (lf 1080981565829988396) (lf 118211661586583) (lf 118211661586583)) (node (lf 7718199347) (lf 1004411580500721714) (lf 7718199347) (lf 7718199347))) (node (node (lf 86321931657363) (lf 3408255) (lf 1044942872669356092) (lf 86321931657363)) (node (lf 138001260109995) (lf 6715425569931664982032) (lf 138001260109995) (lf 138001260109995)) (node (lf 123709890977949) (lf 9298239976024551850036) (lf 123709890977949) (lf 123709890977949)) (node (lf 16712130777) (lf 1099000918181838922) (lf 16712130777) (lf 16712130777))) (node (node (lf 12550643867) (lf 837759151358033948) (lf 12550643867) (lf 12550643867)) (node (lf 48933166964745) (lf 9150404799263056248856) (lf 48933166964745) (lf 48933166964745)) (node (lf 860261) (lf 9150666047623862812768) (lf 860261) (lf 860261)) (node (lf 137455464202462) (lf 8707628889501600137224) (lf 137455464202462) (lf 137455464202462)))) (node (node (node (lf 40133852209159) (lf 3473719) (lf 8707908114877520871436) (lf 40133852209159)) (node (lf 860199) (lf 1116991674574110772) (lf 860199) (lf 860199)) (node (lf 14698569875) (lf 8855419025868775440412) (lf 14698569875) (lf 14698569875)) (node (lf 139104396091621) (lf 891794096455729172) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13892968591) (lf 3490145) (lf 7748434245155675324458) (lf 13892968591)) (node (lf 8929061901273685835922) (lf 1135024762163740739) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 66526963769369) (lf 9150395804158429397038) (lf 66526963769369) (lf 66526963769369)) (node (lf 68727597867061) (lf 122610042732604) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1677910023) (lf 819744752043212816) (lf 1098997064119550012) (lf 1677910023)) (node (lf 68723570810909) (lf 8265105194513416765456) (lf 68723570810909) (lf 68723570810909)) (node (lf 16980353181) (lf 8265105217603160948794) (lf 16980353181) (lf 16980353181)) (node (lf 16846315739) (lf 1044957723861254236) (lf 16846315739) (lf 16846315739))) (node (node (lf 51131384569877) (lf 107214061027372) (lf 51131384569877) (lf 51131384569877)) (node (lf 14698537163) (lf 9150512885654113337368) (lf 14698537163) (lf 14698537163)) (node (lf 7986815079) (lf 1004384089891045384) (lf 7986815079) (lf 7986815079)) (node (lf 3326217) (lf 1062924286098374664) (lf 3326217) (lf 3326217)))))))
set_option maxRecDepth 524288 in
private def p42035 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10228f0c25323c109e6127827884eb093c13a427b849e09ea151c25105450bde12982f685f7094c17d448587421212139c24f04e50f4e1ce83d289d7163c27544e98b1e13a2273c58f09cd0bfe12982fe85f3094c17c42fd84a60bf2152c25105490f461ce83d0879b0e741e643cf873a0f3a271c58f09c513962c784e48b4f162c2d345438b1a150a29fc58d0a7d14f62c6853c8a8316342a043d5873a0f52965c25125954b9e2ea92e6a457163c915526584a6499233bc24f0ced4b7e02492df02f14cb62f7871ea65706bc994c8fb104b25044125327848a031c8ef822904054c960b581ca84ef185c13b483b907608ca991c04307554c8609392f0a63f171438f48519282214246bc90111ad21f64a0887ca63b4c5c382531b83be084a98cc70507564c5e44f8934a62b04949785313859602d41505311903a24d2987c6790cfe175a1eac0770c2e0f52986c2530efa1ddc17f530b81f603dc01743ab87260eaa984c5c7004649f2983c1d1040d4c160f480f104814c0e2f6863ca603091c4818207106f225441b52ff8efa0d9a2d1c5830b454226306863ca087422487181fb20853ede7fc8fa503f63eda97ec69b0d32175a97cc8fb127f250449f4fb99ffa3ea40fd8fba9f2b4be47dc81ff04023e527dccfb903f63e9a97dc60d0c714be67d88f9b03fa3fea97bc06b25eb012404852f385920a7a978c3930086056495683aaa5df0e841cd84b4a5db163c8f192dd0e7613a2975cbf501062de2974c04d01354b9e2e3802304f14b9632380a10b6e0a54485885d91262172971cfc51f5a07ec7cb52e18036008c04852df803e024296ec06b04f14b6e30a86110fbd4b663be8368a5af01240e28096a5ab0e7430583d0a3ff093c306827490bf47fc42f52d381ce0b1a968c57f25994b3e3be836aa59b077c10c52cb8cc202ec15152c98fc21bfc3d152c78d4e1a8c2eb51b1897a141a8cfc0a1052d46468d8919f07c246423f7c2b10fdd46c61f383db23614b162808d96a58713e427984f71b514b062218408a57f1f8c3d152bd8322139a95dc03f07594ae611a81caa56f02ac14b43ad8bc60eb23f7c5e30c8e0e4c050803f0fdd227e47a889ea56b049c0208315245a4ace9108158903b23d440e52b18d861f7a957c39303fa48cc93192ad9142207e449881ea557170c2e28788a3c7185c8f152a98bda183493f52a784760b62137c7d504de0b6246ac587117a23044ae892710162354086821f09a14a96348838f01ce0b12951c94f12a22482950c6910cd61ae294fc5830fd6168294ec5e50c8e02849268295253747ec4225299a4fe1f7a94bc39d0b22163c1ea52958eba1f7a949c0ab052921ae4a4886aa35717a42f291aaa52305042424329871a0ca21d4c039075109de127807705a209da947c32d23c54a362c791e9005e076c120528b92ba217a102c5830b420814944c8f9250f254441752858e4e49ca941c7eb0b061a3c21f86bb250347fc45e527f8ef21ddc2eb527d849e09da8f1c24f23c549ee2f787630c7132563bd856b0f712d3e5a782db192949e60e9852ea4ef1a4435d52758d22098c16348ff920223fa939c38d04c61a44163822d065549c63ba81d906b149be3c2926d8d321f7a935c58b0ae2169a934c58d0f0e1f7a933c7110f6d4996379814105f549462db92510ce9498e186812502b5498630280630789497e08e8094a4bb0c4415a825ea4b7225c1d55259922a211a92bc8d112ba208292ac7970ce9494e4518896874b0e4c1d2525192262524482524f8f2e1c1a926c03d056e097a925c6450ce149260f7815aa48f0c44153825ea48b0e4c1d652438c8e0ac4338524181be082c120523f875219d491ec89b122b24e448a523b8d5a0b8a91bc3110f321c1a42bd23710ad1fd63fa89330e0d1fbe14b88570fde225c1d652398242025291ac0af246922c645892379292225a91ac01d002a02b408e8093036e0902919c5e700860eb2918c6f10f0e0bf2917c12702b548b62f4831504bd48ae39f819b09cd48a612382330b3e20e44ae88f6a44f0e64369812708e9489607486750ce21f8c3d1810f129e2544406522382b64886424881b923a206a90fc23311c6254441d521d91622524400521b83061c940d992198eaa485e4148901128948561c681810e4e0cac909c75510f2257449d52118ef614fa04dc0b101bd026604d8013013119de306833300e609e2339c6770b5619ca907c131048206e40bc520d8c8a19d2905c0b105920a82099c179026304cc0988240a41321ac4a4892ea40f16443548450a3eb01d401751dd84a60c748ee4007800e000c8fa52058daa0bc2901c2c905c548063e886bb12b647fe4ae891ea3fb252445848a38fde228a8fdc94910ad47e600191f78c8e0a52466c7f51199243630083c28fe31fc4486486f8fea21ba452c7f1114947d632283f8a3e722d449c88caa3e31fe442d51ef8fc61aea45cc6cd0c751fe63fc88b890db21b442cc93910b147b608891eb91fa20464938810a3d306540cc802e8327065c0c9802ea3cf06340c5802ea3cb039c08751e380ee09e28f0c319026a0bea8efc0c7020d477609a86e905f5476e11a8218a3af077c0ee91d6a3b308dc10c501387b20f9c1f19012a0a7414c1859066a3af04d401785d105f94756037807304810e9e1c983a6a3a700dc020803d1f29) (q (ReplayFast.packedGroup 6 0x4f9e6ae8b6d27c635845408a7f27ce15142a493df1aa619f4342840f0b1a1dec17185410a7608dc0f581e908fa0a8c2eb92db0d4e0b629f3c245195a031c9f2d1ed010e34e29f1c2450a9a4f8447e8811266a357465683810e554f862a687e50b414f7e2a285490f721dec6a953dd83a24f6e3b8835aa7b3195c14f48af915e23f29ebc90727ab234c26853d3810a043a9ccc1e127314f469bb86b8a79f093404284fd279b168c99481b2a79703740b98214a793209440753c7909a22829e2c08509fa04449e1d1eb0b454f06945880aa77f03bc21f53bd8cd64c129ddc54d0e554e263c38542839f073c103472b848e031c95b938911fa08a4408810c8d2b1dc40e8838b0a9a1f94123858311ee23e44429287123a0d6c1ac820704121e943d1924f0142191c36a81250ce2244c8fd886b10860a54178872b0d2a24129dcc1eb0a8125663d28837906e25629dbc1d90eea0d6a9dad04b056e44929a8c20926a204329d9c23b03954ec6035927ca75f0ffc29e5349a69216829d6c60d24f94eae0e48098a753060c0d953a78a12352a9d2c1e10a814e8e23b853aa7431a3c21e539f8c2e0f4a9cec1d30a961dbc297539b9126255a9ccc3ff0a814e5e2f29395856e493492c8674a713091c9c4539382d608529c5c7e327164ada9b9c77123be1a44144891f251622149b982c4a6df11845b68245010e4dba9c8c24508a64dbc6a188130d1e24a435d538f87fe1af60f587870a811ade35e87c10d6d4e3612385a0a71723e447e891d124a1e943e386b8a66b34e40439334a6db115c9b68d38a66b043c0749334a7134adc9c3d28904114e16408810ea70717bc31e538183a208229bfd2890b414df6229845f1a863574074937b8d1e0ed421f5379828a08529bbd3670b454dd61da83eaa6e708a41ad5371a67602529b7c10f01d2114c6a1536d9a8618b49b5c68f0d754da62d0936791fe24a29b2d2f3021d4d8e2b685a6a6c3048404c535f8c5a49da9aec5170b4d4d6e34b82c6a6b3183496e535790aa24aa9aac10f25e61aea9a9c11126a32044419534f919a22729a6c76f0a594d2e07487faa6931e949a3c91d11f14d168f5810ea687036c10a534190ba210299fc90511ed4cf604180c702214cee033806904814ce63fb883ea66f17b431c533588aa350a8f6d1ed256d4cce1198908a6630b7467f5305821a1ae4979c81512554bb602380df25a7007404852c18bce4c62957c5ed25f54aa606c802ea5431dbc499529d81d2043a949cbd3069a49ac6ac84f31a96066c39f922b08f20cdc0a082fca4f31f94936c54d0b3d498e1ad925b911a240a92ac1410de60bf2927c7a30bc21e92923c5e724b549060268132a47f01349205237873e4b02914c583245148b61c9923e840b091c102521b89f2486a905c24f25d9477e3f192a0a3af178492749658bd248da4b1c5e124a9258612991d692bf09148ef495d8b1a4c124adc77924d9254612792f2929f0e3c969494b849e4aa21d6c3930759252615b929c87530e4c1d4494180864aba49cc64d252524ce2c29278921b0e54486492d808248b2493c5e9248d2406021926291eb011c92f48e784a2482a162c38f05890ff61cb83fc8b43160c2d043bf872a0efa1e2c39507890cae1c6832a858f0e3c16342c1871e0b021fcc39707f10c9e1c6832686af0e2c1ab42c3871e0b0a44ac043074d11ce1cc847287830e541e043c3872a0f0a1e3c395078d11be1cc846e88e30e64238452b8b0a14aa297c5850a5d10f62c4843c9073225441c488d912a2232441c895110521a644a886890ab225442a482b912a20aa40ac895102908ce4808232906b240441a48c39202230a449c90111cd204e480881290532404414401191260042448c89311212136449884c9013224c40447ff91261ffa3fbc8f50fed23c647a88f0900f23d44034065924e0192492c9271249230649388c0915f249c4574865924e2192429c92710a521de4a0887691a7250446948ad928222b248ec951129d238e4a888e2910f2544443487592a221d2482c95d12091fee4ae87fa91c3257447048d192ba234245ec95d117922164ae888490f3257443c4911923a24ca477c91d11dd237e48e88de911f247444748ed927223b245ac9391169200e49c880291bb252c46e48439292210a3f6c9490fd9231e4a488c68fa325943e8490b92be1f42484c9630fa1241e4b087d0920b256c3e846e1925a1b82327c9110c9d16de48385b6908724142db4841921616da41fc9090b6d08ce4208232907b20fc1194839908608ca3fec83d04651fee41c823280cb1ff403240118ff600423fbc7f700211fce3f980108fdb1fb4008482f848e160c2d088f912a220bc0e88207129e1dc43d188f712ba22141868358a65f1104204525d8bc249721acc38b06b10d6e1c5835a8a5b161429644cb8b0e132a267c587099d13362c384cc89a3161c268443f8b1210fa1fbc39707ed0fee1cb83fa87eb0e5c1fa4475873211d22cfc5830b3d166e2c1859a8b3b160c2ce531384a24c4a908c58d24214b7612792dca57b163c95e52d181b64b42947c617251d4ade126929e84df193495b40fb81f609ba948c6f3252148ce1c99232a49b1794926523184a648c2938c38b24e149861ca926088a31644228429d84a20a72150c25105410a7e128829e8a77163429d4409873e) (ReplayFast.packedGroup 6 0x2149fa40f181e203cc01754b383a252c63b88358a95f1cf419b54ad8fca151c2d048d5849a2352a55c24d0b4552a639681890655529e2a68208a94b060c39284cea94721f444452479086491aa50c2e50dee0c824acc37912b1527e47d88fd127e24943aa87cb0d6552764928832a93713b427d84ff09e2138c5f65387848e074c2a493870b3d52660c087270655525e3159214a58b372c60b8bf109ea30126e5d2c3258a372aa44ccef199214045d95485a90a522281bc1ff040240daa4ad49319d6152461b54938a8e1534617536b8c564daa6e8cdd1292613c46d185471b61524e62e854d1b39374627d84ef1b8a151c6e8548589fa5212a48c19b09d54f3612593cca91f151c5d1548d8ede4d22a45c24b03655226a438d9b09fe2fb2a43c4f109e62fd2a42c4fb09de3022a41c7250ea152060c08183196551fe0c09472827704fc09d8240a8fb307c2788c0aa8f718b41f554798096025aa3bd329035551d610c92cd03ba0a8aa39c7e9049613fc9e6547183be0902a37c1df06d535860428d60a8db1fac335876f0a8e1e92a35d3170e01507e0c4941ea8d302c4a33c657054151963ba81d9110a0d6aa31c1df25b151862bb92cca8bf50640f5936d06d52db611b931306d519064828b6c8c7f18fc2dc8640a8bb03a4122945ba7c251668f5810c84471fac1268222a8af0624396823311020ca2a2ac16102da00baa29c8cd08e95146625810ca89f09342c1810f101620443fd88fd0346168aa26c04701bd4d4e23b84e684074d4c101544b8ffa20940d554498be61c7aa23c0850365511612393e0a8871dbc3d2488b9116081aa20c43d287f230447e543d85ce49c2a1dc2e706b150e609a82f6a86f066c2745435923a2182a19c19109d150c62cf9347a68e1e8aa17c8830fa150b61d88052a857121425b53498fca4d22a14d3470b41509e17b82e722615076a0e84770fa614faa12c3a1073e14f2a06c289254a50341ad542383be085a954c57b046a06340c5939327964aa2a10c22d021d507e3968328a83b11dc29e84e7080e47a2a0dc8f70b41506620381e90a8134e6347880b102622f44948d38a82f007c0bc540ba81606caa0ac7e3048a19ac982c0c726094f569ea88bea7934f240d5541383121cb499954118a1a13a2a07c8370411222e41a888aa81b221c430495983a21dc44ac8208a81720943fe538b8cd64e2aa04c04d01bd20be2a6882ea80f020c9a2540588ee48aaa01c0cd0fef202445041cf8fee216a0a5c14b039d50063f88898a7ff012499d802ea7fb4cec04853e5a68e167a9edc46909614ee623484b4a74f3ffc13e90e8a6fb15c4966536d85420a7433093b8a66b03843fd533191a623ea949c77905454a0649286b691c7238c47c4d5d84923566041810e91ab03a4086486fa78e0eaa111c68f01d24c120afc8d111ee168a047c08f005e076c0af821282ff235423188d508c2088a0bec17f02fa0bc443787f29a8707446a14d258d2249d467fc85f0d7129fe0ed81dd005d088e6ac8d5d14fe0884111824b17a623543f582db19fe4db448f928b24ea0cfc6924a7f94fe35626a1c37927b529fe46a84571a8629fc07782db19fd35860c081b294ff29fc6ae4d39887e0f7435d4a7f91aa34e43f582db19fe4db41c78929123e23fc94585a324ea13f4692833f17a5235653f845f11a9352e0f082189a5718b404386b725e60442625c81110792db648f86b891ab312c53f8b6d0aea114c69c8d4301d234ac3df85a709da35841248bd3038e144410d8d4b017e4df41da88d49ac329fc62584530aea169c5b68d4301d234e4043810f101622f49be93a69a57357453f84531a861a3c69c8c4b0aea2db4695824917a6169c288862d1a961aec940937c9a572db453f84531a8603a46ae868f1a7232b6316808726a92a069e4810e94ff29fc9988b6d14fe11546a180e91a7232b436686cb1ab209346258a8127ca1f946b0857f0f721df4695929326694f96074824d0b42168c2a284fd17a605ac10d8217017e077c0868d2b2527202c1448d53a5164fb2540c69701d223dc47e928b117a20449f6843f021a043c15883e1055a461a53fcd591aba1fac17193e5195a354c6b0854518962db45408a7f2526037406c84290f761ee43bc877d05461c6493f80fb005e4fee0ed8165042d4a4e2a2824d150229fc10d92cd043205140ed81dd02d605cc5e9834d005e020c135929327eb168c99481b4a52713b49494d538a8a2db41268c4b0cd6151c6a981e127e94fe645883aaa7eb312c5b68219042e02fc0b593f517a624a4041881302214f966568d5d16da4adc47e892511ee23841268c4b27ea19943358d610afe32543dc87bb1aa61dac3be8d2b03b214bc1f793f9017e4f929fcc21b27ef12b421953f58d6e18b469c53e78d22039c47b88fd2516204449292a527ce04329f9c80912354fc639b87dea7df1a5c21e46ed8dda1f7a9f6c69705894f9e15886b8a65f4cbc21953df91fe168a9c8c8ad07d51a561bc8694a6df039c0864c4b96da312c9ef845f1aba34e4316808726de4e4440587e3117a35849be85731a964f8e28485a6a7bf312c5b682451ab24f8c6b093e708aa1b2c99a8d391a864f7c405881101d222f447e85a10b3a1f0427684fd09de10fc5e98d4b076615e40c884e927d71f4c3dc53e7a7ce35629f4c7d905b1))) (q (ReplayFast.packedGroup 6 0x1ab43eb858f047216347319393056e56bc3398919113e56c42a481fd15e2371c74992bb0f6612b479355b18b1e30b2ad7c58f0b1a151c2a68c72ab5b103420f84271eae3c9c731803f056e55f2ad3d5a7169e1ab4ace858b0b1e2dfcad78f8b2b5a103420f84270af63d5c7938e6318ea00fc063957cab5b5674ad3858b0b1e2dfcad78f8b0b1a370c57b8f7f2b5a108c2088f271eae14847b492911dd656c463a816b1d26010c09283ad2b674ab40aa55b18b16163c2c68dc30fae152c3dc8dccab5b162c2c782392b5956be2c5858f047210a421295ad99ba398c9c980c718e956ae28295a991ba2262ad3c463169d569609386d3267108160e9820499b71fac95b8cd1a6ce1aea659c21f0b452d3eace8df70b16163c2c0858d0b22568c66f8cdd19b633443f5868f0d76248c494891f10fa23fc461928b067e0d2c6598ce10e4e4a144828b4f01d24adc292843cab47568c7c582b51e0d568e2148e632b3f0acc783559d8b16163c11c858d180630145d7959f180e568c214842504325672ad1cf070b1e1f5c7c5866b0572302c73195a1884e1ee2acfc58f08c62fb404c8b2f010e38aaacecf7f0a922e626e5c7430b16163c27f8dca92a356744a8490f921e227c1d2559d9cc609fc1418e3b1bf6566e03595958092070ca755589826e12124a8c9511cb6398cac485dd0fb638dc02183ab1142227440f884d1222565473587690e92566c18a817eab371d24ac883010e12056c72383811259565671b8e6312a256543a180432b1217741d588990fe217cc450884d103e56442c785911c8e09fc1878e3b02b654fc1ea81ff054e393c72f8e3f0c021ec432b95998c621ab434355959c6e010cac485dd07562284426881f2b32566caca817eab37564402187d704720c0418d815b1c8e0da40ff953f1cbe0e041ba87b11b0d566671b80432b12177472d83ab1142213440f95910fae162c2c782392b320c0418d815902b6391c1b484ff09f254fc1ba8d7eab33396c71b95912b325656aca8e46ab33162c2c7815909fe565e27c8d46ab2b0c3c71b495192a2398aac8c58f0b1a048c09381251cae390c379848492a3391cac485dd12a20c04022827f050638ec6fd806b2b2238dc18f83191cd6390c36a83ab113a2444383849f0f36397aac8ce47008a564418d832d1cd609cc16483ab1c7e22844268926ab230514723804506020c847218125093a0eac72f88a103fe207c0ad495192a20a0c6fd4951808a09fc71d81c91c8e56242ee858f0b1a564471b830f12a21d0c3b28e6b26321b4c36a8e571c86564e1d0929092a3391c3eb8239069a0eac450884d2a7e0a9c1968e3f06d2195c4a85591839209fc71d958f82424bdaac6c32305e1562e72783d51c7556262c7859107ce0f646fd8e4f2b0f01b41e755858fca1ea2ac1c5770b4d56063c381eb06d555fe2d483aaaafb1914a93c5e32a4d523e36e877105e54e7e03b939e97372e6ca478b9caaf7155c2a88793279955e622d83ceaaef0d3c15155758c1a5532a8fc0a32a3d55ce15b892caae30aa47ef556f86160c547d7556d8b6a11d2911c2b3244555ae2e582a291e31b4c09381fd12c6244c48c8917118e2074478891108e605540c185e10da6049c0fe879702aa1564a398700aad31ab431d556788e6002c1e2556586220acc12f55638ef614eaab0c2c928cd488e18781fb2446097aaafc2a12abb170c93e555b886a554aaacc0a30199555e0e08240aaab07842a155538146553aaa8c60107c2016c1e1554f8c8a0fe28cfc6470562467aaa6c32d04f1552e3be87b4aa93116c1e85547865a0beaaa2c81f02b14ace959924caa871cfca48554181420aa414b929b2a7f011412f553d807a00dc7ce553ba69e4912a9cc06d11e953c6a78825eaa6f099c1349338aa6b04bc36f8474aa6753f44845531801a0bca6c0cd811b06152462c552daa5a056a02ec0a500ba0042a97c52108e954b640d889d248954ae382931102b554a63238670aa4f491491e8670aa4b161c2395523802e007ca7554f1a9e2212aa90c64712c5547e29083faaa3b4964338551b8b960a92a8cc8a32a2f225c1d5551590fa1ff2a89c1832906544690b81aeaa1f172c38f550d85f20bdc2e2801f04f5542e05080ccaa13198405d82a4aa0f191c42155058c9a0fe29efd3df1101540e27f8dc2a9db176c18694ecaa030f1423988cd115153fe2798dd4a9fb16240778232a9db1b54a7654fb87ae0eaa437c5df008a0f8c437825ea9f318041df54f780da0f4aa7ac0ab0c9a0feaa79c0a301a153c644f9244a9df047404954ed8e921c12a75c121012553a60a086f305fd539e3fa88488cdf245433754e5a9ba0332a71c003000a0a5c43682f2a9c34fcc06854df81420342a6ec803108d536e3a4817ea9b302c414e54d7808a0e9aa6ac60b07a5534e36f812f08e553465e794cf979a151c5ea54cd84be1c144888848a9971b5438254c980d609caa52c4f92949531e61f8d3b06f234a2241c5c507a2120c27546ed8de21bb2a62c7710f494b1e3868719258d530e39284f50e99530631486b6a7df03bc9f754298322072a9f0d4290f3d4d1e2a3876f0fca091c9f0837f268d510612680e92882168aa5fc0db043147d6120813b23e952f60c187e92977092ca5cc1af104a52de47d85a2a96b07ac3c3853ea8631f94a1840f38496) (q (ReplayFast.packedGroup 6 0x38aaa35c1c902a5104e7c781f51eae028c7c5947d2b3e104c74981fd01a2201c425892c8827567c2a28f8f02a61084209946aa8fb00fc2108f26a8d7071c2574c1989ea367a216c58b0b1a31f42788c808827163c2c683a125223bac24b8f27007e179c18594f083eb163c2c68591173a3b440fa8f6908263a4c24b81370926126479384851efe3e3c2e585e7081202cc731803f248a226c48a842d179b0ac4a9049418b961212209cbcd1cc6163c2c6839f03ea3da49488eeb0b22104c7c58655082a10642048f271efe00944a084850dce3e3a209cbcd1cc600ec5ce8ed10142163c2c6839f03ea3da49488eeb024a0ac460c8f2708263dfc0fe80d1100a206c0aa4c19979a398c01d858f0b1a0e7c0fa8f6925223bac0928591072630642048025090a1b9c7c792bb061a354eaa288a09833178c1c98b9d1da2191c5e68e63007602842c7858d073e07d47b492911dd6049448c85c30b96121400f92bb0fde4a5c44b88a11e821fb440f83bd02b20bac4214bcd8b1e16341cf81f51ed24a447758125083a3e2c20b8f270bc6010c92288a1103e0c240ac41f583ea10447314ba389561ed20fac15303ea3a4c2078f071f160adc3eb816f02d62e8c2558f7f0f721e741008c3697473c1c7c587d71f1e1ed41888799195d2e762c68591139702ec330840891831ba417e41f583ea10b62078f8a83eb07d4216879188163c9a216c03b024e0e64ad992ba83eb07f42068f7e82a724642c58bcd0a8a054c3c5842d1eea127c24d8487093a23047498f271ed23e3c09380430da648cc44b88a1118e207c23a81590ede0c0418689cb1eae24cc20c841b11ca23847c58e6310fa23dc3c881f5283e167c5ed83411aa5272e5e6842d1eea23042438f69093a3e3c369849f1d26049c24d8f272466225c463847503a6054c3b791fd00860e4c48c8df70b1e16042c88427084a398c7c581f501461e44aa984c70a5f2e8c7a044c78992131c21c8437266510ee00e80de885b13b45e689190b1e164421d839b0952129c247842d0856104c7498f8f2b7a3da47318f8b1eae30641cc846d097a00ec05186450bc23d041e683cf0bf6015499c443b979a15ec27681530a8a24646fb85810fb63c9c4e58f8f2b7a1da42f3876f107a2e743f284f109de2e844e483a503a6091c44e891118321c141bf93111ed212d426084bf028a081c41688e10ff6241421d852ea623163c2c6929109263bac1868e929833163c2c6846b0daa3da49488eea973b3c9c4e58f8f0bce1f6c2768769179a15ec0a9878b1232162c6a98b9d182e13d41d288a1109a304e1808f07070254fa4e5cf27179a246425584911d263da425e8f41180222544e588969803163c2c883e5079e01b471549cb979a272c2068f56939716442c781271e4e010c1c989cb1cc6028c5d1c7ed00aa0f3a4e5c4271799230624f849b090e12747498f271ed23e3c0219233024e56ca41ec58b0b22570a0a9d5c71d2657047c58bcd0a8a24646fb858b0b0216342c885790af6304c4e58c0118322e8c0e9824702a6129c248849d1e4e3da47ba8043075a049c25e84c1112e03b43fd883d11ee230421f87c10b4103b607580ed0fd9054e2c58bcd0af230642bd8ba3048e163460995c71d2657047c589190fb63e3c2f0947d0e861da424d848726223c9c7b48153075a11aca35547d8b1630645e685451232163c60f947d0e4a1fa42cf95c991f624fc3aa55c7979a162c2c787db0af2127c2558c191eea1da4a3e55c397f613c45ff53118936121c7938f690086179c09386d3262156f62c5858d181a24643ed8f750ed256f2ae0c425179b2f34ae155b788523e2a5e6cbcd2b6e162c60c95c1123212947ba84ef17ed570eadb858b1efe16345cd8239042d2f367bf95c32b823dfc2c5858d2b6e2e6c11c8f07042e0df418f8bccab8b1b2c34355c38b16570c2a38bb2ab8716345d855c19efe56dcae094d11f1e0c4478355c1ab823a4c7bf858b0b1a56dc0ba8b9aab833dfc2c5858d2b6e2e6c11c8145042d53462c5858d29a156fe2c7858d2b2556e6012801f026a4a5c77585c32a6a10242908f56ab6f3dfc48c87d70b1608e42c687b70f7256dcadc8219083a3d5c24c8f690e2212942908f75181a56f62788c10ab7356dcad887d70f6e246411e858f0fb616442528f750e2212647b484bd1e820f54adc81352b770cdc1a655b98b22163c1ea8eb702f2012413e8e2aab6f56c43eb87b7179a3c1c1878e92ab6b005420455b18fae56b638d87b6a6230564988870697a708e42c68c110a922f4c5d04d5398322f3c37f8c1697372e6c6a98c0d0a9a304a6a9c5490a9630625e9c175042d2f367bf89190b16163c2c68bcf179a151c5ea871117a613c463bc51d1ee930e663d80d10cd631da5aec64507264aec44b91fd01460fecaa9889b122a228440485e3007e163c35684632afa19b415895ad16ba032c12680e905ba52b461c8d5311ed2d7612380c7295a23dc16e928b16ba4fb607793ecab5b162c2c78c75018e2dfaad3d593096d56763418466969f091c578ccd10b4124665a7959d0b1e08e42c695a7123210a4212868327263dfcad78dc70a9231ea48cd5a7169e1ab4ace8f8b2b5a3dfc48c842308223c9c7ab85e30c8a01141d688971142226c8fe881f122a19b42a3854d2b5e0fec0b5800d02aa3a4a48ccf7f1f16) (ReplayFast.packedGroup 6 0x1e4605187f51e820e54025839b000e067c2c7858d0a423da494884971dd63a4c1868125007607f40ad881710321fb440180550196040c04841f18fea3d04731858f047216342c8849b0912128c7bf8f691d2608540fe81f11eae0ee62908c6b18e60ed462f41f189463a4c2448f6909363dfc03d803b173a10547688f8b0562191c478407f80fe3d5c02f879080ff398c715803300be3c9c7c78007047216341cb80a303e23dfc1dc848909463da474982150da6148409381fd18be11d403f88cd0fe50ee60038f75180206a42908e93092e3da20f8c05f1e4e001c24d84a91eea06a4749405f808a3e3c2f39245113a24441dc86d300be07c418a87048a4713b425a41f19f1e0ee402f858b0b1e001c0cf87430da6179c9228897118e049c23984f918ed017e7c783b90da607c42f39245113a2444450884d1012001c2c5858f1d26246402f870711d23dfc24f8f7509f213fc6a3857b182631d202fc9191d263e3c1dc86d308d207c42f39245113a23bc44b88c707460e4c003819f1bee1f5c2c5858f0b0216342c883010dfe4f747bf85210a463d5c5ce8ed128a615640f78243095e13b402f84731b9a048c3d9867d2b6a05e202fc1830e4a11b40d7882111a21fec26880a500be1fb2a29c58b0b1e001c0cf874309fe31da9eecf8f0dfe001c2c5858f093e3dd427c84ff0af2373248ccf8f07721b4c0f885e7248a227448888a110121c0447495211f161e6478348e98b1a1644290854b0f2e3d5c7c58b9d083a19542048ed11cc6027415480d0877307c47c785e7248a2274488889710d622840038df70b1e16042c68f6907424a4477586d500ba3a4c24684931eea0ee4472c30b0e090ee67bf8f8f0daa001c27c84ff0616162c2c787071a8e152c0ba8c7480bb1b5440f85e707260c3448081250e0e1c1412181d3291e0bcc178854b0a5a0de40c088e511d221f44468839293201749ee41f19f1e179c922889d1222228440f889710d60e4c0038df70b1e16341dc8f6907424a4477586d512323dfc600848d1d260c3448081250e0a090c0f882f128a6153438354538b16163c2c0858d0b22370c6dc8189294a03b4988c8d30ff93006003858b0b1e1f6c2c68f750ed211aca7f8dc488d7162c2c7858d08d524667c7858f0b1a0e849488eeb0daa227448885e7000e162c24393111eea1c14235c4f92a050ee67c785e7248a22744888897118e001c369953508de11d477581271d260ee47bf846b0e0213e4600446b9efe3a4c7c780070b161f6c2c683190826353c24f86ff0ed23752209c183049613cc3f2932b0b3d0ee60038f8f0bce491444e891108d21b4c44b88c708de11d409385451d26048c0c188ef0746067c25784ed077201ec0248413060205e40f7957a8773179c92286d3113a24441dc84138e0e1e6c78343b99c5613b42f39245112e231c3698475024e048c003846f0306227447783b90f260c047498007033e162c2c7858d0b2252ec2a88d9f03de0f6c0bc8f4100260f3a1dcc4ed11de24442f3854f297a1c021dbc7430a3907d645883ac82a7191446588cd116a22741fd80030759001e0038f2702a63dfc0fa8f57076e178c3228045075a226c48a8f070f3a0ad433a415383ea3d5c0a980a3084e398a0a9c153047a11ac74984131ed2246424e8f750772072a48cd4531142001c793846b1d26010c48c81f51eae0edc322889723fa0fec2098f6908da0e5c25a946b1c5651f47a0805b002151f62c78591079e01540084413800e3c9c02194531142207c2c7858d07424a442488eeb08263e3a1dcc3b9123111ae0fa8f57076e19140038f2728a6225c8fe83fb0bc60e5c48c8493093e3da47ba846d08d612f4a3e8f410072210c71585fb2a8b01b494b5453876e001c79385e3075a0e94021842d1d26300624f8f74800f567c7c780071ed21b4c0fa8f571802126c25195451efe3a4c45b8521024e514a600c0071ed2567c7c783b70cca07d47ab89190fae162c3ed858d1eea1da460084a91efe1ecc29087971bba13c46eb5545800e3da40fa8f57076e191424d8f7f2a3e108c7314c01800e3da40a98919047a3dd40e583b9897a1fd47a04007876e567c7c785e1073607d47ab8645072e054c48c823d0b1e163494884971dd63a4c36a8125061a123c2448f7f0396475c3fa892f126a3d048fe8843103a0ee400381588feb163c2c89586876f0edcadb8e628a5f1fd444e442d98020f5c7a04413824a0c340ac43b79f16104cacf8f27007e07d47ab95451efe028c1cb89190b1e16342168f6907424a4424c848b1dd63a4c7ba812503fa055440b881b0fda22741d38c01076e3d02216c1532a8a02fc11c93932b3e3c9c01f81f51eae3dfc48c85210a5e12947ba84bd1e8230041d38897118e54d477591dd068610b4ad9c2011e0d14be7bf81f51eae14840a980bf04724e4c793803f01460e5c48c858f0b1a164474981fd024e31ac0aa8c5f102e0ed4297559f82a6246411e858f0b22125425084ad1ed23dd40e584bd2b0e3d02aa2d545094e3c9aaa2d545060212ac3d885f302a6246411e8491093a3da47ba81cb097a3d0403692970b8a0d2c38f554589563a4c01d8919092212747b48f75024e12f40ac8f411036300444e83a688273e2c2099521884a3dfaa3ec5910b1e246425e8f4107aa3adc0fa8f57072e054c3f680590386)))) (q (q (ReplayFast.packedGroup 6 0x148478d83a1252237b476e883d0d9e210c608c92f11c916562c5858f0b1a37146ea84f30386304221bc58b0b1e16042c68591086d130e0038f2f1e3e1d246f787db0ed2162c2c785810b1a164470a83e905023a8c1ea8f13086f36446d48da31b3610e421b85970b2a149c29284c509864cca617c7db00be1da4474800718ee30bc3a4827f000e3ac4acd8db785063892617c03f0bba491444c87f11b6e30ba715c58f0b223ac41ea8f3a98ef001c63b86030c0231ba63bc0071efa0f8c01f85dd248a225c8fe8f5f18ee22643f888a307261f6c3b48c2f095e37b42e28e2b1086398c75f959b1da30a0c7194e9380d6025a731c58b0b1a498403f84f107e2367a715c58f0b220f347a44db78bba16c4301860118de12bc01f858f0b1a16441d09291248a227448887051b6e0f541858ede9b6f0c2c74e4c6f8b1e164475f83d51e9130be01f85dd072616346178f5f1efa0f8c922889723fa31dc4218da3107b162c2c7859107e236f46db854909e631bc0b5883c9bdb163c2c6958898ef163c2c685b50d9e547cac48f6e985f00fc2ee9245113a244461784ae98d704d417e4c2f8bba163c2c683a1252204dc24286cf0b9616f438087050f161e5c1858eef1dca0f8cacc48e980be001c2c7858d1f0e176c4748c2f1e4631ac7b283a1252212347738f710daa0f8c3a4830b263131ae02f80071f0e23a46178f230bb6491444c87f108d212bc635874318ee3c8c2c585911bda1ab46fbc12108cd37b63f9863107b23cf403692d698d7017c6178469095e001c6358c778506389a635c58b0b1e071428e4c2f800e3e1c3ed849709463d943b48f710e9230bc1f483dd1c4e1fd479e4c2f8b1e164460984bd1e7a0f543fa8eb30502389a609c58f1b3523a63f98001000a00fc0198f231c4e125c25187f51eca3dc479e86d3097a0f74a8047f38b1e164430186011d660f5479e464f8cae1a1a216c43d1186193a02fc00700be3a3c74280a3085a1fcc24a8e7d0bba00fc92288a1101223a23f9ce8f017e08e410a8e890a4216343f98c2e91d303443f9c2011cf11e462ef803d04bd10b602f82b31cf1068e290953482531ba409a831d05f9017e00384ad0932129402f80bf0472163410c81291e363c5c7918ef50a4208046174129807a177c922803d0bbe225c45091fd118e2024426953f04fe0a0c0d180a301a20334081842d1e063bf4290812883473bec18181a282531bdca9a812903473aa4770812d865a4772094d53501460fdc06883fb019a16d4081824501d211d4094812d034610b61008e271d66070c97b41a38b0237b418b88751075017e01e85df0b1e16441598ef51e063bfc77e8efb0a42491444b91fd118e547c2da846f097a3be41ea827f1d3d001ead188e91cc6017c0d180071d2612acad98f7e800f068c3f98f270bd623a4731803f00be001c0fe814f1efe069c24e884b1eea227c21683aa83471fcc79385eb11d2398c01f8c131d26068c3c892448347068c3f98f2711d2398c01f805f000e162c2c68491093a3da47ba8127085a0eac44b88c708e213cc6cf479191d2304c7bf8e930fe63c9c731803f1142202463b80d11da2028c3c84c1383461fcc79388e91cc600fc02f8007093212ac2528f691efe3dd421683a7112e228444e88c7101223bc0688551001a13cc2384655a69e54d20d3c5eb2a7d068e0d18f7f00be12447b484ab1d26049c3f98f2711d2398c01f85eb24463c1a0d1c7f31e4e23a4731803f1826068c1d388a1103e017c2c7858d0a423da41d0929109323bac749812503fa31aa0d1cc130fe63c9c4748e63007e017c2c7858d0b223d5c5ce8ed10142068c7b484990dce124474984851efe07f401283a70812228432a88091f160ac406841a391d2398c7ab8b9d1da202843f98f27007e0e4c02f80071bee16047158f7f095612747498f75034e068c09384191f160eb444b88a10fda2024050803f05621fbc06880cd03b21dd449980e5243d38ae4748e6318261fcc793803f074e228440488e91cc62e7476880a10fe63c9c01f82a92b66034263bc8e91cc61fcc793803f03fa31ce15494de98271fcc79388e91cc600fc02f842d1eea122c24e84a51ed23dfc749852103fa3d5c5ce840f1da23e2c1588c01a9be1fdc1d64919808e53ba474c05f11d23dd4003858b0b1e067c3b2851c83e3226c48a889d11de07c42a8854f04861e5426341f1849607c426348f18e9a24fc48348e991d2109c7bf48e980be001c0cf858d0b2223c444b88c71232304c4748499009a3da425e8c011e8256e40bc4c13800e246427988f1113a23bc450881f0a8a13b43f98f270b1e16340f785510ab2304c74984b100860e849488eeb024a31ae184815a9827017c24c8f691e0e14843ce8f57083a3e2a48cc8f1112e231c8fe805f11d212647b48919083a3d5c290847108de00342da83fa98030c7c02f49199f1615143eb858f1e0e1ee43ce82b519c523c63f98f27085a535a474c58d0a8a13b43f984b10b1e017c3738485003e001c74981a91c56011c0cf94ee8fe7108c02f84951ed212847ba8007095a3a4c0d48e2b0fea3d0425e84a71efe162c2c782391cc608540fe8c7509fa31723c8cb9d1ead07c63f587e50cd901fe03186050785017e03f805f08463c9a03fcf8f00be3c9c731807f03e230043c8840b1ead1e463c8841f1efd) (q (ReplayFast.packedGroup 6 0x2fe260ccddb0a923782609cc13173a23643eb858b0b1a10343dc8f03183233c42a48cea9833162c2c6854b29263392609c647173a236400385df0fae08e41b5840b081a1ee460c820118263c8c33a837f06f2550260cc03d29be309c61b880706e6212c9264c139226246c8fd884d233e0dc49264bf980b22e747388b9d000e0a0c13f8e072b363a6a46cc2b705523b4a3fbc40f00b1192e09a8178898750041d54185a48a017e3fb80d080b3017c0c284c30c9623645fc84a9093e1f6c3b480590c8a00f400385d90926163c2c88c190506304c13f8e211c66380c70a8e2507aa1d241f18e19187312f46cd4c19872e2114425889f248a3c6c7978c2f0da6210a609c07b00b219140518397007a001c2ec8545249a09fc5ae92452afa225c450889b0c5a18748fe884310122454916955307f65564068876f0df609141bf922497f3017c255818496bb3854acd8ea291b300f402c84ab11b123961f383a891b3001c7af8efb09263d3436985d90f32497418894e680b3001c02c8747850638ba02ccf5b00920164aca801f038615ec0bc474580aa565202cc0a3072e124c7b6800706020c64777803d0f2204bc42287ed00aa0164aca8e2e80b3163c2c8805b00b21a4e7a283d51d75192e26182b705663c2a2ccc1c30121132e24f8efe8987109402f44398cae0a8a0fcc3e32631061602f8e85030a07e473e803f000e17741ec83ab112e0e5c47484251d2e19142bc857b099639d4adf8e89007e001c2ee83d90756225c8fe80a31d2e19141fd852911d222844049553072e37a42618f41007e001c2ee83d90756225c8fe95530872228440488a30146163c2c083c516ba016c0308c39048a312c08744cb90861b7c36a8e8909223a62261c2b701990f0e2c5858f039214720fcc0070fb607e42538e9909363a2c3b48749091e304c25e8e8883f30f7424d8e8a830b001c74085910b1e0612095c58f0b220f9c1e7806d1bfd032e0638cd280bf02fc003858f0472164402f80cb1d1e3a1410a84c3097204ac740818587aa1fd473782811bfd04ae74c8e8f1cfa176c01f9245112e47f405180bf0472085427683c307f6192c32485b507ee0e5c2c7858d07b210e40c28d950bb600fc9228897077604ac3f6418588d212da095c1850bb600fc922889d11de24446f4858f0b02163474483a1252239d409581f90e4a23920fcc4cf11b2234c41c890703f216642a843c391d2176c01f9245113a244444b88a3072e37a42c785810b1a14842928e8907424a4473a86d50d261d143a388430c920fc448488d717f2132c26783d900c20f0a5fcc58b0b1e16446da854918d123a62c785910c06180473783d51d011a4e36a88e489873a64003858b0fb6130c74587690e921a4c3c7879387d20f746ff87f51d011e3e63285491b511a4e2c5858f0b1a37542cacdc509de368a261c5db09123a2436985951d02180426145958b1e16441e685fb09871fe421086451d2d032e02f88e90196130c2ca84a3092e001c3ed87690d261dce24b87730a4210b41f483dd1c421fd479b47738b16163c2c68dd51b8a13bc21646938b0237d47be8f610d261e3a2cac8e900be032c2618497000e128c2ca85db0e923d8436980070f2638ac30187728f2718043b9c7f90d2719142108f788b2b162c2c7858d1efa3dbc29085951832370a2cac58f0b1a13c427d8d948987001c7af869309861d242ca46938fb6128c3b444c3800e130c2cac4a31ea1130e21683e907ba38743fa8f32885b162c2c7858d1b4636a46cd94870a9205ac63240cb91d2017c00384c3091a16541c985dd007e032c2168f4d1ebe1b4c9228897108611b62c785910c06180475483d51e6510b600385dd08da0a0c216446d807e547c4589244885b123471081c526c1032e474805f0986165401f80070bba0e4c24680cb248a225c450889d1012244447782831c421fd479b83d9085a018cacd8eac885b12343fa8f3711463d340518f6f0b6a1fb4486812307e21e4a065c0071bde032c1418e1c8197017c6f78f5f11d2130c2ca803f000e17749228897118e228c2da8393017e032c3b987f51e660f645fc8f5708da3d0407680a10d2610cc332842c9eaf16d42d795669e8311b41dd87ec97f31fd4799807f2b363aa2065c1c500f600fc2ee9245113a23bc48888a11012225c46384ed0b1616342c8846f08ea00340918185019636e45fc824b035a20844128d8b11a223ec1ec85a30f7e13426f7c05f000e37bc1418e332b363c9e13f8ebe9bdf16d402f88e90986165401f80070bba491444b88c70a4211d409191fd01460fdc44e88ef1222228440487931bde1c043cd8f07850638426f7c1c71bdd1e4e05180cb89da162c2c7807b009207141db87010e0a1e4c180817903de032c2a88eeb81d20934731d3c3021d37be2c5858f076d16562c5858f1e2e16543a18c77838e14723fcc3972a3e1fe441f4c2f8b1e164430186011d460f547894c11800e0a0c70a45959e5e123478d80070bb637bc27685810b2a3b743c7864d1d8a09fc1418ea31c2a20f6035832d059209ca3c7c5210da6176c1cb951f116e1fe448888cd107e1c0423784750bfa17fc300878f0f2606149eb45958da6068c4638c10898723a402f80070fb61da46178f170986165413f8ea28b2b3cbc78f87490bb60e5c2c7858d0b220f5478986010b2a) (ReplayFast.packedGroup 6 0x16446f883d51bd511b62d485b108d9187e300860303f238ac2d485b10c3604ac252804518de11b6310861f263107e630086030d2631bc23681f9185d11b623686010c061a4c637874909da25443ed861b0ed220fc095816f09521fca41fc46d0c02180c3498c6f0e9213b44a887db0c361da42fd8145107e21c424787f38b16305c5e987f290e308f40e5833b0fea4b74752483f88da1804301869318de1d242d485b10e0a24d440e8ecb024e3c9a236c6010c0617ec23681a9107e37a4437c7f51d4a1dce035954c88db180c30087db09da186c349876918de1d2402c812b07e207e461784a9082e1fcc3b9846c83f31d242d485b103f120fe30086030d2631bc3a485a90b621c14497886b0bf606a46f487f51d4a3b7c96e81252b191a4e30086030b5216c42fd858f0b1a1a4c76583a12522126424a86e711d230bc242804307c6048c00f83ab25e24a5c44b81a91d4a386476f886b124d1a4e30086030bf6186c349886f10e220fc0cf8f7502fe06a46f487f51d4a0d0496e48718d2621c430186011f1f0a0c6f448718c02180c2d885fb0c361fd475292dd00d655341918edf025e0bc4438881d107e3c9e020815890df1a4c30086030b5216c42fd831f063623a4020812710de056440b886b050637a43fa8ea51dbe249eac692dc90df01040cf81a91bd21fd40258ea51df201ac911809102360fc2349c6010c0616a42d8858b0b1e164461783e30d2612ac474812700864bc41d588971142231c40f847302b613cc27c89270e2e1c6c6f1886f07023be41ea8e9e924f0f8c2c58d348d2730bc1f1846909da180430185a90b6216bc2c5861b0fe612c40a2831f124e1a4c022957f0506187430f8897113637a40bf88c7122a070c388866d29a234d42a384f308dd07e602281f89df73b7c1ea8e9c9d97163c2c88ead07aa3cda761c61b1efd38fe2c585911a7e12742a487f29bd3163c2c88e1907aa380a4a8c6f70c02180c3ed861b0ed2536c7154927847e20f402c80070bf6180c3008c6f07e2249c752929700da304a493c0070b1e16441ea92250c023b7c185841d08da16c42d78ec701563be41a882a7052e538c8fd8845124d0fc62c785912b1508fe02c80070b1e164411f86030c0210a4ac5423f800e04ac41e823f1e4e001c19691e10b8a4b74768423f825620f43ed823f065a47842e292dd07e21da40e3832d23c2172c2e28319287204d43eb823904f2004c0bc849f06d6239c10c43f182560cb418c94390fae08e41b5812b063204d402c8007047238fc6f489511c9608640288179038e0a0c1f84e3f865a47842e588e6847f04ac003823f0386304a1f8ce2507e23842609c27f0506380a1f8c31129b508fe0958319047e56fc09581351d86001c2ef883d00b2304c71f83f09d8720f40958059000e1f6c4a88e4b1f1e128c3b48e5b0e9210b271fc1352b7e1f5c11c804d083a05e4108836b0f6e0bf4367842f1c7e3bf41cc8ec29c7f162c2c78311054e38fc5d38ca519521e6c2094ec38bbe3bec77a864d008a491a71fc311054e32ba1f8c7d71c7e3b2c02686d302f2084476787b71d860c443cd841d07e23b22609c12b026a016411c865728d20a846f48015182508fe0958319026a56fc41e80590fba1f5c11f858d05b22e749e18e3b1d5a3aa4026817904223acc3db8e9f0a420c443cd8d54a78709fc00343f1872e16342c887071aaa351449783f110854bde36582e2a5af02c415052258cae239a7c7c12b00b237a472f4f8b809a1f5c11c8135025200bc058836a9eff12940954f758b16163c5e5cbcb2b2e2f3a5e5c4f109fe2f2a634c9511c9520fe256812a907b04ac02c842918d11e4e0e1811b25ed04ae02c8e37025610a474b412b80b238dc7bf800700b238dc3c9812b1f151e4e7c787931d323dd400388e90bbe0e5c41f889f107a0e9473e483d80b2108c71b4793800e1e4c7c7883ca3db16342c880b308113e3e32286471d0a2e747384793825639f43c984a11d1520f602c8e370b1e163441e8e890dce12442428017004a047c11c821701bd20f602c8e37000e20f47c5c4231cf920f641e8f7f88223a1241ec4270bbe23a41cc80450756225c42186df1cea47f4747852107f602ac738827f050639bc41e8dfe9eeb163c2c686d30daa3da674495931ce93d061ee83d91e3d394e71f8b9d1ca5381e32288429bdf09348f64de992a212a47254ddb8bb2541a6e2cf931f0e1e747874ceb9eb614847b64c8b823e026a60ccc19191531a64a884ad1c952fe63cb87008fef0e4c5e6923d25751d1e369870480b3001c3fb80590e8e3a5a349c58f0b22180c30086928e8f1d1c13f959b1d752d76012817880b32fe402c8b9d0fee23640038b5d18d223a4744827f1cde191c05085df050637fc0358dc5081a33aa6e2c39923f6210c14a86df057639d4196827299d73a3c323803d0bbe162c2c688011226537c33886750a9615343168d9e98d32d745fc8059000e0e7c2c7858d252239d4634840b1cf931a6474803d0bbe0e4c63483ab025704ac1ec8e8098d3191c44b88a123f6210c426919f05d64932625c8a11012542a609c21902f12d765fc864700b22e743fb88d9007a001c2ef8c1303de2d72609cbf90c8e01645ce87f711b200f400385df18262d76a6f88091142246c338828304fe18b41d5840b16b9304e02c87f71826))) (q (ReplayFast.packedGroup 6 0x392c0a2842727b51fd61db8f1f03f23d0430d80590256392c24c8f1b097a12ac791858f0b1a365429084111e2d1066374871e876f3b0c20c87f50832018414183b7084638523fac5df0082122c2508f1b1dea392c09392228833186c252812b008607e41ec85dd07562284426881f0fea049c20c83a300c210b4301953f02b6127441f8e4703fa3c0a41fd223056a31a473347f5883207e41ec85dd0916186c72b805900760eac450884d0fe91fe6468893a8feb186c02c85dd09163bf418782b32a7d106620c806109160a0c1db8e2083e3011c0f846938fd24e1a20cc61b094a04ac02181f907b217741d588a1103e225c463806105061062216c31b0859180e184830f1db110b63eb82390dd20cb417d82f9003e1fd220cc3b7094a04ac0938419033e3c9c1878e1088330edc3b2849d1c4e104470e81a31c160cb418d834c876f011c0e481f180d653ba054c04700d6497a030c0611d62186c054812b00b238ec2468ead0bbe07e41ca80eb03e23afc36984a31d460f6402283ab112e127c46388431d66190c30191ed1d763aa411f81a31d3907c630d80a900c23dfc75840a983e23aec05484251d6507c61db8ead03f210b475183d9008a17741d5889700c23ac40548eb3093a3afc36981f11d520e540758e0683e307e41ca80eb173a106474d8ddb1d7502a60fc842d1d460f6402285dd0756226c48a88a11012207c44b88c723fa0edc7568c751bd6160434987f91d52148423884750b6a1b6c1fd83f5015210a475d81f102aa07dc26386b10f2a19b23fcc3b71d5a10b4751804503f20f642ee83ab112e47f446388a110121044349cc751c7607f421b8ea9173a31cc74d44378a4255b4a8f442d876e3ab40308eb101d6128424d8ebf1d66176c36984231c76102c2108ea91d760f1632287f8876f018475881f909123a8c2ee804507b21224751858f0b1a0e849488e9d18ea162c2458ebf061a1b549789319033e0eda030c61b00c23a8c21b8059084638ea030c1f907ba13b407587db0c361774022806100b204ac71d83c51d5a124c24c8eb30ed220fc21643c5872a163c25e8acb159a0eac44b88a3118e3d5c1e2884300aa1b4c36f8ebf1f163a72030c0450bba0e8c0fc83dd09da37ac1ca80eb0b16163c2c08591028a0eac44b88a1113a228c463881f1222237c4a88eb318ea1a4c75684bd08e611c46c48d97078a1b7c07680611d3a37c425a8c6f029e0c6c6984df187ba05548d8874b03a6091c3fd941a8d27163c2c683a1252212443494c758b1e163409381251d5a564c74e4c6f83f20f742c7861b18de15ec62e4c6f89da162c3ed84bd25863ab4248876892a301140fc83dd0bba0eac450881f112e228c0a280eb0b16163c11c858d0a8a25446ca8d97078a1524005805500b631740aa8e03042a037406d8bd3833e024a4a8c545008a07e41ee85dd0756228440f8145074613b42c5858f0b1a12f475683a125223a7425c81250dce121400b801f12a22f4c617c30925e12f4e27992c3029e1c5c69a4951824a05540cf81a9012e380a496c025002e037a493c54b18e923a600083aa8d273a74a768ebe886f07e41ee84ed028a162c2c782390fb6163430d86931d6610dc75484171c7608540fe8c5d18c2317c27885470f1e319c438c7110ed11a4e0fc83dd09da163c3ed861b094e1da441f8d9b091e12f4756443783f20f746f581450b1e08e475984371d7e1a4c24a8e3b042a3ab40fe84bd18b910de1ee84ed0fb6186c37b87490ed210da349c4171d52163c2c684a71d66125475684bd0d2521be496929b127120fe75f87491d611dce3eb823900d60cb4aa682730b8a1fcc17c4621862a0c3c7878309060218842508ea31dba0cb43b281c90699188618786211dea07e41ee8309061e0c043eb8239092a129c3b986e91d3e01ac19682f90feb09cc3f9c2c906d51dce0a2858f04723b9c77184bd0ee63b8420b82151c8607f462e47738b1e1634349c5211b2918861878efe8c3f4bc40aa94870e224d1c5fb41f983f23e3a301c6430c8a47b475443f1823e4ba20fcc7f51df21fd40fc83f1023a011c752806b012917fe2bd821483f307e42e2861b0bbe01642ff8041244517fe2c7858d0246049c2428eca8b630c3c74f41f98b6221bc0fc45b390d6210c17986432aed16c6aa28ea525ba4ec42d885df06120aec752806b05923b1c2d988f507e116ce02082a90142097c42291fb10d60a542da87f28b633a9430d85b081d7186c2fd86030c020a0c6f495451d4a03ac2d8c05902561e4c1f840eb8c0618041418de901d617ec75283090ee607e2178c32d107d07e62c785911df503ae30086030bf607e471580eb185e0bc47528f8f08db07240258e9285e3163c2c883cc81d7187c02186010c0607e471586210bfe16a42d885b30bf6163c2c0859108da31bc3b286930756225c45088c7103e21c41ea92970fea01546f482f11d3a56fc18d8ecb024e11d423992f102b61fb40e9818309a2069471f80eb262121c630f80430b52180430181f91c5611b463787650d260eac44b886b0bfe16c42fd8ea50fe64b746f482f11dbe1ba418d883f85f6007c13c42f180860eac44b88c710d638ac09292f105e2068419588810916235c76584d108e51fce191832d1dbe049417846938c02180c0fc8e2b07ce0f0c6f4446d8c3e010c23646218b1e) (q (ReplayFast.packedGroup 6 0x4e4445f48ab876a4dd426888d1115522be45785a2a837145c935540189f62eaa9fac3b509a14f7609a82faa32f0f841f39196a7b71454233533f8eea4cfa9ebc13b09094f2e27d93c5ab92168a069c7270ea9033e0698003019d4eee09387eca73301b496a5387a5f2168a9b9c93f12454cf647e86b3924a1aca991c18327994c6603683d0a6231b5409282f2a40b049490252e5803a0a8296ec0b705414aee28a9362a56713e4a8952978b0e515a948c24b27e949d612493c4a4bf091499e524785624b9291bc659246d48b62f1922c9c5713f47154bf98bc22fe2912c0432489488e01f94faa43f151ca4640f389fa03ca906c247294d35861248d60a3ef1e1ca2f51ed86ee4dca417c373105d46c62f183a498df04f46374899848e226230fc5490c3d44e608d944c82bf13c40af43b78bba0eda878c03f2489426e2f1920ca1330e3ca7e4f8f8af64f2a7c5c38127753dfe1c792749d870ac476149bb8e7e26ea7bac0452a793d5e1bc94b29df715a49cc4ed787264aea765c51524d53ade0308eb691cb177447247f18bd61fc2761c0a123ed3aa639f94369d4b17bc3b090888c13181c30487de9c77159471d4e9b8e4e0ca271dc4771c7538fe8dd91c30a4246fa71dc1e10a7d38ae044948a9c0f171c2df86369c0701d41e74483803e06542414df38c1e0f426f8c071048137ae18783032135366e6cd830b061243026cdd099062a450a66dccdb22a60c5484e4cdb86160c248674c75a3320c2c89c4c7387ce0f6c8784c6f847230be37682fc937b093c1ce861724fd26eea48819b091613a244cc5490b3d20fe4dd89bd0bad14ae278852a907b23b4465481b9fce0c0c7fc431785ce0c5a3ffc6a10bad1fd6074868f087d1fc602294f08ee702c415146db8d1e336a30fc1d30c3d188612382068c3f091c104452b8fd2520a264cf5f173a3b5a1dcc58b0b1a367c62f854d1b49057e3f4824b02be52921dbc3d92645022e0fc82390c360edc04584950a56132472d8f6100b2051425382150c3601647b881fd0b1e16342c8840b07723d42264c08b092a132430f84a71ec9187e04584ad0c3607e404584bd0256049c253861b025607e41db808b0a560f7426483a300c2397c30f806b00961884637803b256610847c1461f847a163c0e58e2703522fb2264c1f907ba14ac04584c9097a15142c782390c3e317425682148c3f12f42c5858f0b1a36542a48d96899315140fc83dd0a56022c24a83b700c208e430d8e5700b207f40a282150c3e01ac264819f28f11326295861b0116125472b805903fa00ec1d180610992206c42486210f220acc77e461f828a08f40e58e2103522e52295c423011510b6093952e81170edc0fc839501d6186c7a087f50bba022c02c812b107a1264216852b1cb63de47b08ee5008a1b7c30f88432a2d187e321864523da3d42295c42d0c36022c0958499076e1fd430d812b03f23d04030959b0a55160646384728a57177402283ab112e231c1418e211c16131625e94d2885b186c045812b025a0182045c42d011503b618d82fa811703b43fa85dd076e07e47a0808b0a563b92045c0ed00c2022c3fa83b703f23d042ee95bf1ec2049c97883010ee510b60768061011601ac3fa83b703f23d042ee80430756226c48a889d11be228440f8897118e228c37b858b0b22048423380950d96005c262842d0b024bc418481551dc63bbc25e84711eae095428293470ce9160609381251dc514ae0928c2e899305740aa8301024604942628ee30dd2551a262c58f0b1a0eee373848481db0184045858f0b1a067c07686e7090a005c74940ed81161fd41db85dd008601840768f61024e067c0f88e5b24463bfa076c19f01161fd41db81f91e82177402183ab1142213444b806101da131425e8f6503e2395c8fe8395081a10947a68f6d2aa6028c92683bb02921fb2262c3b703f23d042c5858f1b2e05147a084b10b1e13fc6cd87171a6215ec0a78c5c81db0edc0a285450961022e3fa83b703f23d042ee80430756228440f8145011603b42a284b11b6e1634373858f090a048c1d092910352382c184815b03fe3842076c08b076e03b42488f710352389a076c08b028a0edc11e81cb03f21fd47a085dd00860eac44c87f1112e231c451858b0b1e13140d48e21097a049c0768d96898b0edc6db40ed84960ecc07585810fb6526c0d484f30c6238846f383bf08e61a3c3f586d70db62414a0d408b828a0edc11e81cb03f21fd47a085dd00860eac45087ff103e225c030858b0b1e16342c88bed17de2fac5f8883f0c3e022c0918127024a3d8477194870dd21c5caa3408b87760e542c0815501da1fb412381d307e613146fa8e251ec2022c26480c128a113162c084c5097a37cc90f852a8c3f051411e81cb0b162fc42c68bef0b1e2fb402183ab1142207c37b84910dce12147b881230c3d20fe0a2858f0b1a15142a484b102aa1b9c09184848feb0edc0fc8f41047a162c2c7858d1e3e1fd40a2883f1c2a072c0d48bed17de2fc425e94871e361c442488bf70a8e3c8a41fc7f50b1e163441f8f1b09221b9c24280250246005c03081450472177c020862118e6056440d884904be31d4725811b042e513263ac041004a048c95982a91e5655847624c7380c201ac637c19f29d520fe3fa883f0bbe2546093804124463bd241fc7f5076e) (ReplayFast.packedGroup 6 0xaa48885697ab7a18a466856958c521aeab49c7d90c1e57fcb22462183a61524310569189d24b12b47d5b72d1b4d9c35b486587b641ca161c32b10ca0b0ab45c7eb27a15a265db84fd1999587697f961d25b15006a4484ff280111ee23d851ca4b71dbc0e9854b0a59350ea22925b1a8559b6276966cacb71f64b2d53878fd213c49c3852aad0f08d411d80bd23cd22361c5872705ce1f44441888d2d0b3a6c1138358ad07140480256818a023582b3fc2e71216221c7ab567d83421feab3dc175043559e60ba960ca4db1f8427f926cacef02143148725030622aab3ac5870e4a4ccab39c145035d59c627f9520acdf156c9f1486590ca21fab36d1ad258959ae1bf88369b070dfc6c156698a123aa2b33c4270b4d2fb6a548becaccb24743cf53c58fd21c9427893c4aaff018cabf5663808e024ab30c24d29e1597e1e58078acbb0f6c8d9565b888e50dab2cc137095d595e1b98c50ac53086424f8212ab1b1f7409c958c915f4324184914c87d722bc1f54cdbac52336ab2ac6e905f5594e23d84e6aca334ec69a85471a65593eac984b2ac9b59341f183e91fe159368af83e51ff9592e8bd915b07ce3fe2b24c6ff1a69591e75492c49bb315246ec56458c1e0f32b20c5b92c8152163ea870d0f694b16a4292c4a35b57f48d65643ac8a590cb2384f115995916b228b10ac8f13ecb214c7989de31e2b22cafd09de2b6ab21caf709ea2b4ab20c5bb0d5558fe3928d20ac7b18a481591b5a36a0f6c8d14cb3876a10fc45f88bd11a623dc65993f4ac7702bc0568240ac73013c06f56378026005408053df8e4a0ed49ef84d0ac6b196c150563385ce507ab18c0b7048158be1729270ac5b0e841cd84ae9f4b0f9c7d2562b8ac214eab14c6f70ea557b61d984eaa67f160c99f8898906f1dbc2a581d3106d4a2637f87e92bd948362a692892419589e9b98752ac4b196c14f56239426283c2eb562184c652a28c6c3b5231a168aa1fc6070c754636a1f93be8d3700841e845118d361a743ec8511286e46342d352c98b8a172c3554837840e20dc964561f83021c9ca8852dd86ce4b741b4561d83ce0a82b0cc7d52c3154863f2814f0a9a5482b0dd4812451586634185790f65585e23c84e6ac2b1a0c3d956078fc2581a908c2352421581e1239606ac2711a4a525611809a05e2b07c6510d0d0bd60ef82f506d158362bd821aac174be43a956098faa15e43db560786fe581aa90c2430b3e23ec47c8825250e54840d756078a9a1bfcaf6d5ed0b3d222e7ab837903a2222a3ffc6a50ffd1d5e2868756aba713e412495d2ac0b4ca40d656038336580caa155f7abee570ab01c6f3066d58061d0839d1436550c50455ff89ce138c0cc83d0abfb0e841ce84e2abf726844d185d6abf328ac51785d6944b288451285d699c357e467784ef19c157e627d84f519b957de39288d112761d528d6d1e909d11d5e23c92bc8ea71d5c3df8752a31b1f6498c83cd257a124ca14500fa01e46b41f3918cabeb040412055f38ace1502af8c72701a60b9c9e5893b043e21e474d541183225042af7c62f194157b647d88f9127e24743a887c5259157ae05a82a0abd308d42754e2b830238aa9eac0ef03124f52af3c76f03a61e8c41b8206abaf1bfcaeb53d5876a1cb49ea55dfabbe1472af2cc7321dd578e0c084fd0fca4f32af0c48909d5577e23b9542abbb15fc3dc53a58ad64e92ae9c0852ba55446a888750abb71fa42d15585804a007c080552f83360cda9f2c2430fc2153427f93e52b09366e66d8d9b07c254ba980d3010b414a26944859eabb318ac99e55d78f421f143a855d586163faa9ead3d5087d52f6a5e8da70a02377aae9c1832b86574692b81b2a67b092c99e52178302485c06950bd828a12da85ad0b5217a0f6486255cf83024f32ae1c5010306570aae6c235066d572e0c08e9aab8f091c9c0c375270146463f49190ab870ed4ae0c72509a146461259190ab7b1fac2d155b9830206baadbc7eb0b3556d628b95b38ade169aad1c87d06554f7e116843ea323526427f93dea00b4644802559f808a4912accc13103394cf63f5933d0b4517e638e85f8ab2f1c741d785f8aadb22040c0956cab1b04f4120558b89ee338290bd217036556263f5946a8f1b1e34482557f8c0a0f1aabdc12708e555de27f87e92adf06cc90b8750aadb20a40d9511da25644641ec911caacf13f4a5551b7a05a469c1ed91b68cdf19bc4235545849a13ec2d191eb0211484e90994a8a42b140490a547da8fa51e2aa0c87906554e4e2bd9392aa7f074ca079442aa7b1d9c31f552faade3efc1848feea6ff091c2a4937f0c3d06d6284926a836306d410f81b0aa43089c1035517862a1fc2a89c51726c520be3f2882eaa0f15ec21955038a3a121c275550180e609e2a7fc63f29fb0d2c04c54fba4aa0cdaa78c7e9279553be2b387b2a9cf01dc93e545f80e6517a90cc72724323582809c6ff2905401681290132009538e80d902f07b24032a6dc07509b20f4aa5ec4fd09fe36b2a59c56108ee12baa53c7e10dfe1d42a4dc4ff19d9524e00a801d012d524639381812665523e0358069066d52363f4824b09fe168a21dc0130875521e5d984f1175d51f627f84f919b951e65db8cef09e63382a35c4fd2799517e1998278a8af13e49d452d3802a4b4aa29c8092ab150de2889432a723))))) (q (q (q (ReplayFast.packedGroup 6 0x529c3a787a30f4201042ec85452f1a22247ab927106b20d5c1148227045607540eb864705563a6c446887f11061abc2fe862f050609fc008815510322454338401189da13fc27c8295002222a445288cd00ca16da14ac5a71445004600888cf1082019623886e080232174008829500ca1a5c1df578d8dfe1dc43f082e72d0a1c9c49d874f10fa09fc193568590f22214b42578b8a9a091ca1857898f421f1c35a57878e66138abc2c7150e16175a353c6a70fbd5e0e30583cc890307a4240578188ee14f2bbfc8a3077d5df6ba28f188197032c5be540fa81e1e8abbdcc6117e2053c69a55ff83d61e1c1b454f78c1653da8f9d1f32e9912060f2802e880b1dfc24085d7080a14ea240c4810e6e57fab15c4052c555de634e943ea71307ac9c4477f8efe1e0c2eb57778bd21e6c18896aeaeeb179c87857598bce5d62bb9c2c92839000e2c4858500055dc60fe88b72edf23bc2a8576d890e3e029fcc03f27f25d32bb5c6c10fbd5da62c48585015619341fe57678b0e160c6bf8cdd06ee3732ba0d7512e825d52bb2c7330ed15d8ebad8948aec35d5c78c575faebe0eaa001c8a7114622d444b83f700060eaabafd5a90a055d362c485852e995d762498e54aeb70aec171575987564d3cbabc6d30b0a161c237483d8b0a161c3699755107a11babaac5850b065d52ba9c5850b0e1b4cba983acaeab1e5c2a75753a69e11baba8c5890b0a19141fa54f98b12161ca7c574f91be1412ba6c0a307ed5d2e9a79744ae9307f4ba2883d0aa15d1e0fe8550ae8b16142c3812708e15d0e1fb9741a3fa23aab9fc05b07810fee32283faae7b144cb825331ab7a4cc426853ef81de4fbab9dc50124315ce6124808324355cce28080d28c6b01dcb9946338c6a18cc2eb51d5a3aa09ea88ad115222e0f847eb5071a0d641c41ec90769b3707240e38d9aae6f156c9ae5735978e020c5b057338c2e0f4294dd01f1f523f742f4803d12724a6c12f57318112021c592572f8e7613a2b96c5c30b7618f2b95c6ed05f153362f494ccae533f9c7f283d71fc55c9e0418b9497c3020c5f04dbb9b4a0ed46dd4c71876a31c2375c6ef0dd61f7ab92c7370fbe1bbc27557238dca1b8c3ef5721848a0e040638208a60b0914982535b81de4d6ab8fc6292d2a1404b8ec7cb0ea95c6e398872f0bad5c6639284f90ea95c5e1a4863eae2b1ccc2858768ae27556490e9552ab83060c27c95c0ae234ddc93b54478492511ab87c0892b115c3628a95b2ae171faca55485f8c561f9c073927710be3dfab84c7e7295623ec47e893f124a1d343e586baae0f137c03a83d2ae0b1ccc2745703879a5914309c6130fbd59763048636a3434684b2e9028ae0313d49ef451b8a36169ab7fc24f05b15bf696582d8adf718a4b139694adf34fa419b43bb89720eec25853738c521a449b994c2adcb1a44163885f2d2b1f9cb4a53ef8d2e4fbcb7282c6a7bf1a3c3f386290d76248c49488d311864f7ab7bc6290ea91566b6585588d37172434d56f582d6085a507ca0f142600bab79c5b90b861a1a9b9d3730d755bc60368094a42b18bc90a56ef8ca61a1ab76c57d0f755a5e3f39696a9f7066c754922b283a53eab75c56f27c55ba638d87baadcf18d4319927eadcb230c433415d8116001a0abc15d000a055ab71c60b0c755b862f685c30ca64a5431c4b4f8fd62d3a8d9d1cb07c246ca641cdd31bc2152c64156a18c5a1ada911c5e32445585e33296a0ac071cdcb0b54e78e7e580a9dfc697277d120e39b8482a74b1dec9d247578e6e1d5aa0ec61729cd131e2c484c6a3eb0e748fa4d25a84a5072047c38f1a490236046808e82fb06040be569bad3656f2b6fc16f09715b762238df28c0f1afc30354878c5618bc6d38da10a92318aa3ec4eb0a3951e6a3c947d290d4f1e9e3924cadb71fa42cf4c4b98960eaab02c24b2c09444688896d9856a0adc1559048adaf43a413f9186adab02dc1ae813d03d95b4e0de8240ada3418c154910ead9f45ec13f90e2889b183c2269318ad6f01acb5b56cda48a153cb65c8ed11354ed605c853503d9410682081fb210d43e615982a7207a09fc82750e1a1c209fc8af5087a10e09fc85c5041a08209fc83650f7a76a43e27dccf9505065ab47dc904503f609f48454fcd9f9a0a0c13e90f6a5c7022497146118c2209d29a0c64d268224e29b4c7eb26d21ae2b54c2b320a13f2e812827f1f95593615b96a8a1f3449415490789fa33f4487c827d20593f46141827f1fa143d613e90f4ac975934b2556c9811206cab04c71b2c113e7e7cf83d91f515b1e1f383db23715b16426825ead8718bc3168c1aad8318a43f395f6aa0b02aca82503d85660a9c81e56bfa0be0aa48854f99854e3e627e6cfcd04fe40aa822c27d20894ce60319338ad7b3e5c15496b09f2f3e5c13f8fa8ad77069c9e394d6a3a3177c8e856b98bbe17942f591a6ad6f184493e56b58daa1c1ab59c89723fa0feab58cfdd04fe3f02b57c6d30e0d5ab6b568ffd04fe3f12b56c27d0506439a1fcc8b107f1181e30396ab8bda18ea578c7eb15e1525e1319496a1ab0a0c13e90d4ad530aac7cc5571aae23eaa9dac2ab2769446688c82a722c15a9e153917cad4b010c96056a380823ecab50c5e323555a7e7ff969d8506461ab4dc7eb19a15786af0851ca7a31fac12593d0ad330adc8315111a0ca) (q (ReplayFast.packedGroup 6 0x17562ea802900360e7427685a72cd90a569708e0707360e7414a84a50f5643dc8028a12852b4b84703878b2fca0a5456b8acd2e7226da14ac39b073a0e84043862f29c6408c7fe8fa920120c442f48294afcb17442df85cd0b8e57e412a817ea8bf0b74a2f55d98d1e5762a2fc5bf0b9a1a1cbe485d100460e6c2e3801b073e0e84233858b0b4e3b2c284851709da025431d84332fca0ce438f84b704165fa4be982cf28be0902bf4cb1d15de2c7c4e68b012cee2b7abf2c5bf0b8e18ec2e6868725ce5f4ca2557e18a165f62be9cfd11f9a1e74b5655638ba216fc1cd83a109625f4c257544b963a2c7c4e68aa515be3e863f3862b2e752826014801b01be2822585cb0b162d282616e8a092f7e16fc2e68686961715245854a09af7e1994be4802d004600a400d86832fc209145048fa1142e28a40748a0f1f4f5a8404393649f47204c0874fa1848a558a504c34525c220bc1cf83a114122c1c51489c5018e020c7d38fa30a423e82504c345067228227cccf991f3528269708245105e4b9cbf280c7142e287c4d18a090b1203a40e98083071a06047ca814528955f961228d2b2fca020c4db57e5a5c20e6c1d08f970e3612bc9ed8e06afc35f24bdf882f0d060e844e889e713e627ac2c480e92fca27741c697e1068a4b844cf82490302020c087880b117a1fec9d085290a4e4082bf3c4f3133d5f961ce83a12a8627a419f8341133e27dcbf1c7e72e7318acb9c57e184aa2762ab1c0c704aa29f46958a6a905f0e7c1d095628d2b51144178694a82b03a43479414afbf2c1455c83792bcd5f76bee854b0a9a2c12beec9ef0a8e27aabedc19109c95f6639995fcafaf23f440888d4afab05d425b57d382ea1c7abe8c4af09621c6c0bc455f8abe5ef2b4bc4fb2d2d5f3e1bc94c4af9b1484811562d8e2258b22b3c39f07421dec2b3853aaf9715a4bde57c98d520e741cf80ff08a15f1e11a8216af8b0e741cf869d08a15f0ebe0918305564432be0c2a7056a449abdfc39b073e10cabdec1e12849464e1f09192a78323549e093eca40f03fc903416982d2085aa41c1d1048e1fa4278889911f623dc47c893f110a4a1c9388207061a520a0b1c1db02c6085abddd0af062a462abdcc3112ded5ede5d384fd19415ed6bda850109f62f3abdacd3509fe2f1abd9c4d3096d4e469c893be9c4f1c9c71343eb8fd618a427d83eaaf63091c2a49300af5f13ec31783eaaf5b143495e53498a9a091c9a457ab81721022bd4c5310f1134962b08d24af4f194432987deaf4b13fc0c0948aabeb58ecafa550f8b76543ab29c1952f39526e3999652a4af526c5da44cd830613cc0d9925709995e8e399873f06995e86150829d2f3f197c1b4579d8e66139aa98c3512a620a5a8f8d50523e224e2956d2ad02ad574627c81832ba25702289c1910e66144c273579b848e15242d05711a4a6535aa3dd5bd11f622b4a3d55f18c5a1fac27e9710abb70934aed46b5a5461ad2a97d52f010e0224591552f969a020c5d554a38e7e54baa1ec6292be1507e173943d2946507abccc4410c695e5e05d866105415e56ba788a8af271b3431f5791803a005491c578f88820f42bc6c30b06220c5484b56f7adee0c241879136adef42c4181909eaa7f1c9427a96f6aa2b0604a8a95ca841307441bc8208a53f152ca9f48e3848e152494f88e30a595bfe18087f0ad0b17142de863ca7e3163c9f8447f8dda0bfa0f2c1e508fe14f2b18c2cf24f955962f49564aabb17ac878411185925574473410b8216088408855f189f61facaf85599871a060441c54618efa518421487b8aa831f141ac54dd81d24a0aa1ac2810ea9500e3be87b8a5cb09d413985c325c94e96b4692b68ad719ac3b882890f4250d4952401186e6004220ec1e1274a15ac64a841d04314f2614e80b52c611f763ea87dd0c1249ea92fc0830492053c9e4925ea7cf13f42d153d58fd63344b8553cb8fd64f9cb8553c38fc248561319214a62f18ac1424f8794d605fc53695c314e13e0eacc82409ee30a9c82840c9807a097ca6e80c89ecb170c2dd86389e7b17242e086389e470944b7f4f038be2182c31e4ee788824e623b0c76127053b3e0c787df066e0cec1b08c6e9d671a5c9ea4e2789f61fa4317826301a64f2c49d821f2a8119d6323867494474fcca6f45b781421fb20ebc58f0b225e0a030ca2300c2108c79140619446075c2f58f031c4e16dc77386ad00c20ea444d827d122a3acc3648f832a5219c4767864311cd018602281d700c13b9e7818e270b6e17ac02281d707522284030827d109a3acc0d3860d24f63b9c7c34f03808a075c0308a230bfb162c2c885fc9cbf37b42574a239cbe00f40eb80610d9a16445118e270b1637da747d4030751288e5118f870bd2397c01e81d700c209f4759860d1d1e3c8c2db83a9114221340d38ee786223c0a747c5f11171288e72f803d03ae018413e8eb3111b1834439c6cd24f51b869e1815c8bfb047436684668b6f163c2c883e707b6001cbc18f3c86af171431d4295a1e24c5cb5741d79e060acc15a8e5f08523e0a0eac5ed0d921a1a030c007050609fc713815d00c23e1c0ea81d7062a533431787492d763dc42368f2283af3a3c02c87931cbd075636a86d31dce56fc7b241558da611d2032c5370a6612c2008c2e70e4e1dc43f086ff2d0a21cc49d894d062e) (ReplayFast.packedGroup 6 0x171cbf3505baff2416c8b597f6afcf2bf427f883f02d64bbc1a2871eafaf15ec2bc89faa2d7416c2b6916b0af65f9c4f7516b8af627bc278834b13ed45660ba871725dd417638b97d6a0b715b482e980b09e2600c0e984f9138213d43a18545073a0e842bc8b170fc2604482d9159007e0e9c450881f301212ac0b78a790dfe45dc25e916ab0131dbc27685d10b7e4bbcc0486f70e3e1e8c180895702b2224c093852cb02313c42e885bf0b9a171c1c08a24b0174174bfc854509da17442df85cd0b8e15b457b84ff107e15e42b08b0115e65fd6c058b01048e1fa40f7839b0742604425a814502de20dcbfa581196021dbc37b87a312ae603e47f979ab01b0a54525580b8702286a82ec56d20b960261ce83a1214612f48535807867e0beac02c2b32d7545661cd839d07424562c01c561160945668ac84bd22ad4176bfc905d16222bdc1a597ff938213dc569505daff25ffa82dc39d0742416c25e905cafff5ffc2e885bf0b9a171c57e834b107e13f456657ff89de13ccb21834b136d5fee44b955caff313b41ce839f074257f427297d92fe61c843e987d902f608d411d854308a25fe419488812ff627245848aeb2ffe27dc12181d321334264c00c29514b55ffe27697d9073a0e84272839f2bfa08d43e9854316125fcc4e4872102f65fe4194888111fe5ffc2ba8b10afff092c2be94ad163d5fee27697f32ff613fcbff857b133d5ffe27697f309fe0e741d084e504760e7cafe87d908a226e411a87d30a8626fc390817b2ff20ca4440824703a64264bfec295134d5fee2b684ed2bfa1c841ce83a12fe613940bd97f90652220411d839f0fb2114411a87d30a8627045828ae50af627bc12181d3052a426452957f989da0e741d097f32fb2550c4d78aa109fe15b454d57f78af627a2bfac02d003605e453897f3873a0e84bed57f184721f7abf7c5d10b7e15e438f57eb808a17acbf557edace24b9abf5d53b034521b6364863a84df04bc1a882f310da09babf0d55321e347f444b90f0afaf05bc25a56b383be0d92b38c12125c159b6beb970aa2cb45941ec917aab93008c00d9238ab8f4b9c09092e70046006c04a55c586220c3c86355558b7e1734ae254c58af612baa36c29514854b9e2df839b0b8e0e7497388b920094b9e2df85c728da4b9ca6288b921eb0a0c87a54c59f9616fc2e388b8a8db0ce45358255142551662558432a897178c1d45415af92296a326c0ab0c9a5acaa03caa52a862c02504c5450a9a151c5044a17942e03bc4ff4a3b871a0e3c51d44bf897e14b29e6c24d28b21682585d7dd161627ea36dcb1d14fa28a45868b19138a27cc1c09670852b0b6c14a45d587360e7c06d857f08650a5614a86db0af617529aad78d2ded175616e85d52f92279c4f980e90d1e15b44f7824d0fd632b44f253518fce03a4347862b26a9256619a82788db70a5436d8958958b13fc2798aeb2fc22b824acc5d52f92256450b80e914660914562529f830613cc9e64ac585ba28a434787e3195a284a4acc2dd12b12af64df9389136525662df85cd0d0e175406381ef0052006c06f82450a8a5f241cf83a112b22ba458e80e9021a203494397210412074c55e9389160d25662ea80c7048a1514be4929f12b22bbc56280e903a20dd49a84959818e09143f1866b12b25054556529f87420e7c9c485d5253e501c1c08345068e0ce4a2554078baa031c88882c9207e0d141a3827d25c2381c7cb529f818e091412a8a8714ea1f8c3358381253d1b6e14a85d50a8a15bc16e81ef0052006c06f82452f9217442df85cd0b8e51b450b8a29144a1b6ca03862b069628baa36c2452f920e7c1d080c728da2ba458688d5101a204494388fd2b8e168455e973927120d1c5838a7d06f6187aa36c0c72f92008c2e3946d06960cfc1a28e072e7209e48228def15ca2c4453c80e90d1e18ac1bd9699260941161419044a8db031cbe492e128da020c4dc89c111aa47ac95b546d818e3e6c6f78f9906f60b2453c8f97068e381aa03c5d10b7e17342e38a17145257ec0749407256d517e1ce83a10302060c9efca9b0e27550c57b45d58baa15b44c845d58baa0b744ca45d58baa25c412397c91316151434787eb0b4223e447e891d124a4f7c4cb897528be2614a36838106f6266c4be877d0e261ed433286b8a8db0e841cf9389131e51b4a62545f8fd615141ba945f298b15e44cd545f8cd653129efc5450baa25c4be4898b0d1e18ac5a745d5af92262c2c48545073e0e842ea8981071a4f7c4cb87e90e4e0b744ca868f28be23dc482876b2aaa263c3b7857f1335517e3f4859b09f626222eac5d5132e4f7e1a3897d04aa25d22eac39d0742550c4c6872509e21fa416e89950c5657242cd4295852a0b74be4898b132a26242ea899708ce169c28484ed27be2632504c9712f7a263a2ead7c908ce4f6c2d34295af920e6c1d08a0928be0b7414a871127b612ba14ac2dd2f920a54a0d8466852b517c16e97c9052a119c2d3842909da1eec37b871b12c25f942ea8a1704aa29b24b0ca2904aa29f22eac02d004600a400d868f2df6283c12a8a6a852b517c16e97c9004600a42e6801b073a0e848ec821b23b60864b3d92cd047225841a682a32df2550c16883350fbe1754b368294ae735ce458887eb16315ce63f387e9161959b6bf287e715d2271456b95d315f1))) (q (ReplayFast.packedGroup 6 0x12fc4cf86652712092c4f5859f0ede21da0a9c39b073e0e843cf876b0ede1db429d8b0913d626fc9f2814722ba45b48b9815308e915ae26386f70af6051441a888b2f7a151c3f28295149e085c10d823703be02fc06d8ab514120ddc144856b27822c1cbe28ae2906b05143f28189106a166cbde87e50052173447c891d052a0a8410b81df1076199426097c10f4520d60a287e5031217442df85cd0b8e57ec125859f11ee23f4408821b017e092c2c180db12ea051414a89ff042e0e3c07381cd2cfa0422263c3010f4e131cbde817510ea21ec41a488baf7a151c50f487baf7a00a42e690ab0a8e0a54527821703be2ad414482a1211d21d6bde87e50dee062401485cd10ea0ddc14a82a1042e077c55a89b30ede151c12590910b3e0abc43bd66511f121d6bde8301106b0e6c50f854710691e9e0c4849d2b8d131e18b84a5098d1e7e0c4978b2862092c4cf44c78fca164c1ce839f07421e7c85290a31cee429c855854d2fba267ca12853b0496073411a82370fa61dac3ea84eb08a227a426389e68f3f1f9437b859303120e6c00d839f0f4e2c2c85b8875133e27ac125876f0b3e23e448e879f0cca5bfc15784331916424243ac39b216e0e04b7f48358fe242da3d3c7e503120e741cf83a12712509429d82350fa613ac41a8379133e27dc3d389e8906b1f940c48ac113662ac43d3c7250306092ca8844bf87020ddc4f04317ab8e0626016839b00360e842768189097e5fcc25784b1062e1cb618f8178862f0e842768189073612fc25897d902ea558c25f839d0742550c2e8802d05f6518c18b84ed073a0e8425f84e5031257f42d397f30fb20e7c11d8451158a1f4c29d817b0e425f64aa1872d13922a84584817f1582092c0ec82e706524264440472d862e13b41ce83a1097e13940c495fd0b4e5fcc3ec839f0476114456285890fa614ec0bd87212a8613fc3f489af137e26ac4d9838d0eea0b9c74d887d120e1a5cbfe431789da0e741d084bf09ca06242d3817b2fe65f64aa185d1005a16fc2e6839b0b8e006c5888a9b095e12c437b814523ba1cb458b871b02f229e4a318ab905ce3a6c43d8875062e0dbc512472d83120e841cd84ed097e5fcc1ce84e52bfa169c4e097d9162212bcaa184b123ba051437b839f0fa614ec11a878b0fc2558c58589ef04860da4bef44bf831213b4014839b00360e8482e934b143658b42d389ef095e12c45258a710dee051453c8b1706fe12fc586872d16162c143b78877106a255c3d3866505c2037cbdf487783a6081c12282e113211cb650d84ed03124174b1685a714e22c5c9a589ef149629e41bf83a1073612c40a284af0dee0e7c9c48ab906862a6c1738f57111221dc18b44bf943613b40c4905d2c5a169c5388b17149629e4c01934b13de222c2c3839f07425fd43f184bf271214ec55c876b06862a6c396967e897f286c276818920ba58b42d38a71162e1f8cbfa934b13de292c53c837f07420e6c25786f73006222c2c38b0b160a074c3b792bf12ae253444984bf120958b682e97f92c85286e445934b20ba062427685d10b7e17341cd85c7074213c450d89f7095e12c40a2816f02fe1c7c4178b092c5a0decafc562d8c4220c443e9621852a296cb10833f15414c062a482470fca579a538c18909da58b250dc34b20b9222e9a5905d031213b41cd839f074227a425784b10dee05140b78a712ff22bdc1238a1b0e222c042a687e506fe579c57993891562222c1a182e71525286e9a589e920ba5fe457b8247074213b40c4839b096205bc5388145095e17442df8afd0e3e1fa44178af303a61524980837b14355fe61d084ed03120e6c258816f095e17442df851b2b661c7a9a5d05d031213b41cd83a102d612c282ec18909da41749a585a715ed4d2e0c484ed0b4e5ffa82ed05d0ba216fc2e685c709de13f441f505d959a13cc4db4ac595ca2b144dc4189884e0622137c6df04dd03d607a8450959356a41d34a4b87360e8482e483b8f3e13063b8876f15690626525883b09de13cc260856d0b0e12ecb2189b7068615e42bd8561151e2b7c4f28acf071a06243f281d3048e1154231979b15924d2c4c4483b898215b452584bb15a6590c27b89c1068615e42bd856115362c5c4f78b050312074cc0185870a8a17442df85cd0b8e11542318ae513220914074883b250e5c8451244c18ada292cbfc84c109762b4cb2184f706962702c01c38f2fcd13062b68a4b0fd613bc27985870976590c4db83430af215ec2b08a8f15be2794567838d0e5a5114123876f11ee45642608904aff315b45258b0d09de2b5a9a5d34b11ed5fde1da93beafeb1a3c34888e395ca5f2452944c18d221a243e787c70b0e0e741cf81d311c613043fd80e108a245ae14a8a46a2b31fac34797f49497292c27697f32fb215b48ac916b136d5fd6c078908afcf0a54529516b95a613fc56d515989da5f648ac84fd0a022c428acc4ed2fe65f644e084fb1391416e2b889f6949745643c58a4b15fa416c4f4854509da17442df85cd0b8e15b42b08af715e613fcbfa883ea2b315e45804a4ba0b627a42e8802d0b7e17342e3801b06960a5441f8a4b0af22c041a3834114e205e49848a9306fe053c1319084a0b7416c17284ed005217342be857122d64564538829506822a4c1738ab103be0a841b2516b95ee13b42e885bf0b9a) (q (ReplayFast.packedGroup 6 0x517c0c4846313222b4c12480852add130635684c08a5b0e741d087250e4e4f7a260c15305ea131c4f78175098114a6130935a89832c34bfa8b1716221f84c01818907360e741d08ad30c5215ecab197bd096e147458286f72a8616143b788f10e4e2a6a17ac461098e0624011801b01264b9c28484c105ea267c4f2897113d212feae9845313cd0bd60c480230036024c97385090a5a117c25f839b0742157c0ba85710a5212dc17a87a50492114c4c547a588a626e2260c1890046006c04992e70a1214b4263845f097e0e6c1d0905b139227dc4cb817504920bd425b44bf8fc61f8458c42f58abe14a41ce839f042e08dc17a868908a22ba4348916a85eb157c17a84c1097e14a437b8189103221dc3d288f110ea039c14a8a570c52290a43bc99715d6039ca0a48198abe0bd410b81cd098212fc40c821b017e1e944e48adb15fa265c0c180850ff620d640581088f4b008c00d80931c0e17442df85cd0b8e0e7c392883f131a2be456687a70f4913061c5838f052a508c51f44bf8b0e161457942f583121dac3b8876f09820bd425f8acf131e2c1c5848a970c52486240cc55f0a52085c0e6933308a626e40c18ae08a53008c00d80931c0e162438989b715b62b5c5668989159e060c3f087250d1e03a4124876f1032242499988d711865294294843c90330e3ca36471387360e741d087130f4e0ed440c883510f602144ca8877132d21ee1cd839d074227244e288778c5258f429091ae906b0e741d090150a42404240cc189131e2c1c4df967716111e9e2e885bf0b9a0e6c2e3839d074220fc57e898d15f22bcc04286292f9a58f2389c5d10b7e17342e3839f0e260ed441f8afd131a2be43d2c0850c52407a389c39b073a0e7c807452d898e0e6c1d089cd163e27ec0ba8571096e558c37b850915be2c04296845f163914b639281890fce18a43a689451286235c49295c315de5f2493b8a5e898f054c2638b17031211844cd845f08a614b428497e8898f054c26389c116221e944c8829514a6115c57280ef0d2e1c4a3d2c5810e265fd4586845515ca1a5cbf347138fc2090ca2f9803073a0e7c1d08713160a1584a12853b039a08d43e9876b09d659d457b47138fc2090ca2f9803073a0e842c2876f03a608cca48890915361c94389458181d2039c471452d83125fb2263c1ef0052006c263846101bd131e2df85cd098e117c34344c787360e7c2b68432897f0e7c1d08abc830f0a5451f83391516098ca4c4153830e12fc26381530a5a160458481890a9a1f94123859f11f624fc43e882506722a5c069d4992f4a0a04069472386f24c1a2c0c1890a9a1f94123859f11f24a1c1cd839d073e0e849c48561096e509429d8145039a08d43e9820709d60de42098ab08a5b074c3b781890a9a1f94123859f11f224742968381241a0adc3d2452d852a15343b787e503a61e9c39181890a9a1f94123859f11fe160c14a89750a5a16023d3c5d10b7e17342e395f88e470624123859f1206160c4ff838f01ce48a4acc81832c0116061708a288a5b27fc1c78691106a24220c3c189097e131c2a687e5048e167c47c928711ee23840a983010e4626fc3b781d325421604296896d030e1e9c31041879392061c3d3c3811345061e0c4854d0fca091c2cf88f9123a48343d2803b0146061c231866b13891c8e1cd839f07424e242b089b3096e0de40e88145040d061e0c4854d0fca091c2cf88f9123a07bc1c8812703f605643cf87a5249e205c40c86f90c8a231c42187ed122a11cc3918187077a4cc492545818a9a06243f282470b3e23e494381d32e42268a263c15307360e842638581133d131e0a9839b0742131c2c089f6898f131c412876d91f65232263c4bf02a60e6c1ce83a1098e550c2c0876c87e70fcc3f6476d8b2606244f48183291601ec312c51d25cd131e12587e503120e6c1d08625096e15142cf88fb127e131cbd2857b13b918960c4814502ea06bc0c089dc898f1f940c4887d0c4a131c069462587360e844ee858182ea15ec25b44c78502526225fc76d2fae06244e6824b163e1fa43b685450b3e23ec49f887d104a054c180839b073a0e842638145028e4bbc3d384bb2a862a9456f95cb2f4a5ccc31284bf0daa0f841f38707231e160449747a78b261472263c18904961fa42a2859f11f6209426381ae8edb27342638b1f0496054c0c4839b074212dc0a2932b291915ae41281ae898f0e741d081830302501a0a9c153163e273437b84c7128a12fa263c8ff291912fe3f48189073a0e843a8852b0e4e501a0a9c295098e15ac3d384bf0b260e7c1d0876d0a762c2c25f89d1097e1bdc0a98379005217341508a0d06360d9a43ac62b132920ee3f890068edb164c3b694251616268c2e885bf0b9a171cafc87e50dee0624125859f11f624fc3a888358e4a1c9cb00476d8faa1dac3e987e50b060e741cf83a1039a08d411b84eb08a220d42a6899f13ee27544f489e704960e3c0c187250ed920d61ce87d5073e08dc22887d3074208d427581cd0fca0ce451d81890ba216fc2e685c713a257ec50b961a897f1bdc25f87e50b26160c1ce839f07421534bee899f13ee4e24a12853b049627840e68235046e1f4c3b587d50716114427589e713d2060c392876d052a27523b6c6972a6512fe3f28189005217341cf83a1052a0a840a983812f82) (ReplayFast.packedGroup 6 0xdc42a4948290eb091c0c48a3f0982115c55647138ba200b42e698072c391aae23285670ba200b401485cd0b8e29ac56785d513ca152414a8a1305420deca418aa90af2115cb0e92cf00c2118c17d8331065a1aac76745d582d615f425fc11f043511961cd83a10e3605bc3d240f5873a0e7c07a41878976054c25f818713561c6c232815307360e842bc851d095d131e0c48023003621d2232c4bb030e054c2b78712830f11940a9856703120e6c1d081830baa1c6c0c389eb0486131c41088f71366159c0c485450ade5b6c58244c791a2054c2b381870baa1c6c0c184bb098e226458244c78ace2b3cae1845315c5061e0a985d508ca235c4ca8909098e1c6c0c1818907360e840c38821131606b20c3c295098e1c6c0c185870976159c016802300520e6c1d08879030e266e4f798031322074c2c087fa921312ec0908908932b235c2ea84650976054c03d89951042242426388790e36060c2c384bb0ace00b4011802907360e8414a899b030f162c2b784b70f6e0ce43be8a3b03da061c7c181d92669265603d88d702a6175438d818308ca06241cd83a1132a131c4cd856f136759cc25b499b810626424cac4bb1211262e0a287a49213062497388f188c2147246bc1530baa1c6c0c184bb0b26226628e824b03120e6c1d092e725de12bc03d81450a8a06b499496da90eb147404992e6905f0e2c1c78a3e8f4b15e425b45d5897e119400d802d02f2175425d851d07360e8497797ef096117560a9839b074215bc25b86f714d61754230897c8bab574c53697c908b228dc43a8a7c88cb12fc0a9852b1356060c0a9852b0afa12ec0c485d514f229ac3d2944712fa119422d8a7d2d8229b23d2ca6b1042209c41488d1124a25147c3845914fa1f9cb8f45d5830606241cd83a10fd2092c9c394b90dee42f2295c57d07360e8438d97d4897f054c25f88e3105e26fc29587a513820a544d3838f113225b4170845725a217544e289b30cca1dd446b4899831209349c386f70f76268c341879f13891e9647184bf09761c4c0a9452b897e054c4718301097600b41cd801b074205e44cf84b70dee14ac4e08713936e20bc011801b08c2117c0498e070e261e92295c82f137e06243f4889911f624fc29548e38af2054a25fc189097e571a43dc825127e06bc1898750897f0c040a985d1005a12fc2be88e3042e5f1c10d81df05fa0a5443d88f127d5238e0a984bf0afa0a5425287bb11c623c634180db05c5238e0a98301097e15f425282950f6e1df42e8802d05fa1f4c8ed887a91af1c942c387e70c821a443478a4690f74c24add48758fce4dca25fc18306021c940a9802d003605e443a887b11ae090c25f89ee91af1c940c18301003600b40bc887b0b9a16fc2e8839b0b8e0e842bc84b70dee4acc3f38255144a117c514487b83120e6c1d087e9049654440d786f7104a12dc47d85452db521d625d814f097e147241bc683086512fe23089e5097e25c2263c243049225c20a9c4c702a628ca3d4c39f074220dc43a85210f5121d6890830b21fd20de88f830b21f91ea6880830b2251054e263815304aa2a1a3cfc24d27951176348869714fa117453646db8ba216fc2e685c7073a0e843928727107e550c4d744c782a621d426385d10b7e1c7c0c4802d0b9a0e6c2e3801b074221ec0bc84b70db628144d195f913a2581c121814f144a20dc2ad8a1e8db70e6c2e885bf02a61c7c1d0801b098e00b443d8179096e21d40c488d70ada1b6c588817f2a4227da36dc39b0ba216fc0a9871f0742006c263802d10f605e425b88750ada158401485cd052a0a840c486db13b229d453c8693017e109488846db8fc20e6c2e885bf02a61c7c1d0801b098e00b443d8179096e1514977887503121bfc2d286db0cca1ea44a9893f294e1f143cf852c8db721ec014801b0b7e054c43a85cd052a0a8488880df098e00b40bc85d10e3e0b8436d97ba91af0e6c2e885bf02a61c7c1d0801b098e00b443d8179096e06244e489ab133e581c2b689c08db70e6c2e885bf02a61c7c1d0801b098e00b40bc84b70cd615b436d488b87360e7ca83487baf960a540a98875098e21ec05f888b11ae05fc4d58a3714ea1f8406d857b12fa0924471845f14f24b842a380831ff5238e0738a7d0d224ef246bc25511175f2c0a988750ba216fc38f85cd0b8e0e7c1d08a052bf2287c37f917722e214842bd918490f716fc0a988750052173414a82a1062e07bc2e8871f005a0e6c2e3962903be0bf4aaa9111140a57e482986ff22c6444c8c5803f180121d60c485d1005a00a42e68295054221ec50283770702299c4ec81df28de0d943eb82fb065e51c443a96292b8d21d6011887490f700a42e68295054206242e8802d00460dfc1be83732b8e274450681df28de58a41b287d705f60cbca388875822657d440cc45505c5131e2df81530ba21c7c263887510f60dfc1be89d102d6206243dc0290b9a0a5415085d1005a28141bb838114ce27640ef980706c920662e8802d067e0a5417d97e52f72206243ad5c910e921de126934490eb0a542af80230b8e0cfc13dc27b2d59206653c8a6b146e389c531455f8b7e171c31e44c787360e8428b856d095d130634b918c82a70d140a942f58a1a5fca0a9c15305ea2c4426389ef09822c340ba8b170fc20e6c1d0857b096e1bdc588852d1382)))) (q (q (ReplayFast.packedGroup 6 0x3ff200dc01b062e008c0148347011229aa00dc31705be006c3f58023005206241a383412b9e298a16fc02300520b7c1a38a78862f00a41a5802300520d1c4d542df898e0c5a14ac5e70755008e12a8022805b1faca5d40238312571c01485150ba216fc2e685c7144a284c00d87eb0052062414a89ff0c5a1a4435d892911fe0d2cade824b1345006e1c8802d05be175400d82e11311006e14a80230b8e09e401481890736006c1ce82e1130202544bc92e704c61d9c7e48fcf07b23f1a1c8c029068e2582016c10305be008c2ea85c704f200a40c4801b012a4b9c0168a8f0eca1d9c1a38a630ace5ab2016c2df0baa0e440c4801b0046040c04a92e70b8e09e401485d1005a1d9414a8a43068e098c17d8a6b1fa60c2c7e143918312006c0118103012a4b9c16f85d50b8e09e4014839b073a1d943b394e30abe0e4480b827f1f91157e0c492e700521d9c1cd83a1a0120e7e13f8fc687230b7c0c492e7004617542e3827900520f647e7826904c60e4481686cb14ae5f249ed43918742408c369839f203e179c0c492e700521d0c1c886451086225c497923317f23eec24f902a85bf00a40c4807b25ce14642af82df08c62b5a16fc18900f64b9c0148767004617542e3827907360e742cf82df0c4a02244d38263135d1896af28c7307c243b22cfc0891389157e2cf855f136d17561a080288b3f022404189888acf0e6c1ce831129c5157e043896c8a5b511c0428a808a57114423344c78a2a00a2232d64d2ae111763ea87b6887b0f9c88d42f58af2499a13dc7e50b3d054e150836a82131f4c3db40f5a00e40541ec902a805306240a9802901ea272417a899704920a5452d80e702122c4413d850915b62bf40428183021e203c41281b282130e6c01481530af20e7c2c9845d2e721a0c21980bf05ea265c2328aeb0f820a5452d80e7071e03d44e482490ace2c242c28189073a0e842638adb2a86021455081090302202c40887fb117a23f421e85270b3911962c9845d08aa5ce222ec02901ea272417a8997049206242d188fd102200a414a8a5b01ea272417a89970492054c0c48a2f0f3e4dbc0638b19017e27dc341888a85eb00a42308b11300200a456d802901ea272412582e12be22c620c3c14f0c4103d601481530ace2c240c495b516220a5452d834502fe03d44cb85d5145e1c4c4fb8ac1048e074c2a4837b0eea0a24931859c81eb00a414a8a5b01ce054cada8b11049a2b6c17a8afd2c42021c7d18880805300a419f80f4805300a422e818701ea0bd45668a931c4e603207ac45d030e054c23280f50a5614b4231855e8b03231ca69455fa91a23ec49f839d0742550c3f481890736157c0c094bb028a1c9c3a886f70f49157e5478085130114b60a9845d030e0e741d084652a8603d4295947f08c611544c08a8f0fd20e6c1cf8a910af21a0c21980e9017e5512295c45d030e03d4231896d0db626dc260c62f2cc103d614a82e311c60e741d084652a8611740c387e90b06054c2b3818907360b6c51d834d0e3614acb0484b70f6e03d40a287d30ed613ac0bd94bb137e1b6c4e289b922b2267a232d67108ba0624312445d88be17342e3802902a656d42df85d10ade4f8c41f8acd15f218a422e802300361184049445d82a656d42b793e3159a381c2b38461073e26343d38085203d09ee2b795b5005a0e6c00d83a12b065f420c3c02902a606241ce83a10a5a2bdcaa182f51382061c1709739161a5fd413d89ef08ba20a44a2862b0ea9117617a89c104860e741d09543153606040a98189073606bc0a2814f14f21c6c3d2427b9536159c5828585300614b42e8802d0a5629e417d946315721dd417387d11106572a0c3c2f513820e741d09543153606042b38b05132209240c388212d022b4a0c3c9910b021614c0188790ff6266c74d81d905ca518c55c402982a6061c01495b50ba216fc2e685c7144a054c2bc8153030e56d401486ab04aa29e2014c7e908ba054c0c395b50ace0624014839b00360e7c232827b049a52ac47e88110af21aac26080df08661a0c23397c90d26031c9b7855f146d1a4e0c489f30f3e2752260c153030e09ec12684c08abf09340c480c706f64dbc14a8693149d09ee0a9857908ba054c2b3898f030e1aac4be827b12e222644c282950e2509ee22e8153030e1aac4be846500460e6c2e383a102d612c414a855f0e26261419f81c906de09ea232c45d12ea06243f48465295623f4492815307360e7c2bc882f0f5210ca417c6650d06530451447a9849a1174014801b01be054c0c384c189821bdc9c346ab87360e8438d816f096d119622e8153005a008c014801b131215e450781892bb623f4408824d07360e7c14a8a4326de1e7c05f883715ad11760c381532b6a1174569846508ba061c0a985670312174401685bf005217342e38295068a157cada8a2505421c4c53c89ef160a294c1bd82fd1572074c3ba828906b6222449f86ab0f52070c97347a9894a127c3d446ab831218bc66d4465830e17540a9445d830e054c232845d0d5513061cd83a102d615f425b445d8fd2061c39281530ace062414a8713105e17542608a7513b2299c51b845d267d130641787e90e4a161c26089eb13a227844ea81d90eea0dbc144835b110e242c344869701ea279a260c7e90312091c43a8899149e130422b8ae29133) (q (ReplayFast.packedGroup 6 0x266401382510032037c4fc80c71f31222e36682e29107020415d845f05c521d6129825112f60dcc1bf89832d6625ba355c25304a21aaa416cb13105a2884129825107020ddc55b96b313d920b64168a20907f18ac87348378b8217243d4882f868218e2416c0270b9e094400c882d01be44440ea828a905b0204129824f04a25acc55b828921a6098c12a8a99067229da176c2bb2475020604082db05d91fe631586ba8f53093cb564627849e094431347a784023f32313c6272d7a0ab486a47138e261e9c505837b13bd1e9e1b78371139d1c4e5008a6506ea275a37cc6f9140229941bb8a828df31be41b9837d14151be6518836f15850e460c8973c85db020416e82ed08ce118401080190722544ca7585750102117c17685d304a617042e7824f0b9209443d396b30b4e18ec27686f9158e588c4da8aa701d2020c1248d5d101e5ab4412836f036629a40c0833915191be62ba85a709da117c2e085c90c76094c12896b32a26008400c94eb0f4e0bb412787a90e261be4555471384a60944b598253049e094438989b10df318b404386f88e2703a41248085253a203c4058825117a35840d887f5028a086c10b84230e26008c50382b51f4d1ea61278ae7144e270c55d808704924a74b56880f06de209453d8d6106722a723d3c9871326094c2e0824f0b920944b59863b130618b43d286f99fd63f741a896ac8723020422f85c1049e172436d863b072225cc4b786f92d5a0dd44c1439181021b6c22f85c10b9218ec3d48019004e037c1768253049e09441c88a15144e273c07486270c5a021c1228feb1fba3e9cb56830312910e462e085c90c761b6c12782510f4e0e44b5e47a98032009c06f85d30b82173c2e4898713c6588c3d3c0c70c4d119612884648f4b021c044896a8f3f4a6c81747598a0259da389c253049e094411a82372df11bf694089428df3094c128836506ce08dc3ea8f228db7008400c80948c4f093c177d0451f2d0bb607f86a91e450a2e127828b207e09fc831428b849e094415490d304fe443a12cc11f01bd095e0a780830361081e8c2830b2261027e3bd87b6810327f404083470db50206103809f0042093c12880190102434c13e8fd50c4e0242040c25704b225a40408a3d013e1be451c828d05160aac37e827f0e260bbc17695368e27094c2e085c9226644d436486388dfb081c4d2809f0042093c00c862712ee02440418fc48df327f419c86db84aa28d20a6c7e30cd61e82053c2a920ad027e0408a3d029a0ce451c834714b21c9c1a289a5013e020451e824f04a227f405382e114aa3cf43f3862b0e9e24ec43c95cb06a243547ee811b21f1029e19c8a39068a26940c0834714b21c9c04f897705c609240419577014d1aae7ee83511fd505360a68a34813f027c37b8081147a094c3558a35064227f41ba817513a506ae124808303551aae04f8081147a05361b789fc813f053404f89d30dee094c324c1750641189e52c824f04a21aaa04fc6f704a6093c128809f14b2081c4d28627146a0c8419c81451472060432486ab85c2295479e89fd0c565ab488782a90236418a324c9a5048625dc04181ab1046209c9438811264e27f2313c20703de00ac00c830102f2094cbc64207868a053651a825513f9027e1a38a35062a027c52e970d14a205342a28549149a1dec933414d813e2974b868a51048e0d1c0408a3d03a2081c1a5882d110a20c443e8a35010228f40e889a5068228e40c082e72a820ca204fc09f03de0d1c36d409f8dee296437f8a35013e0d144d2409f94b2027c2a2854d0a962944526846108be114c2d3966f12ee290452a8a4509da59dc52440a788be294204fca5904861f840408a3d04a60c8419c814514721c8c41886250a022902040c96904a6093c12882df2d6629344e9858503a61c4c3558a5d06ca0d9c2a5876f046a1f4c19b8a39068e0d141c68a59134a1f8439382430302027c37b86f90dfa0c840a2814d040e20c4416882510fa23843fd89050356572ca4c92a1269a029c3248081025e54da0a6c25304a25acc4e986ab029a297204fc25304a25acc4e9871306ca0d9c1a289a5049e08d43e9833714721aac52e834714b20b7c5268969013e05361c089fc813f060412187270fc20e343b7854b03a616143d195e7281e254c4ab894d029a051c43e893f112608cc48295cb29321d3c950934d013e192436f86272a6d1c4e12982512d66274c2e985c1146a4bfc1b28a5d046e08e436d87590f3e1c7c389834b029e26923cfc2532ded1c4e12982512d664bfc1b2823704721d6452e86db13a628d41bf82df149a152c980871314a11d6652e86db13a628d41bf85d30b82093c00c813303860d2c38f8751a1d609f480047138ada42aa36dca3504a600ac00c86ff14b20d2c0bc978c85bf07ac16f46ab84a6094497f46a38d460b62349c4ff251118ce1da88bd11a210fc3e593f48c4b1c9c0c0882510fa24fc0d795cb0ea20514a5045d586d20d942e8c65f25ad173628597048b8f5c643fc95c08b7f2f443358bd48b3f1d643ef45679b5631842a58d9e8abf1f643b444c7809602521cec01b0f021e14319439b9306021c553439192de021c4f1436d9332021c56e431793ae29dc2a48a7285bf094c128878706d9062623b85128053066c39f95031d51008e0118ff107c2457a011c3db07b2) (ReplayFast.packedGroup 6 0x37c16f41f3820607cc15ec08105760b8c36d86cd0f5108ce1b68a0a83e705a4129825125fe1c4c122808101ce040c129825102d24bfc1c78021049e006419c8347068a024415e8a89157e26c43938263010606041958e011102204c11981f3020d0af6081802100320d140488347067209140408253049e07441ba82bd153e271c15fc26301060b0c1a88fc2857b0ce45038103004200641a28091057a0d4415f82c38102093c128826301063f0215fc3450ba617042e785c92bf50af60818021003202442e985c10b9e1724afd808101ce0e3c129951501063822015c2c3057a28840158583139e091c129825102d24bfc50581d101020e3c389835106a60d141a389a114561fa427f8339140e1c9c3129515057e241a015c2bd1442273c1238169049e00ac3d282e1106e15e48724837944e05a412785c90a8a152450e877b0f72499c99b883f145520b62a489328f4b02044168253049e528c50c82e1144e1fac19f8341134228ac13e827f243500ae15e8a21139e091c129825102d24bfc50582c301020a44191802b010220b4129824f2946286419f8341134228ac13e827f0fd2486a015c019004e037c129825102d24bfc505878b0056093c86c903f0d0643a42f2939506020b9c1848a07210a0cfc0bc4323aeb6020215ec2c304a609440b492ff0102009c12780190512277c55b82a705520aac19180df1306444481f80e7057a1b2c55d87eb26090c8e0b483230d06255a191c25304a205a497f85c10b92047c145c255051620dc53242c38646020416182e1144225cc07387a511a2219c16287c11131234617089730f4a020407389cf048e3e8a3d2c25304a205a497f85d30b82173c2e487a501061c4c1a295fa85870c8c129825102d24bfc040824f144e1a44161871321a620bc416c263140d0b0e0408345068e0ce44d08a2b0586281a37cc30b0daa5332191c25304a205a497f86f9156e094c128816925fe0204013824f003220b406f898311a25b64191904920a22aec36490f8905b094c128816925fe02041708abb0fd620b43898345068e0ce44d88abf151213fca4b482d8102093c128890921a51be6128824f105a0dd486986f901020b84484c26304a2093c86985c10b920954417827f110729848878837868e18e2416c6f904a609440b492ff01020b844f88691105a1c4c1a28347067226744fa89db0587098c0c08727058520b604082e1049e09448698263105e276a37cc25102d20204013801901be5b6416f89ed12de0c8c4f886f90d060944b5446f982d209441b6c68322210c8e34887eb19fe4a9216fc16901020aec128837522221a0c17141698102094c015824f04a200640b482e112120b7c1918a3104c61f8c37c96b306ce273c3b586b506da28040cf837f029e05e484246f9921205a41918a310fc6020416f826305c2094c1278a0b0ee21ad437c8a0105ce436235ac08104c61a441c7824f068e0d1479e8a2b134218ac39394991d6a50ba191c2df121217042e7816905c21a1c040824f04a20c8c335895704c620da191c32305be17042e7816905c21a1c040824f04a22b0c131828921a60ad486b432385be17042e7816905c21a1c040824f04a2098c485808105be05a42e085cf05c21a1c484832304c6094c12896b313f2093c1bd903d1506046c1a388751e7a3f4415790d48647094c12896b30646093c33586b5105a20de15390d68d6b0204127826321d10b7e04089090d2217042e7816905c21a1c129824f04a220dc16f96b3129a2a544ed8aa3140e152c1c087e30cd643a413f86b4906f24242e085cf02d20b8434388371546281c441866b12ad20de04089090d220e3c129824f29460cfc41b8a311342282c50c87e30ee2161c1a08a2b0e4a241c49f862b2e3120be2e0824f0b920944869827f105e443a41bc5c10b9e05a4170868704a220dc19c86f892af093c128911121d2046c13e8ffe921317042e7816905c21a1c04082511636289c4848263153a253455d8377106f444408d8836929b094c127825106ce0d943e995cc9213094c127825112122aecb5989f10702242e86982ab21d12426040824f04a20a241bb90d291c7098c54e46b58d6a510a0b4c081057605a417148d784a23f543d482ab0d923ffa441caa306ee2a2243ac24f04a20a9c7e0482d81020e0413189da8f4b093c128882c88cb0954532439b849e094415382b504fa435436490d686db02042e982530b82173c12785c9146257ec1a5834514561c7c500833f0dfe281c13190df060643aa0b4c5d30b82173c2e4836d02d211941cd80872c450e6e1b681690102094c013824f04a200643d280df2d660e6c1bb8289105b09f486947a586da05a42328019004202542e085c90f4a020c4da834b0c7a189c3d447a586da05a404384658032008404a85c10b92261c3d2834b068a18f443a87a882d3220c416836d0fca00640108095004e22640b480df0d961192468c9df018e260a44cc0810ba617042e785c912e6588c073824d021e204447e93e7295657ec27d834b2bf105a612982512d660064010809511322a9c12a8a651306020412691e523d61f94a5685a10a8a2acc9f381e102d226c244cc08104a20ddc1448fd486db006401080950102220c416825304a22664518836d049a4794405928b11325acc561828927da115457648999462))) (q (ReplayFast.packedGroup 6 0x179c98e959e933b10bc7bc499b9efa3b942f48041024a1b54a9549998f2e265e3cd8f0a91b3265c4cc8b9d11b1266615b8cea932f399c72b82ab0a42394a4caceff06223df24c9cf510a423d824c8c01d0129263e0c194ba931b0c547b7498b93163a641858e7493170c541848ef09313397c25c498792f2356a41ac2491069261681e90d3055240fa340c7e5279d19ee33d86810ba5024600a801d016e5b4c0484983808e4ff24c0d41d1d5125fe6c484f317d525f636a85e10f32191c383892f23f621aca98452f8bce1e5c29783ac8c9b1934a6b497bab020bfa471c8e3032a13923c3c1eb0f0e56041b4979724ca4e224bccc470a96353a4bbc0c728b525d63f586ba84cb0914132497388ee13924b8d2872e4125be1eb907292db189c0e5496b8bda1a1a4b4c0751be1259e3f5938c81b7036c2bd88830429258613092db0c1a05724abc3350e81253607e802e929709acb7c49338af21eea485c1e12de9242623b93530ac64842483c06d098d238e2718ea90e6e0bea23ac12708e917262e4860d0c16235e03c802e883752d420d9388906b03a40c180850c6620d2468c249010a4d94b4a46138c1a18ea307c60f0c2522663f4824b01125eba00dc01b2f09101600d84048eff006c3bf448180361202441c01b14fd21ee00d96e690eb006cb8d483f80365a1a3ffc01b0ffd20de00d92c681e3006c078482f803651523d4c01b25511e9600d93fe811b006c046471380364c3a36dc01b25f91ad600d894a8d57006c94c469b80364a32320c01b24fd064e00d81928c4f006c8f345d7803647a2017c01b005d174e00d85d68b9f51e412a8bcb02fd171ea6686f9062a39d2298c6ef0a621212260c7970ce511960c081aa87370e6c56c8ad109e22b2a1cdc39b09f613bc57d439b961e13d457a436da1aa5ac21aac74328010d4e39384c0864b092c9f343238fce54fa170c24b2be10b7e3bd94ee858713bc75942bf8a16526a15ec77b2be50a4601e9564851f15d4a30408180360aec040930a80bb161402e428b8fc2575a132c54b2bcd096e27b95f684670dfca9041698d1e4cf2083c38d252d00ae121926c804f178c336402184a2020401080270512041c11986cd0d96443c88880bf023e117c22a84230d36441c88483d9130e2b449e08ac6804f08cc0108107005605a4040838f04a6093c2bf8683057e0af49f5858503b2096c4b980e7049a009c05f8265142a1a5c46a9451101605ec9458885066e253c9388325140d099622a8232804f05a401582330d06325401385cf04ca11542044265846605a4341835284b7118c119c021020e0204127825104b608cc144826321a508ce12d82330042041c0408253049e094413190d321b20d541738a01068e1ad43f38a2a84b708cc01081070102094c127828b29460d0419f83391e7a0b0c1448291051e259c50c8a2b134228043f3862b21ce44cc2e3826504ba096c17582e926710b0e1458107105d0a2e01081070102170412785c904a2281c14490d304fe095444142338042041c040824f04a2289c14490d3105e238a010c02104660c8a010c25304a205a497f8a0b0466260c083802100320b8404889b10106235a119c25304a205a497f8a0b04a609440b492ff046600ac06d81070b82172414542338056036c083825304a205a497f8232820f0b0c16f825304a205a497f8a0b0056041c2bf94bf03c228743ba846114421fac2c180db0436476c0408691071e174c2e080270b9e172422b8a150d361024b1180ef06a6199435c864112521c84461937b143213ac24684e886a700ac0b4857f04364fdc3dd42df820e00ac127825101b640f4159812104fa3e62161c107023e041c2e085c90242118c513863b0c4d0afe0b4802b0d06325450e42bd88be2882083c107064602040108019057a25cc1b7897b068a0ce4048897f04c60e6c43a42bd805605a4191841d020e0204127825105860af413182bf05120ad434190d6857f02041318253049e28ac50e858503b20afc1a28a0105ce0c3c0b59082857f0204073838f0042006404882bf13410af604080e7071e094c12782df14562874503858503b2528c19f8a19057a268216fc36f05be0d1419f8a6085bf0dbc04082890042093c128801901220b7c19c89ad01063f0413f82b50d561b247ef42df8102039c1c78253049e0d34539817f1352528c2c281d90492020c53784f90306502a161c107004200641a58347068202441618a0706de2982161c08104a6093c13182c31402268417380831f850b0e040828906de0b0c4d4410784a609440b492ff020e2afc1a382de820f094c128816925fe041c4d882e182d2094c12892ff068a0b7e2328a0a820f0c8c129825102d24bfc08387e908be2ada083c25304a205a497f898305be2a24129825102d24bfc12794a3155e1c940c18587020e0ce4532410785c2092404080e7005605a41c7887b101e1ff42be81cd043202fc041810685c300ac129825102d24bfc27684ff2b062ada16fc19f04a609440b492ff1306020401080190122020c131887514150afe124951506a20b0a15ec4f903060924041940a83e7189447d402b8056118415e825304a205a497f8713005611840f9896f04a609440b492ff13be02041278339068a1b6c4ed82bf133907ce015846103e6094c128816925fe009c00c89731306) (q (ReplayFast.packedGroup 6 0x3bd24c6c00f04c225040ae871d0e2e42224a0c0970a8a163c2c6964f064124de1468e8a9233163c2c88c7118f524062a289991b891d8613087d712c221cc0ae4707856a3a5a236c941081103ae18c832d0699025e00785450b16163c11c858d0b221d84498800701d611b403581c92756566ca49851d012e548c48c812b096e3e3c242846908c617142e5847504f2102419e843318d207f462483c58c5a30fa075c00f04c224c400381f90ec21c1c251848901d60f8421185450fae08e410a89b102a903ae0758e331c42176c36984231bf610842058e2f078a3872383c00f04c224c400381f90ec2151449b898d0bba24047198993028a1c1c25b95bf1c15264e00787611262001c13081f9126e26344808e330bba0e9444e89110256123471097771c212406498898a8e0f0e9444e89111142207c18686d512021c1c0f7878b02a926364988c1093170a0c003493787c20f6470a49318d9a54f23b0c2610fae25843b0815c8e03268c003400f8e02001c00788d98ec65e4a380c00f04fe022a336cf410b1e164478f8f1307d2561c70a44cd8f1e368a264c58b0b1a0dd41c08d80877312f493043578a8a26243678f7d133e3c7a0aac58b0b1a159c1dc85490a8e319a007c00f136a1b240aa84c90a8a1f5c11e858f0fb616341ab83372b2612bc3b393370f6e5bca1abc6c90a8a1f5c1ab84af0ece071c26643578d9217b41ab8dec8b8f0c2c1888ed88a431484653452f83860262290cca90a8e32ba134c1c904d105562648545136a12e40aa800e899b17b41a68f652b5a1a1a264c421001d11d62c6858f1316564c4c68e8884d3162c2c787670a3907de2a284b32b7e3a2c72d81fd13350556364953c801f26d42c7859104d2003cbc18f48801f09a400787d70a8a1ecc4da85e908ea13240eb8e811e8a125c25187971e6e3cec36981f70e0224bc49891fd118e24542668f330a420fec0068154899b2e7420b8ec7179a393a264c58f0b225e0c789447584d226d42c7859108ea1e5cbc18f4488eb17a4acf889d12220e8c13489b50a8a10b423a84b7099a12ba23ac58f0b2256fcbc18ede885b17a418596b484d3003c4da8545072a10b423a84c90bd214bc2668e7d1cde12dcacf860508d256fc13486d51ce914be1ca8545095e262423495bf0d9e171c3028ebb1d463a74022830b0a5d171e2f482692b3e3cac76e830b0e0e24bc42186450c8e16ce78b8b9d1d8909a62f48897113a210c4888707061626cc322864704d22e7476044c9936a003c21683950a8a3afc74c8f931e5e1814b0b959f112e13344c486cf099113362c5858f099911d64da800f0b16163c2d984751d3116ce4da800f0b16163c3cb8e9708eb11d4266c76718ed11d6007842d072a15144c486cf08ea585c3cb8ebf1e5e1814acf88970993210c3228647099111d64cb8f92885b1f5c2a287b3085a3a5c24b84a31eda3de425e828d099a102c675442d872a1f5c2a287b30b1e16342c885e5085a128c2448e991cde3a243cb86050da611d46dd8dc688eb3a242908e85173a105c23a8e70885b1f5c2a287b3085a3a647be8497051a3dbc25e84cd0a42102c7af44cd8b16163c2c68d951b8613f4ad7816b180510b61ca858d0b221e5c1468eb11d16181424b8f610da610b46dd8993173a105c766847591b2191c928442d8b1e16346e3840b13250a362c5858f047216341468dc71b9a15244d58c7b085a302a146c58b047216341468dab1b4a13cc2a48bf718ce10b62119392851b162c2c884ef076a36fa0fbc58f03ee099e27d84f11b3907de2c5858f1b9a13d46d5400f801e17942f48f92801f05144da800f1d7e3e4c13395bf131607dc15a8f0e83ef56fc778812500821fc412f8f2f109620740fb815a84cf05142a2858b0b1e12cc3b3851d039209f471941f783fa108c735400f828a26d42a2858b0b1e0c540078469024e1b4c25984b70ece14740cf92b51e4e205c40e88c7126a10b423a91d71eb6105c46c400f862a01040078ead1d7656fc74e86d523ae24dc426925d1d3d003e18a8145136a15142c5858f0b1a003c25c84b70ece147413e9685033e07242428e15024626a2007c31500821f5c2a287b3136a09f41468797001e475c38485b50d9e1b543a193970c7e1ab4336891b109a49740fb8e572b7e390a0fbcefd0b1e1634adf84851c16007c08d84c6801f1e5c13e8315008205142a2892f126a24dc498881d109a2454926925d04ce003c2da866d0d5a18fc3b384b32b7e3b62007c1d7075e07dc0079591082e09a432288430cda17ecab442698b1e16342e341f78082163c2c6859102b63c9c0f781f7033e133413485b30c0a210c32186450812171e77095931e9916ce72791391c3109a604e94930fda018c70c4267862a010449b884d04be0aac49a881d125e21ac3cb827d024a1b54902815b1e4e09a413381f7099a1fb404e85b2899b162c2c7839515fe133458a45b38b1a164442185b30c8619142048ec8851b075c18a8041028a3db44d98f452b7e049436a839500c618144db85c70e0a24bc43588430fda0bcc146809d0b663b4a4dbc7432f2526d6003827f1d6d26ce2c7858d1dde564c7b649b188421eca4d7cb451682151c5a149ad8bba48924d5c4f309fa36724d4d2330086354a4d3c11f05c526962c585911bed268e1308c12934303a434793bc933f) (ReplayFast.packedGroup 6 0x8e6007823900c1022e712800f00c2022c00383e70473107c78f4035847a00d2045c269011500d60078061006a1bdc11c87011c2a011423584931c421b4c2e7874310d911ae37b82390e02385402283a7113a244444b886b1142379c6ff84b508d216c436a83570b9e017423547018bd2003c03084a9091e37fc71080410da6049c4468473097a38646f481d70e01223609386d302aa233c463881f125e05646e58704847308e41348e1484730e8c11c4035801e018471984ab094e37fc70a8035111a08e61eb8238911b17ac00780611c661244710812702aa4c841d396bb112e2284435881f02b622340078061092238840aa831b1c22382c1ba86df05e516062c088169173074cbd846398b7a18e23edc58f0b1a3da23b0c00f00c2124c18c8ee2847b1d840aa800f00c208f43ed88b910da1da42558717039624064468bc69173186c3b08155001e018443688b90d9a15ec48083471a6e30fc3478b4e920305542c583471a6922e60aa858b0b1e16446978d8d069225fa446c1550b16163c69884f31a6921b60aa823d0b16163c96281cb02de34c43f9cd350faf13c40bf47b382aa601477c4761801e01841ef841f04710d5e2f383568cdb090cae84603801e109c030408b83ae022c11c8f3a8b9f055470a92c11c6516c62c7858d1c16564c7104475801e126c03043b99dba55d475142398472001c0eb8e1907ca3c4a134c00f083e018211cc3e30cd9057600784a700c1055611c86e10ec209a411c800f00c20554253859102ba4e6423a8041061e3bf477c8ef507ae0ee42f5951884d305740aa8603111a16c20aac239001e018425384ab0b2205749cc826908ea05547458e811d1239d473e83d7008a17ac1d5889711460ee44468e6e82bb08e4007806102ba384418784ab1bfd05762e7800702ba08e22e7c2390ec60c040078061047a162c2c7876109da12ac0e585ce8ec308e40078061093a12ac77f830f1d15132e0078061093a129c78f423989963c3c436830f0fe63df474c81551de21d8400780610b2212a47978045047238cc9cc8f4907ae0e9c44b88a30772223475f423989963c3c436830f1d32055477883010fae08e413e87b31d7d21b618781551de23a64180800f00c2001c02c8e6b009a084432581c31da11fce21b8e988997003c0308311062a39e426583110fe6055476c83151cf21d84180800f00c2164443680492732070c3258ef9042212a47238ef5007a0f5c1d3889711460ee474f888d80d655d2436c311062a39e43f98e1102aa3b6418087d7047209f43d98e9e8fe7055476c83151cf204d4180800f00c2001c02c8e47042258440e18f068f670cb48ff87f328711d8623a8f6f06223bf223ac00f00c211a4248849308e91c1e01282a282ab0c0c18482e502a90f56009941682ab05541ea8e788c7b38cc79783db1e91171e007849d00c110de007849f00c10f5600784ab00c107160e281f086af0c3498a415d85020572146d1fd118e10da11fc9790a9a151c62241f7838a046c04c40db833e147201ac035008600e46ff40359cfa00d470a4097855619d2045c1f71c4a0f6c78f400f801e098404b808b03f2001c306876101b505562e38f0f06063bc2045c28d012e003c2a287d7047a162c2c787db01160514acd876107aa001c3b4898d0c7a1c1c962932502aa1ecc11f828306ad1c1e0078761012e265231ec5450fae162c2c687b72ca10f5600787610c1a025c06dc0db11710d5e719830b1c1507de1ef83d71c29036e2a285bd0be22622045c28d012e003c2a2823d01b6072c045800707aa003c30680970a8a162c2c7858d075e422431d87430ec612cc234847503ee0d5cb2894d109ee13f46a343578a8a1f5cb0a41f78a8a025c259846908ea56fc745899b03fe3bfa045c23d012e036c0e5800f04c2162c2c787db0c36022c3b492c51b6d036e1468097001e098412785450fae162c3ed858d00d60d5c003815d0ed212cc0fb84b908d20ec4263847501b659440bf87b30d06521a0fbc545001e025c1ab800700d608e47a081f72686131a1abc35707ab223425c4357a6b20ec41d78e93068642220fbc00f00d6025c130861b01163d041ee812b098e3df42118463062a07da146c097001e093c146878b0e0e18f41ab83b1075e422400383d510da01ac26380db02aa0f747be84210f2e3de2436c78b0a8a08f42c5858f0472072c4c692c502aa3df410a879713390f561468707001e1e2c1ab83af2112001c04b81752b3626340aa4357801e18f418080970b1e16441ea85450b16163425c89892dbe05d4acd85bd258a2e6c0aa90892d060d5a31ec2610fae25840ae871d0c791c1e00780970e2e1f6c3b4860d051a151438389890b7a21b44804707801e025c38b87db0ed21834146824f0fae0ebc31d87070632125c48086f50cf51c1e38b894083ef001c04b858b0b1a521c0fb44c99b5626ac5fb428d8a8a08e4ad88935051a05140ff82171232319a146c9350a8a56c41808097001e093c3eb828d126e25040958e7d12c21c7438b870f25f61fc433d8706851b24d42a295b106021f5c11c817506320da41468097001e0554acd891909921fc478f83df1c290a360ba89350a8a56c404b81551232080414684231cb526361ee83e11c4924d62a295b1012e3bfc4c6831f06323c3c76c85e9085a24d444f959f051a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8524edcba9174a2eac5d68eb3175d2766bda817e93af50cc4c949d58efe14ea4e9c1390339274692c84c0939b17942f490d09393175c27249c7807a55624e2c8df0a05075e15b81d69387036c0bf497f8e4e25fa4e0c31522fd26fe26582fa8a7314e44dcc65d081126d603089b38a6e5fc24c1c983168d26c61b182a2935b338c6678cd9193633c41618cba8a37107c9b081210d9a146c23345418efe15024d5c363054926a63bd81ec8a37117c28d863e934b1dfc030439d873a04aa4ced2550d7a564a06dc99d01b5268e15a899f856641e24cec4fb09ea351a4cdc481080e02f24ccc2551325265e09084c6932b102c41f499399c2333466284f1199126362a6854718bd262e0f381e3005d26262f897790096102c22b845101fa02524c1cca9193a0d4c650497f84c6484a4bcc18f00c525a6125808928f525863f4824d010e5eba4adc4772c55254623b8561296925060e987e30702152ca21939b269924de09580072db924d62f5959e9233020416c490185925e5a379c07300de018a0a0c1410de6551a467c06707e52236366812129fd21b610580628fe71df43db47df816e018a3edc62b0ea51ece074868f19591e9618a96ba8ec3018c44181328d6b17b435a96ee800f001c4b44705800e4ff2380c0071305183e003860e8123001c04846ed800e5daa2cfc0070b3d1bae003972a8267001c09946e1800e57d2355c0072f4d1a9e0038f828cdb001caab463d800e4f2223fc00708fd182600386a68c07001cb9245fd800e30ba2e7c0072cb9171e003963a8b67001c37545b1800e5c8a2c8c0072e05163e00391d48b1b001c9b8458b800e5b82297c0070c11148e00392b08997001c3764487800e47d223ac00728e104ee003813a88d7001c3d24437800e4cea1f9c007247d0f0e003895a8773001c96d4357800e4a52134c0070d550906003926e83f3001c91a4159800e483a098c0070261055600392408257001c3ef4063800e0902030c0070dd64f5a02ec007041604ca02cc00712d20f4201ac007049e1eac33e92db0ba5003e2ee83aa800f0564031805d000e16442c780352b0e0f642ee81f90256010c02c807b02aa003c030849d090e26b47a48f37112e228444e86d3024e231c40f8911135255ec917866d0e0907e621b805882b3056401a405980b2017403183a30b22163c01a95871e763d0400381598d9a269202ec15900b200d40fc805d1d1608e6090852e83f30f0c01a405d80c6010c0ac8059006a01ec0aa858b0b1a0f0c6fa82391efa0a5444b88a1113a21ac48882691ec256fc0fc8ee50daa017490296a528fe367a134c063028a0e8c9dc42398472018c01a8155001e01842488f61264208f60cf9360847317ac03141f980c6003c03084912b7e3df41ab8ee482b30d2c11c4059806a4d8402c806303f20f5c11e84bd02b209a41a58063001e018424881550b16163c2c692c30c7e5a14363848502464bc42f185e71f2509a6031800f00c20564248849304d205542c5858f1c6e3a643ed803f0daa4b043a184f1258a34d4366971682b309a40318e57007e0ee47448063006a0554007806109563dbc1f987432582070c36a876102b10fce0aa858b0b1e4b140b787f28773236403183a3028a148a134c5fd0069016630181f9047a12f4007806104d204ac02c84931cad09a603181f9047a12f43708007076e2274488826900c607e41db88a1109a0f5c0aa9805249a3c3c03181f9076e2274488823d097a003c03094ed084a26ca134c00f00c2395c24895bf1cd653b472141f984d2001c13f81f884d3018c01a800f00c216449cc86031c9e10947a28ed702aa4f1a11ec58f0b1608f413492c4874f01ac9d6439984c64fba134c06307ae0d140aa858f1a6108f603183d702aa163c11c83491a6108e69b0803480c709a43018e4b00c63cbc0aa800f00c2162c2c885e90472119c20684250d5a3c5c795924d056e49649254239824200d2064c2b30191075e926803d29c905762e285bd0c7505660aa890081b734d42788d3081870d2c0bf408b8c0a210a031c6e102ba00d42e38f1f0186070c73e8155033e003c03084911e36049c7938817118e01040458e4b08223c5c1cc858f0b224e6478984bd098a11c476e831b1a7a018c1f940c382ba162c2c785c71e3e030c962408b8116030e3b186e08117132c2c7858b258a003c030849102ba3c6c2558e7d024e00ec045839902aa067c0ac8817118e1fb4370806380aa132c00780610922057478d80350b224e6478984c500c60ee2045c0a3014216ca01ac035047211ac23a80db086e16c44c58475086e0e4c01b8155001e01840eb87b300b6121c1d396bb112e228415b827d103e022c2e7823d1eda030c9dd45cf801e018498186c90af25bca045ce6f01163a5a2d8c3a302aa003c030858b0b1e0f9c1ed851d000e1274243819f03ae18f479b8e81024e26a206dc46b0472180c06d83e707b6001c0eb8e4e81b7180c01a823908d610dc71b959108ea17ac0aa858b0b1e036c97844758ece262a235c03508d611d421b8e7c88d7180c01a800f00c211d4725849d090e3cbc78d85e912a108f60aa922f1ed908e601a800f00c208e424d8e148473180c6fd81552aba228442681a705663842045c60d260500d601a808b1c4a00dc0aa800f00c208e42f58427084a0eac72d93c71ef1) (q (ReplayFast.packedGroup 6 0x30beb4c9186961f172c5874c198fe2468a4d1d30d0f6d267e4cf82b71345304e024820d0e09304683b81d72391302e98b862b10a6250c5354a97adb22a5a0b4c4f302d1300e13f918098030c44181913c8a6314c40954bf9846a084a5f6c7170971069e18781a694bf1f6452f4bdb8b724c7a5e6c2fd259217f239ac7350ed1006e58d801a89f313e45e6958b176d2f3627a8501175d2f2e666862b19952e762f986ab0f561a1a4dcc7ad0ef626e42194b4f884a12e25a2d655027304f409c8062968705fc317862b1a6d2d0631694d6963f4b242d84b1da4f61eac297465d829e06c232cc6590cba285258dc65f0cb6287a27cccc5175613e46664b19a0ea07ec8614b1786ba546c17f4b158b8616ec31d42a583be0a92589c7d30ed1272ea8495ff139518e62e2863888fb11f44ea4b118d224f42587c5bd0d0d2c36316862f19112c2e3158c569613495c6794a6594ca0c3c181909c94cb44cc18490ac931f308c6578379193d25f62c98a64806b1a1401a458f89e6263a183c30712f90b5616a858e92d313f44b44a0f88c6283a04bc5e5012d29a63f38a68960f091c93c495b8f06256a4c4c9890a3503b637480ec954f1bc455342bf832a0afa582c61502552c062c3941295ff00e47474afd8fce527a57dc12115952be63f3936a872f0e5c9a046518e7e53ea2c5c6510b150236010808c95ef04040314af5ab02564a537c02114dd024605a8090932300544c84a4f8486293a23dc51d08f6550a579c4ed2d212bbeaac93f324952bb601080f089070bdc24182f895d737ac8548309225d2ba681197eb20112b9e38c86da94bb29741904ae58bae139a571c565043129be36d8a6e95c3342c1318d66854b02dc1524adf896204ec1dd45318a6212e2389c7e527c119fe33f87130c824fc251bca3702552b76517830f13e12b6e34f861095b3264c4eb87d3146d2b5e28e848d2a85295e0f08a56959f33bc5d98cb519e233249e18c96958f098c64e4abf957e2b1c5678bb295a70ecc9df4ad18ef604aa567cac709ee3372566c7d50f7106bea4081ae959743d47e54a57afe2077c52b4ac7957e13bc27e8bae958b5aec7f84ac39f6209f48424ac19ffa0f747f94abf975633242798cc493af13b44eb4abd8a3a1cfcaf0435586aa5a24a44466f8cde097a55dc3b904e91f5e65487d719492636701898c9573528ca0e9542956f170c2e5874104812636a0e94af07990e76361875d073926064c094a28acf159c4c68c670a92369255ac0210432086c02488829567120429e4ab19ff60a0c8c04aaf9f360aa47ea4aad85660a9c8264aabad5a2aa6b5e90d5055a4112553c361027a0bfa0f1c36b03c626fc1b341e9a21a0aa483041e783d2079c3c44aa5ad7e0acc153904a8c6309fcb6844c38bba130c3184aa39782098c5ed490f8bba243a39bc73b0c3119ee2eb91ad2e5e1cdc33d4aa18d3e5ada54fc2b50556443a54ec2ab056a434a549ca931fbd2a6e014851c95330aac15a8fd4952f44441598f709347268c82f490f921e18c254ac0b909021022549c2a71ffd2a46b539124951f435c15390e8951b197c14f4a8b8ef61eec2be81ec9513197c095499f933e45f252dc35d14b527ae00389eb00c52a1e3b497650fa61642541c19b0e7e29e653c806295034b145208635294529fe286942894fb5ab415a8fd094f7282415b886494f30d8cbf845318a6212d253bc5b109960c8253ac3e507be31d239cc739066d29ce5f787e926fd29c62868741146b16c451a4a6f8cc6174a536c0b7054527de30686f313ed29ae3f3875494d31fa43f08de094cf17bc2d8871e934b269409549418cd62502532cc190a9a151c63f4a398256090451c4a6382ce00ba52fc7d314bd21d643a8768837f06fc9694a618d561a1a52fc6630e712976a7484b694b7018c52cc139137d295e355878889ab135428e4a558be6543c3434a538b62512250dc01d1435294626b851c949f053cb35469384961a4a526c0c71891292e6b280111b59292600383d2948f1bcc139458fabd6170c2c74a3d8e7204aa432ca3d1f3e0f9c4324a45800e0f3a521c4250b4d29062769646947f0ee413c4a3da0d241b41f08f9c94770cd409548e3a4ca238a51cc7810ba528de9f8873b0ba525be4b7906907ba41b226ac4d5096d25be1f1896e943316942848a18946b16cc25b4a338af210ca518c60f07a128be51790b91f760f6c85f4a2f945e0f9c1ec8fb4945f3ecc1f090b28e731cf439c85d2945752645f64a298546172c17f4a27a8ca23da512d605064928863f387e91b4d287e3ad812a943b195c2e94a1b804a067250cc0630d4e067409d84b689b7136c0954a178996478250ac75f0255284e22a8634941f5824b074a0d941a457c1ee9156941b0f5c1f1916894175ecc28e4a09a36e465c80583d9203110f688a8a09087a3f62504c3d907b63f72503c4d3079d281623d947c837706ec03149f1804627c48ab4a01a0ee3e9483549ff8f6e1f4c30c864093fb02c42ea829c93f702bc06f49f98e821aaa4acc61512b109a6134868693ef09e4441819300c527d611b821693e7083c03149f1a2d20f9c7f9426990ea09a24f7c62708e927b659f838116f527ae26c83ce93d306f42e349e7837a018a0dfc1bf00c52796441806293c704d401749e18fd213ec3928cb293bf044c03149dd83be) (ReplayFast.packedGroup 6 0x8dc0304b01a1560c2489841439106050a4d0c7e313412b8e05b8b1693c707845714307855e0c1a41ac4f710691bbe3f5935e8d4b1a9478b46538ca61bba4a6c59312990b5611b82d485af196c16b4539817214e2129c25313c528761288a1c95b32b641aa49f7849e27da545c77d1515275e4eb8354944b13f4512438d871a2c02642cc8520cd3f8e966821903ba10e27efccf119ca152c6184fdb99d62ab26eec6bd0ef6506421c4c858552444a640cddd190a32342a38c809fb359047e9c45d2c1d3f2e22e87f30bf93f2644182189f8f32bc611854d19512d7600a8b5c817b02f47e2c17302ca00ba725c92d2c213776725854d0a9237727e0c21703b607842424a3588ba3d8451a4ef1826a4f7477882f69f6b195cb0e93d88c6343e43184fb3a40e0b8a556c35f025515761bd905285f7195c9ec95eb1c22587217cc2fb05f204f4967409f8aba027a16bc2d72bd507a655681e880bf00fc02f4fad82720bda4e0d5c51381041e0748106817b077405e4fa7a2f20c448e349c1938242a2263c06b098d3cce8f192071e653e968d99028941b28348b2915a946b28d42424fa383864b7a2ccc0490b313e7e12693868a8704fc01744818902150a7ccc7272c7d2636a51898c9f2f12bc7b784849e4714247914f938c6a27c27c3d00d06163f8a7c1c81f02ad3df6284942a9ef30d2c31f4f7185ee1bc41b545cf8f56173a7b7d65909713a3e747802e9edb1f1c9b44d8383fa08048564c69895e49547514c5798d232341b98c5698a7314c1b88d829c97392c6f14f69848e168a791ca5d0d7a3c8a7b2c7e70d713d86568856302113d7e2b684b89eb71e6c6334f51865a543257bc6f306662bda7a2c32f06623bbcbf880629e7b3cf47a24f4d96f62fdc6c98d531b5d3d26a638f492cae319a7a4c37f06e235ea37ec7e70c561bf43a74f4586223d06817827d21f53cf61888f3b850609fc7e94ed99db245d2783c7491e0d255e63b89569e6f09fc7d64f33a83a09cc308806f08a13cbe8ee926509613cae181914894d3147424683cb09d5253653487e50fd6379207cc0f912992bd657a92548ec304e423f42718042086c8ed91d902e652bc13887609e47569c190483f907e072a78fc5671f993c6e8f18fcc9e2f0f2439b4f13862226c2787cedf2d593c2e2f696e29e0f0a0c8004eff841a018a377c7af0dde5ea277ecfe304fa436a4bfc7e712fd28f68f1827714793be632087b69deb44b418591629de31bc4a374eef80c60d846384ee583260cda771c5eb0bd2177c8d44ee1abd214f276fc30306223fbc76ec28322a5112e17b86eb05f204e422592c89db345bc89997eb22bd09be8108fe91ff63f6c137901c96e32f640418b709da7064474f84e69da318ac35b4ecf83c214f2295c40f0a552bf63158afc9d63476c75883369d9b478417d818b03953ac610d92cd18d5081e75882069d9309d45238aa707713b1e09f93b49d8b3b1417c92c90dd53b161b581e3046e4b247084ec1a6ce5a8275fc88f0711321e6438a651d7e3aea643ca65061e321a75fc30904fe436275dc27f2109321e181827f2105314e643837318a53ade25a926526a93ac61888303229d3a8e7518ead86220c0c8a54ea3a2fe0c2c8974e9f8fa61f6451b4e9d881e3a6e6f391e3240d397e315919c8abf157c4df93548ce3397c3384e9984ea0ee43be89a984ea09cc52383b9003a007c4d44e9786ea0e046bd49b1a9c65b1c8cc83e123511c1e05b89b086bf197c1af870708fd150e3bf854292ef09344bb4e93894a1eea3a6c7e90e990166003806300b203e40174e8f8c4e01e23efc0b50fbd3a2e06e80d90c4d3a262e394089d0b04d42fe4a0194023a147d483e31f393a161f283e920d9009e3cb80269d0307849554e7d8a160f3a73cca09055610f273bc49d043539d60c086809c2b085c21382129bef0d7c70a47318e6237da738cc2906f232f2549ca99152503f60cc80fc84f7093413d4e6f8a1628d4a154027804e0eb207ec0fd2cbd2a2654487729cd700fc32395269ccf5e5c2194e5fa47a0eaa51cc6191471396e0b2820b000e00ba72bc2451665394e1ba8d869c9f0e041bb8c56804f48f40134e4b8a963752723c49d0f69390e27f8da29c6f1c3438c85d29c4356cc7104e338bca547412f47099d521c2246bc0bd107e235a717c62d19e5389620f85a69c43156c9554e1d894e169a70cc2b31f55385632f87889c2304e417d4e0ba11e40d415890ae9c0f0fa48014dff94120ad44f84dfb895a51626fbc7d30e5e29ba524c60b149137d6354920701fe5bf26f8c0e7268937b629785d29bd7519c5524de78d52379a6f4c463087611541e84a9195220ad4155910a9bcf03fc16c4de18af605d425c4dcb8672371e16492e49b7704ac30787409593108c6dd45079592141a557cf9905662aba6e2cbf30c562fd26ddc427097136de5f9866b17ed0bfe09c82fe9b030d740f64d618cd636aa6a9c08304924d424e2c89d0e9227126a3c57909711c26a8084e88e071c242d6870294c705dc53141558226055267fc0b119d70b34b1a4cdbad1a5c2a659cba701062d1a64ac6cb152d31fe8f195012e0931ee2a58b8098ef48ac8f184e309ca1854a80414d86fa19ac0a692a30d6d31d6348968a98e717c4b714c7182720bf2634c37106fe361a62fd1470612430a622c2b320fd))) (q (ReplayFast.packedGroup 6 0x47840c7849318ee12ac787881718222bea2c8c3712d59063e0b7808d08ae10cc55d97970a722a5c3dc83672d5a263c8088f4918ae13ec57d40b980a605b40b78161028a071c01080f102b20d2c19f81b9031e02e425582db06960cfc2318457062e20fc75686fc831f0234231964b0172158440b818e8173008407882db011a115c2198591017212ba0c7cc29199a33246638a21117106362a48cc683171f4c5d193ea827717cc388875b14c102ee9cf82d91bce5912029c34502764ecca14808d00a6118c010896d031602ec0c6842509722b7c2f98ddd0c9d063609d81cb031e118422b942908c60d2c7bc82db0b2a063441fc8171325063657586fc831725b40e5818d03164ecca14883f133610341dd413b80420d1409d413f827e02e24bfc2751d322f6a37ecb4302fe205c6558ca5193a25fc647413b867e046409d845708c6146416d8b1f0c7e127437b81c10a1a0234029866d062e16443328a55006a3ed45558c8702fe32ac64e87270df916462198abb0a721ee42c8950f00f22a522c0c7d3173904ee08c851908ae070428684ed0cda04ec212833f08c618fc16d831726aa205c650846d9946329464e8eb3191d04ee33684570a1a023425b813b017210cc19f846c8a6b219415989f088db023425b813b0cda1464286846305b628d4b798fd914e226d205cc0b90a6a11b21a4c581069125766b78c4f0a9635b2046c11f011a249e0b5960c8f070c448e54581932a26a41ef899886933e94493830b1fce0f8489f431788c60cfc16d8580811b11840468349095205b421087bb023e04640b78497038605840e3846302b22a343c1895d062e275454b8f791582311c8e783112301311e1a5861b132631dc7e649d5816e36023c1cc11152e275405b8782982332a46508ae389f6030a4eaca97016e33ac0f6836316262754571881693ab27548c082b523992c4e1ab863e93ab0d2c5a1495d811a0d240b781c702da05842548497023e2a3408c84210f7600840e181b9040e30444ae8783152e0ebc2058b130b922752589c3af0816275429d85c316263b4c4c94783a96a4b2c15187830a75304608f846315830bcc5608ae3868648ac08a4ac19ef2205a546c4210f76267c5468ea31f4e0bcc18bd231062d2a363dd8caf1f8e47148e3879922f126a6aea902e933346e41859140932b0f741f489799fca0c2c80d4927861645221a4c3450692072428c85170a1a126c046833f05b6047c231863f0842115c4998817135a5f4c764935502fe323c64e8ca91c4e32822c0c581154e3b1246bc62f0c56369a183d12323960c1c8a4486ba2f63fe414090e28693047c1a443b19ee23b321a4c46308423de41a4812103964ecc01092b912f202342308933083e0ec42598dc724ca400caff900686930d2409081cb2766008495c89792852118cb8b8421102e11841d889931b8e2b2a40bca971b8e29f21d8c3b11329165676692c914b11606031813915c513c6a438c80882b159c27d898687375bcc3a042f3a92a3f7a06bcac107d20f7c8b4408d86960d1404680d6822b159c6408dd109ea37344938dc281af17dc38f846305b6115c58f408d8942129c25680d7042e077495c811b0119035e1cd84630e2218fc27882f3094256cc386871b094e1254256819f022a105406b8581115e322440b862b0b29160631f8b43138643248e0914d0976049c2c08f2681af118c25684a709421c4438d839b0e1a045420a95b32852035a20ac63f18be2d0c8e1439b89421254256841502420e6a40bcda71b9213d46ef45958c5a36a21cdc4a12b66118c2568495094e1c4438d84f105e61c3408a859501af0e6c25084ad039606340c5871b0e1a045495c92d927660cfc25383b1084225b406b845705b60f3c20589a911ae2a343dc459595d618fc5a18c471a9e43140fe8e3f082e41da278c4a7092a1dec18bc40b0a750bce25095b30e1a1c6c38884a7092a12b4231833f1ef20bcc18b811518be266420ad7ad2fb631e4a144115867e04547664317833e118c5a1817f219247048e181271e4e270c27888172852231c08a94d322990bce23184ad092a1284388871b0e1a56cc1d88f79067e16545a1817f062e0bcc27d8d330a9230fa179c19f218a46fc0938f27102e21ac4638c11022a452436f82f3034654d41a791bb0a92105420b92cb21ee308a608c10312da108404e80d71821165638d84ad092a1284388870d2b660cfc62e811515d61654644d7ad2fb631e639d84572631045608a8e1098bb0cfca148ecd15d616562ca84fb09e231723c7cdd9191116562ca878f0a9231e262ecc5d0a9236523c6c6af0f19394e1218e569827304c96f448580c256142424e4fa4d20cc4aff4c8d9c9e394c64650218fca168a80ec2ab220d40662e1826d295e0a8c95350159fa20db415796ac95772aec29c8a46a01b40348315011986233c41bc8cbe91c73aa447143a58bba0e92807cea323c2270277acc011de9050e010802f0286037a318c631130940367cd8281207d28d651a84b693f30ce44fc4fc1815a040239ecfc1096d182639e8608a00f3f3417796ad1e1e08fc1008c4ca0073f3417796ad1e1e080461e8c2306ee31326dac5830b0e16246da40bda3b202f2582c2750c224aac582477f825618643bf4fe99f623c5e14190ac8b1f1fac2c74c039806439258bd58106ca) (q (ReplayFast.packedGroup 6 0x1696557827d130913ae0758317009a012411a82db00a2006400a801300a65e4c53183391d520ccc19784f92f422aaa18bc04d009203ac498823505b6005c00a801300a613ac75985a523b61ebc0ce833906660cbc25282ef2d5a3f34bd08f0f15520c5a3d7c0eb00a613ac2848eb289d724c400b801300a60d043b29715033903ae22b80ea82ef37ac4cf40eb809a0b6c028801508c603ac31f953d162a05744da834706821d8c3ae970505420d5c0bb846103ab014c55f900f1a6105de231815d162a2a5c0ea87af15a23e5a075c049009a0b6c0288019002a004c029817709d6298c19c8ea909f203ac478c2ef2d5a2aac15c94671fa103ae02682db002a004c029846301d62564aaf927d154a2a5c2dc8a812b66298227cc05308c6063c27c8acb22f640140758f2b194113ae0bb8049009a0b6c00a801300a60d1c1a0970504e62b2cb568a95157e169c2558ec482ef012402682db00a20054009805309d623c428e817702e6129424f834104e60bbcb568fcd152a08046988f13185123c628a88f09d8b014c231811908da165478748f189d6014c47844eb8a12012402682db002a004c0298eb3068e0d043af876504e613acb569265152a3c3c6984eb382ee3ac656b834c94c7298c1a64d3180a6118c6984ac7958e323a14bc647052d3a762c5896a9d2f31dc9f484e29a632e9c6508c8f19560b8465441699a6205a46974b4f8e360b7a515c4f726e9282e8f5810a93f3182cbc749a396f2031c632430d861a4c424bdc57f0435016602c86c7068e18fa26fc017003e025226dc34501310d7e4d1832080b30d1404c80588677019c080405980b21c6c19d80590be61b2c17184670c9e0ce474e433b80b21c6c02c8a430eca17cc3658b0f0d0e5bcc1af42d3879213a209cc3e51455016621486cb0272137c02c84db081e119c799833b05a5136e26f85a500b20ce420784211e4504e6365834509be016409c82d38842103c212846705c60d1c50592068273137c2d2805905c60ce409c8421059a3f4c16985bd064256344bd8f7c8273137c2d280590672108409c87f314b904e602c84df06720d1c09c435f8a1227e209ccb0f2de60b8c20782bb06020c845a78657262604e4556835f00c6136c3a04b4f95563ac2329c4b90ca612d2515c3d7202d21fe19a827489bf01642108b4e80b310a4365834510fe103c23384250842016401082e301fe481c19c83470262478c74d8e97258a05dc25780fd0d4a137c5154b71ac960acc5004ae9aa5e063c1aa902490ff016452141678ae61a1477c40598d9621fc233840f00b20ce474d82e280b31b2c43f840f08ce10940e3802100b21a1419c83471e6614743db86a50c810166365887f081e119c0e380212de60ce41a38f330a3a059c0bb80fd14c602dc7d984d900b128ae53180b700b121fe57486cb0946071c3328301081e114c17182bb06720d1c758887f02c218d4555487f955e0d1c2848aab04c22dc49758a2b10fe24947688b7701062fca758d52f031e1e7a756cfa119752ba62d286cb0946071c18c8301081e372c1a3848d15d20bbc15996ac95d3063ca978c19203e2ba47f54e979b962b2a738cd8d01de341a72bd1e3148e08d4b824e4789b2147271fd1a723920f948164307a2f60c1c8e44de58c5a37924c6d41d1319055602981549c5f36349f68d069bef3f6cbd04d4f8fd2353a6eec8c708e1376624f84a3086537460848eb09b9b1a44b7d4d818cbe0a826b7d1db259a18f258ccd6f206e2c626b7d0a920be07f48bc4d4f8fd633ca644c7cb29e1321e7d68e1103be1e0451a836a831b33240c68c2898f30cb47084bf997f218f45fc847498bb0cbc62e4c5fa946066c62ec99500c511b66508ba7194a13dc2364c579fba407c7dd886f205d31466de93ed1a3515065cd8c810a02159a15ec2bd2de61502627cc71066d311e6508ccf1962004465e4a51942a2942608c4cb1bee04aa576caed1dfd2e8e3ea87b4963f1f143a74b0d94da0b6256fc0b715832c6c1514abbabd65e7c31e41539f5a4f7437885cb02a52a5640b946715512a3630783d294eb3a8c46bca7511ad29ae97c8a6a935702dcbf8865f135529c65868c650c56318a51dc6290ea50b0e3168ced19aa32dc64c82c319bd28d696b89fd0b963842514d7f106c62a224eac5eb235526d6b20943e93371fcc9ec435d8696063a0f4c56703d104e605b813906ba28a24ccc2d11475265605b835d2ad631c2493ce9f09d50be637482f88b2b04e42ca4053823e249c029498f8fa6391c9f5497f86060c447f749798efa0bd24b6c7111265235eb948f8712f20c2c1eb91a080a7047c029483f9f6a193a37ec6fd1d2e319c1bb8c508dfb39c466745959c224b244df439b91ae36a20c7cbcb0c5e38ba0b0c43d01730aa4432408d84c62612029c12108c2118c7bc80b9084a0cfc02981b9038e0584b0191e1017202340b780210696118c0c785f314aa126433e8ed2831f0b6c23194b3031e0e6cb798275200d0e6e74c8fb515560bbc7878fcd062f0804611418fac96063c2b38ab0831f3a64b5641618172109405c805302da05bc0b0808d038e0084078815905b60d2c19f81b908c6115c18b818f12fe29547da8aab13262bea0c7c4af1fb201842d98f61073626ca05cc05302de071c0b68161017206e419f834b05b6008407881592c06) (ReplayFast.packedGroup 6 0x118c61996951246209449f846318661f9c3149733184a140404484130fb50386042824901c230947d096811866209c16e881102d3479461040e182d230ac09d817304c2528c19c84cb1e8a03844688459186505ce042874302e6039c61082dd1866063cb4a9357050905ce124808511a2043c619880b05ba4a2c0b9416984920214074929d101e202c41288bd2d0210fc10f8c24827730a41618c35027630cc231869d0d3e2cec6158c21031a2e2c0b4808504924a74407880b104a234c45e96812b864efc6128c2d043f0eccb34418d858630d4614818d09f613d461883891859063609d8c330d3e308434e8c2b08c62cec1618c35185206346188389185a1c941da97f7117e2314469881509a2087c043929c871304ec2888c32831b04ec619869d1856118c59d82c3186a30a43f480871dd504ee1618c3518521a243ec9695125223fc4618389167604ec5c5818d2e021fd461683b3286650dc276970b186104ee1c48b3b058630d43448c292d2a24a440980850492234494e80e702750e261c482c3186a1a246149695124624fc31487e700a62e2cb998c250a022094044841383620c5419c8c2287130b0c61a868918525a54491893f00a62e2c28087da866f060c51588ab115a1efc49186ba864703a494e863310150b0e1618c310a2a0b0c9b18c308587164c0b4817186962e2a0b4cc3102e205a2134c4fd185105c661884630d3a05c20eac7eb26ee2be20c6cc2b171607540c68c3083ab1a7461986892cb630a46169695124624fc191418d98561a746198689049a5a5c6144173929e30820b8cb3b185630a427e80851dd61fac3f487e5186630d461b87112c3105a661987eb0d1230a4192862d19a104ee61086a9185503c66198463167503ae230805301d605c410c8d4b005a035428e865908ae5eaa075c053003203ac23080210032051402984631f9200b406a8137003a376427684a5094603c4a9e851d05b6519c69887430682115c9b08ef113b63b141038ef504ea17ec09d82c3121e33242c78cc482773b7c76c40f1803200847e482db1ade035409d846101e104eeb6c84a300a6118c1a68ecb0ece0954318806b283a2abc22b8535050634dc69a8169178d03c602983410a3900b600c8021005a00742bd8fc8805b278c0b2813701aa0b6c00c8463027603c40bb802d1a6205cc96684af0bfa06341a0863f031e4524181917a831b014c1a687630e222c1457d417382ca008457684ab03262964751402d82ca05140298463095212b496685fd1d4632946548ba7005a32aa078c0210032059406a82db02e612a425691db1ade03c413483410ed21cbc0c681d484d3014ca3c818d88422a5a078c0f108c604842e485f10c7505ce09d80d505b6014c2318173095635bc0c6812b173a2a5c55f418d80a61d6c9624173826e531209dc0d505b658d40b98269026e014c23194c5031a2a5c09d92c484d3118c25484ad08ba063454b85f52c1d06360298abe82e71f5416d963528de1f64010801902ca00bc07889e301aa0514029817702e631c40c684a9095a11747518ca5195e1484134418d826e03540a28053031a12bc75185450afa329465782699952104c5d3418d81aa0b6c23187dd02422b2ca0e8611068213e20b9c165026e035416d818d095a12ac8ed8172831b0b6c23186f528723d441a086392d9e34c40c7878282e717140298463095e49ec460870b069a523c19b941d09f104de06a80210032118c09b849901e2125c246849313c63e5c7e480610b7a00747e99237086503560b980d503ba15ec10c4173803200840b280f105b61a6c2eb847502e605d40298463069a06d4328873f091a29a45e68ab882e70064010816501e2175c03181e104163bfc23187330b9a142c572849709325c547858b15265d05c600c805301d5054e31e83631356196c96e402d830600b2075c119026500c66c0812a803301240268015002603ac018801880a3162c134403185b6507423180311b022aac7858a9680630b6ca0e8463151a28c42238b1302565ab439f8a948033012416d80eb283a0054009805308c6006415096350cbe04ac0188a8d162628c43998acb08b60d52018c4d715190066075801308ae0f442e285c30b7237cc5188463003254f40a984d7009a0b6ca0e8051023227ac29c8031093e10ca018c04d00920bbc018836d0206542c40488a1100a223cb568051002e00542318b9d0d0e1094771878b15a21df47e681ed248a08040b88dd11de230041c4415381d6004c22b83ce803303ac009801929aa012416d80eb283a004c0298acb2af22afa00cc019002a004c02981530e661cfc531415380920b6c075941d00320054009805308c6054c31f8a63159648ac1aa84930b4d054e075801302a65e740c687ae82a70d041a382db01d6507400a801308c608d411d8153126e0d940c68afb0ed22e740b995491c42169a0b9c0492d5a014c6988173095621c462997d31e920c5e27e8bb8831b115c96a40eb8092013416d8051002e0054009805308c603ac11a823b062e13ac1a3834104e6054c0ce97a12f0e1ccc2d2818d0f5e05743b18173092611dc2d387bb1a62403c46b8567040d1ebe24c8768831b005c009805306820674bc382350092013416d801504760d1c0a997a106ca01442318461084a34c48ed813b08ee31a446b818d040d)))) (q (q (ReplayFast.packedGroup 6 0x132c16145998b320adc15a903e8b3343a415990468a8700f4154950a8773286c3ef435f8fa60ee443f4331866226fa0b1c57d02ea1c6c19c816306bd136e3f484fb010e398a1d3ce9f09c50a66012801505322462066c5f32dde583c50f8a5481930484b78405180a2437c13e827f1fde22348a9409580ee27e2028c09522a601444468fee80a302548a980510c7e0254366915280a302548a986cd019202548a9824f05a218340289155019a415c3b3914b0592441415582bb074e17c489e83e50822451449c885728950e9e04a861322a5014636485ed00a24c0a066c09522a603340644095874e177c06482c9220a0b3c15d806b012a0aac0a190571d86216c8fd9239113e244c0259529168244f20a1c06b049e011c0f8811b0f2606f41bc81430a86018a04ac09522a9075e42b8ec28193136c2fd85c120ae00f40eb91530bbe17247f785d701920254882913726aa45543c880d1108d03262e48fef00d617ec84f85c120ae16640eb91530bbe557c89b935525a607ec08180c88bf7566c2e48fee8baf170482b82b3226d17260eb8edc8b83075c8a984db03e20e9a0aac1551c95136e0eb915305063fbc215c33f29910e9e1418fee83af075c82b86cd134d08369aa96ba83af0e9c7f781d70c1a0ce413a41d783ae17048aa80cd856e00dc16484db220a216c0508807113e0334366808729ae12fc89e41d7911617048aa8037020619dc15b85e5017e16640eb80cd100247ec26d93ad00de10ac9aa8063041a04ca26dc2bb0592136a2ccc0a3014216648a245c18c1a1b24b5545999202441226dcec3220910ae82b91370572453c3ce820108b6017c6b7910486f327a496941578242136a053c9071311025609080a7012a454c36494fe814f04849b081c30392452c053819f20ae427c89b832126aa07ec611821b02ae10ac89e4157834e48840ab40a7808e10bcb78913d26aa450c1eb96ba812b048404a827f21bd02564c8806b2ac202548828047014d03460508859100624548cf80d106f219d22c7c1b91d11162e51b8a8c89074954aa184828aef32746508caf19522d1c73a8ba68a73523427f960a8a5b0b3c4fb451186025aea0b8c7ad02e113e611b81db0b9113ae57b8a46817b117c05e40bb8176481a25fc5f10c2502f625f80bc89bb1a3cb7d40bd817a15dc10b80210436037444184dd27d62b3451487b90ef21eec2758e36897f02f42bb84be89bb15dc05e842904350a3eb659244817b02f4ac184a50aee103c3dd40bd817a15dc2148e932b0502f626e8461004215dcac18e93094a059c3db81dd051e10e422f80bd09d703ec17144dd8aee086222dd4df27e619d20f4cfed1fc21e647f741e7968e021c65041378b7216ec2de85c10bda17cc2fa86cb026e0ed4214845b084a1a142078a4308ce481c257970703ce481c07f806314da379c05d8e9b29661e244cc41e7895e5c1c25c80ff0d52290c9c78f9709ba0f2c2cc812b0ed2018c0f38363105e07a457444e1867e38420f4cb7103d1080e12280c70405134634786911a25116e97b83b588ae16e42f68121076a0ce416d8275068e014c09b85f50be616ec21284290d0a118422d95eb053e519c8fb801d004a02dc1e88063095e06742708afb1f9a275c29a856688b7014c57d8aab06a90bee22d82fa876b10941da445b98ba3ed2209caab194104ce029801902650ed62f985f5023e03ac25c4137876a047c21283b50bea17cc10d8137095d0ed63658425085217042dd92f70b4e119c2079207076a01dc10d947501790ed62d394750713379c23343378d22477c7b28de285e308dc0ef8b0c85873d1470842698b7a16e4178418d84362c6402f41738bde1eac33c86bf02e316c46f6413b88ea313a078c11b0e01017e02f8b8b01e2544c61840f180be2e2c19f8c2500be2e2c0298b3b01e230d41a98c2881e305c402fc05f18510386348969a80bf04ec61980e11862017c170817280bf2cec04280e1186203c461b87e5027630cc19288fd124a204447d88ad09fa18b46ae86b724ea0fb476b80e300bd05a63f28681031a03ca09dc0e1186203c461b87e518520c9447e881108c62cec042824b05ba05a2078c0e11862092c614808901e2118c59d813b186a1fa4a46946b043f23f41169384827703c409d89cf0e22087c61687332e2a21ec095421f81c230c4134871106823094614824b043e2084412887911f616742a287f3184e58cc1a38c2281e330a40708c3104d2092c61995bd11f620947158c2501e20d0461a40f181c230c412582692b7a30a447d88251c56309449f89690766067c3a180f115fa28ec61686650dee00a43dd40f181c230c43f4826904964f14991862b010603c2134c0e104d230c2117d473252206361168227045e513a070c0e105862cea070cc29031a3084073824901c230b40c184f70a590b0e614818d1842118c619869101c230b427b80890c5a116c19b8c2a843f060c27b96c8831b06342298c2a831b0b74619818d05b62cea0c6c0e1185a092404180e9021e202c45e937b1851038661480e108c22cea070c0e1186a117c12484531866143c61595b3186e1f8c3d940e1985203840c6821f18660b74610869708b230aa10fcb3b010a1f2c2808fa10d221a3c6128c21185603fc60582610672317c6f3418d88c630cc348817385b63082070c0e11676) (q (ReplayFast.packedGroup 6 0x23c1d98a4117b1038622b805308c603846c98daf1b5657645fb40e185b621c422b811f00a6118c1cd80e105162fcc6c78d09291a23dc945935b04c60ce46b2428b9da224a447f8b07291a59e45ca40e180a60a2c76889231252248449f88ff123a0384a468bc68517014c2318bf3051652321cdc2db10e2118c510839b1b4e341c7388337011e248c6b1893f067259243a9428b91f623e457e893f123a36bc69b80e186fa0a2a06ac05308c633245d58ccb1922063c12580e08033014c098801901aa1cb2438c05308c633245d58ccb1622324242cc341102d20fe029846319da325c5d98cb50c5a022442c884f10a24a2c43c8923107d112e54b844b102e31744c0485b86aa1ccc55f444b868e0ce4bc98816805b15c4016411386020b6c1a087671d961d8c089811f0059044e180846326aa044c98d844a8227044c64347698602014c9aa8769093e0174075485984c60a123fcc7e70ff120fe93987bf24ed16de3de8b1e85d30ba42db46bf80961afa410c5d30c821aac3dc480792222592402c32d01d902ee07f80ba89c30d14270447d8b8a11f202ec23700b9200e6c0936c86631f64198473b80de58c2169c73b05a51f761238e52816f118c05b455f8602157a138d67b04e11ebe73784b88f270c0475b4791809a396a127c24f1479185630a89568ce3178c33847838f5626e233dc0210cf511f62de847c8bff1bc4777415f83c215940108efb07fe114c22a87d30faa3b3c0f28da708ee03e42288d9908d200847c78a4900c6121c3d480d917e617fc0af848d09321da46d640f99f1e03e2397c36f276d1c0628a85a68dfb1f7c15045f5843e51ca1dac083284251ca13bc27719410bee6cd8348854b1f9c3f18db0816f0b6c05b82fb076a193a05bc2db0cae0a8400e82fb2de65e5ca34864f0bea109422b83d108c24f6435e80b72bd625ac15280530242018c34f817b2d5a3f34177856702022e6c10085352e1e30c217dc2fb0af2266a152c2db0cae0a94a34962885f70b6c32b93130be6193c41f86e906360bea37ac6850c8228da274d5e109d11a7e98995611b8e02dc19980628a63043c979897484ef2d840638c3e84df1bd4aa942698af627d203bc07704d2433a03bc27700ee434437e90bb0e0240ec15b96bb050609fc7df908d04de5324196935484df1bf485d82770d3e01dc86885e30e0240ec1d5889723f609ba13bc531218e1bf485d83e507c609da380c70104d322341348fbe8e03433c1418fbf008e09fc35f908c8d3f1bf402290ba84d309f4134908c8a631a6c7df8531050654f4867469b82424eaa102c441263101de03b81211f7e1a7c03b81211f7e14c42f6870080ef01dc7df842920760a0c10290ce80ef2234867842920761cbc86080770d351cbe37e90bb111a433c1ec872f056642c2397c88d219e14c404c834b17951bf637e888d1f7e17c4298870184fa184c84646fd8d3e3efc090869f1f7e433c13f84c721191bd62ef91fd122618b4925469f8506433a298c6f50a620a0c7df4531911a433c34f86fd2182265c29846fd911a433c13f8a13211914c644690cf0766118c13f908d00d62a844ac809909be4eac0de84e90a611bd636690ce84d31bd436682688deb1b3437e426984d20d3c16482d1212a1bd40288351216109a613490d10bda184a134c2690dfb183413a83410c7d09a6332888d1f7e0aec16490950c8e00dc4e682ab052647ec422825f0602184c13493548deb0cb4aba801f08fd1afe035923884ef3efc44690ce80ef09dc86780770c2e4ec491c82c904f2011c84a903b05521b2c1a0818e84ef1b2435a92af04ee0d5a215c2dd08551a7e035869b84fe4232053c121014d1a1e09094fc87931034903426f85920aec7619094840b1b1c7bc90b1056654ba0fbc3c92f0d01e603c898a8377086c02f4193915e3062080c97d1905020604080af015a06ec00e84a5094608143438081015e02b40dd804d0822127c010848d003a2acc0588025020207dc25280bf028a0364214817912660c0418c8339032654bc1379495173632044ae8cf116a61f84317973a8d0f020406c8687010202bc05681bb009a104424f8021091a007455980b1004a04040fb84a5094610a40bc8933063224c41b285c71c8e39e42b386fd15611a1e04080af015a06ec00e84a50946081650c833901b2392a0c9c05f199e33242b38cc70fca0812040c4110202127ca04817502d64fec0c9845f0101064e010940902d605d40268e5b082204047584081804201341a6819305c602041f941018ece04020cbc54d18f5040621483470d0e129424f85190f7612347258ecf27f6082c010804d0ebe0404058802f032e37dc90382dd27b5065e37981971dca018c16b8c1082030d1c24f848d0a32392c76793fb041614540fb84a50042013434f80ad010203e408086f306821a6a34fc347094a127c24685191c963b3c9fd820b0a2a07dc010804d00c6036401781930de61a6e77887bb1f9a3c3c80a85208d0f1464725820b0a1600840268e5b000e02b41a086a68d03311c6664185807e06122e7c0432a5905ce2f981730b9d19e66d88dad0cd6333233bc05308c636dc5d54659803a0ee496a84e284271dcc53682128c67492c05194e08c6302d416b8d8106ad17ee13f85988baf267c02f9043158e27042e4cb4515d5170606a8bf88587) (ReplayFast.packedGroup 6 0xb6c014846308ae04641a08595023e04840298b15126247fc070802d011e2fe405b829f054203542eb954b003a4b54089808907be09f42df90f28227044c70c93a682270ad415b8f9a811f047c08c8029126200b416d846308ae0d042ca801901c247fc046812100a6023c2d280d580be2b1c9718ba6811f047c08c89312c1a00b6099802d01d5023600c82db0052118c22b81190682165408f808f23fe035404680e1a6aa044c099408d994233ec0468d1e81ab00a4047875d1262118c58a801905b6115c08c83410b2a047c02980b7053e0a84aa587870cb20ee423485c102664d546508d371a7634cc4a08c3e811f006416d802908c6115c08c83410b2a047c090808f016e371c40b8f0f1941023e00c82db0052118c22b81190682165408f812101aa0d7c1398a4700261da46508d371a5e33ec68f96d901de023c23087eb1a6903567878412819b27c44d88313145d006623180d5019a00a43b1834108ae047c09082db102e00646618ccb199e324465880ef1efe0e6443383ef11fe37ec230960d1992511402f401980521d8c08f83410242118c06a80cd102e1d9416d84570232165402980191596507472b900508da12b4575401988c200a43b1811f0682048423180d5019a205c16d8457023216540298d31107e2afc27e8019176a18b453240d58e2200a205cc859016e2aaa014c4612f26115c08f812105b6014c23180d5005202e468c8c991a222f0c68e87e9049618bc044889928d6096ca7883b302f6345c39084e90a6902e601480d508ae047c02984630172370460d8ddf09fa092c07093ed10c6219c41288ff118638ac2ce93bf2fee35c41d98dcf1d52550caef848d2c1a1e3a070c0d5005202e4231805318360224679811f02420a1c55740b980520354bc9811f0242118c05c80e119da18bc0448fa9056e40b47fe80b7055a3f72070c0d50172140423187e9291a23ec45680e1031e02241f685392a2e4a42070c0b901aa5e4c08f81210c5e523447d893f0fd214043aa87cb11ee4a2c0448fa928e608b415482c4817300a406a979308ae04840298463176a30545fe8e2709f61fa434b80ef17ba2784603873f033602e45cf8f6911ee0ce494588bd17a24d6c9df837b04c20ecc01195e110d502e608c806300a6115c014846317fa2ed408f847503c22f9c607828927da2184443872f2cf22f42014c0d508ae5e4c08c811f02420b6c0298029017213ec070868f2e022be40ea8929123e0884125824711fe230c94593a1087e56dc1f783b302c2389c16382c504c206c45d48baf00be1cfc0cd833929ce04ea0d8c54500a60a240d88b9317222e6419c86bd1d52550c23d94a31736122c7e541b180a64b34b3c8be517ae120ca51416185b6014c5c68ba52cf209545dd40e189f618a40708c93177e0224a468fa9056e2bf2070c4fb05c21bbc3488bad1252247cb4b88ff2516088412395b7058a2e5c2a28289259a2f8a05cc0d5005218a43f3979308ae048416d80530172343c5fd921524ee14040448d6b12463734412833903623ff41898d3e8173035401486290fce5e4c08c811f02420b6c029970115f2248c428893f01722f0468a80892e66038498b8d031fba098419c8c5e81732be448f928b1252230c491970101de5b949df93ed07660a1c0708bb3154602e460240e1927e22b441286290a0202243ed8fa907da06c415495168173550c754848902c100a606a979308ae047c09082db00a618b40148d1b182e36f467780891f520adcb50902d125210844619009277e0f5c0448dbd1a364e441d98cef1246247c456928b07da31441d180b8805318b426887eb12ea24a448f88ff11864a2c1928bb7178a2ffc07793bf27da3dfc9bd83b305122f7c6048a4117d200a47b492cd1741035622b82db00a60cdc1cd80d51a1636446d48bf509a203bc3f5824b0d72023c63a89290e5a359a06ac46314420e6c19b82db01aa038422b80531da2248c494891f10fa24fc47f88c32516112ca46828b177a14a45f5444b8c5636345f88d071c5e5c6494293bf0512365c6b183b31aea3aa4014954309161fca145c33707363b4449488ff0c56118c51082db01aa5e4c22b811f0242014c145948d2d1e3da42a28b951ade2aaa1cdc2db01aa5e4c22b811f0242014c2318bf31b1e369c6848dad291a23dc945935b27da09841438aaa866f0b6c06a979308ae047c090805308c60cdc5f98d8f1b4e34246d6948d11ee4a2c44540d580a60d5406a43378cca115cbc98119023e048416d8053066e19dc6858d9117ea1344077824b07360b1c43388ff2b7a13b422592c487372fd41258d0b04c22b8443d93ed10ce23fc461839b2b7919de31586771a0a2fac348824b09fe5a6a33bcaf91252247c47f928b291a222c5de4337af26115c08f812105b636346d48d0715f2247c9458e2f10fe4d6a070c46301c20cdc6648d611b4d0cde23180e10cf219dcbc98457023e048416d948d09fe23dc47e80d52516249419b8d8f1a12222e9ad93ed10ff098443dc2af0562403219bc66b15f2364a070c457023e0b6c029846301c236b46858da917ea36c466684d123da092c6bc93690a8a15349668c6481c3115c16d805308c628840708355051636346d38d071ce20cdc04789291ac61cb6461839b95a62902145c4631442014c27f8bbd17d62fcc6e280ef2506))) (q (ReplayFast.packedGroup 6 0x3c8228bc1fd2edd13a62f384d1a1e25d3225fd25329f112ce1f189c505290f6e42688f2878f16142c1854e84df0f64a7c4095812a3e442108f2d04de3d742148e692e9a47f4bfd426f812a103c7c840cf807e178c1d54095819e12fc79680951e8e0f6cb88805a812b09bc73484bf1e5a033c2f283c727f209f41418f5d1d7a02547c643c784de39a415b80cf006e16241e38f5d010e5c4a1e3c0cf2f320f1a02dc5890b0e016c1ed83c084df09bc7c684bf1e5a033c2c2811f0d9a09f475e920312623b547bd83e50c9a12ca25fc26f1f1a17c406786cd0c260f1e13e8ebc84df0a0c067ce31024238c41e38e690bca16240678f8d014e3cb4137840d2fc23d72137c0a71e5a0f1c73486650b0e160c2198ee71e8e4d840cf869b1ef6488c1eb95aa819f033c796827f097d033e1e38e69056e17942c480cf1f0a10347ae826f27f1033e1e38e691e1a0adc3e68585044a08c43e185830f3a08042aa88f311de202444e8917019e535c6568672897f131c75e43c7878e12ce2088f5c878f011c08e85890b0a161c32283f511662294b7888f51e8e015403583c70c0a3af2047c08f129d083e023820f0b1904e680284b307c604e2259c4b307be0f7480444b39c0e46520d9c085049223ec47e8825102206cc1168330890b197c2cf44838112197223dc66b26d111b64eb818c889f4fac30c8820889b0dec225c14f0079093e4de824e887f0ffc903439d82fe0e745b58d4117a2574c6a4439d887e0e746218c410eb22e3a21fcb632e022d921cec245073a34f4bf18bc8873b1f9c3d9435da9b2399a1a1c17f194232ac65197011949059e0b38cca813f118422f82e30ae60d0cb74809e84db1fc4804409f8ae60d0c3dc8779013e4aec01095b306ba145c1368e3686bb118405e95b308a64aec04f85730686500c3dc93eb2dd60d743bc8acd08be54f401085170e3238dc1a687391c0618621aec8c1004a24b425087828687117c04f858108c2016433e95b32576008428b8e37069a18241714167818e318a04fd5b308be54f495d845308c200842b980bd0fe61eec3db842108ba027c342816700b21ddc28b850906860f541e789ff05c609b6136834c8687142428b84b71efa564c242802520320d32198c24927a5094612195b882b34d8c233402d82b209440ac865b059a4b5c016425186320d5c742877d063204d41988a171d0a393c6084159863204d41988159065e31743ef82cb062500b618c82510c620d040168fad073a0b8a0acd1e1142e1b0c31c40f785460a7c536801501ee0562175d6970c5232220d7c829035d083602580c882271d2461c4091883e12ca03fc04d0632056201ec07f215a00f48508091014e3ec2048c07b00fe42b401e90a115861b3425f407f8c363fa401e90a1003209fc2639084807b0d747d8807f00d600f48578091056e0aac81a8111211d02461ae8fb100fe01ac00c811305920244aaf4113841a42b408990a307b20bac01e90af0bc601141d5889723f65aec18085c50b7218041ae8fb100fe0e4c8478647245a1e2c6ed86fb00ee1c7c21f81f108220d0c85294c9057624e221fd08f06ba3ec403f806b007a42bc81a8ec305760a2a175c20d215a044c851860107b20d747d8807f27620aec164908f007a42bc3238045041a42b41ae8fb100fe01ac2f1839307565aec44b91fb1bb60a4caa682eb212d044e1ae8fb100fe006401e90af0c2e507410296f10c6a5dcc15d90a5008e10d4847811323e108361ae888d1f6101fe842807f04fe42b203fd085041a428c21f835d1f62535c44b88a300fe10d400c93610d9a544c233420d887e011401e90af0bc63aec85683ab1142213444b91fd087e0d747d88019007a42bca7b860b2732026426f96f1032210d40239035056e554c92690a506021134227844b10e60832225c5ff0662148c589443f9d7642b421f90a306ba3ec400c96f1008e40d49cc8435007a42bc77390a52aa647f444b8ed6887f0d747d883d70895104e02396f086bb01ec7f4807b003200f4857893121520f94366835d05c6423c1558ac30c1a1cec168927b041a5aec265830118f10d76366807b00320b8c1648ac28197032c636403d887e3ec42149035007a104c85685df04fe42140359239002a012cab090a108da423c1d582a9114220242a1810301321b2c1ae446da14242b41f1844b8d3642a221fcf17082710843648e9d2a7a2c746a343b980320b8a1cdc39b05660adc8c5439ba1020ad48334161831e29c4063816113450e662db87a0866f142cbc3431385ae00c208cc11910950b8611b81e100c10b6e4718af4858b0ad4153909285170d0413940d581aa4462130ce9f15c9029613090af20720804865405780ae02943f6426184c207fc0fd907a84c341940fe918284b707ec83d879920f90756b788a0c83635c9c59f417b97c22dca0b0c62b16ed04ce5858c54823300fc08c408b872a022a08cc89f0759044e3328e0b055e0ae481940e18666291a06ac2b5203902e62bc9402811f568c431408da91a23ec014c93f09fe1fa48c88727286a51fa00cc019068e00a200cc119023e0064016c0eb093e00b200cc08f011a006416d802908c6115c08c83410b2a047c090935501aa2164b06834105b6118c05c82751d325bca06ac0532e2a11b205cc341023e048416d805301720352047c08d0032) (q (ReplayFast.packedGroup 6 0x16242c28529042a07842298d8a8a530a442c285830b3d145e14885850b06145c29485450aaa167e6cf81e10429155628b821503c216142c381b51b2914a61488039094e145c0f780951d1a00ec210840b1f023d4c15b974d243a53ca28bc0950816107c28b841f081610847468e951d065d3445b88ef074a00f228bc039092a13440fe8f631ea647ccba244d18b12160c62d845318c10f1e664845319850e962c2858304021e742aa429185220e9214ac5890b0e0a541e087451c250a4614883c70472384a1e3c29100721b3413e8ea10c1a49ea1d2c2911e4a145c792827f2b363a8218ec4a500710a462568038812b00e404a8e35052212b47244291812a38d401c858509a239342948e55078e397414883a5063a390432a94d6874b134472683c71cba0a442948e55074a13b41d180951c6a00e42c485850b0e535c44b91fd118e54d423784711c8216d400681291e5e0ff4a5a922b1ca211046d944d189a2228c44b88a9119a0e941eb80951c6a00e42c285870932395423784710b5a00141d544d189a2025471a859500b638e4ac78df889a30e942c485870b06067c2cf8e4d07ae134428285a92efe236a2cfc3a5078e39740cf85870b060a442a7c50511be2274a6b4291874a0f8c1f28e611bf201141484529812a38d424c8038878f025471a83b7895600e2097c6df025e54921d2ce59007202542528e34812b00e42c48585076e392402183a51cca103c72880951cb2122c72a97451196233445a889d07ea16ac9224095876e392402180951cba16142c183c70a5222521e3c3b71c92010c04a8e5d07c60f1c73043a5876e392402180951cba0e943ce8e44878f0edc724804307ca0f5c6fc82911c99003e1f1800e876f00e424a8e552e8a232c45a840b1ca25d442108e64874b16142c180430bc65b32148c0390bde3b9c72881f5126a399436383c6851f0f6425f83b6812b10942068e6503ea394201cc2910a9e0e947328039012a0a3c72a848f1cba5d042058e50851f0a442a7828f1c6a02542c29227119622d414883a50a9e399401c840b2ea23942147c291074a153c7328039012a0a3c72a84a9107a39722a7c42300710f6e2c3858303520f7cbca82958b12161cb9f428f892e00e614a85bf00720a3c1ed85bf052a00e42cf83a50b6e3e02147c0950bce491444e88ef074a16142c1828f0a9e1e6c78445bf812a0a4472483a51e520f6c2df429587b60a441d28095052a392479485bf9e425d042088f148b4b01a4033886c852b16941ed83a5052a3e0402285b783ea12362088f52852b16941d280950b6e010c1478e2d008e1a6c7bb8295091916de1d285b71d2a08e471645b7812a011414745a587b601142cf428f8bce0a3a2cfc0950bce0a441d28e651cba0a3e14797548a4700e40218dfc89a316242c3858307ae141446d88df11462274291448d81923d0a0fac1f52ea10f6e14883a5012a109c2068e651c923944ba888b723fa233444b92331c6a5d5cbae4291812a12342f083db007e5d4c92284d1113a23bcbaa82911e9610347b1429187b6025424685e109a2167c148840d09263a0a148c03f0bc2491444e88ef2eaa228442682911e01167e04a848d07b600fc2f0924511422134ab945739ba632b45c043db891a02542b9859f0816107c2d2814507b516962b9859f0816169424b8e8287b73d4c741975507b655ca2d2c59f0ae6123404a85a51e965d5c46588ed2eaa107c7a945a58816167a286c50d2fb5167e2b98f15091a02542068f212eaa23cc42682911de515ce04a848d0b12554c45b88ef2eaa167c79083ef017e0e942c28583146615ec2b0856d1bae31f46dc845508ae15cc672459f883e1624aa988b711de5d5446697571ec61624aa988bb109a55cc24b8e8c8b2b16242c3957e8ae719ac0638b848967028c2c485852e8615ca246c3a5091a3ca42058f5901460e942468f29012a16242c283f7116e233447797571ed6125c74a8573091e3e02246c3a5012a179c01f848d1eee12cc2688f891eb20a547a18ee70b2a38b47b583e52eb10a561d280950b0e160c1eb8295112e227445188df00b6141411e8e2c8b2b16242c28ee70c16110471683cd07ca150e23b8d8a827f134c22083cf027e001a246c03f012a179c1d2848d1ed654ecbab448d874a5db41d280950b0a160cbba889d11de15440fe848d1d29145e1418e1289d3103cba68f14874b10842a183a5012a145c2148e4909d239ecba688b7119a1234bb045438a2e02542f384d1074a13a421480951c6a24d444b88c72eae123472a43a58a2e10842148095026e10942a185e709a2396472e83a51cc21b1c1e38934874b161c2c1874907c6140cad483a48a8716142c18e491e425d3445b88ef0aa20804779452391d20f0228bc4e90842103c21480951ca23c547419775112e228c28b8f3100b608e470d4517aeea225c46397571e9600fc24681371e9e12cc7aa86c72dc513a6210840f085202542c285830a8613a428b44b38b0e160c25944e9812a10a4207842109d2176c2a184d10a4515ce2c285832e8d150e2c285831c9210949198e5d0a532274477855103fe3912274c4e91c92394473085ed0d8e10949198e5d078f225c44e91fd11de5da41e38e3d0f16193a274c5850b0613a428bcf15084a48cc7a98517113913a627485238b0a160c212974d2ee2) (ReplayFast.packedGroup 6 0x387c090806d03f200844178092812b161c2c1854e80b7161c2c18505001716142c388db11be231c44e846f0b5a0eaa004c009008a4d841f185dd0b0e160c0cf95ab075500261f180390506387ca6b8897118e04bc09f8e08800722d4130400180160a3c00880011e3a098445988a50b2a09bc7508e7b07b608aa000c0110822032c0058001114e22d400183d71eee5d447a740039146225c00488a7116a16242c280030b560fd2004d1b11eb100060088411001616242c2858700b6165404a83d707820efc00480010b520eac44b91fd07ee386c0548ea6852b047c008400b8072122c14a828f0016004401c8f1907b23d9c0658ea51ed63aac2ca88a7116a5d442088f4a852b002c14782251e320a061408f4b052a00442148f6a852b5d4445894d6850310440084261802210a42088f292ea23c52112c48b007106fe05680af037d069e15a81a680170044211800a80d7128401c400b80d6002c01c8f1d044a129473d422580d6002c78e9745119222942ca8ea10b12098479282252aa2072470942619d4a00e2112c5951d4200442c48f252aa207c4709406b801600442c38583044a232445288dd0b2a0a041478e7b1d420f6c1308e130a0a011c08e806b17a50a3e211801085032324452800b007212b4137c5951d420a54130c01107be08ae0548e12844b002cba2812f044a00e425684ab09663b6a112c011038b108c73d416f850239b209fd1dd0a5204a2005c5890b0a161c09f83d702de11c42378005001505be2c4858711922334452889d077e0f042d488e8827f04fc44b88a3118e016c2ca974502dd04fe2c28587027e11c423780050b5a491209fc8c9114a016c2ca813f02df02541378595007205bc0e28ea5094a39b20e2c0111d22071475a416f80b60c746fe413f919222942ca805b00720a3c04a813f1c523a94700413f808623244528595002202a406583ad1d71032e2148010812b004471180a91d5d002e00585ad2a320f02008c16f081a032c2d3816f012a0e942c28583057a089400881fd0aa223ac47788c7113a5d1476b840f02de3d0c09f8f6a8023032c0b780111cfe1104bcc83b71cda37f41408e910a125e0a112c095074a05bc008803904560894748840f1d2a3b5c1308896844b02541d285850b0608921dbc0cb02de11042849586857b0044746816f074a025401c848b1ec65d14466889d1dae103c7c04261914616547528e6c84570e942ee8095007e0f6425f83aa82df02540b7974d23fa225c49a83a482df05bc00883a5012a16142c18f531d0608960fe855111de07de44e893482df15b4065c5850b06032c0b78c7d0b1236e404a84571702031c67240cb8ac207dc231816f012a16242c18455019507de1d283a3007207dc112938f07fe115c21980210be6160415e94190a7608dc21c86e70ffe114411884770f9208ac2c385831afe5d9c5bf8dc90176503468a42318be619f430785d2844b07dc0b780950b12160c63680c700322df20fbc1f70b12160c22b8cd283ef0e941d180390b0e160c23383ff086633742c093a282df00440b78425043505be2bd816f08ae11541d283a30f9a161411282310f86160c21983ff0ae6367a0b7c16f0b0a160c2c48db903c20044206821482df16142c185891b7207846da85692f0100460b78261002200e42558499094a14ec29e87d3046a4d4c6da84550b0237ea0b7c2610022025401c85890b0a161c2c18b030932370c6dc845708aa37ec6e985f303ee144c0b797ad0a1a1d5c38f87d90796167a0fbc0390be616142c18b810932161c6e184a5245635b46cf85891b7230340428fa11baa1c2c19b81f70796287467292f505523812130c039095612942d34011876e051401c86f70b0a08943e1858309321294130922b0b4e004422083370a1a138c27287d3046a14fc6b68dd5181a587c2808d9e80230edc01c84a50022169c1d3c01908cd09862d385850b0e160c6da83ff1b85004600885b708be0ffc6da401188be008401c84a509320edc2c485850b0611546dc895b002217bc202860b074d00462c1858908aa00e424c83b70b0a36e4a5a8d7d080e256c252922b1ad636342318b7d00421ab420784d1074a02542aa85e31dae226c48a924300223b4c1308bfb009202149658e04802300e42c485832b2e1c5438c8d3f1b7a00446df45b78b1216142c385831b8611646d94555812a0e9401f8f6b1dda3ddc7c4812f269e003a294c0390b0a161c2558499094a52d49158d9489a300e425584b3807204a48ee85890b0a161c2c18499094a52d49158dc308a636ca1d2c09509a20e9401c84ad094e102c21084950aaa14a425945558b0a160c7a98e832e923d2a259ce951eb212cc7c043a5874a3c94274c6cd0c7e1d8c01c43a58aaa134404a83a51e5216dc45b84e88b6f23342df8f1d07d216dc70945bf80721294245977d1cf516de79083dd1e2201b42078f150966565473d43a58aaa3c8404a85b711de0e9477945b789a202542c488b72aa63c541418e1304fe1a6c7508f1d2f320f74788459f8be619f43d5858a8aab15542128f288aab134404a840d1e2a14a62c4955323fa244c45d88090f9a089411887c30bca0adc4e38cad2495145e2298d8889a30a4428b8e7b012a14a42aa8f2103fa13422aac56d0b0a160c2b08d9e8a5316142c185290ae215946cf45298522))))) (q (q (q (ReplayFast.packedGroup 6 0x1c5c00e86cd000a109c3628a1f06961c540054005884e108c00e846300421b1400280470132264447a80df0c4e0e4403383f300c60b8425b4005803a108c213845f0d9a1b143658463000a0d1c1a583410f7601bc0398e79136227c4188857680e71eec14a406f8d960b74058835d0ba24b5c4018241142a172c3998f96800b109c22a86c50d96118c16e828b00de0d7c1a38341087601cc3dd812b1b8e09d400285ff2d663a02037c06f1f81024e19c8650803b0a3428c845501260af400e8021068e0b6c3c883d485b70a34285828d0ebe1d94211842708aa024c15e801f2c8a12dc3d789b314890a36146953908aa18d43b1809315950af6a9c863525aa39f45654093aa7213b4049828d88aa0a32049c09308aa18d421386cb0ec61c443628a1f05ba174414ad7d3202a333a049c34b09da1154049828d8d9a2a1a049c42308aa18d423180930ec61b2c22f871105190a461f183e9073d0a3e14783e507c640b2147d1a707d2402a146c4ed2c963f4415a828d084e5f4a146c31719e10a067d582b51f3509be033845084c34b4c01c88cf25e9024604884b480372d5c5a4801b16a500de01b96a284570a3440094f2832f26bc0cb8b830a922e1a112c445067507e644186e083ef2d1c6548c8f049a13ec6f895da83eb02c4a2641c5849a1fa404184ff2d3651cc94887cf045a089ca2741a99bea0b8a0d3c31b18ba2d1204bd23d012d063654e8a8e82e7267c0c6416f89ae36ea0b2c2cb053904fe2be86e928060c6c9fd82fc824304843d580350f6210a410d85f30256283c07541218f5600d437682e30f5600d40958021106d02de02982e2806b103c3d8842923b2008437187ab04621f6422880bd2b3a1ec421491d9043604fc37187d9004217cc3d586650e2202f402980b70432077433e8231006a3a7c16c8173095a14740bb8121027221c209fc4290e2200842f9867d1d3e1ec405e821b025f05ac962412380421b6a08ec2cd2c49032ea018a88815b198c51b400180021e3204ac001240101d6000945080e300043fe406b80021fea034c0011071017600087d080b70004482403980d24bd2014c95b1d3d006e3f48b2309fe092c01494b6802311546c6400f88aa364a005c7110faa1d6c3b284630042002c0078011046e08ec4fa843b08aa0b7437040118d96108c25882db08be004401c801b00ca0d0416e8a4680730b6c3ea834105ba395c58b401b8faa00849558709134900463ea846300421dfc51c94fd027240546678cc9198e32f4650854706e62c02007c75b1636006c473861880171c443b2804d095a126402e800f00c61b2c0aa81650eca169c24c8337009a01742568711004203647e2846b00e6002a007c6cb02aa05942d38337009a017401080ad1f8a11ac037800b82722b2cbe984c8800b038437986e080070b0c9aa40018002000c30580390bde18ec3668002800300040028f39007201c400080051e7200442118f11007224d444b88c72e8a032a001c039001e002c03584a51cf6089478c80032e89003e02d8005001e0a0c7b9400f807212940078e9100ea122c7b34075ae8a23340fb400f8072129402d8225012a003c03a409580b60f9c140405b800a00e402d80951c4612946fe8935112e231cba2848b1c3d025604a8011000a000479c811d2755032e2528e7e80e3122c79a405b8002004401c800b00b61284788811d0392024a02dc00b00721284709400fae962392005c0050022108c78e400580b60014038803911b238a2002c071000a002c0218011001e032c45081a9109a10a471681a71c1d032e002800b0086161c2c183e32b56003a038c071012b54e4008407180e2000400583e309d23cfa038c001000a002c00894d7114221342148ef7034e3d0a02dc00500160f940d4809480170004008800b08463c42005c28f0022002ca9c8e1280170a3c01c800b1e4a1d8c01c86cd00e1002e14783e904c200140d485870b065d3c45b4005802200140e280050521000e00188ca801300843c840058072001424c8011023e00246fe83e500b616142c385831b2e002c6cf405b801237f41f285890b0e145c0048dfd07ca00142c4858508a6150a005c477000900260008e7f08260042002c001002216142c3858300123a1c73f82950016024c0cf80cb1d220f8c02d8505000a377446d40cb800239fc3058ee729ee3a0c289804503ea4c0c74a400b80123a1c2c385830a4637f406583e51d22002c4db8502819700246fe80751d0d024e036966280eb00e42c2858711ca225c4638471025e048c73980ed065a05ba038c5ef00e10026008811f001101c630586368013008401c80090bde024c03a83e5033e004402680010b0a161c2c194d7112e22748fe88c711be23bc281874301963cd430580710c6e27e496a848108b2367a065c5890b0a161c238846f001a048c2da86cf07fa004401c85850b060c7c2559611265a07bc3c585530919002603a83e5001200e47b384ab29ae225c463812f09663ba203ac009052a024c0cf8045000200440658e291c2e01c44fc807480e3007403840cb80024bd403680cb1e69024e04a83e50126032c0228011082201d62148e1b03ea38b2038c07500e20fca065c021002201340fc8001002216242c28587082224d444b91fd118e11c4006812307ee00bc0368f308127004402680011e6a) (q (ReplayFast.packedGroup 6 0x23ec192441d830e2ed40698cdf09e6120a202c34719e5082e67981af00be0bd4676820b04670d1c655420b81a6337c0c38bb509e608ca0d7c34719560bd467681af19ea061c1058bb4835f06bc1a38cab01a6337c2bf8711083a1fcc1a08ce71982507c65b41af868e32ac0698cdf030e2ed417a8ced09e6092c1a08cb7080a33d42bf87110fe6117466086eb2c665ee44408145035d10161b98cc1076b15ec1c4d42300124b3217acccb030e2ed40698cdf08c2114c5aa822519a9061ea898ced00a62d541a5818719e5094647f95da830f0cfc0c340d384a233b40699513176909460698bb504a20d2c679425181a62ed419f80d3176a014c5aa8187996e0d4c665415d8af6508a069c01916aa057467980d319da092ca4688fd10220ed20aec15d01a633b46658347195605cc67a87112e2905760698ced199613f41a38cab02e633d438887670682057480740d3836a034c284936281a7061c67a805f033e33b43f28251068e33cc584802b11f6209443e893f0672034c65b425199da061c67a8cab041705cc6654187830e32ac1a3820b2dd633b2105ccf3030e32ac02f820b067232da105c71b0eda13fc412887d04a2572c0a282e50641061e00c8b552dd633b402f818706e233043be82f50711061e5aa8ced029e082c67388b9030e353c41888250682119465b420b99da082c1c4cd4f02a6332a108c1e11a96002410b420b8a1610120fcc0530b1d04c601081f8823f37946d840f1979e2e3c2a68bd481031f4c29d4009823e0364010879101b2020410885a7001204c4105816b01e200840b581751f8a0d343798a411595002604082110b4e0014004838908cd002606c80088713104490383b882631b3406c804d0416020410883890c7e06dc026841101b20204105813119d64c4c003845102b10e261dc852d0b4e0e22262ca5f1dc902060408211041652fa25fc43f05b112ce843830f21c106ee0dd82ab056e413222cc23705ae26fc22c44a7888210ca221c24d09b50c4e15a9698851b0084221411586e20452048c0bf0121071631581c4844b13dc1464117822e089205ac0b50625038611a80e0891b195c34f4445846a1112240c11b25d911f638882de82cb02d40b24471824204fa01bc045006d0de608d837888df08dc4ca446b8e6a157a22dc67d0de90abe158845a81a30abc06844599576018a22bc7d914a100063588000888f296c3b041718bde05c2222c1dd09f10f7e1ef8b7885ff0bfc190422992ee5114114897111f1110e5d1870d15cd10fe16682a30ef204aa21bc6832dd91056b618dc488275cc4b9a44078702091c2a6866b08f61f1c9a444058e6624221fed62f06410fceaa592930f690f76a31813f2a950d66058963885030a0415b82b31ffd0aa62be816b13e909be38d8648811f098c0474253808e07d42d2813083fb25bc83841f1885256820ddd07b0552449a0dbc65b0cbe0d5a0d9cb591772333c67a8ead19ed00e60db803882e71f940b9801902a60d045ab86ff0c5e14e20b9c0190fca054c5a4819f2a5e578a0a9c4fd0366559a097c77105ce0dcc1ac411583a250ea089d6d1054e0acc82740a78226507419f81f106660cd419680a700320ee436286cd0256171c11b83f308be0cfc1a0833914822a445028a9b2bbe147455e97c313762a2c73c93552ca1044e19985c713be206427540a78592054c4fe4091828a15140fe81ba80c3012c91c8421014e01842118019013210dc24a820d09425f6c4c884c709be17dc25384ad0436146c2058e1d0042119c36285b1089e02443e9875b0a76300c08a96ce812328e43bf81ec80c308e400c820d0d36029c28d8421009600849b08997098e264431380670226119c36289330122108c20f80030b6658340b9812f00c21734270832102fe1054601412f8842029c089841f08461a6c0b98091075e119c362840b098e083428d802108ee1dfc097873107f904be053811308ce008420f840b0d7a4d8402589910c4e0b7431e41138d363892053c04b014e102c13740a7884200841d787ff290a110c20f847d08a6115c21186a10d3a111c3ec80a7095a128c24b977910ea138c089918122f604bc08a4113892e128c256811309e205ac04c4113a30a459c8bc83dd022645ca053c41f0fb2583426380a7013250441a593ab180613c408a917a8263008497480b10416094c01789fd059604c21eed17907ba459a1feca9713250fde61783f5856a3112137d23900da09ba1f0c1f702fd0f7e6d88da918ca3e2c6d643db808a0eb21ecc7ab02550f5e16483b8879312647fb43c187ae13149a794d6877f3d24a5a8566876f1aac98987df08720b3453c43a583721bf21cfccc9199a2d347cf8cc48733047c0404391887e119a1aec24b09ea1fa42d188fb11a65704412872527520f84a78433ba55614ba001c30100050cdea0e8fcc86570c3c1888076864725342d142318b0216c4118431d948e0784582431789ce138c0cc92d485fb093429842ed944654a2115c03b03fa08aa170d24305da3b0a16dc263129e1f2c19542bd80421c3c38e86da806b4fac01a8108852b1eb4095428d8306092404283228517208c413928710224c9a03ac7e300ea24fc1cc874f12aa1f2c35940758fc6248c4a9978880e70e2c0e8807480df0f24233401d994234ec3358d368017282caed4005800a) (ReplayFast.packedGroup 6 0x840e586fd08c21f7cb7885bb2a1e2724248844e815b009404d82dd067e0d2c02993ab038202b436582831525009608b804f068a0cfc1a5802502ee05c602980ed168a137c9d94025822e026c027834500260b7419f834b00a64eac0e0817114ca03b45a28ec9004a23c413480de82e3014c01086c92e5a47fc3618a67270605c430586fd152e171c0ed80de82ef5e4c532411786960d140bf809b009e1bdc16e833f00a6045c5b08d1f19f61c9c073826302ee1d3c49d893d251621e448e894f05820c9c3e38287054e0a2415582e51a521e8497f8d3a82ef0d1408b834b02fe1f843f48d3b2b6a34d208bc34b068a05fc04d804f0dee004c16e833f00a6045c5af872702ee1d3c3f087e916de56d45b44177867e014c1a28b5f05ba2d6c131893b128e21e442a94a9050a2d9403d8a7e822f05fc37b8087022e078c142885312861d3c393817683c7045c0bf86f703c633e41a9951319f9078e04380e704c605dc4a2881312be30eca0d84431a4505de02994c30e9e1d4c690872109da50a4b789432822f05fc3f087e902ee045c1318d272b6a348a0bbc7e90fc21f040438285109e4a2c4a781179a0256d467e409b88be013c1a282dd067e014c04d80ed168a1154ac2409b809e0d141a5809b2a1e0b7419f801300a6019408b86fd17b64e0c13a81772756127424596ad1f9a078c34096b3077d078e532862f19ee1b2cbe9417797b64e0c029806514ca09d4a87802103962bac4c896f11326275c4e487d3092a4b7434083e30965045e11d819103822d144c98aea8137014c1a5833f068a0194027809b1326045c11d81c10b91045e1a5809b1326014c19f834500ca013c16e846105f22bac9d5849d022e086c74c849d0436017cbc98fb8822f013c1a5809b13260d140098053067e019416e846105f22bac38c849d09424eac3c586f70042171c06f868303de5774b7a8641088a5ae4532811723c62b741cf409b80a6013c0098191013629fa08bc36d2d5a3f4433a891b11220e1c1a8828304fe3f0a04dc02127562644b7891ad13925cbc3ec867f09224faa027c04f068a0cfc029834b08be01949aa82dd1d92026c9d597930029013e04d81c100a64eac027833f06960b7464a80ad94fe118204dc04f08be0d1416e833f069602b408b81cb276650a404d80e10d821b2400189c31595045e1a5833f068a004c22f80ad009e0b7402981bd1322137c2c696f102ee08dc1cd86c10cf6000c4e140ad80a6045c0329355138249944c9850d041a29fa04dc99f276650a44e180030d86205a027c04f08be0d1400982dd067e0d2c02980ad046624b44fd809b28520ec49aa8065138610a454840ad80a6008474593250b1a5bc4107823703be321c31e935500ca02b421784b8815b03640108a91138646b425c87d30fb210441d780ac809f117c1a2801305ba0cfc1a58053275607042e380df04d2014c2e380df004227944f789f3190e007c31e935500ca10a401089ef2dda0c74747901514fe3c0cb42873c80970d2cbc940159e7a5ab2009c345067e0d2c0298015002e013c0e181bd008e4eac02584310026117c08bc79300cb260c0bf40138d960d2cbc9804f008e012c08b8a3306960cfc1a2804f00a6005416e81c3037a011c00b8431054211643628455068a0d2c5ed8017067e03b402580532756011c0de81c3002609cc00a963707a2279c0e6806526360d9c02f87d30ed650440f18ca1199a32c46488b4d198a330c5328aeb0e96039c12286970719078e02f81fd141a07ec82090b50fe20f8c53240658b62078c3a0812b00ca1e220f1c50d12e6124455a81ec822f0d2c19f8345002a005c07682a108b211945ed86c500a60d2c19f8345002a005c16e8013009e070c0de8047009610c49d58117040a279c2068ab526ba11b425887d303c63b1a232c04f0096014c9d580470386005400982dd2c3a045c4f3840d156a3b1c25844598b8616ec2e5950f0ef229bc20687b885430b741504431a7560b740bb84310d962a5c150cceb1b020a8409581872a1d10c6365839b952e0e6c67582a108b25cb4001817f0e920fda0f3c17f19422b1c0f3862f1f9d013e16e833f002609cc00b83450696014c0b68a7f08ca544c06e804f0382118436289bf2f2610a422a8427202a1b84be989ad002e005434192ff131e2b440f6404f88ca544c027816d14fe0b7419f801304e6005c1a2834b00a64ae49d98a350762120c26387930972270c2188a90898f1b3480a86c10d06294a241c99315962bac30d848283ef05fc0f381f71941120e0bf8f99168e32a4b308ca088cb05b4a1644618c7a2adc37e41db82d60084b7a89f503b63a3a20ec2dd067e10ac07093251d3110160ab8fa285fb03a434782fc85171044228427b80124ba2114c54704f507ce2a6822880571f84121802b09fe07ca12bc08306f6095c0a7828a801f003c1aec01916f5003e6d5800f038a36ba007cdab09fe020c3f48eeb001d0bd634787eb288108ce1bc944c8417197c38341af8bca47420c3c5790cfa4faa08ac4a51401034e08a8187176a0bd467680d319be0d74665411599e6082c67a811512f2330208accf3046633cc0d7805f01a6337c0c38bb505ea33b4279824b0306053c2b58cf3035e017c20287bd111204541a08cb6880b33cc0d7805f030e2ed417a8ced080a32ac665841d104a))) (q (ReplayFast.packedGroup 6 0xe42e3944c82ef49740bb88490b6a201a155c24b049a2caa150c1e11f1e3492144c0e11356018a13bc277050b00645bb427781a6152c0e981ef048a5c840b3883310220434129c0e908a6363a128d66f0ab65cdc6cc8701296a2fccb098dac849f094443340f581ea46d41f39192848314246ce423196d62934069422b96de2da42a38b66843f00842e941af8bd206ba107c4270d79081e15a8e3282ef0ad43cc8176840b00fc62541fd9eda1c4a0f4d4a30c6a26ea0f3c5610d79078e38b8de083b7046c12941cf886a272a018c0b1006106de2f2825e826b0de489c403199fe00c2083c32d1d91040605081cf1d8502eea74965305ed00b61a08767005a23640ed879300b2076c46c89d500320d2c9b0834706821d9c0168743082612d4932810115260a040db8773069e041c09a81e301760ad401e41e3856a400209ac2b51fc1041e7de90311fda02ee1869209017504061a083470ece00b446c81db069600642098ca1193a2e9c0c086cd01a656247af8ca881fb00dc12f40bba99607a4381402d8176109c05d856d0176236424f849303b6531436680bb11b2127c1a083b90032076c1a593611eea1d741a384930a8a051430d8b5d005a034c02f87dd020203f41728a17287204d434486a9039a2bc418b8cdd16a632d40838cd282031f745a38c9d174e32a40c0808328ee259a07ec7432a5e25fc7f086f9200100b61a5834716ba0f5436680bb11b2127c1a083b90032076c9b08f7500b227543a18a970502267c0db802d26260b341f983570416104c3538ef509760f94283975f0362020c5bb840716f502ee36680fd11b201643dd80bb0712084419d863a8177076c1a5834711b21d9c7b781dd00b210cc1a084af24ca4d841ea89f903ba03ac2d380590f7605142338101017503f61a5834711b2076c3b38f6f03ba0d0425792650b4e01643dd9361028a00842dc85bd0032119c0808f9718fe03f4219844108063f1405dc0bb040e29d42b341dd80125842080c05904220ffcb0884328177104c140883b01e2261c2b3819702021fac05d4135826a4f744df86f119d60daa0edc767083e169c00c840b0d9a119c1dc8c73240d072e1668aac83830cac01e83150ea106e633086a2831b51e4255849923b613920c5c7e90e9e4be42d041778bca19ba0b8cb39170e13fc5c44155858a00f209bc68f0fce1aea090c1270455045e19c82fe82270164a0140f783e61a5205dc24d064a087c51240ad801207e40aa4059815a027c056951300b202b428a8a4280b302ec365801900b2295205dc01900b21b2cb7980ad08a6290c28483cd0852103c210856d022e0d3431f8019013202ec09080f7065a3f3417796ad04023c4c7ad40f78d96006417182bb0c7e0264787848d01ee14d408981610aba29c2090c63f01322d0c1ce841304ee3ea208bc137069a1b2c00c8099017602b4171856d1486108420782bb0852142425b8117133a048209bc34d0d96006404c863f017602b417181550ada103c15d811702420cb4555818f1e81045e365863f091a045c5388f40824318fc07b8113190a29c41bd8b42817702b43658019004249ac2b8838908524764b14821b23b607747e28439161e0b8c635894a815b02b4365812100320084171848d05760b3c16880590852119c1618421081e14ac05d8f330c2e1cfc199833f0682116c0bb806301322c3c52b80f7155e044c2098a711dea0dec1f3816120a503de04c952f031e26a43cf40ad80321b2c1718059004210942078467240e03fc6f386a90cae03dc09b80630fbe0edc10580ad02e2135c3af8b0f067e36ea09bc0190d960b8c01081c129b6391c26c96f30682286c05640f780321b2c214842505c610842338de71fc6195c354840f240e016401081370c9e08c43f987b701ee194a0bbc3d914a505c63af97a30a39048636480190c0e18fc7858e9d06ae1df435a81a908cd045e08b82ef04025ab208bc48d1f990426090845c815b1a14118824f02121fcc25f409b80fa0ba203cc37f0895014e029804f06820b8c05e857f08ce10a4207867d28ea3a6a029c7112dd9013e388843680271b2c012816b00a606e474481c703860d1419f834b0136004c027979323ba12b454b805f05ba1ab40f3807925fe02b42c88cbc815b2a5c08a964b06063f441b68e6b1df901e6256805f095601e408a87a72c9501e6be98cce809f00940e382dd068a0cfc1a58275083a2f6a009c02502d60d1402981b91d12026c54b805f038e070c16e833f0696012c056801323c63b2420e804f2bde05fa027c3491d463334667837f1e0d004e1a28013004a05ac02981b91d12026c54b804b06960cfc16e81c3009e071c01081e71e1e4784a1c8135142e49943c08b6d07621a74b498078815b0d14012816b00a606e4744809b152e070c16e833f069602b4029834b067e0d1416e80250386026c0b581b91d122a5c02781c7004209d48f18ec915b616e4183845f15b102b60f38f0f0d8a285a027c5c30b9609d48f0804e813700940b5805303723a240e1834505ba0cfc1a58dc7074a18f43ef85cb2e5a09048f0818b2a1e23c4027cf0f03cd0096056802501360b74365804f022e072c215827f0319045e30d81bd01c24052027c6cb0d8a0cfc1a2804f015a05c4012861b0136004c16e834b1b8e045c11a81bd13fa205a08bc5b100a6) (q (ReplayFast.packedGroup 6 0x7e0538add03ed005e00b801f125a065409840118ae2017a003c45f00260d04008801900e20244049800703be58a404ac4270711001e365809101260b7419c86c5012a134c55c8c6f058658a400384491f8102560cd873f0672540c56b860313ea086c053813a81270b741da80928123026419c86cb0a3a4b140488413012a0df41b7800f07ba05ea04ac6cb05ba1b3443580a7133d02460398ff880e301c466440738d960ad48134011868201cc00c801317e22dd40418c61048a0044407882519920ce400c8b7517e2020c630977b1a6a06ac1bd8227040501ce0398c650026006459f824d03622e542fa948c80e70064009807100e60ce412a8b6080e7004c03880c700e613b49629405067227641bd809102162034943861f1c862fba048c019010629cc9754073802601c406382470d9601cc0418bf52bb623f4408936f05ba2ef2039c1f3018e091c005810b1b622fd4408825711fa05fc2ce8b4f099901c600c8b4d06aa2eac666952f0fd208ba008d29d0021003e6d8800f17ed01863748019067e595426f8ecc8057332c01582551a6d00ae0308c6300e601c46d38059068e0d1419c96e91b5a2fcc6b2802b1b5d018603980710042332c00c8b7700c236bc029811300b25774b7687791c6e02445f98099297a025400484a5133d025602c821301062a4a048c77902d61ea405b82a92c1a084c07d80dd13c9018600c8ccb00e601840b594231aee02441a28d3681230d2c19f8a4a80c301c46d38bf3049601846d085470ede01cc5bb80911a6e05d41a39423297a35dc114837711ee50c444286f707f902460398301012235dc966942327f60772048c0711b4e2fcc0308da10a8e0df43498dad069e0c0403993fb0682509c6b2408ba8c611c43dd4073803201c46d38b77049a01846d085791b5e1514a56857b11f2318c94381d32e42034a038d2bb1b5a01846d08073283615c40da85a717e600646cc84ed16ee060c12484531b1e03a4045880f021a02fc9668d7707160764038408b817a36bc3f0941b17e624fc8098d37067218946b2407380c236846318277013e36ba030c08b00e601846d74073813e01ca030c0732e6e01845f9408b80e6156c1084073850a040c233856100e636bc1428da715aa057c9c78c6301ee35da039c77b0ac601b602c87b880c3318c12182771b4259bc6cc801903062ddc0b38253021a203c469825100e635da024c2b5056641ba023c1810e52016c36e83288073046c0df944c80672a5c0484027801a0a0c05f828101a602fc140803f0746103422a8ff50c6a19144f88670801b012401c8ffd001a02fc02c9187062600cc8c0802722be00fc1c9804700fa3b5c3f88105112e228444d91fd10122454206916f014655f4aa994f321361fb434781f50295012601c96ac808f003405f8059230e0c4c013915f007e011c024916f28a622ea024c0391ffa003405f8059230e0c4c013915f0bc6011c8b780a32aa62bfc21a8f92808f00cc2069180807301648c3800d004e457c01c806d231202fc18987f114ca1ba4180801926c2137cc034039838600640199181093e012400680bf00b2461c189802722be304c0ea8510806700cc01e80392d5a011c8879773011601848c4408b804e457c0068059230e00e405f83132d5a011c887977313e25aec164830b020e44ca030d169004e457c252812d22f644cc1e0849922e9011e01c8033007a003405f8059230e0c4c013915f2d5a3ff401f85e3072602843fb811923124934252812d2c9644cc0678aff0fde026c44b4039806600f4013803922bd00ce02c9187001a02fc1898090804f003405f8059230e01847fe8033083e102c8c0916f004e00f410d8d83008e45d404591890f7617843cb82af221e1224633917b01ae5dccb56408b80b2003420f9181081645bc013803d008e12548ba4047817e0fdc090402780c20b92006d06308220034211915e801b01648c3916f0032022c213802704f600f4006804700b2461c0458427004e45bc00680de8117109c045803d00b20984013408ba302443c02c918722de3c1402183ad112e226c8fe89152a0a53d42938525153e47ec05585e30c8a55f484d829712721a3c3ca80ef23de0254494891f11864a2c44293bf058e52c436c808a812f5e644f8406d80b21bdc01e806122be545c1fb8411084e009a01cc04904320c0449a889b122a225c8fd85eb0a8a095401c906300b2070c34d9187012e524ca7583d522f6169c07582e100da4b340c68ac1221d08663f8803903b701641fb4039823600e204bd1890092151402c918707b61e5c022889d012e2444887842d2266076c18c864b08de08620fad49d23dd049e379811081bf5ab402c918707ee2a7c04ec2c906be00c2023c1450846457c3f88a652d5a0b24083400d828a006402381f5001a02743f8400d803207d40f780470192003204ec30114ca11bcb7a8704801b011c49a88a1103e225c8fe80450bc6095434d800d0b9e0fec09281270a3e44cc8ba95930636238a013d18722de19148c08019074646243cb8045004e025c356910f04f6480cb56869b09710036006809d2492037a04bc09707590b9602c91872d5a128c2568497095245ec8c4917518ee2ac43dd8797273e035c8b484bd1b390b161a2833f137d098618f80ac807300e413042c188c6004c04c403982d6) (ReplayFast.packedGroup 6 0x247494388f7110a240c3f2838b2f9e3d5c0e882090ee2350c06087a30daa05f4034806b01ca0402150c3a70816481a14fc05912d90a7628783a6852f1a6cb5640218a16008203fc00900fd04260848acc83f305ac0fc429580b25bb2146c0592bb9022e02c808a85131b2cb79428585620bb20b7c16f0255096e0ff825a82d302140b4427f8fa6115a07cc23701f100960b5802484f724a43fc408181023b8213bc247048a045213ac6292d1d09c643b970a84df03cca674265887e0a72131c49d2055095e3728785043d04ee096947f027501a61c780e700d1094e5fb825181060d72127c47712e6083425a401b933228fa00cc0190035024e00c8092802f006400b4243803209ea115c0190455008601082a0846700641554231803208c20b8c01902e108be00c83de8453006465942278032104a0fbc01903ed086600c840480cb006403240538032014a108c0210989081600c89ec840700641ac420180320f820d9c019036507d600c958480df006403741e980320e420cbc019032d06a600c81a8805300840144161803205820acc01902b103e601080f883bb008441041d98042162a0ebc021124d075600c84de839f00642bb41bf80321f720dbc021147106c600c8f4c8357006449641a380323a220cac0190875063600c952e830f0084441417b803258da0b3c021090d057e010882e82970084320414180322cd209fc01916dd04f600c8b60827700645af413180322d92096c01916d1048600c8b24805f0084017411b80322d6208cc019168d045600c8b5282270064591410580322d5a081c019169103ee00c8b4a81ef00645b940ef80322ca2075c0191659037e00c8b3881af006459540bd80322d3205bc01916c502ae00c8b6a814f00645a840a380322de2050c0191679026e00c8b3281330064597409780322c9a02ec019166d016e00c8b2080ab006459840478aca084201fc0010506003201ec7730cb62a22019c31b0831009e2fd83f6800300047f8802308423ffa011c05b1f36009c7fd80450cca5ab4011803f007a00cc18482c9020e3f8201fc0011fe2102c7fa80271ff6016c7cd80452d5a19941408645092e3fdca8f88b723fa233448981a312c63f840969000804f000420f8ff08003016c0008059050100061d1805b1f360114b56802300b20c047ff80271ff600040238fd508665dcc1648ff3012e01141d1805b1f3601647ff80471faa00fc00685dd0756225c44d88a3122a13043388673200216bc3c584c30e862f6c93e827500aa0cb40e7890c8003011402c8fff00465ab402d8f9b001a00047ea977305923fcc0838fe106160c24800803d094a3fe41e083c8804f016c7cd804500b23ffc01196ad007e00342ee80270d6200043168fd507560b2444b88a1113647f44048915020e3f84206830b06123fd405194f32ab2426c13283fa804f0164013405b8032016c02e803d062a0c248008fe1013204f470a892c8133011440296ac80bb016c18080ac80b7008c022c02d2f2500062ec82b10d5a18b430e801900020b8c15d8a11248d00063578e0d00b61b7435886d900ba21a436f8ff70c360ac4000827f0612011401e84971fe1016e36780190d5a186c7f096ad00020b8c1968301059e3842023c647001a3fc42ee803f2a5219c4489809713e247f47fa955b0c6901162ec862d0d5e033c102894f03ad008eb5680591ffe0004023802305760b247ea864712923e6c2118e33008a3fc2011c0591ffe011c00685df283a008c7cd924d108e24549258ff5081627c45624023a83a008c02c8fff008e108c56240239fe6108c011404780b20a0404e8a98800301647ff800d0bbe5ab400c86ad0c3a18ac04c8a931faa026c1dc82bb05a2011c0bf80ab000202841cb80a71fea0e4c2058ff0800301647ff86b10d5e177c706805b0ed6287c80087b50da2000454280a681570064405810b168d028636c86d71fc205047fb4047801a5ab42ef86ad0c5a01647ff86af0d62187431583b90576006404c809b1f363f545498047067a478c7f983950142029e32388431082211442e91f9036d028605380a11fc1029e7ea8319063600f480087a510de3fc420b8ff481431b5438b9000808f006402c8fff0d5a026404d8fd50c8e383400c8339068a2d5c5168cb9176e042c0c0880f1016209443e80470356210402096c481330b246e5835f02fe0d0404c409baec63f5204cc2d50c220a22027c04f05ba026438d86cb003e2a5c04d80a1030e0f0a050d313053e0b0cb0e409b8d32047416b81a72c390266365828d0026118ca97809901360284048804f003e029c02f80ab052a1274255856f10b63eda055c04f0026026c050809108c6007c36682dd013254bc00380a700be3e5425284ad022a592c09c8201066d029e38c801f00421b2c2be813f0f7209c432040a18e22013a04dc71b009d024e5918ba5176e2ea45d68bb304c6093c9ad404f8d9624ca00fc5790d961eec0278423003d013e02784630465007e38c801e8123004c1a6401f8e361b340028455009e0b7422f80910c6a1b2c231843b04c209cc00f800681231c6c36680050d962b342d887b90efa115402784630042113c21d892d079e230400981e90699013e16e86cb08be013c23888d9159a4fac22a85b108460984be389f504de004c16086cb08c60d3409d8007131a)))) (q (q (ReplayFast.packedGroup 6 0x2a6054821481f303e40b38450815314f424b84328127062c69a80930c5a01646548045001a02a415a902c815332a40228d35012618b4006812d00b21a1c9b081bd07ea05fc05f88f52a7204d4054810b00ce11d440981a9125204dc69f418b9a6a021c09640cf90ae033a0c0c08f027e356cb368d4482db037c335814082bf0024335802a823f0024317811e8177021c09f4009801e36ac004951317ed002600484ed001e36ac2d3819f001e36ac05d8453036102ee667800f1b560d741a383411a7635a40c0925f0aea319a004c0bb1af6003c6d5815f02da00242b8942282db003c9be8daa82bf09440af823d000234ec633837b199d02ee128819f02be4d8405d415f80560d1c152815e817709441ae824902da35a4ab680ba82db003c6d5835d00560d04bc98db10c565f8c1209024817734ec1a78251001e36ac6b482e72c66572c6ce8db10a1e02ec7f3415f86ba09240158347067236c46b4862b242d003e00783471a76095466740c98696003a046c3ff02e5003e2c9808d067e003a046cd691b620d74015824d011a18ac42f8bf702fa343427682670322057c03d920b26a2364c35480ff1bce03242288973037210442068da5043e070c63389dd042503261ae802b049a05f4133819109da35a439380592a720324106816d0316369410f820718cd062e12784770dee12c42a2818a82bf06441ae802b264a319c10f8da512e60ecc8f1815f29ba364a0afcde707960644a1487df02bd074612681d0843f00ac1ae8549199e031c3958def06f634ec128834517ed081e2bd84a6836306c46d84005800a0a82100c005053900ae002802a83ef001411841f5800a08ba08fc005023d034e00280d283d3001420a41b3800a06ca0ebc005064501be002806e839f00140f441a9800a06a200ec005003905860028160838300141a14159800a0562099c005026506de0028a70831f00140c741b1800a06c20bdc005168505e600283d682e700141d34141800a05020a9c005189104e60028be6824700146c240e7800a3502055c005015503360028bd0816b00146a44093800a355a048c005173d023e0028d5e80e7001460e4071800a3542028c0050771013e00292c50a3a2bac1138b432049006618180508027048c7e8400785e63f32002c455000e055c009804f00e6033422f80050d960b74366881700320d540388acf011e024a039c339000f1154048800701ce0b7400286cb0d9a0fdc54b80730122033422f801326c20b1c28e873f016a317a073c6c50122001c03986cd019a117c002801305ba4d840c6835504022b2c28e94a3058608dc0bd81f52c5205e402f81c1093a3ee2039c0e70d8a01cc2d884550c6a024400386cd019a0b0407a85f7009e1c7a07acadd094a04e2039c4550c6a024400386cd00e6103407a832d000a1b2c9aa959b1bb20d2207ac073083e115431a815280e7024419684550c6a024400386cd019a117c073935506660cd4acd834905f6578403940e788aa18d4073815280e7001436586ad1eea26c44f88073141203d44e8925c82a7024400386cd019a117c00982dd26c201cc0fb40e7819a117c00286cb0d7e004c16e8227050207da070c27d0b31024604880cd88be0014365804f00260d1c1a08687005a115416e8817031a073c066800101c20dfc073805f0c6a371c0b9815281c333c40708bb881cf5ab41bf80e682e7004c362802d0d0e0d041a3804f08be0014365841f007e205c10d818d039e12b450b897e82e325fc3b2881a81cf1b2c7e896ad000a0bbc15c86ad0f325f4c087840d083e1d94b5c8f75159618cc0738291203d054e00286cb0d5a5ae47ba8a0910ca0a1421e41238f32043e79d8f4081cf0f941f4808715de466a072c4a51ced03860b9811b011f05a40a98c9b19761efc3e08181011d033666480bd19622eac64882330302039a040c97f000101ce00286cb14f50096072810e800b0014bc89139000a00949b0403194ee045a002c6cd0009007e23f83390bf9006e044808700b9005e00d82d8800b0b74018845f000a005c00986cb031a007ca0e80e106be2bcc04e8a90803f004c018842708be001400f86cb00e65f4c0b8808704a501ce00b8aca8063115422f80050846005c0008073027218d416b86cb006101ce213845f000a004c00f86cb001e5f4c04e8a9300e100c615a828f00e5005e16e8013000a117c276801f084e115400b808104fe18d401886cb202a5f4c0c68093159e33dca3f8cba81031b2c21180050026117c00b80910bf20c04208842705ba0e6401b851d003e0334019870f057a122c04081b729b22c1439b821f0c86048c80a8070836f0b74211801f071217540ca823504e6075c3218f1f02471b2c3568a09040e27c2066c6cb012217e416e851d096e135423c812314ba0c8408381b6802f004c002845f0a3a0b7422a8017084e108c1cc80370d961ab400382db141226ec4d880cd02ee27c216dc3390732001400f84d3131a12dc5ed88c1071237a216bc01306aa2b2a16acf1b01e9065e2b38087032d020e5ea8083027d0b1e14083e9133d0abeb378098841f104410742ab850643ba073c0e7021e203c405887d25160b6a154c4f3035a569426741d18c5605f69ea95bd0f9629aa080c6290fce1404080892b128e5c74b4a4101902a20ac198822d288d01a62a692b711f2) (q (ReplayFast.packedGroup 6 0x26415f8733123e22144948893003a002c2bd802100aa4d34234922b09ce025c11a8199025e3e3c077802f01b24b3201dc02501ae026c03284fb09de017404c8047125223fca56803a80cb009404d902111fa2494023c78b01ae0504089816d2d4100ee0108054804b0074005809f01be4aec02e86ff004a050406b8629005305340894025813e037c3b5876f00aa3bec07581411c763b2c04c805d2e02035a00ec175068e01740a0862b02c6044c06f801d076a03bc1bb800d2d0a09a408b401d868e01740a0862b02c6044c0b680df0dee01d41bb83b501dd002e012800b003a114ca89856d01ce00ac06685a70a12089405a4025801615b42d385092a26114c02c8025257605fc315979326c2089c816866b03810096005809f011e4aec0bf801d004a506c0da8bd52fc63532012c01d0016027c6268245257605fc04787e708a635143d98008803b002c95d801d02fe02ac005809f027e008e31585450b4e13b4498800d0f3a1e6c078401d82fe02ac00e862b008a003200ec17f027a011405586290016016404f813f2a2615b42298121239a02dc280879909b9003e2bc893327d61c640ee400b801e002c049811900462e9c00e800b00462e9c0498119001e00a495b88fd10221fac032805f004a08a408581fb008d009614f800b195e0094032805f0e86008c5d380930232003c01492b711f24a1c47b8885049a280c0388ca700fa327c7ab8723024a082401d806880fb002c2b08023174e0464007809312a24e3c35e8ca519460fbc27982f480e3199c33492b711f2247494388f711c222f4310861f0ede496c9ce803b028e030495f87470da624bc8fe88c710861fb4aa78473077a1fd2012c00b00ca017c0118ba7012604640078029256e23f4492881111f6234c412824d14061fac11486b90d6e07f40128d5d02161f2c346868b0c36188c37b822d01c60314b8a82a9194901960058023174e024c08c800f00524adc47e8925102209343f581ef053e32bc114810b00ca1adc0fe861b0dee5c5494f8ca480cb002c08c8023174e003c0498029256e23f44088d5d01c632bc47d88ad0cd2061465097b70c5a0fb2011c34b004500a6014806500470cfc0114065869600a601485450126002c08c824d001e2e9c032829f0a4207840108ca509e6060cb8588fb11fa20944088229021606b405f937880cb002c5d380930232007400740298016024c02f8fc70a92329c005802900b211f40bf82df0dee0464007809300ca5c22014c00b00b20b7c38c847d09da1f5c014890880cb18ac007404781e63282012c07d0049008e0058064801f034c005c051001e024c055800b01ce03a401180ab01d2093414f834b011e03340f98d5902a6204447e94ad008e01c2011c17f088600aa005c00f0156024c005817f053e0d2c04780cd02d200aa005c743001e02ac0498059005605ecbc984fb010e2584006800b076602fc0fb82b9055a481c002806f223a1004a3a401d838a05fa007c00f003a089a007c01d001e0a7c4ec801d001e0a7c0bf809300460484125813b010a028475483b307d604f2050c023001e0a7c0bf8093003a0484a4688fb104a092ca2b8130810b003c00e829f02fe048409d80930496016409e851d07d6066c39f8933091657b2011c01d001e0a7c0bf80bb0126008c005401d803a024c04284ed001e0a7c0e8817e810b0074007829f02fe024c0e8800f053e01644e18173032215e449982d30109007600e813c810b1c640a587b8803b003c14f817f0126007404280a1048e0baa042c0bb001e0a7c0bf862900b20a542bf803502d6236410d8acd01962a7a00ec093001e0a7c0bf84fb0c5209340be400f8176030c04987eb027e003c00e80c9010a036c571813f02ce5c2a06dc13f017e0ae4158821b263615142b48d2d256e289c6aa4085803a04fc3f58bd524ea0214011c2b926c2008a064c13f028a05ac0798bd4817703242a2809300b202ec14f87bb27d61bdc46c812d02f604f437b817f01260164b8484ed01b6276427f92bd092a11dc24c91a71a66433444a8549255904b614f817f0c5213ec078d6270d6d02ee0618093027e002405d817f0c5213ec66d40bb8186002402c80bb0c5a0d2c016936120590326061809301924e94078829f0c5a0022078c093019205ec9d240c98186024c09f829f02fe04f427d82748187024c203878b0192028409e80f1024204b457180f1024219acb478629018504b62a2890b045503c633587eb1d820c92064c00f0af60324335800f01261fac078821b028a05ac096813705664e2a09bc09304de5942096c09300b241ecb289275299d03c60648173086a19ac049824d00b202fc211841101e234acb2840f18cd61fac126847b274a46f49e68def234a1a2c07183f911c903260b9800f00b20ffc04180c781b203e2041c56903c202a2007c1730126003c62680c7010615149c78c3d06ee30fc3168087001a22340004083989a19ac04140c7801e31343358093047e020e1e293a4801f024c0638f8b001e35542a48def010602ec064400f825a024c7c583ff001e079c696400f81263e2c06387eb049a0dd4395800f24ea03c409b95bd02cf23f440880bb021504de27d84ef02fe06246a6412d81263e2c06387eb1a8a0604074822311aa34e400e40f99df61f542b481e1275e0ffc7c781e501f1) (ReplayFast.packedGroup 6 0x1942138007001600e45f6400786fa0dbc1bd800718b1019602e801b1d9605cc213841103c6002c1a080070072014474d879315be085a02ec4230036002402c82c700b700b41fb405780b200c400080570846038202bc01b001200b4b25402f80b2416415b9160803700bc00d804500b200c402196ad202a0ae417780330ee6323432f81f0806b0bdc532401b805e002401a801b00020ad4021403582d605741a2800b067e00bc022805900625ab440b901506fa0dbc01e8427006a361a017c15704aa002a004c02f013e00240af804500b200c402196d702ae015a017c02f053e1a1c0af804280af0df4005404380b200c40228fd0805f015c021854500b6017402b80430a8a0164018808b1af200bcbc996ac80bb015c021854500ba00c4028936100da5bd4084877905e1017602b80430a8a016e02c84cd0ef61ee202bd79300b64d841a2805680b7057c02c80311fa1015e0fa800902be36a4051824d00b2002c1be921f02e6368c063808d0105010e6d480a300564adc47e89252f26010c35b82b50019010e30d8da900b200c40218fd12d5a3f3415c842705dd010e051802b00f608e46f780bf12f60582018c17900b200c454b403b859e2d12018c03b00860ce47998347060200c446c8423013a016402882cf05a216c40298143009a2a4c130815501aa00ccb5c83a911421c6c015800902be5a7c1c083771f0635e407b8d531ae5010e018803b00863ccc02d834d00ae065413c8bdb013e05ca02dd2bb02e5015ea0d8172808700c41308051059e0b442d8805311b2002c5328423013a01640a1804d15260d04135833f0666266419a85c700c6035446c96b90752225c44e88ef008603740c34043839a1dac00580d502aa010c1c98033035607b428f853315a214dcbe184b109da07a40d2844d034205242a881330aae075c1c5837311ee2214035805706b5014e18d8c78809b2a4c06a83e7153e0034153912a8063014401c803305a20b3c001c0030062002a01dc40f1202104454b4039815a05d41cc8339009a096405996671916014474d81728067001c1cc801780a2005c2139422802f011402980070846065401c80170066083c213842908a600ec1798fcd273e478c947850b067201a40c9403b8076044453e403b9526065cbe14033800e005c0ca8a0707a2170c20d86351be60a642048053051216e496a83cf007206ac15d8a3100b6405416c823700ca0b140b98201031a00ec0f4803318ad016e02e836313d5005e003803900a6108c05f801700b601540af8009005601bc102838106fa316c00589a104920d145ca406f800205cc95d979300b25a7202dc0bf00a6034c02f805b199e02f466182450d1e51740748cc9021a4aec409827b1999016e0038423007224c456e89f1145e002c0ff842706720b5202ac059126237fa00bc6a901fe0a2a003c05b03be02bc11a81a303d6001c1b196d5002e0d1c0058ceb143e4d5200bc05b03d6077c00396d5015e44e411a81a32572599c11b801706022bac1a68ceb15064b1200bc05b03d6077c00396d506c602bc11a81a32cce065411b800b06420144675829b0e3a076402a400780a6016c0ef80af227208d40d192b92cce07ac11b805900a2001c3ea836105b2005c037828b23c60ce4005800315d62364532842700d21504be1406facce05ca034c00b01a6017c1798b0106fe18ac67b4017acce0d048f18054800f016c0f580af00a208dc0ef81952272005c16882350346599c02c8427000e2364564405b812a016c09a966700a60164028805d059e560403488d9084e001e80a800680d3016c04a823b03462b22032c5d505960d9202dc09500b60fc403f836480b7019404a9667026a016c56488d900c601a419c832f0336013a034c8d9032a06ac1a680ed033a0da41b281270e3a095c352817280cb025409a81ab068a0cfc0fc800b00ca4d541d88cff058901961a2833f00b6014c5ed8b4503f2025409a94292cce06540d595ff0baa0d9410183bb07a601ba02ec2cb00a1016e1da8347015a002c1a58341257602fc0d5805b00a233fc01682cb053e111c23595ff14ca1bdc12a805f05e601745d98bb1268e2ee202ec0d300f2046c67882831bdd016e1a3800b068200b41b280ed08d50156145817280a7016405c404781a633dc0e28cf0807702fc95d966708460e64107803b06021204bc9818f031a09b201dd2bb013e017c005803b00f2114c2848cd9199e20d4671403b814e046c5278104805f0dbcb74800a805315c41c440258ae2169c25294228043307c04f8c16803b044c00e805b004201540e98141004a016404d81bf0fd61524bcd840711ee23e406f8885250e15e4a0180ef0eea0dd49c0835b017e0a1c0dd4025813e037c0b681410fc6007402d8381004201542a5944312aa249495d8ed100b900860a0802108a603ac95d805d01ae5c0415740218042037c02c847d00ba007402d81bf0136050417580d68043044c00e805b0136101c0a0401d803a002c0a080d70042037c029979300ba18a4006857d011603bc1b781128043011c01280d7013600740058141124624fc010805d0dfe13ec314874d0f8a00a2010c929118623fc01d8221004a035c0a0809b0fd60164017859b0a8a151c02a81e1004202649bd80eb01f20ffc06c80a8805f00ec10e802501ae026c276859709de))) (q (ReplayFast.packedGroup 6 0x6c8fd8dcb000d0026022800b04aa0034009801525760d2c00580090eca1d6c0018005031a00040b88abf02b237ec24c844109c5005600580130606095412e8051001e063c0028f75000644ec7f5905522a20eac13e889b21ba03441649102801b011400b800d068e0d14007801181a602f46668bab1aa607141e3400d8016003402280030506004c53284ad001100360018005010212b4000c003000a000418783031f5d002600183110031000e004800300221ba4256800b008a003408382cf00a50046001800b008a004400e800500290076196810705a2285a008c0450006002c1958012801b004c187800c80070024211830100120114002805100b20c6418d834506720d1c8e981af002e004c12f8849111e00446e5928f05a20b3c00184cb069e0e0c1c2801d0936123c74b861502562a9c37989d300c500460d7800523a6005c12f8013001a0044177884903f63afa00ec0a504b61e6403b4009808a002400bc0590062001453e400980a20014004800b0026005c00e91dd142e0b4479e401d80160c3c195803b0019005e004800b00260c3c188805900a20aec002832d068200747e8801b001a043c007836d015a04a432382ef069e033c1494013800a00fa006c0050025002602c96b900a20aec002830106360c6407e884523f60ce41a3800f001a372c16782d10006005cb5d8007800a001c1418008803b0b2c62e401b803609f4155401b800a0e82009c01305063cda006c00513aa03f4424888f122200dcb568fd10022043c1c2834f29d25aec0bb87032d5e397a003cf9d20163b0c7eb4005a6c2001c18082550392070c1a5804b000a01840c78a64800b4d8419f81c30392001c00287928013469c004906c800f007c9b040058d7e10840229361000e009c028834b008a063c106800d28360012003d361000e0d2c0c79361067e0d140e1804511ea019c0174013a11609f47dd401180265ab2007c00f2a26001c0c68007001e0044069809f020a2edc67b82490fc61ecc2298cd6802318bcbc9936100b240b400d902f0022003c04f8007067200043cc81b2803718bc008830126c25e4c0038059063e0c6c81680011f763fac2f28041024a097c425881d00823c9c0ad850103fe098c8124011a6c2003c2c997930016016400e8001003600443178501205a4094011902f093a00843ce902a80470c44000402180b240b400584a5094212747dd90092056053c0a885590759004600e800f013e001c67b93610002002c1bf8373002218b40db802902450046005837f00b24d84bc98007205a1e74008902a803700749b08001001e016400585932f2607a4816801b00421e641bf8373205e2e840128be8803707a400e93610002002c007809f2f26006c03986ff06fe0dcc8178091004a04e200dd793001e4d8400e81e9013e001c5dc80230ada40aa007c00f003600b400380d300be09dc175802b02022eca006c00d0d360d1410c800b14ca0184195402d8036003c003802d00be091c17580d2805b006c003805f000e003c317834500165e4c006837f19e25e4c006800b06e2016400380b9197d00ae069805f04ee0bac08a401b801e006c015816b02ba01443179793005a0cfc7dd8173068a03fc006800b1f5a0c147f5402d82d6057431781d5068a002c19f8034805705ac0ae800701a60cfc04380fb022a040ca1e801f868a002a00ec0870112007200dd361001e18bc02c9793000e0d54028818d205a40940b9857b01fe1aa4006902b27f60e2400f879d00660a5400d828d02c6263c38c84a501b20374145802f082226f41328210801f014401584ed00b25e4c003835501a6063c6708cef020a064404382fd0eae335c07f82d3005a017c003818f2f2600341a2800f00160dfc67b402d82d60d142708a65001500ae028800701a6001c01e862d000e33bc08287eb2d3656f401680870f661f1c47d88f711fa0ecc1388cd7115a23844088925240e073c07183ed00565a841f78ce90bc620b40c2403d99de093408240339772011c08d402d810e51ea015c087021500264a49116800f014401580070e860164bc9862f005a00cc00483f708460132019c007005618bc01687432f26003402c8033056a38fa019c02b000e1d0cbc9862f0846076a017c00b00663eb4532402d800e1d0cbc9805902ae4d840e181d507ee0cfc0058033006900ae01580070c5600b40af809f02e61aa40188de70e865e4c02c857927d6032c1fb402d84aa002c0ab80428013002419f80090d360b3416580070e8619b41a281c7041611bc005935514ca16c40b784a101ea18ac015401b81ca0a52004c0070e860164018800907ee006c04f811f005a002c1be8296805b0164004869b0059006e165869b00b2002400387430a3a006c016c339102d006e0188c5f0699002621180b105961a6c12182cd000e1d0c0188033000600f415181a70fa6002419c94a32a1e027c02740098b62001c3a1834d02de0154021871b02bd001e00386870035001e00d8009000e00bc2118059005a00e4019804d0ee604740b28485000500be003801b00b22a5c0178057009100be00480590502006c0038a97005a0fdc1f3802f00af0d041a387650ebe01440e5800b09464d52024c0590502006c004804907ce016a003c00900b2015c02e80070502267c1f28048800f017402b801b053e) (q (ReplayFast.packedGroup 1 0x40058347068a0c8400788d9002e0042000c00326aa000446c828314c9001602882bb001a00241a3800f008a0c040028f752d72005c12f96bb108a) (ReplayFast.packedGroup 0 0x16400180050072)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42035 : (runProg 6 (evenMask 217) (s42035,get4 s42035 0) p42035).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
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
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 44] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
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
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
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
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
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
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h20 h82 h84 h86 h88 h92 h96 h100 h102 h104 h106
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u28 := (R u92 Z1394 92)
  have u32 := (R u96 Z1606 96)
  have u94 := (R u96 (R u92 (R u88 Z1643 88) 92) 96)
  have u80 := (R u96 (R u92 (R u88 Z1649 88) 92) 96)
  have u128 := (R u96 (R u92 (R u88 Z1650 88) 92) 96)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s42035 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3372,(R Z6838 u94 94),(R u1 Z3 1)⟩,⟨Z691,(R Z4258 u86 86),Z691,Z691⟩,⟨(R u102 Z1900 102),Z5035,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u49 Z2597 49),Z5967,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u20 Z155 20),Z3578,Z7036,(R u20 Z155 20)⟩,⟨(R u20 Z980 20),Z4416,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2121,Z5185,Z2121,Z2121⟩,⟨(R u102 Z2791 102),Z6136,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨Z349,Z3763,Z7419,Z349⟩,⟨Z1288,Z4692,Z1288,Z1288⟩,⟨Z2262,Z5430,Z2262,Z2262⟩,⟨(R Z2986 u42 42),(R Z6519 u94 94),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u15 Z518 15),Z4000,(R Z7727 u94 94),(R u15 Z518 15)⟩,⟨Z1520,Z4894,Z1520,Z1520⟩,⟨Z2401,Z5701,Z2401,Z2401⟩,⟨(R u127 Z3163 127),Z6695,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3432,Z6870,(R u65 Z26 65)⟩,⟨(R u15 Z728 15),(R Z4298 u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z5073 u86 86),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u20 Z2657 20),Z6008,(R u20 Z2657 20),(R u20 Z2657 20)⟩⟩,⟨⟨(R u1 Z200 1),Z3641,(R Z7118 u94 94),(R u1 Z200 1)⟩,⟨(R Z1072 u86 86),Z4464,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u106 Z2176 106),(R (R Z5330 u86 86) u100 100),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u127 Z2846 127),Z6255,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3827,Z7478,(R u104 (R u88 Z398 88) 104)⟩,⟨(R (R Z1339 u82 82) u94 94),Z4733,(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2300,Z5515,Z2300,Z2300⟩,⟨Z3018,Z6555,Z3018,Z3018⟩⟩,⟨⟨Z567,(R Z4058 u86 86),Z7762,Z567⟩,⟨(R u113 (R u65 Z1705 65) 113),Z4919,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2478 u40 40),(R Z5780 u100 100),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3199,Z6723,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3465,Z6922,(R u18 (R u1 Z43 1) 18)⟩,⟨(R (R (R u79 Z757 79) u80 80) u95 95),(R Z4330 u100 100),(R (R (R u79 Z757 79) u80 80) u95 95),(R (R (R u79 Z757 79) u80 80) u95 95)⟩,⟨(R u104 Z2004 104),Z5107,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R (R Z2699 u84 84) u100 100),Z6051,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩⟩,⟨⟨Z249,Z3684,Z7144,Z249⟩,⟨(R Z1150 u24 24),Z4508,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2193,(R Z5360 u86 86),Z2193,Z2193⟩,⟨(R u88 Z2889 88),Z6300,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u65 Z452 65),Z3861,Z7602,(R u65 Z452 65)⟩,⟨(R u96 (R u92 Z1427 92) 96),Z4763,(R u96 (R u92 Z1427 92) 96),(R u96 (R u92 Z1427 92) 96)⟩,⟨Z2345,Z5563,Z2345,Z2345⟩,⟨Z3068,Z6592,Z3068,Z3068⟩⟩,⟨⟨(R u92 Z601 92),Z4108,Z7837,(R u92 Z601 92)⟩,⟨Z1787,Z4962,Z1787,Z1787⟩,⟨(R u113 Z2529 113),Z5835,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3234 63),Z6764,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3538,(R Z6988 u94 94),(R u1 Z103 1)⟩,⟨Z917,Z4370,Z917,Z917⟩,⟨(R u104 (R u102 Z2071 102) 104),(R Z5153 u100 100),(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u113 Z2745 113),Z6091,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z300,Z3733,(R Z7343 u94 94),Z300⟩,⟨(R u96 (R u88 Z1228 88) 96),Z4628,(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨Z2231,(R Z5406 u86 86),Z2231,Z2231⟩,⟨Z2935,Z6420,Z2935,Z2935⟩⟩,⟨⟨(R u106 Z489 106),Z3883,(R Z7695 u94 94),(R u106 Z489 106)⟩,⟨Z1492,(R Z4816 u100 100),Z1492,Z1492⟩,⟨(R u106 (R u102 Z2379 102) 106),Z5586,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨Z3111,Z6656,Z3111,Z3111⟩⟩,⟨⟨(R u79 Z648 79),Z4144,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1828,(R Z4992 u100 100),Z1828,Z1828⟩,⟨(R u49 Z2546 49),Z5870,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3265 63),(R Z6807 u94 94),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3380,Z6845,(R u1 Z8 1)⟩,⟨Z695,(R Z4264 u86 86),Z695,Z695⟩,⟨Z1923,Z5045,Z1923,Z1923⟩,⟨(R u113 Z2622 113),Z5979,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u20 Z161 20),Z3593,Z7063,(R u20 Z161 20)⟩,⟨Z1025,Z4422,Z1025,Z1025⟩,⟨(R u106 Z2164 106),Z5190,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z2806,Z6148,Z2806,Z2806⟩⟩,⟨⟨(R Z375 u40 40),Z3773,(R Z7435 u94 94),(R Z375 u40 40)⟩,⟨(R u18 Z1296 18),Z4704,(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨(R u106 Z2269 106),(R Z5470 u100 100),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R Z2991 u42 42),(R Z6527 u94 94),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4012 u100 100),(R Z7731 u94 94),(R u15 Z531 15)⟩,⟨(R Z1526 u32 32),Z4903,(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5762 u100 100),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3175,Z6703,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3437,Z6877,(R u65 Z30 65)⟩,⟨(R u15 Z732 15),(R Z4304 u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R (R Z5078 u86 86) u100 100),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨Z2664,Z6019,Z2664,Z2664⟩⟩,⟨⟨(R u1 Z212 1),Z3647,(R Z7123 u94 94),(R u1 Z212 1)⟩,⟨(R u18 Z1082 18),(R Z4476 u100 100),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨(R u106 Z2180 106),(R Z5336 u86 86),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u127 Z2852 127),Z6264,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z421 1),Z3831,Z7485,(R u1 Z421 1)⟩,⟨(R Z1364 u28 28),Z4739,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2313,(R Z5522 u100 100),Z2313,Z2313⟩,⟨(R u63 Z3031 63),Z6563,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z580,Z4066,Z7767,Z580⟩,⟨(R Z1735 u38 38),(R Z4939 u86 86),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2509 49),(R Z5784 u100 100),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3203,Z6728,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3493,(R Z6935 u94 94),(R u65 Z63 65)⟩,⟨(R u15 Z763 15),Z4346,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 Z2010 104),Z5112,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u49 Z2712 49),Z6063,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨Z268,Z3699,Z7167,Z268⟩,⟨(R u88 Z1156 88),(R Z4560 u100 100),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2204,(R (R Z5378 u86 86) u100 100),Z2204,Z2204⟩,⟨(R u88 Z2898 88),Z6320,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨Z462,Z3866,Z7624,Z462⟩,⟨(R u92 Z1436 92),(R Z4786 u86 86),(R u92 Z1436 92),(R u92 Z1436 92)⟩,⟨Z2352,Z5574,Z2352,Z2352⟩,⟨Z3085,Z6600,Z3085,Z3085⟩⟩,⟨⟨(R u92 Z611 92),Z4116,Z7846,(R u92 Z611 92)⟩,⟨Z1808,Z4971,Z1808,Z1808⟩,⟨(R u113 Z2533 113),Z5857,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3239 63),Z6770,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3543,Z6992,(R u65 Z116 65)⟩,⟨(R u20 Z926 20),(R Z4382 u100 100),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z2083,Z5166,Z2083,Z2083⟩,⟨Z2764,Z6099,Z2764,Z2764⟩⟩,⟨⟨(R u15 Z309 15),Z3741,(R Z7351 u94 94),(R u15 Z309 15)⟩,⟨Z1241,Z4640,Z1241,Z1241⟩,⟨Z2240,(R Z5410 u86 86),Z2240,Z2240⟩,⟨(R u113 Z2947 113),Z6439,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z497,Z3915,(R Z7702 u94 94),Z497⟩,⟨(R (R Z1496 u94 94) u95 95),Z4822,(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u102 Z2383 102),(R Z5616 u100 100),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R Z3118 u128 128),Z6664,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u79 Z659 79),Z4168,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1838,Z5000,Z1838,Z1838⟩,⟨(R u49 (R u18 Z2550 18) 49),Z5882,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨(R u63 Z3270 63),Z6814,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3395,Z6850,(R (R u1 Z18 1) u17 17)⟩,⟨Z715,(R (R Z4275 u86 86) u100 100),Z715,Z715⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5049,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u113 Z2633 113),(R Z5988 u94 94),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3604,Z7078,(R Z188 u84 84)⟩,⟨Z1038,Z4440,Z1038,Z1038⟩,⟨(R u106 Z2168 106),(R (R Z5317 u86 86) u100 100),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u63 Z2815 63),Z6159,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3808,(R Z7442 u94 94),(R (R Z379 u24 24) u40 40)⟩,⟨(R u18 Z1306 18),Z4716,(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2275,Z5485,Z2275,Z2275⟩,⟨(R u106 Z3003 106),Z6535,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u79 Z545 79),Z4036,Z7736,(R u79 Z545 79)⟩,⟨Z1659,Z4908,Z1659,Z1659⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5766 u100 100),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3188,Z6711,Z3188,Z3188⟩⟩⟩,⟨⟨⟨Z35,Z3454,Z6883,Z35⟩,⟨(R u15 Z739 15),(R Z4310 u86 86),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u102 Z1970 102),(R Z5084 u86 86),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2668,Z6027,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z226 65),Z3661,(R Z7127 u94 94),(R u65 Z226 65)⟩,⟨Z1086,Z4492,Z1086,Z1086⟩,⟨(R u106 Z2184 106),(R (R Z5342 u86 86) u100 100),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z2870,Z6276,Z2870,Z2870⟩⟩,⟨⟨(R u65 Z434 65),Z3845,(R Z7584 u94 94),(R u65 Z434 65)⟩,⟨(R u92 Z1371 92),Z4746,(R u92 Z1371 92),(R u92 Z1371 92)⟩,⟨Z2327,(R Z5545 u100 100),Z2327,Z2327⟩,⟨(R u127 Z3049 127),Z6571,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z589 u28 28),Z4074,Z7788,(R Z589 u28 28)⟩,⟨(R u106 (R u102 Z1756 102) 106),(R Z4947 u86 86),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u49 Z2515 49),(R Z5788 u100 100),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3220,(R Z6737 u94 94),Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3510,Z6944,(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4354,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2029,(R Z5128 u100 100),Z2029,Z2029⟩,⟨(R u113 Z2727 113),Z6071,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R Z272 u38 38),Z3716,Z7172,(R Z272 u38 38)⟩,⟨(R u88 Z1162 88),(R Z4574 u100 100),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2214,(R Z5391 u86 86),Z2214,Z2214⟩,⟨(R u49 Z2917 49),Z6340,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z473,Z3875,Z7630,Z473⟩,⟨Z1452,(R Z4794 u86 86),Z1452,Z1452⟩,⟨(R (R Z2370 u38 38) u42 42),Z5578,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R Z3094 u28 28),Z6612,(R Z3094 u28 28),(R Z3094 u28 28)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4128 u86 86),Z7852,(R u15 Z621 15)⟩,⟨(R Z1814 u100 100),Z4976,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2537 113),Z5862,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3247 63),Z6777,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3560,Z7004,(R u65 Z127 65)⟩,⟨Z963,Z4400,Z963,Z963⟩,⟨(R Z2105 u42 42),Z5171,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R Z2776 u38 38),Z6112,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u79 Z328 79),Z3747,Z7367,(R u79 Z328 79)⟩,⟨(R Z1259 u17 17),Z4675,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2248,(R Z5414 u86 86),Z2248,Z2248⟩,⟨(R u113 Z2956 113),Z6448,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z502,Z3980,(R Z7711 u94 94),Z502⟩,⟨Z1506,(R Z4828 u100 100),Z1506,Z1506⟩,⟨(R u106 Z2387 106),Z5650,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u63 Z3128 63),Z6676,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z678,Z4178,Z678,Z678⟩,⟨Z1885,(R Z5017 u100 100),Z1885,Z1885⟩,⟨(R u113 Z2570 113),Z5918,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3320,(R Z6829 u94 94),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3415,Z6854,(R u65 Z22 65)⟩,⟨(R (R Z721 u80 80) u94 94),(R Z4290 u86 86),(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,⟨(R u102 Z1958 102),Z5053,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z2645,Z5996,Z2645,Z2645⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3633,Z7098,(R (R Z192 u84 84) u100 100)⟩,⟨Z1063,Z4454,Z1063,Z1063⟩,⟨(R u106 Z2172 106),(R Z5324 u86 86),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z2834 127),Z6168,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3816,Z7451,(R u104 (R u88 Z389 88) 104)⟩,⟨(R u92 Z1317 92),Z4724,(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨(R u106 Z2284 106),Z5503,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u106 Z3008 106),Z6547,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u79 Z556 79),Z4046,Z7740,(R u79 Z556 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z4915,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2470,(R Z5776 u100 100),Z2470,Z2470⟩,⟨Z3195,Z6716,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3460,Z6899,(R u1 Z39 1)⟩,⟨(R u79 Z750 79),Z4318,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1990,Z5096,Z1990,Z1990⟩,⟨(R Z2695 u84 84),Z6039,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R u65 Z238 65),Z3668,Z7134,(R u65 Z238 65)⟩,⟨Z1096,Z4500,Z1096,Z1096⟩,⟨(R u106 Z2188 106),(R Z5350 u86 86),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6287,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z446 65),Z3854,Z7588,(R u65 Z446 65)⟩,⟨(R u96 (R u92 Z1421 92) 96),Z4750,(R u96 (R u92 Z1421 92) 96),(R u96 (R u92 Z1421 92) 96)⟩,⟨Z2341,(R Z5549 u100 100),Z2341,Z2341⟩,⟨(R u127 Z3057 127),Z6583,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u92 Z594 92),Z4092,Z7795,(R u92 Z594 92)⟩,⟨Z1782,(R Z4951 u86 86),Z1782,Z1782⟩,⟨(R u113 Z2525 113),Z5828,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R (R Z3227 u94 94) u128 128),Z6744,(R (R Z3227 u94 94) u128 128),(R (R Z3227 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3521,(R Z6982 u94 94),(R u1 Z91 1)⟩,⟨(R u20 (R u18 Z877 18) 20),Z4362,(R u20 (R u18 Z877 18) 20),(R u20 (R u18 Z877 18) 20)⟩,⟨(R u104 Z2064 104),Z5137,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u113 Z2738 113),Z6083,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u102 Z282 102),Z3724,(R Z7321 u94 94),(R u102 Z282 102)⟩,⟨(R Z1181 u95 95),(R Z4582 u100 100),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2224,(R Z5396 u86 86),Z2224,Z2224⟩,⟨(R u49 Z2927 49),(R Z6408 u94 94),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z483 u42 42),Z3879,(R Z7691 u94 94),(R Z483 u42 42)⟩,⟨Z1470,(R Z4798 u86 86),Z1470,Z1470⟩,⟨(R (R Z2374 u38 38) u42 42),Z5582,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨Z3100,Z6623,Z3100,Z3100⟩⟩,⟨⟨(R u15 Z634 15),Z4136,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1821,(R Z4981 u100 100),Z1821,Z1821⟩,⟨(R u49 Z2542 49),Z5866,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3257 127),Z6784,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨Z139,Z3572,Z7029,Z139⟩,⟨(R Z967 u84 84),Z4408,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u106 Z2112 106),Z5181,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z2781,(R Z6128 u94 94),Z2781,Z2781⟩⟩,⟨⟨(R u79 Z341 79),Z3759,Z7395,(R u79 Z341 79)⟩,⟨Z1283,Z4684,Z1283,Z1283⟩,⟨Z2252,Z5418,Z2252,Z2252⟩,⟨Z2966,(R Z6500 u94 94),Z2966,Z2966⟩⟩,⟨⟨Z506,Z3992,(R Z7723 u94 94),Z506⟩,⟨Z1510,(R Z4866 u100 100),Z1510,Z1510⟩,⟨(R u106 (R u102 Z2391 102) 106),(R Z5670 u100 100),(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨(R u127 Z3152 127),Z6684,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z686,Z4186,Z686,Z686⟩,⟨(R Z1894 u38 38),Z5031,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2593 u82 82),Z5955,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3326,(R Z6834 u94 94),Z3326,Z3326⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3375,Z6839,(R u1 Z4 1)⟩,⟨Z692,(R Z4259 u86 86),Z692,Z692⟩,⟨(R u102 Z1901 102),Z5042,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u49 Z2598 49),Z5968,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u20 Z158 20),Z3579,Z7055,(R u20 Z158 20)⟩,⟨(R u20 (R u18 Z986 18) 20),Z4418,(R u20 (R u18 Z986 18) 20),(R u20 (R u18 Z986 18) 20)⟩,⟨Z2125,Z5187,Z2125,Z2125⟩,⟨(R u102 Z2793 102),Z6139,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨Z353,Z3764,Z7420,Z353⟩,⟨(R u18 Z1293 18),Z4694,(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨(R Z2263 u42 42),Z5439,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R Z2988 u42 42),(R Z6520 u94 94),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u15 Z519 15),Z4002,(R Z7728 u94 94),(R u15 Z519 15)⟩,⟨(R Z1521 u32 32),Z4897,(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5704,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3164 127),Z6696,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3433,Z6871,(R u65 Z27 65)⟩,⟨(R u15 Z729 15),(R Z4299 u86 86),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z5074 u86 86),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u20 Z2660 20),Z6011,(R u20 Z2660 20),(R u20 Z2660 20)⟩⟩,⟨⟨(R u1 Z201 1),Z3642,(R Z7119 u94 94),(R u1 Z201 1)⟩,⟨(R Z1074 u86 86),Z4466,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u106 Z2177 106),(R Z5332 u86 86),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u127 Z2847 127),Z6256,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z406,Z3828,Z7480,Z406⟩,⟨Z1341,(R Z4735 u86 86),Z1341,Z1341⟩,⟨Z2302,Z5517,Z2302,Z2302⟩,⟨(R u63 Z3023 63),Z6556,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z569,(R Z4060 u86 86),Z7763,Z569⟩,⟨Z1712,Z4920,Z1712,Z1712⟩,⟨(R Z2479 u40 40),(R Z5781 u100 100),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3200,Z6725,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3467,Z6927,(R u1 Z44 1)⟩,⟨(R u15 Z759 15),(R Z4332 u100 100),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u104 Z2006 104),Z5109,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2700,Z6052,Z2700,Z2700⟩⟩,⟨⟨Z255,Z3686,Z7163,Z255⟩,⟨(R Z1151 u24 24),Z4510,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2197,(R (R Z5374 u86 86) u100 100),Z2197,Z2197⟩,⟨(R u88 Z2892 88),(R Z6308 u94 94),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z455,Z3862,Z7604,Z455⟩,⟨(R u92 Z1430 92),Z4764,(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨Z2347,Z5564,Z2347,Z2347⟩,⟨Z3071,Z6595,Z3071,Z3071⟩⟩,⟨⟨(R u92 Z605 92),Z4110,Z7843,(R u92 Z605 92)⟩,⟨Z1788,Z4963,Z1788,Z1788⟩,⟨(R u113 Z2530 113),Z5853,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3235 63),Z6766,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3539,(R Z6989 u94 94),(R u1 Z104 1)⟩,⟨(R u20 Z922 20),Z4372,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u104 (R u102 Z2072 102) 104),(R Z5154 u100 100),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨Z2750,Z6092,Z2750,Z2750⟩⟩,⟨⟨(R u15 Z302 15),Z3735,(R Z7348 u94 94),(R u15 Z302 15)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z4632,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2236,(R Z5407 u86 86),Z2236,Z2236⟩,⟨(R u113 Z2940 113),Z6428,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z491,Z3885,(R Z7696 u94 94),Z491⟩,⟨Z1493,Z4818,Z1493,Z1493⟩,⟨(R u106 Z2380 106),(R Z5613 u100 100),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u92 Z3112 92),Z6659,(R u92 Z3112 92),(R u92 Z3112 92)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4150 u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1832,Z4994,Z1832,Z1832⟩,⟨(R u49 Z2547 49),Z5871,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3266 63),Z6808,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3392,Z6846,(R u1 Z9 1)⟩,⟨Z702,(R Z4266 u86 86),Z702,Z702⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5046,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u113 Z2623 113),Z5980,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z163,Z3595,Z7065,Z163⟩,⟨Z1031,Z4424,Z1031,Z1031⟩,⟨(R u106 Z2165 106),Z5191,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u63 Z2808 63),Z6152,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3774,(R Z7439 u94 94),(R (R Z376 u24 24) u40 40)⟩,⟨(R u18 Z1297 18),Z4708,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R u106 Z2271 106),(R Z5471 u100 100),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u106 Z2994 106),(R Z6528 u94 94),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u79 Z539 79),Z4020,(R Z7732 u94 94),(R u79 Z539 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z4905 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5763 u100 100),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3177,Z6704,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3439,Z6878,(R u65 Z31 65)⟩,⟨(R u15 Z734 15),(R Z4306 u86 86),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u102 Z1967 102),(R Z5080 u86 86),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u20 Z2665 20),Z6020,(R u20 Z2665 20),(R u20 Z2665 20)⟩⟩,⟨⟨(R u1 Z213 1),Z3652,(R Z7124 u94 94),(R u1 Z213 1)⟩,⟨(R u18 Z1083 18),Z4482,(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R u106 Z2181 106),(R Z5337 u86 86),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z2855,Z6271,Z2855,Z2855⟩⟩,⟨⟨(R u1 Z423 1),Z3832,Z7486,(R u1 Z423 1)⟩,⟨(R Z1366 u28 28),(R Z4741 u100 100),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2317,Z5530,Z2317,Z2317⟩,⟨(R u63 Z3036 63),Z6564,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R Z586 u28 28),Z4068,Z7768,(R Z586 u28 28)⟩,⟨(R Z1736 u42 42),(R (R Z4942 u86 86) u100 100),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2510 49),(R Z5785 u100 100),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3208,Z6729,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3495,Z6941,(R u65 Z65 65)⟩,⟨(R u15 Z765 15),Z4348,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u104 Z2013 104),Z5113,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u49 Z2717 49),Z6064,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R Z269 u38 38),Z3701,Z7168,(R Z269 u38 38)⟩,⟨(R u88 Z1158 88),(R Z4566 u100 100),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2210,(R (R Z5379 u86 86) u100 100),Z2210,Z2210⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6328,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨Z465,Z3868,Z7626,Z465⟩,⟨(R u96 (R u92 Z1439 92) 96),(R Z4787 u86 86),(R u96 (R u92 Z1439 92) 96),(R u96 (R u92 Z1439 92) 96)⟩,⟨Z2358,Z5575,Z2358,Z2358⟩,⟨Z3088,Z6607,Z3088,Z3088⟩⟩,⟨⟨(R Z613 u80 80),Z4119,Z7847,(R Z613 u80 80)⟩,⟨Z1809,Z4973,Z1809,Z1809⟩,⟨(R u113 Z2534 113),Z5858,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3241 63),Z6774,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3553,Z6996,(R u65 Z117 65)⟩,⟨Z960,(R Z4384 u100 100),Z960,Z960⟩,⟨Z2095,Z5167,Z2095,Z2095⟩,⟨Z2768,Z6100,Z2768,Z2768⟩⟩,⟨⟨(R u15 Z315 15),Z3742,(R Z7352 u94 94),(R u15 Z315 15)⟩,⟨Z1242,Z4644,Z1242,Z1242⟩,⟨Z2241,(R Z5411 u86 86),Z2241,Z2241⟩,⟨(R u113 Z2952 113),Z6440,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u106 Z498 106),Z3974,(R Z7704 u94 94),(R u106 Z498 106)⟩,⟨(R (R Z1497 u94 94) u95 95),Z4823,(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨Z2384,Z5628,Z2384,Z2384⟩,⟨Z3124,Z6667,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z660 79),Z4172,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1843 u40 40),(R Z5013 u100 100),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u49 (R u18 Z2551 18) 49),Z5890,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨(R u63 Z3272 63),Z6815,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3397,Z6851,(R u65 Z19 65)⟩,⟨(R (R Z718 u80 80) u94 94),(R (R Z4276 u86 86) u100 100),(R (R Z718 u80 80) u94 94),(R (R Z718 u80 80) u94 94)⟩,⟨(R u102 Z1955 102),Z5050,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u113 Z2634 113),Z5991,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R Z189 u100 100),Z3613,Z7080,(R Z189 u100 100)⟩,⟨(R Z1045 u17 17),Z4448,(R Z1045 u17 17),(R Z1045 u17 17)⟩,⟨(R u106 Z2169 106),(R Z5319 u86 86),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u63 Z2820 63),Z6160,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u88 Z382 88),Z3810,(R Z7443 u94 94),(R u88 Z382 88)⟩,⟨Z1307,Z4718,Z1307,Z1307⟩,⟨Z2278,Z5486,Z2278,Z2278⟩,⟨Z3004,Z6536,Z3004,Z3004⟩⟩,⟨⟨(R u79 Z550 79),Z4038,Z7737,(R u79 Z550 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z4909,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2454,(R Z5767 u100 100),Z2454,Z2454⟩,⟨Z3189,Z6712,Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3455,Z6886,(R u1 Z36 1)⟩,⟨(R u15 Z741 15),(R Z4312 u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u102 Z1975 102),(R Z5085 u86 86),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2678,Z6028,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z227 65),Z3663,Z7128,(R u65 Z227 65)⟩,⟨(R u18 Z1093 18),Z4494,(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨(R u106 Z2185 106),(R Z5346 u86 86),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R Z2880 u40 40),Z6280,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u65 Z437 65),Z3847,(R Z7585 u94 94),(R u65 Z437 65)⟩,⟨(R u92 Z1375 92),Z4747,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2331,(R Z5546 u100 100),Z2331,Z2331⟩,⟨(R u127 Z3050 127),Z6572,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z590 u28 28),Z4076,Z7790,(R Z590 u28 28)⟩,⟨Z1765,(R Z4948 u86 86),Z1765,Z1765⟩,⟨(R u49 Z2516 49),Z5823,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R Z3224 u128 128),Z6738,(R Z3224 u128 128),(R Z3224 u128 128)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3512,(R Z6960 u94 94),(R Z87 u82 82)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4356,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 (R u102 Z2058 102) 104),Z5134,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u113 Z2731 113),Z6072,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R Z273 u38 38),Z3719,(R Z7296 u94 94),(R Z273 u38 38)⟩,⟨(R u88 Z1165 88),(R Z4576 u100 100),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2217,(R Z5393 u86 86),Z2217,Z2217⟩,⟨(R u49 Z2920 49),Z6344,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z476,Z3876,Z7631,Z476⟩,⟨Z1456,(R Z4795 u86 86),Z1456,Z1456⟩,⟨(R Z2371 u42 42),Z5579,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R Z3095 u28 28),Z6615,(R Z3095 u28 28),(R Z3095 u28 28)⟩⟩,⟨⟨(R u15 Z622 15),Z4130,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1815 u100 100),Z4977,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2538 113),Z5863,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3253 127),Z6778,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3563,Z7006,(R u65 Z128 65)⟩,⟨(R Z964 u84 84),Z4402,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2107 u42 42),Z5178,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R Z2777 u38 38),Z6119,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u79 Z331 79),Z3749,Z7368,(R u79 Z331 79)⟩,⟨(R Z1260 u17 17),Z4676,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2249,(R Z5415 u86 86),Z2249,Z2249⟩,⟨(R u113 Z2958 113),(R Z6495 u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u106 Z503 106),(R Z3986 u86 86),(R Z7719 u94 94),(R u106 Z503 106)⟩,⟨Z1507,(R Z4839 u100 100),Z1507,Z1507⟩,⟨(R u102 Z2388 102),(R Z5664 u100 100),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 Z3138 63),Z6679,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z679,Z4180,Z679,Z679⟩,⟨Z1886,(R Z5018 u100 100),Z1886,Z1886⟩,⟨(R u113 Z2572 113),Z5930,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3323,(R Z6830 u94 94),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3417,Z6855,(R u65 Z23 65)⟩,⟨(R (R Z723 u80 80) u94 94),(R Z4292 u86 86),(R (R Z723 u80 80) u94 94),(R (R Z723 u80 80) u94 94)⟩,⟨(R u102 Z1959 102),Z5054,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2647,Z5999,Z2647,Z2647⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3635,Z7102,(R (R Z193 u84 84) u100 100)⟩,⟨Z1064,Z4456,Z1064,Z1064⟩,⟨(R u106 Z2173 106),(R Z5326 u86 86),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u127 Z2837 127),Z6236,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u88 Z391 88),Z3817,Z7458,(R u88 Z391 88)⟩,⟨(R u92 Z1318 92),Z4726,(R u92 Z1318 92),(R u92 Z1318 92)⟩,⟨Z2287,Z5504,Z2287,Z2287⟩,⟨(R u106 Z3010 106),Z6548,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u79 Z557 79),Z4048,Z7745,(R u79 Z557 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z4916,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2475 u40 40),(R Z5777 u100 100),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3196,(R Z6720 u94 94),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3462,Z6900,(R u1 Z40 1)⟩,⟨(R u79 Z751 79),Z4320,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1993,Z5102,Z1993,Z1993⟩,⟨(R (R Z2696 u84 84) u100 100),Z6040,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩⟩,⟨⟨(R u65 Z239 65),Z3670,Z7136,(R u65 Z239 65)⟩,⟨Z1129,Z4502,Z1129,Z1129⟩,⟨Z2189,(R Z5351 u86 86),Z2189,Z2189⟩,⟨(R (R Z2884 u24 24) u40 40),Z6288,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z447 65),Z3858,Z7594,(R u65 Z447 65)⟩,⟨(R u92 Z1423 92),(R Z4752 u86 86),(R u92 Z1423 92),(R u92 Z1423 92)⟩,⟨Z2342,(R Z5550 u100 100),Z2342,Z2342⟩,⟨(R u127 Z3061 127),Z6584,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z595,Z4098,Z7809,Z595⟩,⟨Z1783,Z4952,Z1783,Z1783⟩,⟨(R u113 Z2526 113),Z5831,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R (R Z3229 u94 94) u128 128),Z6745,(R (R Z3229 u94 94) u128 128),(R (R Z3229 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3524,(R Z6983 u94 94),(R u1 Z92 1)⟩,⟨(R u20 (R u18 Z878 18) 20),Z4364,(R u20 (R u18 Z878 18) 20),(R u20 (R u18 Z878 18) 20)⟩,⟨(R u104 Z2065 104),(R Z5149 u100 100),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u113 Z2739 113),Z6084,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u102 Z288 102),Z3725,Z7322,(R u102 Z288 102)⟩,⟨(R u96 (R u88 Z1216 88) 96),(R Z4584 u100 100),(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨Z2225,(R Z5403 u86 86),Z2225,Z2225⟩,⟨(R u49 Z2929 49),Z6411,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R Z484 u42 42),Z3880,(R Z7692 u94 94),(R Z484 u42 42)⟩,⟨Z1471,Z4799,Z1471,Z1471⟩,⟨(R u106 Z2375 106),Z5583,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u92 Z3101 92),Z6624,(R u92 Z3101 92),(R u92 Z3101 92)⟩⟩,⟨⟨(R u79 Z645 79),Z4138,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1822,Z4987,Z1822,Z1822⟩,⟨(R u49 Z2543 49),Z5867,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3258 127),Z6789,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨Z141,Z3574,Z7032,Z141⟩,⟨Z969,Z4410,Z969,Z969⟩,⟨(R u106 Z2113 106),Z5182,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u102 Z2782 102),Z6131,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u79 Z343 79),Z3760,Z7396,(R u79 Z343 79)⟩,⟨Z1285,Z4686,Z1285,Z1285⟩,⟨Z2259,(R Z5421 u100 100),Z2259,Z2259⟩,⟨Z2972,(R Z6504 u94 94),Z2972,Z2972⟩⟩,⟨⟨Z512,Z3994,(R Z7724 u94 94),Z512⟩,⟨Z1517,(R Z4867 u100 100),Z1517,Z1517⟩,⟨(R u106 (R u102 Z2392 102) 106),(R Z5671 u100 100),(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨(R u127 Z3153 127),Z6687,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z688,Z4188,Z688,Z688⟩,⟨(R Z1896 u38 38),Z5032,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2594,Z5956,Z2594,Z2594⟩,⟨Z3327,(R Z6835 u94 94),Z3327,Z3327⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3376,Z6843,(R u1 Z5 1)⟩,⟨Z693,(R Z4260 u86 86),Z693,Z693⟩,⟨(R u102 Z1905 102),Z5043,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u49 Z2610 49),Z5971,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z159,Z3589,(R Z7057 u94 94),Z159⟩,⟨(R (R (R u20 Z995 20) u24 24) u28 28),Z4419,(R (R (R u20 Z995 20) u24 24) u28 28),(R (R (R u20 Z995 20) u24 24) u28 28)⟩,⟨Z2135,Z5188,Z2135,Z2135⟩,⟨(R u102 Z2796 102),Z6140,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨Z364,Z3765,Z7422,Z364⟩,⟨Z1294,Z4696,Z1294,Z1294⟩,⟨(R Z2264 u42 42),(R Z5465 u100 100),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R Z2989 u42 42),(R Z6521 u94 94),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u15 Z525 15),Z4004,(R Z7729 u94 94),(R u15 Z525 15)⟩,⟨(R Z1522 u32 32),Z4898,(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5705,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3165 127),Z6699,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3434,Z6875,(R u65 Z28 65)⟩,⟨(R u15 Z730 15),(R Z4300 u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R Z5075 u86 86),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨Z2661,Z6012,Z2661,Z2661⟩⟩,⟨⟨(R u1 Z206 1),Z3644,(R Z7120 u94 94),(R u1 Z206 1)⟩,⟨Z1075,Z4468,Z1075,Z1075⟩,⟨(R u106 Z2178 106),(R Z5334 u86 86),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u127 Z2849 127),Z6260,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z414 1),Z3829,Z7481,(R u1 Z414 1)⟩,⟨Z1355,Z4737,Z1355,Z1355⟩,⟨Z2303,Z5519,Z2303,Z2303⟩,⟨(R u63 Z3024 63),Z6559,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z576,Z4062,Z7764,Z576⟩,⟨(R (R Z1733 u38 38) u42 42),(R Z4937 u86 86),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u104 Z2491 104),(R Z5782 u100 100),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3201,Z6726,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3488,Z6929,(R u18 (R u1 Z45 1) 18)⟩,⟨(R u15 Z760 15),Z4338,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 Z2007 104),Z5110,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u49 Z2706 49),(R Z6059 u94 94),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z258,Z3688,Z7164,Z258⟩,⟨(R Z1153 u24 24),Z4512,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2198,(R (R Z5376 u86 86) u100 100),Z2198,Z2198⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6312,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨Z459,Z3863,Z7611,Z459⟩,⟨(R u96 (R u92 Z1432 92) 96),Z4767,(R u96 (R u92 Z1432 92) 96),(R u96 (R u92 Z1432 92) 96)⟩,⟨Z2348,Z5565,Z2348,Z2348⟩,⟨Z3073,Z6596,Z3073,Z3073⟩⟩,⟨⟨Z606,Z4112,Z7844,Z606⟩,⟨Z1789,Z4964,Z1789,Z1789⟩,⟨(R u113 Z2531 113),Z5855,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3237 63),(R Z6768 u94 94),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨Z113,Z3540,(R Z6990 u94 94),Z113⟩,⟨(R u20 Z924 20),Z4374,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u104 Z2076 104),(R Z5155 u100 100),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2753,Z6095,Z2753,Z2753⟩⟩,⟨⟨(R u15 Z305 15),Z3737,(R Z7349 u94 94),(R u15 Z305 15)⟩,⟨Z1235,Z4636,Z1235,Z1235⟩,⟨Z2237,(R Z5408 u86 86),Z2237,Z2237⟩,⟨(R u113 Z2943 113),Z6432,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u106 Z492 106),Z3886,(R Z7700 u94 94),(R u106 Z492 106)⟩,⟨(R (R Z1494 u94 94) u95 95),Z4820,(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R u106 Z2381 106),(R Z5614 u100 100),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u92 Z3113 92),Z6660,(R u92 Z3113 92),(R u92 Z3113 92)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4152 u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1833,Z4996,Z1833,Z1833⟩,⟨(R u49 (R u18 Z2548 18) 49),Z5872,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨(R u63 Z3267 63),Z6809,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3393,Z6847,(R u1 Z12 1)⟩,⟨Z704,(R Z4268 u86 86),Z704,Z704⟩,⟨(R u104 (R u102 Z1952 102) 104),Z5047,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u113 Z2624 113),(R Z5985 u94 94),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z172,Z3596,Z7067,Z172⟩,⟨Z1032,(R Z4430 u100 100),Z1032,Z1032⟩,⟨(R u106 Z2166 106),Z5192,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u63 Z2811 63),Z6155,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3794,(R Z7440 u94 94),(R (R Z377 u24 24) u40 40)⟩,⟨Z1298,Z4712,Z1298,Z1298⟩,⟨(R u106 Z2272 106),(R Z5472 u100 100),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u106 Z2997 106),(R Z6531 u94 94),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u79 Z543 79),Z4028,Z7733,(R u79 Z543 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z4906,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5764 u100 100),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3182,Z6707,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3451,Z6881,(R u65 Z32 65)⟩,⟨(R u15 Z735 15),(R Z4307 u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u102 Z1968 102),(R Z5082 u86 86),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u20 Z2666 20),Z6023,(R u20 Z2666 20),(R u20 Z2666 20)⟩⟩,⟨⟨(R u65 Z221 65),Z3654,(R Z7125 u94 94),(R u65 Z221 65)⟩,⟨Z1084,Z4484,Z1084,Z1084⟩,⟨(R u106 Z2182 106),(R Z5338 u86 86),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z2859,Z6272,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z424 1),Z3841,(R Z7578 u94 94),(R u1 Z424 1)⟩,⟨(R u92 Z1369 92),Z4743,(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨Z2318,Z5531,Z2318,Z2318⟩,⟨(R u63 Z3037 63),Z6567,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z587,Z4070,Z7773,Z587⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z4944 u86 86),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u49 Z2511 49),(R Z5786 u100 100),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3209,Z6732,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3496,Z6942,(R u65 Z66 65)⟩,⟨(R u15 Z767 15),Z4350,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2015,Z5114,Z2015,Z2015⟩,⟨(R u49 Z2719 49),Z6067,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z270 u38 38),Z3703,Z7170,(R Z270 u38 38)⟩,⟨(R u88 Z1159 88),(R Z4568 u100 100),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2211,(R (R Z5380 u86 86) u100 100),Z2211,Z2211⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6332,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨Z470,Z3873,Z7627,Z470⟩,⟨(R u92 (R Z1444 u84 84) 92),(R (R Z4789 u86 86) u100 100),(R u92 (R Z1444 u84 84) 92),(R u92 (R Z1444 u84 84) 92)⟩,⟨Z2364,Z5576,Z2364,Z2364⟩,⟨Z3092,Z6608,Z3092,Z3092⟩⟩,⟨⟨Z618,Z4120,Z7849,Z618⟩,⟨(R Z1812 u100 100),Z4974,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2535 113),Z5859,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3244 63),Z6775,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3557,Z6998,(R u65 Z118 65)⟩,⟨Z961,Z4392,Z961,Z961⟩,⟨Z2096,Z5168,Z2096,Z2096⟩,⟨(R Z2774 u38 38),Z6107,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u15 Z318 15),Z3745,Z7353,(R u15 Z318 15)⟩,⟨Z1247,Z4646,Z1247,Z1247⟩,⟨Z2242,(R Z5412 u86 86),Z2242,Z2242⟩,⟨(R u113 Z2953 113),Z6443,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u106 Z500 106),Z3976,(R Z7708 u94 94),(R u106 Z500 106)⟩,⟨(R Z1499 u95 95),Z4824,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u106 (R u102 Z2385 102) 106),Z5643,(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨(R u63 Z3125 63),Z6668,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z669,Z4174,Z669,Z669⟩,⟨(R Z1844 u40 40),(R Z5015 u100 100),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u113 Z2568 113),(R Z5910 u94 94),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3317,Z6816,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3399,Z6852,(R u65 Z20 65)⟩,⟨(R Z719 u80 80),(R Z4282 u86 86),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u102 Z1956 102),Z5051,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u113 Z2635 113),Z5992,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3620,Z7081,(R (R Z190 u84 84) u100 100)⟩,⟨(R Z1046 u17 17),Z4450,(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R u106 Z2170 106),(R Z5321 u86 86),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u63 Z2824 63),Z6163,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u88 Z385 88),Z3813,Z7444,(R u88 Z385 88)⟩,⟨(R u18 Z1308 18),Z4719,(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨(R u106 Z2280 106),Z5495,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u106 Z3005 106),Z6539,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u79 Z551 79),Z4040,Z7738,(R u79 Z551 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z4911 u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2466,(R Z5774 u100 100),Z2466,Z2466⟩,⟨Z3191,Z6713,Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3456,(R Z6890 u94 94),(R u1 Z37 1)⟩,⟨(R u79 Z747 79),Z4314,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1977,(R Z5086 u86 86),Z1977,Z1977⟩,⟨Z2684,Z6031,Z2684,Z2684⟩⟩,⟨⟨(R u65 Z232 65),Z3665,Z7132,(R u65 Z232 65)⟩,⟨(R u18 Z1094 18),Z4496,(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨(R u106 Z2186 106),(R Z5348 u86 86),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R Z2881 u24 24),Z6283,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u65 Z440 65),Z3848,(R Z7586 u94 94),(R u65 Z440 65)⟩,⟨(R u92 Z1376 92),Z4748,(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨Z2339,(R Z5547 u100 100),Z2339,Z2339⟩,⟨(R u127 Z3051 127),Z6579,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z591 u28 28),(R Z4082 u100 100),Z7791,(R Z591 u28 28)⟩,⟨Z1770,(R Z4949 u86 86),Z1770,Z1770⟩,⟨(R u49 Z2518 49),Z5824,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R (R Z3225 u94 94) u128 128),Z6739,(R (R Z3225 u94 94) u128 128),(R (R Z3225 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨Z88,Z3515,Z6968,Z88⟩,⟨(R u20 (R u18 Z875 18) 20),Z4358,(R u20 (R u18 Z875 18) 20),(R u20 (R u18 Z875 18) 20)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z5135,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u113 Z2732 113),Z6079,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z275,Z3721,Z7304,Z275⟩,⟨Z1167,(R Z4579 u100 100),Z1167,Z1167⟩,⟨Z2218,(R Z5394 u86 86),Z2218,Z2218⟩,⟨(R u49 Z2921 49),Z6347,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z481 u42 42),Z3877,Z7632,(R Z481 u42 42)⟩,⟨Z1465,(R Z4796 u86 86),Z1465,Z1465⟩,⟨(R Z2372 u38 38),Z5580,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R Z3096 u28 28),Z6619,(R Z3096 u28 28),(R Z3096 u28 28)⟩⟩,⟨⟨(R u15 Z630 15),Z4132,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1817,Z4978,Z1817,Z1817⟩,⟨(R u113 Z2539 113),Z5864,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3254 127),(R Z6782 u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3564,Z7027,(R u65 Z129 65)⟩,⟨(R Z965 u84 84),Z4404,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z2108 u42 42),Z5179,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R Z2778 u38 38),Z6120,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u79 Z335 79),Z3756,Z7389,(R u79 Z335 79)⟩,⟨Z1262,Z4678,Z1262,Z1262⟩,⟨Z2250,(R Z5416 u86 86),Z2250,Z2250⟩,⟨Z2961,(R Z6496 u94 94),Z2961,Z2961⟩⟩,⟨⟨(R u106 Z504 106),(R Z3988 u86 86),(R Z7720 u94 94),(R u106 Z504 106)⟩,⟨Z1508,(R Z4864 u100 100),Z1508,Z1508⟩,⟨(R u102 Z2389 102),(R Z5668 u100 100),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3140 63),Z6680,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z682,Z4182,Z682,Z682⟩,⟨(R Z1892 u38 38),(R Z5019 u100 100),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2573 113),Z5934,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3324,(R Z6831 u94 94),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3418,Z6859,(R u65 Z24 65)⟩,⟨(R u15 Z726 15),(R Z4294 u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u102 Z1960 102),Z5055,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u20 Z2654 20),Z6000,(R u20 Z2654 20),(R u20 Z2654 20)⟩⟩,⟨⟨Z194,Z3637,Z7104,Z194⟩,⟨(R Z1070 u86 86),Z4458,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u106 Z2174 106),(R Z5327 u86 86),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u127 Z2840 127),Z6244,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u104 Z392 104),Z3823,Z7459,(R u104 Z392 104)⟩,⟨Z1324,Z4728,Z1324,Z1324⟩,⟨(R Z2293 u100 100),Z5506,(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨(R u106 Z3011 106),Z6551,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨Z562,Z4050,Z7756,Z562⟩,⟨(R u113 (R u65 Z1701 65) 113),Z4917,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2476 u40 40),(R Z5778 u100 100),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3197,Z6721,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3463,Z6917,(R u18 (R u1 Z41 1) 18)⟩,⟨(R u79 Z753 79),Z4322,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z2001 u40 40),Z5103,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R Z2697 u84 84) u100 100),Z6043,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩⟩,⟨⟨Z244,Z3680,Z7140,Z244⟩,⟨Z1142,Z4504,Z1142,Z1142⟩,⟨Z2191,(R (R Z5353 u86 86) u100 100),Z2191,Z2191⟩,⟨(R (R Z2885 u24 24) u40 40),Z6291,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z449 65),Z3859,Z7596,(R u65 Z449 65)⟩,⟨(R u92 Z1424 92),Z4754,(R u92 Z1424 92),(R u92 Z1424 92)⟩,⟨Z2343,Z5560,Z2343,Z2343⟩,⟨(R u127 Z3062 127),Z6588,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u92 Z599 92),Z4100,Z7813,(R u92 Z599 92)⟩,⟨Z1785,(R Z4956 u100 100),Z1785,Z1785⟩,⟨(R u113 Z2527 113),Z5833,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3232 63),Z6746,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3525,(R Z6986 u94 94),(R u1 Z100 1)⟩,⟨(R u20 (R u18 Z879 18) 20),Z4366,(R u20 (R u18 Z879 18) 20),(R u20 (R u18 Z879 18) 20)⟩,⟨(R u104 Z2066 104),(R Z5151 u100 100),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u113 Z2743 113),Z6087,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u102 Z291 102),Z3726,Z7329,(R u102 Z291 102)⟩,⟨(R u96 (R u88 Z1217 88) 96),(R Z4586 u100 100),(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨Z2229,(R Z5404 u86 86),Z2229,Z2229⟩,⟨(R u49 Z2930 49),Z6412,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z485 u42 42),Z3881,(R Z7693 u94 94),(R Z485 u42 42)⟩,⟨Z1490,Z4807,Z1490,Z1490⟩,⟨Z2377,Z5584,Z2377,Z2377⟩,⟨(R u92 Z3106 92),Z6627,(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨(R u79 Z646 79),Z4140,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1826,Z4988,Z1826,Z1826⟩,⟨(R u49 Z2544 49),Z5868,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3260 127),Z6790,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3575,Z7033,(R u20 Z147 20)⟩,⟨(R u20 (R u18 Z973 18) 20),Z4412,(R u20 (R u18 Z973 18) 20),(R u20 (R u18 Z973 18) 20)⟩,⟨(R u106 Z2115 106),Z5183,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u102 Z2787 102),Z6132,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u79 Z344 79),Z3761,Z7415,(R u79 Z344 79)⟩,⟨Z1286,Z4688,Z1286,Z1286⟩,⟨Z2260,Z5427,Z2260,Z2260⟩,⟨Z2976,(R Z6512 u94 94),Z2976,Z2976⟩⟩,⟨⟨(R u15 Z513 15),Z3996,(R Z7725 u94 94),(R u15 Z513 15)⟩,⟨Z1518,Z4879,Z1518,Z1518⟩,⟨(R u106 Z2393 106),Z5683,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3154 127),Z6688,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z689,(R Z4254 u86 86),Z689,Z689⟩,⟨Z1897,Z5033,Z1897,Z1897⟩,⟨(R u49 Z2595 49),Z5959,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3345,(R Z6836 u94 94),Z3345,Z3345⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3378,Z6844,(R u1 Z7 1)⟩,⟨Z694,(R Z4262 u86 86),Z694,Z694⟩,⟨(R u102 Z1906 102),Z5044,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2621 113),Z5972,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u20 Z160 20),Z3591,Z7058,(R u20 Z160 20)⟩,⟨Z1023,Z4420,Z1023,Z1023⟩,⟨(R u106 Z2163 106),Z5189,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R Z2801 u86 86),Z6147,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R Z374 u24 24),Z3767,(R Z7434 u94 94),(R Z374 u24 24)⟩,⟨Z1295,Z4700,Z1295,Z1295⟩,⟨(R Z2266 u42 42),(R Z5469 u100 100),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R Z2990 u42 42),(R Z6524 u94 94),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4010 u100 100),(R Z7730 u94 94),(R u15 Z530 15)⟩,⟨(R Z1524 u32 32),Z4900,(R Z1524 u32 32),(R Z1524 u32 32)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5707,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3166 127),Z6700,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3436,Z6876,(R u65 Z29 65)⟩,⟨(R u15 Z731 15),(R Z4302 u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z5076 u86 86),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u20 Z2662 20),Z6016,(R u20 Z2662 20),(R u20 Z2662 20)⟩⟩,⟨⟨(R u1 Z207 1),Z3645,(R Z7122 u94 94),(R u1 Z207 1)⟩,⟨(R u18 Z1081 18),(R Z4474 u100 100),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R u106 Z2179 106),(R Z5335 u86 86),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u127 Z2850 127),Z6263,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z415 1),Z3830,Z7484,(R u1 Z415 1)⟩,⟨(R Z1363 u28 28),Z4738,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2304,Z5520,Z2304,Z2304⟩,⟨(R u63 Z3025 63),Z6560,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z578,Z4064,Z7766,Z578⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z4938 u86 86),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R (R Z2503 u80 80) u128 128),(R Z5783 u100 100),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3202,Z6727,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3491,Z6930,(R u65 Z62 65)⟩,⟨(R u15 Z762 15),Z4340,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 Z2009 104),Z5111,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u49 Z2707 49),(R Z6060 u94 94),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z261,Z3697,Z7166,Z261⟩,⟨(R Z1154 u24 24),(R Z4558 u100 100),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2203,(R (R Z5377 u86 86) u100 100),Z2203,Z2203⟩,⟨(R u104 Z2897 104),Z6316,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨Z460,Z3864,Z7623,Z460⟩,⟨(R u96 (R u92 Z1433 92) 96),(R Z4785 u86 86),(R u96 (R u92 Z1433 92) 96),(R u96 (R u92 Z1433 92) 96)⟩,⟨Z2351,Z5573,Z2351,Z2351⟩,⟨Z3082,Z6599,Z3082,Z3082⟩⟩,⟨⟨(R u92 Z607 92),Z4114,Z7845,(R u92 Z607 92)⟩,⟨Z1791,(R Z4969 u100 100),Z1791,Z1791⟩,⟨(R u113 Z2532 113),Z5856,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3238 63),Z6769,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3542,(R Z6991 u94 94),(R u65 Z115 65)⟩,⟨(R u20 Z925 20),Z4376,(R u20 Z925 20),(R u20 Z925 20)⟩,⟨(R u104 (R Z2081 u100 100) 104),(R Z5156 u100 100),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨Z2755,Z6096,Z2755,Z2755⟩⟩,⟨⟨(R u15 Z308 15),Z3739,(R Z7350 u94 94),(R u15 Z308 15)⟩,⟨Z1236,Z4638,Z1236,Z1236⟩,⟨Z2238,(R Z5409 u86 86),Z2238,Z2238⟩,⟨(R u113 Z2946 113),Z6436,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u106 Z495 106),(R Z3911 u86 86),(R Z7701 u94 94),(R u106 Z495 106)⟩,⟨(R (R Z1495 u94 94) u95 95),Z4821,(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u102 Z2382 102),(R Z5615 u100 100),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u92 Z3117 92),Z6663,(R u92 Z3117 92),(R u92 Z3117 92)⟩⟩,⟨⟨(R u79 Z658 79),Z4160,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1834,Z4999,Z1834,Z1834⟩,⟨(R u49 Z2549 49),Z5874,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3269 63),Z6813,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3394,Z6848,(R u1 Z16 1)⟩,⟨Z706,(R (R Z4274 u86 86) u100 100),Z706,Z706⟩,⟨(R u104 (R u102 Z1953 102) 104),Z5048,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u113 Z2632 113),(R Z5987 u94 94),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z178,Z3602,(R Z7071 u94 94),Z178⟩,⟨Z1037,(R Z4432 u100 100),Z1037,Z1037⟩,⟨(R u106 Z2167 106),(R Z5313 u86 86),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u63 Z2814 63),Z6156,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3799,(R Z7441 u94 94),(R (R Z378 u24 24) u40 40)⟩,⟨(R u18 Z1305 18),Z4714,(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨Z2274,Z5484,Z2274,Z2274⟩,⟨(R u106 Z3001 106),(R Z6532 u94 94),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u79 Z544 79),Z4032,Z7735,(R u79 Z544 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z4907,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5765 u100 100),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3183,Z6708,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3452,Z6882,(R u65 Z34 65)⟩,⟨(R u15 Z736 15),(R Z4308 u86 86),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R u102 Z1969 102),(R Z5083 u86 86),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u20 Z2667 20),Z6024,(R u20 Z2667 20),(R u20 Z2667 20)⟩⟩,⟨⟨(R u65 Z225 65),Z3656,(R Z7126 u94 94),(R u65 Z225 65)⟩,⟨Z1085,Z4490,Z1085,Z1085⟩,⟨(R u106 Z2183 106),(R Z5339 u86 86),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z2860,Z6275,Z2860,Z2860⟩⟩,⟨⟨(R u1 Z426 1),Z3842,(R Z7583 u94 94),(R u1 Z426 1)⟩,⟨(R u92 Z1370 92),Z4745,(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2319,(R Z5543 u100 100),Z2319,Z2319⟩,⟨(R u127 Z3045 127),Z6568,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z588 u28 28),Z4072,Z7784,(R Z588 u28 28)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z4946 u86 86),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u49 Z2514 49),(R Z5787 u100 100),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3211,Z6735,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3508,Z6943,(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4352,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2016,Z5123,Z2016,Z2016⟩,⟨Z2724,Z6068,Z2724,Z2724⟩⟩,⟨⟨(R Z271 u38 38),Z3706,Z7171,(R Z271 u38 38)⟩,⟨(R u88 Z1161 88),(R Z4572 u100 100),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2212,(R (R Z5381 u86 86) u100 100),Z2212,Z2212⟩,⟨Z2912,Z6336,Z2912,Z2912⟩⟩,⟨⟨Z471,Z3874,Z7629,Z471⟩,⟨Z1447,(R Z4793 u86 86),Z1447,Z1447⟩,⟨(R (R Z2369 u38 38) u42 42),Z5577,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R Z3093 u28 28),Z6611,(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4126 u86 86),Z7850,(R u15 Z619 15)⟩,⟨(R Z1813 u100 100),Z4975,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2536 113),Z5860,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3245 63),Z6776,(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3559,Z6999,(R u65 Z126 65)⟩,⟨Z962,Z4398,Z962,Z962⟩,⟨(R Z2104 u42 42),Z5170,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z2775,Z6108,Z2775,Z2775⟩⟩,⟨⟨(R u15 Z320 15),Z3746,Z7359,(R u15 Z320 15)⟩,⟨Z1248,Z4648,Z1248,Z1248⟩,⟨Z2247,(R Z5413 u86 86),Z2247,Z2247⟩,⟨(R u113 Z2955 113),Z6444,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u106 Z501 106),Z3978,(R Z7709 u94 94),(R u106 Z501 106)⟩,⟨Z1505,Z4825,Z1505,Z1505⟩,⟨(R u106 Z2386 106),Z5649,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u63 Z3127 63),Z6672,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z671,Z4176,Z671,Z671⟩,⟨Z1871,(R Z5016 u100 100),Z1871,Z1871⟩,⟨(R u113 Z2569 113),Z5914,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3318,Z6817,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3412,Z6853,(R u65 Z21 65)⟩,⟨(R (R Z720 u80 80) u94 94),(R Z4284 u86 86),(R (R Z720 u80 80) u94 94),(R (R Z720 u80 80) u94 94)⟩,⟨(R u102 Z1957 102),Z5052,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u113 Z2636 113),Z5995,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3632,(R Z7096 u94 94),(R (R Z191 u84 84) u100 100)⟩,⟨(R Z1048 u17 17),Z4452,(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R u106 Z2171 106),(R Z5323 u86 86),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u63 Z2826 63),Z6164,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u104 Z386 104),Z3814,Z7450,(R u104 Z386 104)⟩,⟨(R Z1311 u28 28),Z4720,(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨(R u106 Z2281 106),Z5496,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R u106 Z3007 106),Z6540,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u79 Z555 79),Z4044,Z7739,(R u79 Z555 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z4913,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2467,(R Z5775 u100 100),Z2467,Z2467⟩,⟨Z3194,Z6715,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3458,Z6896,(R u18 (R u1 Z38 1) 18)⟩,⟨(R u79 Z748 79),Z4316,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1989,(R Z5087 u86 86),Z1989,Z1989⟩,⟨(R Z2694 u100 100),Z6032,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u65 Z237 65),Z3666,Z7133,(R u65 Z237 65)⟩,⟨(R u18 Z1095 18),Z4498,(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨(R u106 Z2187 106),(R Z5349 u86 86),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6284,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z441 65),Z3849,(R Z7587 u94 94),(R u65 Z441 65)⟩,⟨(R Z1393 u95 95),Z4749,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2340,(R Z5548 u100 100),Z2340,Z2340⟩,⟨(R u127 Z3056 127),Z6580,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z593,(R Z4084 u100 100),Z7794,Z593⟩,⟨Z1774,(R Z4950 u86 86),Z1774,Z1774⟩,⟨(R u49 (R Z2524 u17 17) 49),Z5826,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R (R Z3226 u94 94) u128 128),Z6743,(R (R Z3226 u94 94) u128 128),(R (R Z3226 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3517,Z6970,(R u1 Z89 1)⟩,⟨(R u20 (R u18 Z876 18) 20),Z4360,(R u20 (R u18 Z876 18) 20),(R u20 (R u18 Z876 18) 20)⟩,⟨(R u104 (R u102 Z2060 102) 104),Z5136,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u113 Z2733 113),Z6080,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u102 Z277 102),Z3722,Z7305,(R u102 Z277 102)⟩,⟨Z1171,(R Z4580 u100 100),Z1171,Z1171⟩,⟨Z2223,(R Z5395 u86 86),Z2223,Z2223⟩,⟨(R u49 Z2926 49),Z6348,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R Z482 u42 42),Z3878,(R Z7688 u94 94),(R Z482 u42 42)⟩,⟨Z1469,(R Z4797 u86 86),Z1469,Z1469⟩,⟨(R (R Z2373 u38 38) u42 42),Z5581,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R Z3097 u28 28),Z6620,(R Z3097 u28 28),(R Z3097 u28 28)⟩⟩,⟨⟨(R u15 Z632 15),Z4134,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1820,Z4979,Z1820,Z1820⟩,⟨(R u113 Z2540 113),Z5865,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3255 127),Z6783,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3566,Z7028,(R u65 Z130 65)⟩,⟨(R Z966 u84 84),Z4406,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u106 Z2110 106),Z5180,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R Z2779 u38 38),(R Z6125 u94 94),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u79 Z340 79),Z3758,Z7392,(R u79 Z340 79)⟩,⟨Z1282,Z4680,Z1282,Z1282⟩,⟨Z2251,(R Z5417 u86 86),Z2251,Z2251⟩,⟨Z2965,(R Z6499 u94 94),Z2965,Z2965⟩⟩,⟨⟨(R u106 Z505 106),Z3990,(R Z7722 u94 94),(R u106 Z505 106)⟩,⟨Z1509,(R Z4865 u100 100),Z1509,Z1509⟩,⟨Z2390,(R Z5669 u100 100),Z2390,Z2390⟩,⟨(R u127 Z3151 127),Z6683,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z684,Z4184,Z684,Z684⟩,⟨(R Z1893 u38 38),(R Z5020 u100 100),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2575 113),Z5942,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3325,(R Z6833 u94 94),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3420,Z6860,(R u65 Z25 65)⟩,⟨(R u15 Z727 15),(R Z4296 u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5056,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u20 Z2656 20),Z6007,(R u20 Z2656 20),(R u20 Z2656 20)⟩⟩,⟨⟨(R u1 Z195 1),Z3639,Z7106,(R u1 Z195 1)⟩,⟨(R Z1071 u86 86),Z4462,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u106 Z2175 106),(R Z5328 u86 86),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u127 Z2841 127),(R Z6252 u94 94),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3826,Z7467,(R u104 (R u88 Z395 88) 104)⟩,⟨(R u92 Z1330 92),Z4732,(R u92 Z1330 92),(R u92 Z1330 92)⟩,⟨Z2295,(R Z5511 u100 100),Z2295,Z2295⟩,⟨Z3013,Z6552,Z3013,Z3013⟩⟩,⟨⟨Z565,Z4052,Z7760,Z565⟩,⟨(R u113 (R u65 Z1704 65) 113),Z4918,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2477,(R Z5779 u100 100),Z2477,Z2477⟩,⟨Z3198,Z6722,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3464,(R Z6921 u94 94),(R u1 Z42 1)⟩,⟨(R u79 Z755 79),Z4324,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z2002 u40 40),(R Z5105 u100 100),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z2698 u84 84) u100 100),Z6044,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩⟩,⟨⟨Z247,Z3683,Z7142,Z247⟩,⟨Z1145,Z4506,Z1145,Z1145⟩,⟨Z2192,(R Z5359 u86 86),Z2192,Z2192⟩,⟨Z2886,Z6292,Z2886,Z2886⟩⟩,⟨⟨(R u65 Z450 65),Z3860,Z7600,(R u65 Z450 65)⟩,⟨(R u96 (R u92 Z1426 92) 96),(R Z4758 u100 100),(R u96 (R u92 Z1426 92) 96),(R u96 (R u92 Z1426 92) 96)⟩,⟨Z2344,Z5562,Z2344,Z2344⟩,⟨(R u127 Z3063 127),Z6591,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z600,Z4104,Z7834,Z600⟩,⟨Z1786,Z4958,Z1786,Z1786⟩,⟨(R u113 Z2528 113),Z5834,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3233 63),Z6747,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3536,(R Z6987 u94 94),(R u1 Z101 1)⟩,⟨(R u18 (R Z889 u17 17) 18),Z4368,(R u18 (R Z889 u17 17) 18),(R u18 (R Z889 u17 17) 18)⟩,⟨(R u104 (R u102 Z2070 102) 104),(R Z5152 u100 100),(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u113 Z2744 113),Z6088,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z294 u86 86),Z3729,Z7331,(R Z294 u86 86)⟩,⟨(R u88 Z1218 88),(R Z4588 u100 100),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2230,(R Z5405 u86 86),Z2230,Z2230⟩,⟨(R u49 Z2932 49),Z6416,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z486,Z3882,(R Z7694 u94 94),Z486⟩,⟨Z1491,Z4813,Z1491,Z1491⟩,⟨Z2378,Z5585,Z2378,Z2378⟩,⟨(R u92 Z3107 92),Z6628,(R u92 Z3107 92),(R u92 Z3107 92)⟩⟩,⟨⟨(R u79 Z647 79),Z4142,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1827,Z4989,Z1827,Z1827⟩,⟨(R u49 (R u18 Z2545 18) 49),Z5869,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨(R (R u127 (R Z3263 u95 95) 127) u128 128),Z6791,(R (R u127 (R Z3263 u95 95) 127) u128 128),(R (R u127 (R Z3263 u95 95) 127) u128 128)⟩⟩⟩,⟨⟨⟨Z150,Z3577,Z7034,Z150⟩,⟨(R u20 (R u18 Z974 18) 20),Z4414,(R u20 (R u18 Z974 18) 20),(R u20 (R u18 Z974 18) 20)⟩,⟨(R u106 Z2116 106),Z5184,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z2790,Z6135,Z2790,Z2790⟩⟩,⟨⟨(R u79 Z346 79),Z3762,Z7417,(R u79 Z346 79)⟩,⟨Z1287,Z4691,Z1287,Z1287⟩,⟨Z2261,Z5429,Z2261,Z2261⟩,⟨Z2978,(R Z6516 u94 94),Z2978,Z2978⟩⟩,⟨⟨(R u15 Z517 15),Z3998,(R Z7726 u94 94),(R u15 Z517 15)⟩,⟨Z1519,Z4890,Z1519,Z1519⟩,⟨(R u102 Z2394 102),Z5694,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3162 127),Z6692,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z690,(R Z4256 u86 86),Z690,Z690⟩,⟨(R u102 Z1899 102),Z5034,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u49 Z2596 49),Z5960,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3359,(R Z6837 u94 94),Z3359,Z3359⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42035 ok42035)
