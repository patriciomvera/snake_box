import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s36919 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2105567) (lf 7305739392490930634764) (lf 57349)) (node (lf 8191210140627507527822) (lf 1008900885470511148) (lf 909828286778523704) (lf 8191210140627507527822)) (node (lf 516151) (lf 9150368781461153497132) (lf 516151) (lf 516151)) (node (lf 876647) (lf 122607492284452) (lf 876647) (lf 876647))) (node (node (lf 5033517067) (lf 3522847) (lf 7969876226739257507860) (lf 5033517067)) (node (lf 96218878664843) (lf 1080969474624847936) (lf 1062957271447568452) (lf 96218878664843)) (node (lf 15772278987) (lf 864791189650931766) (lf 15772278987) (lf 15772278987)) (node (lf 16040943819) (lf 1004423675128807474) (lf 16040943819) (lf 16040943819))) (node (node (lf 720655664502898824) (lf 3293529) (lf 891813885987192868) (lf 720655664502898824)) (node (lf 7583834157) (lf 7600761199080276983824) (lf 7583834157) (lf 7583834157)) (node (lf 1089990970954113218) (lf 9298167932724164952142) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16443662547) (lf 972888576562495562) (lf 16443662547) (lf 16443662547))) (node (node (lf 6107144219) (lf 878287698908119056) (lf 7969876236634862157862) (lf 6107144219)) (node (lf 66524816023607) (lf 8265123208911926280208) (lf 66524816023607) (lf 66524816023607)) (node (lf 51133398278219) (lf 1062972116733624328) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445854497302812229816) (lf 801715503818375176) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 1335435) (lf 8658067553) (lf 747678904554389524) (lf 1335435)) (node (lf 15100813457) (lf 963877534318641198) (lf 882808886426894396) (lf 15100813457)) (node (lf 1597507) (lf 864785692092792876) (lf 1597507) (lf 1597507)) (node (lf 1925315) (lf 115461539381284) (lf 1925315) (lf 1925315))) (node (node (lf 9887652990688889487364) (lf 3506491) (lf 9002956945263654748180) (lf 9887652990688889487364)) (node (lf 33538124898341) (lf 1080977173353726030) (lf 1062960569982451786) (lf 33538124898341)) (node (lf 15906611341) (lf 8265069188806141919290) (lf 15906611341) (lf 15906611341)) (node (lf 16980484331) (lf 1062972119954849848) (lf 16980484331) (lf 16980484331))) (node (node (lf 14161240211) (lf 3162467) (lf 103361072824356) (lf 14161240211)) (node (lf 1089973376620322978) (lf 8855211853688846254096) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 64327672078421) (lf 8265123247394833252438) (lf 64327672078421) (lf 64327672078421)) (node (lf 8121131109) (lf 134155384815696) (lf 8121131109) (lf 8121131109))) (node (node (lf 51129237020685) (lf 107212048072720) (lf 846770193803214890) (lf 51129237020685)) (node (lf 94905178124558541550600218) (lf 7895981168451274506268) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332555817045) (lf 1004413776973873164) (lf 53332555817045) (lf 53332555817045)) (node (lf 16846250171) (lf 9002758780282980319240) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 10000343173) (lf 17248821441) (lf 7231871355800711905300) (lf 10000343173)) (node (lf 819750800901554310) (lf 107214598209590) (lf 1098981670956695612) (lf 819750800901554310)) (node (lf 1613957) (lf 1116987273641623596) (lf 1613957) (lf 1613957)) (node (lf 6778560549) (lf 134153237332004) (lf 6778560549) (lf 6778560549))) (node (node (lf 10537246853) (lf 3211591) (lf 91264834125860) (lf 10537246853)) (node (lf 130303739125901) (lf 981902379597906006) (lf 9003002018643323879512) (lf 130303739125901)) (node (lf 100949364644900102929432590) (lf 1008911876090396736) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175194343) (lf 1004413780731969604) (lf 16175194343) (lf 16175194343))) (node (node (lf 1237127) (lf 3482023) (lf 118753162035236) (lf 1237127)) (node (lf 7852236857) (lf 8855256889685120040976) (lf 7852236857) (lf 7852236857)) (node (lf 65426780905495) (lf 105013293342740) (lf 65426780905495) (lf 65426780905495)) (node (lf 8121147447) (lf 1098997064119607384) (lf 8121147447) (lf 8121147447))) (node (node (lf 103914654638221) (lf 819744752848519196) (lf 7969840214434912895026) (lf 103914654638221)) (node (lf 4094124077) (lf 8265006121918684200988) (lf 4094124077) (lf 4094124077)) (node (lf 139103053766813) (lf 1004393986301149204) (lf 139103053766813) (lf 139103053766813)) (node (lf 139105067245805) (lf 972852293282758664) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 13355835527) (lf 3244301) (lf 7231952420594004721684) (lf 13355835527)) (node (lf 303113) (lf 963872585778118714) (lf 7969903274725300846660) (lf 303113)) (node (lf 14564253833) (lf 819750795330633774) (lf 14564253833) (lf 14564253833)) (node (lf 15503777959) (lf 122606687420454) (lf 15503777959) (lf 15503777959))) (node (node (lf 11745222791) (lf 3260753) (lf 990885382684229668) (lf 11745222791)) (node (lf 1071961176664227982) (lf 1080987068958376032) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1513262256791076880) (lf 981897974504915022) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 7584161873) (lf 122608834707526) (lf 7584161873) (lf 7584161873))) (node (node (lf 12416360585) (lf 3539325) (lf 134148204068900) (lf 12416360585)) (node (lf 93696104730989123407855638) (lf 7896134284241535614992) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526963769431) (lf 882780300131205128) (lf 66526963769431) (lf 66526963769431)) (node (lf 66528305946681) (lf 6272523563778688778248) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 778267) (lf 1116999920441557020) (lf 7305757431078695960632) (lf 778267)) (node (lf 106115557187741) (lf 8265105201110486532124) (lf 106115557187741) (lf 106115557187741)) (node (lf 53332555800657) (lf 1004423673115541524) (lf 53332555800657) (lf 53332555800657)) (node (lf 9445872513900345131196) (lf 945832893064970252) (lf 9445872513900345131196) (lf 9445872513900345131196))))) (node (node (node (node (lf 90119) (lf 2056415) (lf 9002839847275296391180) (lf 90119)) (node (lf 6509830173) (lf 1116987276527599660) (lf 1062950674377605176) (lf 6509830173)) (node (lf 1564855) (lf 819749695819005996) (lf 1564855) (lf 1564855)) (node (lf 876579) (lf 103360468844580) (lf 876579) (lf 876579))) (node (node (lf 13624254603) (lf 3162419) (lf 7748524305053594992660) (lf 13624254603)) (node (lf 102816082649227) (lf 1135014321366990912) (lf 7969939304621831503942) (lf 102816082649227)) (node (lf 129207314800843) (lf 1008906378532257846) (lf 129207314800843) (lf 129207314800843)) (node (lf 9224444023324234301610) (lf 1062947375842844722) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 87970662154376) (lf 3490139) (lf 972878680487821348) (lf 87970662154376)) (node (lf 925713) (lf 8855139796094808195088) (lf 925713) (lf 925713)) (node (lf 8929206034056095482002) (lf 1008923970718318676) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846315731) (lf 111057654505546) (lf 16846315731) (lf 16846315731))) (node (node (lf 10537361547) (lf 878297594512916496) (lf 909818391173873702) (lf 10537361547)) (node (lf 991289) (lf 8855446040869469945872) (lf 991289) (lf 991289)) (node (lf 104576584825608357357961290) (lf 76972189581324) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2056315) (lf 74772159692808) (lf 2056315) (lf 2056315)))) (node (node (node (lf 7158066364012550996100) (lf 8658034753) (lf 846758097832935444) (lf 7158066364012550996100)) (node (lf 417827) (lf 1080971124630487086) (lf 882808888037507132) (lf 417827)) (node (lf 680003) (lf 9150449846254446313516) (lf 680003) (lf 680003)) (node (lf 1597603) (lf 118753631862820) (lf 1597603) (lf 1597603))) (node (node (lf 86321394720907) (lf 3408193) (lf 990873288862040084) (lf 86321394720907)) (node (lf 59927477723179) (lf 117658683621460) (lf 1062968266563715152) (lf 59927477723179)) (node (lf 129757137682572) (lf 1135009369000935482) (lf 129757137682572) (lf 129757137682572)) (node (lf 16980517101) (lf 909830485197799484) (lf 16980517101) (lf 16980517101))) (node (node (lf 1946329107) (lf 3342691) (lf 945863679390810148) (lf 1946329107)) (node (lf 4094107699) (lf 6862972500923845558288) (lf 4094107699) (lf 4094107699)) (node (lf 64327403610133) (lf 8855446079352376918102) (lf 64327403610133) (lf 64327403610133)) (node (lf 139104933028083) (lf 115455701016658) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 85837127537679366701088780) (lf 981891930814890000) (lf 8707836073776157229098) (lf 85837127537679366701088780)) (node (lf 103916399583387) (lf 9150359765465805717532) (lf 103916399583387) (lf 103916399583387)) (node (lf 51133398294557) (lf 972854491702034444) (lf 51133398294557) (lf 51133398294557)) (node (lf 68727732084845) (lf 828737105206640648) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 13221666949) (lf 3195139) (lf 9002758786880050085908) (lf 13221666949)) (node (lf 8486322024707295297670) (lf 1080963977066709046) (lf 9002956967253887303740) (lf 8486322024707295297670)) (node (lf 12027664488512300269574) (lf 8855401020266358947884) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 134156258156740) (lf 1004400584578973734) (lf 134156258156740) (lf 134156258156740))) (node (node (lf 1171471) (lf 3342663) (lf 91266444738596) (lf 1171471)) (node (lf 129753983303820) (lf 1080981571400237142) (lf 9003074078436385194076) (lf 129753983303820)) (node (lf 131405532717199) (lf 8043744292016778559552) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040943791) (lf 972885278027612228) (lf 16040943791) (lf 16040943791))) (node (node (lf 14429642899) (lf 3408249) (lf 134148203872292) (lf 14429642899)) (node (lf 4093943829) (lf 7896044212248988041232) (lf 4093943829) (lf 4093943829)) (node (lf 103367511432038939215052822) (lf 12818645087) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712130775) (lf 1062970465587028060) (lf 16712130775) (lf 16712130775))) (node (node (lf 121508719730837) (lf 864780749122306076) (lf 9002857882564526833714) (lf 121508719730837)) (node (lf 68723570860077) (lf 927827290783072284) (lf 68723570860077) (lf 68723570860077)) (node (lf 16980353181) (lf 846758100181942292) (lf 16980353181) (lf 16980353181)) (node (lf 139105067180221) (lf 666609713080860684) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1122313) (lf 3178773) (lf 8117396136133673811988) (lf 1122313)) (node (lf 7046733833) (lf 1008913531397734458) (lf 107759119499332) (lf 7046733833)) (node (lf 13289160840) (lf 7600923345159537033262) (lf 13289160840) (lf 13289160840)) (node (lf 13282196226605860044900) (lf 122606955855914) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 1187857) (lf 3195219) (lf 828760191729549348) (lf 1187857)) (node (lf 3154485265) (lf 1135030264486920288) (lf 3154485265) (lf 3154485265)) (node (lf 1728595) (lf 1135020364117213262) (lf 1728595) (lf 1728595)) (node (lf 16175186156) (lf 990900776048754758) (lf 16175186156) (lf 16175186156))) (node (node (lf 14563942537) (lf 3441023) (lf 6789203551122010554406) (lf 14563942537)) (node (lf 135802102669479) (lf 9150512881256066826256) (lf 135802102669479) (lf 135802102669479)) (node (lf 1549304248486510676) (lf 909801897895477256) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 113643749955258445950943288) (lf 8707493781512778776584) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1319063) (lf 878297596391964716) (lf 8117414170323392626744) (lf 1319063)) (node (lf 139100906021021) (lf 8855446047466539712540) (lf 139100906021021) (lf 139100906021021)) (node (lf 53332287299617) (lf 1062930883168428052) (lf 53332287299617) (lf 53332287299617)) (node (lf 9445872510601273245884) (lf 1062926485121433612) (lf 9445872510601273245884) (lf 9445872510601273245884))))) (node (node (node (node (lf 1138821) (lf 2023615) (lf 8117540246923703418892) (lf 1138821)) (node (lf 1319069) (lf 819750800632234030) (lf 945857083797553208) (lf 1319069)) (node (lf 96718788228421268288241696) (lf 9297978762848117375020) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1990885) (lf 122608700391460) (lf 1990885) (lf 1990885))) (node (node (lf 13624369291) (lf 3359031) (lf 945837291111841812) (lf 13624369291)) (node (lf 8633859947400709554314) (lf 963883580894396494) (lf 9003002008747719229510) (lf 8633859947400709554314)) (node (lf 15906463941) (lf 8265105215404137693238) (lf 15906463941) (lf 15906463941)) (node (lf 68727060930605) (lf 1004410481391730744) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5570453523) (lf 3318163) (lf 1098979471933243428) (lf 5570453523)) (node (lf 3691405331) (lf 6715389541134645952528) (lf 3691405331) (lf 3691405331)) (node (lf 48933972369429) (lf 1080983764853276756) (lf 48933972369429) (lf 48933972369429)) (node (lf 2007157) (lf 1098989367538212938) (lf 2007157) (lf 2007157))) (node (node (lf 14698111123) (lf 878304191582781456) (lf 972868785957175334) (lf 14698111123)) (node (lf 16711622839) (lf 9298239956233342550032) (lf 16711622839) (lf 16711622839)) (node (lf 121510733439179) (lf 1004403881369075724) (lf 121510733439179) (lf 121510733439179)) (node (lf 8255135803) (lf 1062924286098178056) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 4630585349) (lf 17249050865) (lf 81369229459476) (lf 4630585349)) (node (lf 368677) (lf 1135014320159031342) (lf 9002902924058358759484) (lf 368677)) (node (lf 1728707) (lf 8043708252224643252268) (lf 1728707) (lf 1728707)) (node (lf 7852597349) (lf 122610311200804) (lf 7852597349) (lf 7852597349))) (node (node (lf 10537246859) (lf 3547567) (lf 9003074038853966594068) (lf 10537246859)) (node (lf 7315234853) (lf 123156241842260) (lf 1099008059235991632) (lf 7315234853)) (node (lf 44535523139655) (lf 9150666026733141884986) (lf 44535523139655) (lf 44535523139655)) (node (lf 15906676909) (lf 1004421476776607804) (lf 15906676909) (lf 15906676909))) (node (node (lf 10537312403) (lf 3309929) (lf 1062957271447273508) (lf 10537312403)) (node (lf 4094058533) (lf 7895990169053459496976) (lf 4094058533) (lf 4094058533)) (node (lf 64327135043605) (lf 8855446081551400173658) (lf 64327135043605) (lf 64327135043605)) (node (lf 138555110105330) (lf 1098993765584724050) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 85837127663781805736230924) (lf 1080971122617221136) (lf 7305739413381651562546) (lf 85837127663781805736230924)) (node (lf 9224227824150620029098) (lf 9150368772665060474908) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68725987057693) (lf 122604942589964) (lf 68725987057693) (lf 68725987057693)) (node (lf 68727329235005) (lf 846751503716155400) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 4764803079) (lf 3285391) (lf 6936777493816350752788) (lf 4764803079)) (node (lf 7046750245) (lf 1135007172595253302) (lf 990895279094595644) (lf 7046750245)) (node (lf 15503843527) (lf 9150566939844758159404) (lf 15503843527) (lf 15503843527)) (node (lf 7047274567) (lf 1004411579695415334) (lf 7047274567) (lf 7047274567))) (node (node (lf 5301723143) (lf 3260747) (lf 828755793682972708) (lf 5301723143)) (node (lf 3154468903) (lf 1008926174237950042) (lf 3154468903) (lf 3154468903)) (node (lf 1071978770998050958) (lf 8855419045659984740416) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8855513644349823500462) (lf 107759119622212) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10134659209) (lf 3539321) (lf 1098993765584617508) (lf 10134659209)) (node (lf 11363464596172407341076) (lf 864770298930003984) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 9076798002144061571270) (lf 1004384089891045384) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577781975) (lf 129749620686943) (lf 16577781975) (lf 16577781975))) (node (node (lf 8117414157133615939732) (lf 107212853379100) (lf 97863514849330) (lf 8117414157133615939732)) (node (lf 8389140541) (lf 8855364982673246896156) (lf 8389140541) (lf 8389140541)) (node (lf 778331) (lf 1004411578487455764) (lf 778331) (lf 778331)) (node (lf 141304224719037) (lf 765688905285795852) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 9731907717) (lf 3375389) (lf 846758099175309332) (lf 9731907717)) (node (lf 7046897673) (lf 1135009371618508858) (lf 945863680867319876) (lf 7046897673)) (node (lf 1663051) (lf 8265069182209072152622) (lf 1663051) (lf 1663051)) (node (lf 7315742795) (lf 846774592856358962) (lf 7315742795) (lf 7315742795))) (node (node (lf 5435957261) (lf 3359063) (lf 97861903990820) (lf 5435957261)) (node (lf 925743) (lf 1117024662070427760) (lf 925743) (lf 925743)) (node (lf 50033618214931) (lf 9150548944137946316878) (lf 50033618214931) (lf 50033618214931)) (node (lf 1990771) (lf 1062958370959122502) (lf 1990771) (lf 1990771))) (node (node (lf 972865490509791368) (lf 107212852977692) (lf 6936804525309719674918) (lf 972865490509791368)) (node (lf 9076653869361651925142) (lf 1008885487811330064) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16711885015) (lf 972852292678778888) (lf 16711885015) (lf 16711885015)) (node (lf 113643749955257345633878072) (lf 6567707497755597504520) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1269911) (lf 864785697394393132) (lf 7748515317645549535288) (lf 1269911)) (node (lf 139100905906333) (lf 9298239962830412316700) (lf 139100905906333) (lf 139100905906333)) (node (lf 106390194929471084095471648) (lf 91263693275172) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 1007735) (lf 747674510937079820) (lf 1007735) (lf 1007735))))) (node (node (node (node (lf 1138823) (lf 9445859000902036996286) (lf 9003001976861882023948) (lf 1138823)) (node (lf 1319057) (lf 878307492130979886) (lf 990893080071340088) (lf 1319057)) (node (lf 1153027620231151800) (lf 8855274919476792344620) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990887) (lf 111057050353700) (lf 1990887) (lf 1990887))) (node (node (lf 15944059559947) (lf 3522871) (lf 1098959680724140052) (lf 15944059559947)) (node (lf 3020251173) (lf 1008919577168183374) (lf 8117513259410799607882) (lf 3020251173)) (node (lf 15906463885) (lf 864793388674187322) (lf 15906463885) (lf 15906463885)) (node (lf 13429788191944845590572) (lf 1004418177973239864) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 14161191059) (lf 3473761) (lf 103359462211620) (lf 14161191059)) (node (lf 133603213631667) (lf 774698306382430224) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327135158341) (lf 1117015860944044116) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727329415253) (lf 122610311200848) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 8043618171440365453450) (lf 878307490117713936) (lf 1062940778773151782) (lf 8043618171440365453450)) (node (lf 33539064487979) (lf 6862963500321660567580) (lf 33539064487979) (lf 33539064487979)) (node (lf 9224371956933029675162) (lf 1004410478438940684) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980598971) (lf 7969741112153366380552) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 2483200005) (lf 17249018081) (lf 81370840072212) (lf 2483200005)) (node (lf 6912663591) (lf 878307492667850806) (lf 972880879511273532) (lf 6912663591)) (node (lf 1459221259480481796) (lf 963864884029325356) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7315693637) (lf 14966128676) (lf 7315693637) (lf 7315693637))) (node (node (lf 95118293082253) (lf 3260741) (lf 846767993437601828) (lf 95118293082253)) (node (lf 33538124849165) (lf 136352529055828) (lf 9003002015344788996178) (lf 33538124849165)) (node (lf 44535523106831) (lf 8265069192104676802624) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584211023) (lf 1099000917242314812) (lf 7584211023) (lf 7584211023))) (node (node (lf 3691175943) (lf 3309933) (lf 1098987168514752548) (lf 3691175943)) (node (lf 7852154917) (lf 9297942718657935556624) (lf 7852154917) (lf 7852154917)) (node (lf 1761367) (lf 9298239996915272777818) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 118754235899992) (lf 2023543) (lf 2023543))) (node (node (lf 103914386186381) (lf 1135014318145765392) (lf 828760194950823986) (lf 103914386186381)) (node (lf 1548349) (lf 8855274910680699322396) (lf 1548349) (lf 1548349)) (node (lf 15101305051) (lf 105013292859412) (lf 15101305051) (lf 15101305051)) (node (lf 114852675792889672658288700) (lf 9002893888271801679880) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 10134560903) (lf 3211529) (lf 801722104512135188) (lf 10134560903)) (node (lf 3825524745) (lf 927843788759089210) (lf 9003074060844199149628) (lf 3825524745)) (node (lf 127008023109831) (lf 9298167914032467279916) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040911047) (lf 1004421475300212774) (lf 16040911047) (lf 16040911047))) (node (node (lf 11745239183) (lf 3490127) (lf 909820588183601188) (lf 11745239183)) (node (lf 131403384938639) (lf 1117012567442522202) (lf 131403384938639) (lf 131403384938639)) (node (lf 53331750412305) (lf 9298167925027583557696) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129722695761) (lf 1098986069003329604) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14564139159) (lf 3391869) (lf 1098997064119549988) (lf 14564139159)) (node (lf 1499191) (lf 8855301925681393827856) (lf 1499191) (lf 1499191)) (node (lf 9076798001593970114710) (lf 1004393985495842824) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2039929) (lf 1099008059235991647) (lf 2039929) (lf 2039929))) (node (node (lf 270363) (lf 981891931620196380) (lf 9003001997752602951730) (lf 270363)) (node (lf 8389107757) (lf 1080949679992766492) (lf 8389107757) (lf 8389107757)) (node (lf 1827035) (lf 1004418175557320724) (lf 1827035) (lf 1827035)) (node (lf 139104664527037) (lf 882782497342259212) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1138699) (lf 3522845) (lf 9002857866071852417044) (lf 1138699)) (node (lf 58827831877675) (lf 107215269298240) (lf 9002983993249698086980) (lf 58827831877675)) (node (lf 12175256455500754599946) (lf 8855446057362144362542) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040960235) (lf 1004413779524010034) (lf 16040960235) (lf 16040960235))) (node (node (lf 82209907356971112272592904) (lf 3178841) (lf 1062947375842476068) (lf 82209907356971112272592904)) (node (lf 532525) (lf 1135043458626453624) (lf 532525) (lf 532525)) (node (lf 133605361377491) (lf 9150566958536455831630) (lf 133605361377491) (lf 133605361377491)) (node (lf 8255332403) (lf 1099000917913403462) (lf 8255332403) (lf 8255332403))) (node (node (lf 972878685320413320) (lf 117658683621443) (lf 8117414160427787976742) (lf 972878685320413320)) (node (lf 4362543159) (lf 8043744265628499492880) (lf 4362543159) (lf 4362543159)) (node (lf 1843417) (lf 105012488110088) (lf 1843417) (lf 1843417)) (node (lf 141303956283577) (lf 666607518621007880) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1237135) (lf 107213927120940) (lf 9002893914660080746552) (lf 1237135)) (node (lf 1135011022429847708) (lf 783720898799976492) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 9445746397716005191840) (lf 105014769303588) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 115457138689183988937637950) (lf 7969759128750899150860) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))))) (node (node (node (node (node (lf 90117) (lf 2105535) (lf 828739302619283468) (lf 90117)) (node (lf 1318945) (lf 1008913530458210348) (lf 9002920936257845018680) (lf 1318945)) (node (lf 516143) (lf 9297942734051098345516) (lf 516143) (lf 516143)) (node (lf 942183) (lf 105015708942372) (lf 942183) (lf 942183))) (node (node (lf 9597722763) (lf 3162411) (lf 8117450179329202356244) (lf 9597722763)) (node (lf 129204361732267) (lf 1080971125838446656) (lf 1098986069003403332) (lf 129204361732267)) (node (lf 13893197963) (lf 8855301946572114755638) (lf 13893197963) (lf 13893197963)) (node (lf 16040943787) (lf 105015306682418) (lf 16040943787) (lf 16040943787))) (node (node (lf 79724123619464) (lf 3359067) (lf 909828284765110308) (lf 79724123619464)) (node (lf 7583670289) (lf 702640712344371216) (lf 7583670289) (lf 7583670289)) (node (lf 981902380672499858) (lf 9150666037728258162766) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16443662515) (lf 1004421477716131914) (lf 16443662515) (lf 16443662515))) (node (node (lf 3959644179) (lf 774708755769425936) (lf 882796793409601574) (lf 3959644179)) (node (lf 8120639543) (lf 8855419019271705673744) (lf 8120639543) (lf 8120639543)) (node (lf 67626206978131) (lf 1098953083654496264) (lf 67626206978131) (lf 67626206978131)) (node (lf 1121531563521802424) (lf 828737101985251336) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 1597579) (lf 8658067521) (lf 765693303332306964) (lf 1597579)) (node (lf 15101075617) (lf 981891932828155950) (lf 7748515319844572790844) (lf 15101075617)) (node (lf 565315) (lf 8043645201829859950636) (lf 565315) (lf 565315)) (node (lf 1925283) (lf 115455096930340) (lf 1925283) (lf 1925283))) (node (node (lf 9887652997286160605194) (lf 3522875) (lf 8117540251321749930004) (lf 9887652997286160605194)) (node (lf 24741897609229) (lf 1117005970372755534) (lf 1098993765584617552) (lf 24741897609229)) (node (lf 129757137682628) (lf 981886979388637242) (lf 129757137682628) (lf 129757137682628)) (node (lf 15906726061) (lf 1099000916973879352) (lf 15906726061) (lf 15906726061))) (node (node (lf 14161436819) (lf 3195235) (lf 1062952873400696868) (lf 14161436819)) (node (lf 1089971177395601554) (lf 9150359758868735950864) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 51133264076821) (lf 8855419057754612645974) (lf 51133264076821) (lf 51133264076821)) (node (lf 8121131093) (lf 972892974609006674) (lf 8121131093) (lf 8121131093))) (node (node (lf 51131384569877) (lf 963859940119330832) (lf 8117414162626811232298) (lf 51131384569877)) (node (lf 103916399648939) (lf 8043555121041219354652) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725987057755) (lf 122604942393356) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846119099) (lf 9002776794681489833992) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 13221568645) (lf 9482761497348356702400) (lf 7748380189865518874644) (lf 13221568645)) (node (lf 1035927981531652258) (lf 963877534855512118) (lf 7969939299124273365052) (lf 1035927981531652258)) (node (lf 1630279) (lf 1135001672419541036) (lf 1630279) (lf 1630279)) (node (lf 16443613413) (lf 134148203995172) (lf 16443613413) (lf 16443613413))) (node (node (lf 11610988677) (lf 3227975) (lf 945847186716147748) (lf 11610988677)) (node (lf 130304812884109) (lf 1008923975214694486) (lf 1062968266563846232) (lf 130304812884109)) (node (lf 100949364644899552838074382) (lf 1080969471202066496) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16175194319) (lf 122608700489796) (lf 16175194319) (lf 16175194319))) (node (node (lf 1499287) (lf 3277173) (lf 120952453726244) (lf 1499287)) (node (lf 3825508373) (lf 9150404794865009737744) (lf 3825508373) (lf 3825508373)) (node (lf 103367511432038939215151174) (lf 105015977697340) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986667575) (lf 1099000919121363032) (lf 7986667575) (lf 7986667575))) (node (node (lf 121508719763613) (lf 878301993364799516) (lf 8117414167024857743410) (lf 121508719763613)) (node (lf 4094124061) (lf 8855301932278463594524) (lf 4094124061) (lf 4094124061)) (node (lf 16980386013) (lf 1004396185324437524) (lf 16980386013) (lf 16980386013)) (node (lf 139105067245789) (lf 990866691792273416) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 11208417415) (lf 3293453) (lf 828743700665794580) (lf 11208417415)) (node (lf 860197) (lf 963877535123947578) (lf 8117477227315245695044) (lf 860197)) (node (lf 14564237449) (lf 8855256906177794457646) (lf 14564237449) (lf 14564237449)) (node (lf 7584161895) (lf 1098983323579875366) (lf 7584161895) (lf 7584161895))) (node (node (lf 13892706439) (lf 3293521) (lf 93465468026916) (lf 13892706439)) (node (lf 8781505959233624260750) (lf 1117015863829921888) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1513271052884099088) (lf 1008919572671791182) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 111225898279995991999184976) (lf 1004418178912763974) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 14563844233) (lf 3359103) (lf 1099008059235991588) (lf 14563844233)) (node (lf 93696104730989123407757334) (lf 8043708236831480463376) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 66526963769429) (lf 1004410478170505224) (lf 66526963769429) (lf 66526963769429)) (node (lf 70926621024345) (lf 6567671468958578475016) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 516111) (lf 1134996726765027356) (lf 7453331383668640809016) (lf 516111)) (node (lf 139101174472891) (lf 8855401011470265925660) (lf 139101174472891) (lf 139101174472891)) (node (lf 70925010313297) (lf 105013293416468) (lf 70925010313297) (lf 70925010313297)) (node (lf 9445872513900345000124) (lf 972854491231846412) (lf 9445872513900345000124) (lf 9445872513900345000124))))) (node (node (node (node (lf 155659) (lf 2056383) (lf 846753701128798220) (lf 155659)) (node (lf 4362346513) (lf 1116999921515298860) (lf 1098979471933440056) (lf 4362346513)) (node (lf 1564847) (lf 8264961094718503436332) (lf 1564847) (lf 1564847)) (node (lf 106994141370981130044981282) (lf 122608163455012) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 11476787339) (lf 3375413) (lf 9002902902068126203924) (lf 11476787339)) (node (lf 129205167022219) (lf 113255335444515) (lf 8117513257211776352326) (lf 129205167022219)) (node (lf 129207314768011) (lf 1080963973643927606) (lf 129207314768011) (lf 129207314768011)) (node (lf 1941613) (lf 1062972119552196658) (lf 1941613) (lf 1941613))) (node (node (lf 1204243) (lf 3539291) (lf 990893079265738788) (lf 1204243)) (node (lf 7583834129) (lf 9150287701274697891856) (lf 7583834129) (lf 7583834129)) (node (lf 51133264076883) (lf 1080981565829988436) (lf 51133264076883) (lf 51133264076883)) (node (lf 16846315699) (lf 122609103339594) (lf 16846315699) (lf 16846315699))) (node (node (lf 12550643867) (lf 819744752043212816) (lf 91266445082662) (lf 12550643867)) (node (lf 8120705081) (lf 9150593946049359642640) (lf 8120705081) (lf 8120705081)) (node (lf 104575551798932480008470554) (lf 122604942032908) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8389615707) (lf 972852292208590856) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 872488965) (lf 8657969249) (lf 882786895388770324) (lf 872488965)) (node (lf 1368227) (lf 1116988376039227438) (lf 9002893916859104002108) (lf 1368227)) (node (lf 1614019) (lf 9298023798844391161900) (lf 1614019) (lf 1614019)) (node (lf 8929278100447367282850) (lf 122610042732580) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 95117487743115) (lf 3440961) (lf 9003001981259928535060) (lf 95117487743115)) (node (lf 59926403964941) (lf 117660831105108) (lf 1098997064119550032) (lf 59926403964941)) (node (lf 1062970471896088716) (lf 8043744288718243676218) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 139104396091565) (lf 1004413780195098684) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1946329093) (lf 3178857) (lf 972885277557686308) (lf 1946329093)) (node (lf 3825623077) (lf 7084333429808762830864) (lf 3825623077) (lf 3825623077)) (node (lf 64327672045637) (lf 9150593984532266614870) (lf 64327672045637) (lf 64327672045637)) (node (lf 139104933028069) (lf 122609640210514) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 85837127663781805736280084) (lf 1008895936393117712) (lf 9003001993354556440618) (lf 85837127663781805736280084)) (node (lf 138001394393259) (lf 9297933718055750565916) (lf 138001394393259) (lf 138001394393259)) (node (lf 68725718605853) (lf 1004421473555382284) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727732019261) (lf 9002839845076273135624) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 882786900221427845) (lf 3219847) (lf 8707628896098669903892) (lf 882786900221427845)) (node (lf 319525) (lf 1080971125167358006) (lf 8117540273311982485564) (lf 319525)) (node (lf 12027736546106338197510) (lf 9150548925446248644652) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1892455) (lf 860288695038050342) (lf 1892455) (lf 1892455))) (node (node (lf 3154255887) (lf 3162443) (lf 1062940778772611108) (lf 3154255887)) (node (lf 1062952877763674252) (lf 1117010368419266646) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 131405532684431) (lf 8265105220901695832128) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040911055) (lf 1004421477313478724) (lf 16040911055) (lf 16040911055))) (node (node (lf 12282159239) (lf 3424633) (lf 972892974139195428) (lf 12282159239)) (node (lf 7852236837) (lf 8855274904083629555728) (lf 7852236837) (lf 7852236837)) (node (lf 119311441748167) (lf 630578720997998600) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712130743) (lf 1062972122370768988) (lf 16712130743) (lf 16712130743))) (node (node (lf 121508719730829) (lf 878307490923020316) (lf 8117459203021131530290) (lf 121508719730829)) (node (lf 68723570860061) (lf 7896134290838605381660) (lf 68723570860061) (lf 68723570860061)) (node (lf 1135030266232520860) (lf 1004406080929234964) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 139105067049149) (lf 8707529812508821061644) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 1188959098322862084) (lf 3227925) (lf 828743702276407316) (lf 1188959098322862084)) (node (lf 466953) (lf 1080966176089964602) (lf 1098986069003206724) (lf 466953)) (node (lf 118760544960648) (lf 864786791604420654) (lf 118760544960648) (lf 118760544960648)) (node (lf 1925227) (lf 1099000916034355242) (lf 1925227) (lf 1925227))) (node (node (lf 44531361898505) (lf 3227987) (lf 846774590507466788) (lf 44531361898505)) (node (lf 7583686701) (lf 1117024657037197347) (lf 7583686701) (lf 7583686701)) (node (lf 50033618231379) (lf 8043744299713359953998) (lf 50033618231379) (lf 50033618231379)) (node (lf 140753663541484) (lf 1004423676470984774) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 14564139169) (lf 3473791) (lf 6936777503711955402790) (lf 14564139169)) (node (lf 135801968418983) (lf 9298086833846011674640) (lf 135801968418983) (lf 135801968418983)) (node (lf 1549304248956297302) (lf 1004413776705437704) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 113643749955258445950812216) (lf 9002641686692668473352) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1319055) (lf 819749701120606252) (lf 846777891995222072) (lf 1319055)) (node (lf 106115557073053) (lf 9150593952646429409308) (lf 106115557073053) (lf 106115557073053)) (node (lf 106390194929471084095537232) (lf 1062972117538930708) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 1056891) (lf 1098955282677268492) (lf 1056891) (lf 1056891))))) (node (node (node (node (lf 1204357) (lf 1958111) (lf 972854492306014220) (lf 1204357)) (node (lf 10805813393) (lf 878301994572759086) (lf 9002956965054864048184) (lf 10805813393)) (node (lf 106115557171361) (lf 7084387488397454164012) (lf 106115557171361) (lf 106115557171361)) (node (lf 1876163) (lf 108858027065380) (lf 1876163) (lf 1876163))) (node (node (lf 13624500363) (lf 3408183) (lf 990873288056635412) (lf 13624500363)) (node (lf 8633913990596238000266) (lf 963883583041880142) (lf 1062958370959196230) (lf 8633913990596238000266)) (node (lf 13624713357) (lf 8265123229802647207990) (lf 13624713357) (lf 13624713357)) (node (lf 13429788193594314408036) (lf 1004411580903374904) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10134659219) (lf 3375457) (lf 882808885621522468) (lf 10134659219)) (node (lf 7717969971) (lf 6862963493724590800912) (lf 7717969971) (lf 7717969971)) (node (lf 51132995625029) (lf 1117012562409111636) (lf 51132995625029) (lf 51132995625029)) (node (lf 68727597867123) (lf 1099000918181838922) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 12550627467) (lf 864770297587589136) (lf 9002983976757023670310) (lf 12550627467)) (node (lf 16711688377) (lf 9298275985030361579536) (lf 16711688377) (lf 16711688377)) (node (lf 138003542139091) (lf 846753702135431180) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980599027) (lf 1098953083654012936) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 1409392645) (lf 17249050849) (lf 945837291111481364) (lf 1409392645)) (node (lf 1368103) (lf 837769597188259894) (lf 909830485801779260) (lf 1368103)) (node (lf 1613893) (lf 8265069181109560524844) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 6979837988) (lf 7047258181) (lf 7047258181))) (node (node (lf 11610988683) (lf 3178821) (lf 765703198936973348) (lf 11610988683)) (node (lf 4094009357) (lf 123158389325908) (lf 8117540285406610391122) (lf 4094009357)) (node (lf 61028331806795) (lf 9298239979323086733370) (lf 61028331806795) (lf 61028331806795)) (node (lf 16980484269) (lf 122608163815484) (lf 16980484269) (lf 16980484269))) (node (node (lf 10537312389) (lf 3178861) (lf 1098986069003108388) (lf 10537312389)) (node (lf 4094058517) (lf 8264925050528321617936) (lf 4094058517) (lf 4094058517)) (node (lf 102762974726248130400632900) (lf 9150593986731289870426) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 136355885498596) (lf 1099000918718709842) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 86322065875085) (lf 1116982327450206224) (lf 828760193340211250) (lf 86322065875085)) (node (lf 9224227824150620029082) (lf 9297942725255005323292) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725718556701) (lf 1062926485121916940) (lf 68725718556701) (lf 68725718556701)) (node (lf 68726792364093) (lf 8707709954294892953608) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 2617434119) (lf 3293443) (lf 7305712375291212873748) (lf 2617434119)) (node (lf 466983) (lf 1135014320695902262) (lf 9003002003250161090620) (lf 466983)) (node (lf 13893165191) (lf 9298140892434703007788) (lf 13893165191) (lf 13893165191)) (node (lf 7047274535) (lf 122606687223846) (lf 7047274535) (lf 7047274535))) (node (node (lf 5301985295) (lf 3342667) (lf 846770192460890148) (lf 5301985295)) (node (lf 96218744414351) (lf 1008926176385433690) (lf 96218744414351) (lf 96218744414351)) (node (lf 1071978770998018190) (lf 9150566950839874437184) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1974385) (lf 122608700686404) (lf 1974385) (lf 1974385))) (node (node (lf 12416376981) (lf 3187075) (lf 990910671452045348) (lf 12416376981)) (node (lf 11363716799950966112292) (lf 7896071233846752313360) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 8191327264458147414166) (lf 105012487553032) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577781943) (lf 129757338239080) (lf 16577781943) (lf 16577781943))) (node (node (lf 8117414157133615939724) (lf 963859940924637212) (lf 1098976173398556722) (lf 8117414157133615939724)) (node (lf 68723839311917) (lf 963856087936303132) (lf 68723839311917) (lf 68723839311917)) (node (lf 778327) (lf 909808494965243924) (lf 778327) (lf 778327)) (node (lf 141304224653501) (lf 801717702841630732) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 9731907717) (lf 3391773) (lf 7969840197942238478356) (lf 9731907717)) (node (lf 1400875) (lf 1135014320964337722) (lf 9002956971651933814852) (lf 1400875)) (node (lf 50033081278475) (lf 981880382318870574) (lf 50033081278475) (lf 50033081278475)) (node (lf 7315742763) (lf 1004406082942500914) (lf 7315742763) (lf 7315742763))) (node (node (lf 44532435656713) (lf 3408215) (lf 972875381952888868) (lf 44532435656713)) (node (lf 4362461201) (lf 1135039058432458864) (lf 4362461201) (lf 4362461201)) (node (lf 102158438020456222141603906) (lf 9298122896727891165262) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7852679251) (lf 1062972120894373958) (lf 7852679251) (lf 7852679251))) (node (node (lf 972878685320429716) (lf 95668450910254) (lf 828753597881057318) (lf 972878685320429716)) (node (lf 9076653869361651826838) (lf 1080943082922999824) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777879) (lf 1004421473286946824) (lf 1777879) (lf 1777879)) (node (lf 136905775554745) (lf 6789068426640514777096) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1269903) (lf 878307491996762156) (lf 7969876246530466807864) (lf 1269903)) (node (lf 864795044787617948) (lf 6715398563727063498796) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 106390194929471083827036192) (lf 105014500835364) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 1007727) (lf 8707610877302113878028) (lf 1007727) (lf 1007727))))) (node (node (node (node (lf 1204359) (lf 2105473) (lf 1062926485121990668) (lf 1204359)) (node (lf 1581217) (lf 927848737299611694) (lf 9003002001051137835064) (lf 1581217)) (node (lf 9445602264933595545760) (lf 9150422824656682041388) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1892547) (lf 122609103093796) (lf 1892547) (lf 1892547))) (node (node (lf 15944059559941) (lf 3359035) (lf 7969939277134040809492) (lf 15944059559941)) (node (lf 4094009387) (lf 1008919579315667022) (lf 9002956974950468698186) (lf 4094009387)) (node (lf 15906611397) (lf 8855301948771138011194) (lf 15906611397) (lf 15906611397)) (node (lf 13429788193594314358828) (lf 1004421476508172344) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 12013723795) (lf 3490145) (lf 945859281344233508) (lf 12013723795)) (node (lf 133602945163411) (lf 7895981161854204739600) (lf 133602945163411) (lf 133602945163411)) (node (lf 46734814781461) (lf 1135030259721961556) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727597867093) (lf 6980100176) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1286173) (lf 927831143100301328) (lf 1098969576328986662) (lf 1286173)) (node (lf 94902964506261946789871642) (lf 7084324429206577840156) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 9224371956933029609626) (lf 891789698409218060) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846315739) (lf 8117315064743311228936) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 4630683653) (lf 17249018049) (lf 1062930883167944724) (lf 4630683653)) (node (lf 100617059360903) (lf 927841589735833654) (lf 990895278289190972) (lf 100617059360903)) (node (lf 11953940565910645915652) (lf 981879282807242796) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7315693605) (lf 129755190755364) (lf 7315693605) (lf 7315693605))) (node (node (lf 10537279629) (lf 3293509) (lf 882796790993436708) (lf 10537279629)) (node (lf 59926403915789) (lf 138549404860500) (lf 1098993765584797778) (lf 59926403915789)) (node (lf 61028197556295) (lf 8855365002464456196160) (lf 61028197556295) (lf 61028197556295)) (node (lf 7584210991) (lf 891820484734795844) (lf 7584210991) (lf 7584210991))) (node (node (lf 5838659591) (lf 3342701) (lf 111057654333476) (lf 5838659591)) (node (lf 7852154901) (lf 7084369458605781860368) (lf 7852154901) (lf 7852154901)) (node (lf 48934106587207) (lf 9150666047623862812768) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121147507) (lf 122610042863704) (lf 8121147507) (lf 8121147507))) (node (node (lf 121508719730843) (lf 774708756574732316) (lf 8707691962986127622194) (lf 121508719730843)) (node (lf 4362575931) (lf 9297996768450533867548) (lf 4362575931) (lf 4362575931)) (node (lf 139103322218715) (lf 81370236092436) (lf 139103322218715) (lf 139103322218715)) (node (lf 114852675792889672121417788) (lf 74773770665992) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 11208302727) (lf 3227913) (lf 8707664924895688933396) (lf 11208302727)) (node (lf 7046897703) (lf 927848738104918074) (lf 7969885260326791331908) (lf 7046897703)) (node (lf 8486466157489704943750) (lf 9150666019036560490540) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911015) (lf 1004423674323501094) (lf 16040911015) (lf 16040911015))) (node (node (lf 13892722831) (lf 3178833) (lf 93463857414180) (lf 13892722831)) (node (lf 855780147877691534) (lf 1135026963804553306) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 62127843434513) (lf 9150666030031676768320) (lf 62127843434513) (lf 62127843434513)) (node (lf 7584194665) (lf 1099000917779185732) (lf 7584194665) (lf 7584194665))) (node (node (lf 10805747849) (lf 3416479) (lf 120953259130916) (lf 10805747849)) (node (lf 31339772796967) (lf 9150449830861283524624) (lf 31339772796967) (lf 31339772796967)) (node (lf 1777753) (lf 1004400582565707784) (lf 1777753) (lf 1777753)) (node (lf 66528440295513) (lf 1099008066416705644) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 270359) (lf 1008913529384468508) (lf 1062947375842918450) (lf 270359)) (node (lf 8389107741) (lf 1116978477548601372) (lf 8389107741) (lf 8389107741)) (node (lf 1827031) (lf 972858889748545556) (lf 1827031) (lf 1827031)) (node (lf 139104664395965) (lf 891789696731217932) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 2885787659) (lf 3359007) (lf 7305793440084505690132) (lf 2885787659)) (node (lf 90068884478223274941366282) (lf 963877535526600768) (lf 990899677141106756) (lf 90068884478223274941366282)) (node (lf 12175328513094792527882) (lf 9150666020136072118318) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16846266603) (lf 122607492530226) (lf 16846266603) (lf 16846266603))) (node (node (lf 79724190736521) (lf 3211609) (lf 1098976173398310948) (lf 79724190736521)) (node (lf 368657) (lf 6346382602065745772560) (lf 368657) (lf 368657)) (node (lf 120410953375891) (lf 9298140911126400680014) (lf 120410953375891) (lf 120410953375891)) (node (lf 7718199347) (lf 122609103142986) (lf 7718199347) (lf 7718199347))) (node (node (lf 1269787) (lf 119857706909763) (lf 846767996390572070) (lf 1269787)) (node (lf 466999) (lf 8265105194513416765456) (lf 466999) (lf 466999)) (node (lf 16711950553) (lf 74773770788872) (lf 16711950553) (lf 16711950553)) (node (lf 136905641107641) (lf 9002677715489687502856) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1826967) (lf 963877534184423468) (lf 891813888269008952) (lf 1826967)) (node (lf 1135012671898615964) (lf 7895990184446622285868) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 1153045214564941984) (lf 93464864047140) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2105595) (lf 8707628891700623392780) (lf 2105595) (lf 2105595)))))) (node (node (node (node (node (lf 286725) (lf 2056439) (lf 7969822179145682452492) (lf 286725)) (node (lf 2214830097) (lf 1080958479508570156) (lf 990893079265935416) (lf 2214830097)) (node (lf 1581247) (lf 6863008545114027376684) (lf 1581247) (lf 1581247)) (node (lf 843811) (lf 122607894986788) (lf 843811) (lf 843811))) (node (node (lf 10403029131) (lf 3309867) (lf 882786897804951572) (lf 10403029131)) (node (lf 102815948431499) (lf 1116999922857476160) (lf 9003074065242245660740) (lf 102815948431499)) (node (lf 15772377291) (lf 9150512902146787754038) (lf 15772377291) (lf 15772377291)) (node (lf 16846250155) (lf 97863514972210) (lf 16846250155) (lf 16846250155))) (node (node (lf 87970662170764) (lf 3391835) (lf 101160438923300) (lf 87970662170764)) (node (lf 532497) (lf 8043483056850111528976) (lf 532497) (lf 532497)) (node (lf 1089988771729391762) (lf 9298239990318203011150) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577880275) (lf 990902975072010314) (lf 16577880275) (lf 16577880275))) (node (node (lf 6107389979) (lf 878296495001272336) (lf 9002893904764476096550) (lf 6107389979)) (node (lf 532537) (lf 9150566924451595370512) (lf 532537) (lf 532537)) (node (lf 51133398278171) (lf 1099000913752653832) (lf 51133398278171) (lf 51133398278171)) (node (lf 1153058410315055288) (lf 846751500763168776) (lf 1153058410315055288) (lf 1153058410315055288)))) (node (node (node (lf 1335443) (lf 8658034801) (lf 801722100888141844) (lf 1335443)) (node (lf 319523) (lf 1008913530592428078) (lf 7969876248729490063420) (lf 319523)) (node (lf 581699) (lf 8265006130714777223212) (lf 581699) (lf 581699)) (node (lf 1990851) (lf 122609640030244) (lf 1990851) (lf 1990851))) (node (node (lf 9887652997285959254020) (lf 3350935) (lf 972858890352525332) (lf 9887652997285959254020)) (node (lf 59926403964965) (lf 1135020366734786638) (lf 990910671452045392) (lf 59926403964965)) (node (lf 120959836651660) (lf 1008908577555513402) (lf 120959836651660) (lf 120959836651660)) (node (lf 139104396091621) (lf 1004410481660166204) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 7748434236364146507923) (lf 3228003) (lf 1098981670956531748) (lf 7748434236364146507923)) (node (lf 1089973376418857106) (lf 9297933711458680799248) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 64327403610181) (lf 9150566962934502342742) (lf 64327403610181) (lf 64327403610181)) (node (lf 8389566549) (lf 1004421478253002834) (lf 8389566549) (lf 8389566549))) (node (node (lf 51131384569869) (lf 963877532305375248) (lf 846770195413827626) (lf 51131384569869)) (node (lf 103916399648923) (lf 8264916049926136627228) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332555816989) (lf 945832893937762316) (lf 53332555816989) (lf 53332555816989)) (node (lf 9298289549712696230074) (lf 801715507442368520) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 10000375941) (lf 3162371) (lf 7969741118750436147220) (lf 10000375941)) (node (lf 1035923583015338118) (lf 981891933365026870) (lf 8117513251714218213436) (lf 1035923583015338118)) (node (lf 56630687948871) (lf 8043744281021662281772) (lf 56630687948871) (lf 56630687948871)) (node (lf 15906676933) (lf 134155384815652) (lf 15906676933) (lf 15906676933))) (node (node (lf 11611119757) (lf 3260743) (lf 972868784883023908) (lf 11611119757)) (node (lf 103365704237196) (lf 1008923977362178134) (lf 1098997064119681112) (lf 103365704237196)) (node (lf 131405532717255) (lf 1116998268757901376) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194287) (lf 945863680263340100) (lf 16175194287) (lf 16175194287))) (node (node (lf 1761431) (lf 3252619) (lf 6979977252) (lf 1761431)) (node (lf 7852204069) (lf 7084387473004291375120) (lf 7852204069) (lf 7852204069)) (node (lf 103366625961301253300994070) (lf 122609103093823) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16712130803) (lf 120953259155548) (lf 16712130803) (lf 16712130803))) (node (node (lf 103914386137229) (lf 837759151358033948) (lf 846774593460338738) (lf 103914386137229)) (node (lf 8389107771) (lf 9150449837458353291292) (lf 8389107771) (lf 8389107771)) (node (lf 15101304989) (lf 1004400583371014164) (lf 15101304989) (lf 15101304989)) (node (lf 139105067245757) (lf 1062924286098735112) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 13355901063) (lf 3326221) (lf 7748461254658811691028) (lf 13355901063)) (node (lf 3825508361) (lf 981886984287633466) (lf 9002920942854914785348) (lf 3825508361)) (node (lf 14497136836) (lf 837765193840148526) (lf 14497136836) (lf 14497136836)) (node (lf 8121032807) (lf 1099000915765919782) (lf 8121032807) (lf 8121032807))) (node (node (lf 13892968591) (lf 3342673) (lf 1062942977795899428) (lf 13892968591)) (node (lf 385069) (lf 1117015865977405536) (lf 385069) (lf 385069)) (node (lf 12396716473473078771728) (lf 1080977167783460942) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 140753663541484) (lf 972886377539240006) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 14564139157) (lf 3383707) (lf 6936741474914936373286) (lf 14564139157)) (node (lf 101717107957927) (lf 8265069165716397735952) (lf 101717107957927) (lf 101717107957927)) (node (lf 12691900407449987498068) (lf 891787499385962504) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 66527500640313) (lf 6936606350433440595976) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 86441664369572614215221262) (lf 1135014318951071772) (lf 846777890384609336) (lf 86441664369572614215221262)) (node (lf 103916399599773) (lf 8265123215508996046876) (lf 103916399599773) (lf 103916399599773)) (node (lf 53332555735073) (lf 81370840555540) (lf 53332555735073) (lf 53332555735073)) (node (lf 9445872513899808129212) (lf 990868890009763852) (lf 9445872513899808129212) (lf 9445872513899808129212))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2023663) (lf 846753702739410956) (lf 77978150488493595035746308)) (node (lf 6509830161) (lf 1135001675037114412) (lf 7969939296925250109496) (lf 6509830161)) (node (lf 1581121) (lf 8855256905078282829868) (lf 1581121) (lf 1581121)) (node (lf 1892581) (lf 107764957872164) (lf 1892581) (lf 1892581))) (node (node (lf 13624270987) (lf 3391797) (lf 7748542319452104507412) (lf 13624270987)) (node (lf 6862972516324592599178) (lf 113260637093966) (lf 9002956972751445442630) (lf 6862972516324592599178)) (node (lf 8634058124478159274122) (lf 1135007169977679926) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727060930661) (lf 1099000916571226162) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 3422724115) (lf 3244381) (lf 101162049536036) (lf 3422724115)) (node (lf 1466419) (lf 9297861653864642740240) (lf 1466419) (lf 1466419)) (node (lf 48933972369477) (lf 1135024762163740756) (lf 48933972369477) (lf 48933972369477)) (node (lf 16309182643) (lf 1062960569982378058) (lf 16309182643) (lf 16309182643))) (node (node (lf 14698127515) (lf 878301992559493136) (lf 945847188192903206) (lf 14698127515)) (node (lf 12953526455) (lf 9298167898639304491024) (lf 12953526455) (lf 12953526455)) (node (lf 104576584825608357357961242) (lf 1004393985764278284) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389615675) (lf 990866690986508296) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1409359877) (lf 8657838145) (lf 891794094777729044) (lf 1409359877)) (node (lf 1400995) (lf 1116999921649516590) (lf 891816087292264508) (lf 1400995)) (node (lf 1630403) (lf 927836086876094508) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 120959097602084) (lf 1876069) (lf 1876069))) (node (node (lf 9731940491) (lf 3506497) (lf 1062930883168501780) (lf 9731940491)) (node (lf 4094009381) (lf 119857706909780) (lf 1098999263142838352) (lf 4094009381)) (node (lf 129757137633420) (lf 8265105217603160948794) (lf 129757137633420) (lf 129757137633420)) (node (lf 16175177901) (lf 122608163618876) (lf 16175177901) (lf 16175177901))) (node (node (lf 5704491029) (lf 3211625) (lf 990899676335603748) (lf 5704491029)) (node (lf 3825623061) (lf 7600842263873569800208) (lf 3825623061) (lf 3825623061)) (node (lf 51132995510293) (lf 9298167937122211463254) (lf 51132995510293) (lf 51132995510293)) (node (lf 1135043461982863588) (lf 1062964968028889170) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 85837127663781805736280076) (lf 1008913528579162128) (lf 9003074050948594499626) (lf 85837127663781805736280076)) (node (lf 138001260109995) (lf 7084333436405832597532) (lf 138001260109995) (lf 138001260109995)) (node (lf 68725987057749) (lf 990868890211549196) (lf 68725987057749) (lf 68725987057749)) (node (lf 68727329366109) (lf 846751502105542664) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1105927) (lf 3252619) (lf 9002776801278559600660) (lf 1105927)) (node (lf 3825524773) (lf 1116992774085738550) (lf 972880880585080892) (lf 3825524773)) (node (lf 12027736550504384708614) (lf 8265123224305089069100) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449944167) (lf 1004403883113906214) (lf 7449944167) (lf 7449944167))) (node (node (lf 5301739535) (lf 3195211) (lf 1098969576328445988) (lf 5301739535)) (node (lf 129754989961356) (lf 1135024764781297750) (lf 129754989961356) (lf 129754989961356)) (node (lf 1071978770998051014) (lf 8855401031261475225664) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16040911023) (lf 990899676537126980) (lf 16040911023) (lf 16040911023))) (node (node (lf 14429642887) (lf 3449251) (lf 990907372917112868) (lf 14429642887)) (node (lf 7852236821) (lf 9150422809263519252496) (lf 7852236821) (lf 7852236821)) (node (lf 135804116164807) (lf 1004379691844468744) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577880279) (lf 1098999263142862940) (lf 16577880279) (lf 16577880279))) (node (node (lf 6936696433977169445004) (lf 927848736091652124) (lf 9002902918560800620594) (lf 6936696433977169445004)) (node (lf 4362575917) (lf 8043708243428550230044) (lf 4362575917) (lf 4362575917)) (node (lf 1826911) (lf 882786897200971796) (lf 1826911) (lf 1826911)) (node (lf 141304224719085) (lf 9002677717688710758412) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 9731907719) (lf 3277077) (lf 9002839851673342902292) (lf 9731907719)) (node (lf 860217) (lf 1080971125435793466) (lf 7969939303522319876164) (lf 860217)) (node (lf 14497136776) (lf 8855301942174068244526) (lf 14497136776) (lf 14497136776)) (node (lf 7449976939) (lf 1004403883919212594) (lf 7449976939) (lf 7449976939))) (node (node (lf 1140957193) (lf 3277139) (lf 891810587452260388) (lf 1140957193)) (node (lf 532527) (lf 1117024659922944112) (lf 532527) (lf 532527)) (node (lf 63228026200147) (lf 8265105228598277226574) (lf 63228026200147) (lf 63228026200147)) (node (lf 17181843694) (lf 108858631249990) (lf 17181843694) (lf 17181843694))) (node (node (lf 14564139145) (lf 3506559) (lf 801732000116785190) (lf 14564139145)) (node (lf 7010591510958326464662) (lf 963849490866536464) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101272279) (lf 122604673957896) (lf 15101272279) (lf 15101272279)) (node (lf 113643491687329514818043960) (lf 666607514057605128) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1564833) (lf 878301994438541356) (lf 8707709980683172020280) (lf 1564833)) (node (lf 139101174472877) (lf 9298167905236374257692) (lf 139101174472877) (lf 139101174472877)) (node (lf 106389051217826615441096736) (lf 1098959680724262932) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 1056887) (lf 6272640659568023879692) (lf 1056887) (lf 1056887))))) (node (node (node (node (lf 1335429) (lf 1958079) (lf 9002983962463372509196) (lf 1335429)) (node (lf 12953329821) (lf 837765199141748782) (lf 8117540271112959230008) (lf 12953329821)) (node (lf 141300197728441) (lf 837764094328520748) (lf 141300197728441) (lf 141300197728441)) (node (lf 1876131) (lf 122608834625572) (lf 1876131) (lf 1876131))) (node (node (lf 7453250302387237781643) (lf 3424567) (lf 81370840432660) (lf 7453250302387237781643)) (node (lf 8633913991695749628042) (lf 981897979403911246) (lf 1098989367538090058) (lf 8633913991695749628042)) (node (lf 15906611403) (lf 9150666024534118629430) (lf 15906611403) (lf 15906611403)) (node (lf 13429734148749317144620) (lf 1004413779926663224) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 10403094675) (lf 3408225) (lf 891816085010481188) (lf 10403094675)) (node (lf 92487031319406406267060242) (lf 7084324422609508073488) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 64327672045651) (lf 1135026961187029076) (lf 64327672045651) (lf 64327672045651)) (node (lf 66528306159701) (lf 122609640030288) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 14698111115) (lf 864780748316999696) (lf 990883184466690086) (lf 14698111115)) (node (lf 136352328261814) (lf 6420241642551826022428) (lf 136352328261814) (lf 136352328261814)) (node (lf 9224371956933029675210) (lf 1004406080392364044) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980599019) (lf 6789149491433807593480) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 2483134469) (lf 17249050817) (lf 972858889278357524) (lf 2483134469)) (node (lf 3691372583) (lf 878304194132918326) (lf 8707773033276978577468) (lf 3691372583)) (node (lf 1459221260487139394) (lf 8855364991469339918380) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 7047258149) (lf 12818645028) (lf 7047258149) (lf 7047258149))) (node (node (lf 86321394720901) (lf 3195205) (lf 801731996492808228) (lf 86321394720901)) (node (lf 7315365933) (lf 131952334995540) (lf 9002984000946279481426) (lf 7315365933)) (node (lf 44535523139599) (lf 927847081992372288) (lf 44535523139599) (lf 44535523139599)) (node (lf 9298240007368016167084) (lf 1062952873400983612) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 85771907383428) (lf 3195245) (lf 108857020432420) (lf 85771907383428)) (node (lf 7852236851) (lf 8855220860888101011472) (lf 7852236851) (lf 7852236851)) (node (lf 102762089264516544363790356) (lf 9298167939321234718810) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 138554908754148) (lf 990910671653404760) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 103914386186389) (lf 1116999919636250640) (lf 7748461271151486107698) (lf 103914386186389)) (node (lf 9224227824150619963546) (lf 7084387479601361141788) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12839492374438441861204) (lf 1098955282677751820) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 114852675792889672658419804) (lf 9002857859474782650376) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 4765048839) (lf 3326211) (lf 801722102901522452) (lf 4765048839)) (node (lf 319497) (lf 864793393975787578) (lf 1062952873401057340) (lf 319497)) (node (lf 15503909063) (lf 8855446056262632734764) (lf 15503909063) (lf 15503909063)) (node (lf 7986798663) (lf 1004418176765280294) (lf 7986798663) (lf 7986798663))) (node (node (lf 9731956875) (lf 3359055) (lf 882798990016725028) (lf 9731956875)) (node (lf 131403384971431) (lf 1080983768276009050) (lf 131403384971431) (lf 131403384971431)) (node (lf 8781650092016033906830) (lf 9298140903429819285568) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129856946281) (lf 1062957271447494724) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12416376969) (lf 3219847) (lf 118754235842596) (lf 12416376969)) (node (lf 11363716799950966112276) (lf 8043645186436697161744) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 9076798002144061571222) (lf 122604673597448) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577650871) (lf 134148204068959) (lf 16577650871) (lf 16577650871))) (node (node (lf 8117414155484147122316) (lf 963877533110681628) (lf 9002983983354093436978) (lf 8117414155484147122316)) (node (lf 68723839311901) (lf 981870486714220572) (lf 68723839311901) (lf 68723839311901)) (node (lf 778319) (lf 1004413777510744084) (lf 778319) (lf 778319)) (node (lf 141304224522429) (lf 828739301008506892) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1122437) (lf 3440925) (lf 8117414150532183326740) (lf 1122437)) (node (lf 32438747504683) (lf 927848738507571264) (lf 8117540277710028996676) (lf 32438747504683)) (node (lf 58829979607051) (lf 1080959575597416494) (lf 58829979607051) (lf 58829979607051)) (node (lf 8255266891) (lf 1004410480989077554) (lf 8255266891) (lf 8255266891))) (node (node (lf 5435957257) (lf 3424599) (lf 990889780730806308) (lf 5435957257)) (node (lf 7583834159) (lf 1135039060579942512) (lf 7583834159) (lf 7583834159)) (node (lf 102158438002440724053245970) (lf 8265123242996786741326) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7852679219) (lf 1098987168514752575) (lf 7852679219) (lf 7852679219))) (node (node (lf 972878684649324680) (lf 107214866432035) (lf 9002839861568947552294) (lf 972878684649324680)) (node (lf 9076653868811560468630) (lf 1116971880478834704) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711885015) (lf 990866691188293640) (lf 16711885015) (lf 16711885015)) (node (lf 136905775325369) (lf 7231790284410349322248) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1564827) (lf 927836092177694764) (lf 8117450199120411656248) (lf 1564827)) (node (lf 1135012671898730668) (lf 6862972516317008347180) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 1153045214564942040) (lf 91265840758820) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 1007711) (lf 6789167508031340363788) (lf 1007711) (lf 1007711))))) (node (node (node (node (lf 1597575) (lf 8658067577) (lf 1098955282677825548) (lf 1597575)) (node (lf 1843361) (lf 95668451049518) (lf 1062950674377801784) (lf 1843361)) (node (lf 1153027620231151776) (lf 9297996777246626889772) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1892515) (lf 6375997476) (lf 1892515) (lf 1892515))) (node (node (lf 24740957921293) (lf 3391803) (lf 8117513229723985657876) (lf 24740957921293)) (node (lf 3020251149) (lf 1080977167783411747) (lf 9002983996548232970314) (lf 3020251149)) (node (lf 14832672909) (lf 9150449853951027707962) (lf 14832672909) (lf 14832672909)) (node (lf 139104396091627) (lf 1004423675531460664) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 14161207443) (lf 3514795) (lf 972880879511109668) (lf 14161207443)) (node (lf 133603213598867) (lf 8043555114444149587984) (lf 133603213598867) (lf 133603213598867)) (node (lf 64327135158293) (lf 1117024657037197396) (lf 64327135158293) (lf 64327135158293)) (node (lf 8389599349) (lf 14966128720) (lf 8389599349) (lf 8389599349))) (node (node (lf 15944730714125) (lf 927848735286345744) (lf 9003074048749571244070) (lf 15944730714125)) (node (lf 94905178124558541550665770) (lf 7600833263271384809500) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9224371956382669815962) (lf 1004411577950584844) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846315707) (lf 747672311913824264) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 4630814725) (lf 17248952545) (lf 1098959680723779604) (lf 4630814725)) (node (lf 127005875364007) (lf 927848737836482614) (lf 103361072988220) (lf 127005875364007)) (node (lf 11953940565910645915652) (lf 1008900880974118956) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7852564549) (lf 129749620613156) (lf 7852564549) (lf 7852564549))) (node (node (lf 11611021453) (lf 3342661) (lf 891803990382395428) (lf 11611021453)) (node (lf 103915460059277) (lf 138551552344148) (lf 9003074072938827055186) (lf 103915460059277)) (node (lf 100949364644900102929465414) (lf 9150512907644345892928) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449731119) (lf 1004411581708681284) (lf 7449731119) (lf 7449731119))) (node (node (lf 5838921751) (lf 3285391) (lf 1098989367538040868) (lf 5838921751)) (node (lf 4094107685) (lf 819734302656217104) (lf 4094107685) (lf 4094107685)) (node (lf 65426781003847) (lf 9298240000213807661152) (lf 65426781003847) (lf 65426781003847)) (node (lf 8121147495) (lf 1062968266563772504) (lf 8121147495) (lf 8121147495))) (node (node (lf 88521223348365) (lf 878296495806578716) (lf 9002839868166017318962) (lf 88521223348365)) (node (lf 35738222026781) (lf 7600923335263932383260) (lf 35738222026781) (lf 35738222026781)) (node (lf 16980353243) (lf 122605478903828) (lf 16980353243) (lf 16980353243)) (node (lf 114852565098911132447113276) (lf 1062924286098538504) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 13355786375) (lf 3326217) (lf 9002812830075578630164) (lf 13355786375)) (node (lf 7046750217) (lf 102265520816186) (lf 8117459212916736180292) (lf 7046750217)) (node (lf 14564253893) (lf 9298239971626505338924) (lf 14564253893) (lf 14564253893)) (node (lf 16577781959) (lf 105014501376038) (lf 16577781959) (lf 16577781959))) (node (node (lf 11745222795) (lf 3211601) (lf 945849385739436068) (lf 11745222795)) (node (lf 1071961176664260774) (lf 1135026965952036954) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 62128917192721) (lf 9298239982621621616704) (lf 62128917192721) (lf 62128917192721)) (node (lf 8657969261) (lf 909835982755938374) (lf 8657969261) (lf 8657969261))) (node (node (lf 12416458901) (lf 3441021) (lf 1098999263142838308) (lf 12416458901)) (node (lf 93694038668630720082395158) (lf 9298023783451228373008) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 53332287348821) (lf 846751503112175624) (lf 53332287348821) (lf 53332287348821)) (node (lf 66528306077785) (lf 5460866824533992112136) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 778273) (lf 1080953531236483100) (lf 1098976173398753330) (lf 778273)) (node (lf 68723570745373) (lf 1134992876326518812) (lf 68723570745373) (lf 68723570745373)) (node (lf 1827023) (lf 1004421474092253204) (lf 1827023) (lf 1827023)) (node (lf 139104127525053) (lf 909804095509135372) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 5033271307) (lf 3440927) (lf 882786896194338836) (lf 5033271307)) (node (lf 90068884532266470469812234) (lf 981891934036115520) (lf 8707854102468317904964) (lf 90068884532266470469812234)) (node (lf 12175328519691862294538) (lf 9298239972726016966702) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 15906726091) (lf 1004418177570586674) (lf 15906726091) (lf 15906726091))) (node (node (lf 88520417976457) (lf 3227993) (lf 846777889042399268) (lf 88520417976457)) (node (lf 925741) (lf 6420169578360718196752) (lf 925741) (lf 925741)) (node (lf 133605092909203) (lf 8855446074954330406990) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577896691) (lf 945866978798223434) (lf 16577896691) (lf 16577896691))) (node (node (lf 1946378259) (lf 123158389325859) (lf 9002857875967457067046) (lf 1946378259)) (node (lf 8120639543) (lf 8855401004873196158992) (lf 8120639543) (lf 8120639543)) (node (lf 2040025) (lf 122604674154504) (lf 2040025) (lf 2040025)) (node (lf 1153058410315284696) (lf 747672307484622856) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1564815) (lf 981879287706239020) (lf 9002902921859335503928) (lf 1564815)) (node (lf 532543) (lf 8264925065921484406828) (lf 532543) (lf 532543)) (node (lf 1153045214564909216) (lf 122606955348004) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 2105591) (lf 9002776796880513089548) (lf 2105591) (lf 2105591)))))) (node (node (node (node (node (lf 548869) (lf 2056431) (lf 828739304229896204) (lf 548869)) (node (lf 4362346525) (lf 1080971124496269356) (lf 101162049732664) (lf 4362346525)) (node (lf 1564859) (lf 7084369473998944649260) (lf 1564859) (lf 1564859)) (node (lf 942187) (lf 105015977410596) (lf 942187) (lf 942187))) (node (node (lf 11476770955) (lf 3326251) (lf 9002893894868871446548) (lf 11476770955)) (node (lf 129205167038635) (lf 1135012670153392192) (lf 1098987168514834502) (lf 129205167038635)) (node (lf 14698504331) (lf 981884780365381686) (lf 14698504331) (lf 14698504331)) (node (lf 15772246187) (lf 122607492726834) (lf 15772246187) (lf 15772246187))) (node (node (lf 87970662170760) (lf 3440987) (lf 945857082320945188) (lf 87970662170760)) (node (lf 925761) (lf 8264843985735028801552) (lf 925761) (lf 925761)) (node (lf 1089990970752647314) (lf 981902372551442516) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577880243) (lf 1004423676739420234) (lf 16577880243) (lf 16577880243))) (node (node (lf 10537361555) (lf 783715955024183312) (lf 891803992664358950) (lf 10537361555)) (node (lf 8120705081) (lf 9298140877041540218896) (lf 8120705081) (lf 8120705081)) (node (lf 67626072694859) (lf 105012755988492) (lf 67626072694859) (lf 67626072694859)) (node (lf 1153058410180837560) (lf 882780298319003656) (lf 1153058410180837560) (lf 1153058410180837560)))) (node (node (node (lf 1597587) (lf 8658034785) (lf 828743699055018004) (lf 1597587)) (node (lf 352291) (lf 1080959579020197934) (lf 8117450201319434911804) (lf 352291)) (node (lf 614467) (lf 8855301941074556616748) (lf 614467) (lf 614467)) (node (lf 1990819) (lf 118760074313764) (lf 1990819) (lf 1990819))) (node (node (lf 9887652997286160605188) (lf 3375425) (lf 9002983966861419020308) (lf 9887652997286160605188)) (node (lf 33538124898317) (lf 1135020368882270286) (lf 118754235842640) (lf 33538124898317)) (node (lf 129755929673868) (lf 1080966172667183162) (lf 129755929673868) (lf 129755929673868)) (node (lf 16175177957) (lf 1004411581171810364) (lf 16175177957) (lf 16175177957))) (node (node (lf 1220629) (lf 3309923) (lf 107757508788260) (lf 1220629)) (node (lf 8929061901273685835922) (lf 6715398548333900709904) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 48933972254741) (lf 9298140915524447191126) (lf 48933972254741) (lf 48933972254741)) (node (lf 112434676557187077582389332) (lf 1004423677276291154) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 85835946946058649289785356) (lf 981874338628845584) (lf 8117513241818613563434) (lf 85835946946058649289785356)) (node (lf 138001394393267) (lf 8855211860285916020764) (lf 138001394393267) (lf 138001394393267)) (node (lf 68725718605909) (lf 1004418175020449804) (lf 68725718605909) (lf 68725718605909)) (node (lf 2072701) (lf 9002812823478508863496) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13221601413) (lf 3187075) (lf 747678908983590932) (lf 13221601413)) (node (lf 1035927981061849222) (lf 1008913531129298998) (lf 945859282820808764) (lf 1035927981061849222)) (node (lf 12027736550504854511682) (lf 8265105209906579554348) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16443547845) (lf 860285396503117862) (lf 16443547845) (lf 16443547845))) (node (node (lf 6346382602072256233604) (lf 3293511) (lf 990883183660941348) (lf 6346382602072256233604)) (node (lf 129754989961386) (lf 1080981569252753494) (lf 1098999263142936668) (lf 129754989961386)) (node (lf 113813078204559) (lf 1135012667535818816) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040943823) (lf 1004418178778546244) (lf 16040943823) (lf 16040943823))) (node (node (lf 12282159251) (lf 3375481) (lf 129749620490276) (lf 12282159251)) (node (lf 7852204053) (lf 837748701165731856) (lf 7852204053) (lf 7852204053)) (node (lf 103367511432038939215151126) (lf 14966128703) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130791) (lf 122610311299164) (lf 16712130791) (lf 16712130791))) (node (node (lf 121506572181645) (lf 878304192388087836) (lf 8707709977384637136946) (lf 121506572181645)) (node (lf 33539064438813) (lf 9298023790048298139676) (lf 33539064438813) (lf 33539064438813)) (node (lf 139103322218653) (lf 1004403881905946644) (lf 139103322218653) (lf 139103322218653)) (node (lf 139105067180253) (lf 1098953083654569992) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 13356032135) (lf 3457297) (lf 7969822183543728963604) (lf 13356032135)) (node (lf 7046897701) (lf 981891933633462330) (lf 945863679390908484) (lf 7046897701)) (node (lf 118760544960648) (lf 8855274920576303972398) (lf 118760544960648) (lf 118760544960648)) (node (lf 8121098345) (lf 1004413778987139114) (lf 8121098345) (lf 8121098345))) (node (node (lf 7600842263877932630150) (lf 3162451) (lf 1098971775351734308) (lf 7600842263877932630150)) (node (lf 4362461229) (lf 1135030262339436640) (lf 4362461229) (lf 4362461229)) (node (lf 1513271053890756624) (lf 1117005965339295822) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 140753663541484) (lf 1004421477447696454) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 12416458889) (lf 3408255) (lf 765703203097755686) (lf 12416458889)) (node (lf 101717107859607) (lf 8855364976076177129488) (lf 101717107859607) (lf 101717107859607)) (node (lf 1549291054346977364) (lf 1004411577682149384) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 113643749955258445950943320) (lf 7969624018563054534664) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1319067) (lf 783720904101576748) (lf 7748479288848530505784) (lf 1319067)) (node (lf 139100906021037) (lf 9298140883638609985564) (lf 139100906021037) (lf 139100906021037)) (node (lf 70925010280529) (lf 122605479460884) (lf 70925010280529) (lf 70925010280529)) (node (lf 9335178535360133824700) (lf 76972793561100) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 1106053) (lf 2023647) (lf 9002956940865608237068) (lf 1106053)) (node (lf 6510092321) (lf 1135014320024813612) (lf 8117513249515194957880) (lf 6510092321)) (node (lf 4362575929) (lf 9150404810258172526636) (lf 4362575929) (lf 4362575929)) (node (lf 1925349) (lf 107758515421220) (lf 1925349) (lf 1925349))) (node (node (lf 11476885643) (lf 3424565) (lf 9002920916466635718676) (lf 11476885643)) (node (lf 8633913991695816810658) (lf 113262784577614) (lf 9002983994349209714758) (lf 8633913991695816810658)) (node (lf 14832722117) (lf 8043744286519220420662) (lf 14832722117) (lf 14832722117)) (node (lf 62129722662957) (lf 1004406083345154104) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 5570207763) (lf 3277149) (lf 1062950674377408548) (lf 5570207763)) (node (lf 3959873587) (lf 6420241635954756255760) (lf 3959873587) (lf 3959873587)) (node (lf 64327403610195) (lf 1008926169741606996) (lf 64327403610195) (lf 64327403610195)) (node (lf 9224480056519836713138) (lf 1062972121162809418) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12550627475) (lf 837759150552727568) (lf 9002956955159259398182) (lf 12550627475)) (node (lf 136902151184567) (lf 9150666003643397701648) (lf 136902151184567) (lf 136902151184567)) (node (lf 104576584825608357357895706) (lf 1004400582834143244) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8255332443) (lf 74773770305544) (lf 8255332443) (lf 8255332443)))) (node (node (node (lf 2483101701) (lf 17249050873) (lf 909808493555646484) (lf 2483101701)) (node (lf 1466531) (lf 1135002774548742190) (lf 8707755018878469062716) (lf 1466531)) (node (lf 1663171) (lf 7896134299634698403884) (lf 1663171) (lf 1663171)) (node (lf 7315726437) (lf 120952655151140) (lf 7315726437) (lf 7315726437))) (node (node (lf 95118293049483) (lf 3522881) (lf 1098959680724336660) (lf 95118293049483)) (node (lf 3020201997) (lf 119859854393428) (lf 134148204068944) (lf 3020201997)) (node (lf 1695823) (lf 8265123232001670463546) (lf 1695823) (lf 1695823)) (node (lf 16980484325) (lf 1004418178241675324) (lf 16980484325) (lf 16980484325))) (node (node (lf 10182981046450943836164) (lf 3228009) (lf 107759119400996) (lf 10182981046450943836164)) (node (lf 7852204083) (lf 783705505637187600) (lf 7852204083) (lf 7852204083)) (node (lf 64327672045589) (lf 9150666042126304673878) (lf 64327672045589) (lf 64327672045589)) (node (lf 1135043461982863588) (lf 1062972121699680338) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 85837127663780156267462668) (lf 1080953530431176720) (lf 6936804531906789441586) (lf 85837127663780156267462668)) (node (lf 7010609527555859234970) (lf 8855220867485170778140) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 53332555767837) (lf 76972794044428) (lf 53332555767837) (lf 53332555767837)) (node (lf 68727329366077) (lf 8117414143935113560072) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 2617319431) (lf 3260675) (lf 6789203541226405904404) (lf 2617319431)) (node (lf 2617548809) (lf 1116999922186387510) (lf 9002983988851651575868) (lf 2617548809)) (node (lf 14430101703) (lf 8855419034664868462636) (lf 14430101703) (lf 14430101703)) (node (lf 7986815079) (lf 1004410480183771174) (lf 7986815079) (lf 7986815079))) (node (node (lf 5301723147) (lf 3244363) (lf 801734195516096548) (lf 5301723147)) (node (lf 1433647) (lf 1135024766928781398) (lf 1433647) (lf 1433647)) (node (lf 999912930287337614) (lf 8265123235300205346880) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16040714415) (lf 1004423676336767044) (lf 16040714415) (lf 16040714415))) (node (node (lf 14429905047) (lf 3506553) (lf 115455700910116) (lf 14429905047)) (node (lf 7852040213) (lf 7600923328666862616592) (lf 7852040213) (lf 7852040213)) (node (lf 118211661586583) (lf 666607518017028104) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880247) (lf 1099000919389798492) (lf 16577880247) (lf 16577880247))) (node (node (lf 8117288054694580748428) (lf 89620667334684) (lf 8117477217419641045042) (lf 8117288054694580748428)) (node (lf 4362575901) (lf 8265069172313467502620) (lf 4362575901) (lf 4362575901)) (node (lf 794719) (lf 1004410478975811604) (lf 794719) (lf 794719)) (node (lf 141304224719069) (lf 747674506507878412) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1122439) (lf 3326229) (lf 7231970434992514236436) (lf 1122439)) (node (lf 860169) (lf 1116999922454822970) (lf 8117513256112264724548) (lf 860169)) (node (lf 14497120392) (lf 9298023799943902789678) (lf 14497120392) (lf 14497120392)) (node (lf 8255283307) (lf 860290894866645042) (lf 8255283307) (lf 8255283307))) (node (node (lf 44531361882121) (lf 3424597) (lf 909824986230177828) (lf 44531361882121)) (node (lf 385041) (lf 1117024657037197379) (lf 385041) (lf 385041)) (node (lf 63228026216531) (lf 8855401038958056620110) (lf 63228026216531) (lf 63228026216531)) (node (lf 17181843692) (lf 122608834904134) (lf 17181843692) (lf 17181843692))) (node (node (lf 828750302433935496) (lf 3539327) (lf 9002812839971183280166) (lf 828750302433935496)) (node (lf 9076653869361651925158) (lf 981863889644453904) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101272279) (lf 1004418174752014344) (lf 15101272279) (lf 15101272279)) (node (lf 113643749955258445145505848) (lf 6124985639985762959368) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1826977) (lf 837764099630121004) (lf 9002857885863061717048) (lf 1826977)) (node (lf 139101174472861) (lf 9150666010240467468316) (lf 139101174472861) (lf 139101174472861)) (node (lf 106390194929471084095537184) (lf 1099000914557960212) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1056863) (lf 6936723446222775697420) (lf 1056863) (lf 1056863))))) (node (node (node (node (lf 1597573) (lf 1827007) (lf 990868890815528972) (lf 1597573)) (node (lf 15100813469) (lf 864786796906020910) (lf 972878681561825336) (lf 15100813469)) (node (lf 869299194305118368) (lf 8264979109117012951084) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1925351) (lf 111063492804644) (lf 1925351) (lf 1925351))) (node (node (lf 1155085) (lf 3506487) (lf 1062930883168305172) (lf 1155085)) (node (lf 1417261) (lf 981897981551394894) (lf 7969939306820854759498) (lf 1417261)) (node (lf 14832722061) (lf 7600923351756606799930) (lf 14832722061) (lf 14832722061)) (node (lf 13429788193594314407980) (lf 122607895183416) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 12013707411) (lf 3440993) (lf 909830483788398628) (lf 12013707411)) (node (lf 102816619585683) (lf 7600833256674315042832) (lf 102816619585683) (lf 102816619585683)) (node (lf 51132995624981) (lf 1080987063388209236) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121131123) (lf 122610042732624) (lf 8121131123) (lf 8121131123))) (node (node (lf 14698373275) (lf 864770297789153296) (lf 9003001991155533185062) (lf 14698373275)) (node (lf 1531963) (lf 6715389547731715719196) (lf 1531963) (lf 1531963)) (node (lf 8191345281055680184474) (lf 882782499154460684) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980599003) (lf 6936723444023752441864) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 4630618117) (lf 17249018097) (lf 990873288056274964) (lf 4630618117)) (node (lf 3691307015) (lf 864791194952532022) (lf 9002920938456868274236) (lf 3691307015)) (node (lf 1459212463387459588) (lf 9150512896649229615148) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 7852630117) (lf 6980100132) (lf 7852630117) (lf 7852630117))) (node (node (lf 9731940485) (lf 3227973) (lf 828753594659684388) (lf 9731940485)) (node (lf 7315234829) (lf 131954482479188) (lf 990907373722501202) (lf 7315234829)) (node (lf 61028331806791) (lf 8043708263219759530048) (lf 61028331806791) (lf 61028331806791)) (node (lf 1957999) (lf 1062972120223285308) (lf 1957999) (lf 1957999))) (node (node (lf 1237015) (lf 3244397) (lf 108858631045156) (lf 1237015)) (node (lf 3422855189) (lf 9150368766067990708240) (lf 3422855189) (lf 3422855189)) (node (lf 102762974726248130400632852) (lf 9150666044325327929434) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 138555110105316) (lf 1004423677678944344) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 121506572230805) (lf 1134996725959720976) (lf 7969822200036403380274) (lf 121506572230805)) (node (lf 9224227823600260169882) (lf 837755298235498524) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12839366271999406669852) (lf 1099000914021089292) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 114852675792889672658419772) (lf 7748515291257270468616) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 9597689991) (lf 3178761) (lf 7969795161945964691476) (lf 9597689991)) (node (lf 860199) (lf 878307492936286266) (lf 1098981670956892220) (lf 860199)) (node (lf 14430036103) (lf 9150593961442522431532) (lf 14430036103) (lf 14430036103)) (node (lf 6912794663) (lf 972868785353195558) (lf 6912794663) (lf 6912794663))) (node (node (lf 9731956871) (lf 3457359) (lf 891806189405683748) (lf 9731956871)) (node (lf 131403384971407) (lf 1080983770423492698) (lf 131403384971407) (lf 131403384971407)) (node (lf 62128917192783) (lf 8855446067257749012544) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584211049) (lf 1062972120760156228) (lf 7584211049) (lf 7584211049))) (node (node (lf 14563860617) (lf 3375485) (lf 1062968266563715108) (lf 14563860617)) (node (lf 11363716799950965997588) (lf 8265006115321614434320) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 9076798002144061472918) (lf 860278797419986952) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9150697582724241866934) (lf 134155384815720) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 8117414157133615890572) (lf 981874339434151964) (lf 990889781536456754) (lf 8117414157133615890572)) (node (lf 4094009373) (lf 1008892084881096732) (lf 4094009373) (lf 4094009373)) (node (lf 1843423) (lf 122605479264276) (lf 1843423) (lf 1843423)) (node (lf 139104664527069) (lf 846753699786424332) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1187977) (lf 3490077) (lf 846758100785922068) (lf 1187977)) (node (lf 32438613270539) (lf 105564055699520) (lf 972885278631592004) (lf 32438613270539)) (node (lf 12175328519692063694914) (lf 8265123225404600696878) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7181262891) (lf 1004411580500721714) (lf 7181262891) (lf 7181262891))) (node (node (lf 5436088337) (lf 3490135) (lf 97863514603556) (lf 5436088337)) (node (lf 7583686673) (lf 1135043456478969976) (lf 7583686673) (lf 7583686673)) (node (lf 102158438020455122562727954) (lf 8855419053356566134862) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7986896947) (lf 1098987168514957382) (lf 7986896947) (lf 7986896947))) (node (node (lf 972878685320429704) (lf 13086916643) (lf 846767994779959334) (lf 972878685320429704)) (node (lf 1515577) (lf 1134986279256752144) (lf 1515577) (lf 1515577)) (node (lf 16711950553) (lf 1004423672310235144) (lf 16711950553) (lf 16711950553)) (node (lf 141303956283609) (lf 7748299118475156291592) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1826971) (lf 94568939421740) (lf 882806689014251576) (lf 1826971)) (node (lf 1135012671898730652) (lf 7084333445201925619756) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1013431976714764448) (lf 122606686879780) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 974943) (lf 765688907835981836) (lf 974943) (lf 974943))))) (node (node (node (node (lf 1204363) (lf 8658067569) (lf 9003074034455920082956) (lf 1204363)) (node (lf 12953329809) (lf 107214061338670) (lf 1098979471933636664) (lf 12953329809)) (node (lf 1153027620231119008) (lf 7600923344060025405484) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1990891) (lf 14965932068) (lf 1990891) (lf 1990891))) (node (node (lf 9887580933094851559428) (lf 3440955) (lf 945837292588253204) (lf 9887580933094851559428)) (node (lf 7315234859) (lf 1080977171206242382) (lf 9003002010946742485066) (lf 7315234859)) (node (lf 15906414733) (lf 9298023806540972556346) (lf 15906414733) (lf 15906414733)) (node (lf 16175177963) (lf 122607895380024) (lf 16175177963) (lf 16175177963))) (node (node (lf 12013756563) (lf 3539297) (lf 990895278289027108) (lf 12013756563)) (node (lf 837769598262853778) (lf 8264916043329066860560) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 51133264076869) (lf 1135039055815114836) (lf 51133264076869) (lf 51133264076869)) (node (lf 66528306045013) (lf 129757338239056) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 33537050976269) (lf 89619862028304) (lf 6789203553321033809962) (lf 33537050976269)) (node (lf 94905178124558541550665754) (lf 774704903452196892) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1810525) (lf 909804096918732812) (lf 1810525) (lf 1810525)) (node (lf 16846250203) (lf 8707610875103090622472) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 9463472261) (lf 17248952513) (lf 6936723450620822208532) (lf 9463472261)) (node (lf 127005338427527) (lf 100066497560630) (lf 1062952873400860732) (lf 127005338427527)) (node (lf 1876165) (lf 1080958476085788716) (lf 1876165) (lf 1876165)) (node (lf 7852564517) (lf 129757338239012) (lf 7852564517) (lf 7852564517))) (node (node (lf 95118293049477) (lf 3162439) (lf 909818389160312868) (lf 95118293049477)) (node (lf 130304812884139) (lf 981902377450422358) (lf 990910672257384536) (lf 130304812884139)) (node (lf 100949364644900102929465358) (lf 981890277923520576) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194347) (lf 909834883244310596) (lf 16175194347) (lf 16175194347))) (node (node (lf 1237139) (lf 3457393) (lf 115454224498724) (lf 1237139)) (node (lf 4094107669) (lf 7896026197850478526480) (lf 4094107669) (lf 4094107669)) (node (lf 47834326425623) (lf 9298276037806919712880) (lf 47834326425623) (lf 47834326425623)) (node (lf 8121147479) (lf 1062972122102333528) (lf 8121147479) (lf 8121147479))) (node (node (lf 121506840682645) (lf 783715955829489692) (lf 846774591849726002) (lf 121506840682645)) (node (lf 68723839311931) (lf 864776895999770652) (lf 68723839311931) (lf 68723839311931)) (node (lf 14832853149) (lf 860278798225293332) (lf 14832853149) (lf 14832853149)) (node (lf 114852675792886373586534460) (lf 9002956938666584981512) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 11208351879) (lf 3178765) (lf 6936804515414115024916) (lf 11208351879)) (node (lf 466981) (lf 107214866645050) (lf 9002902928456405270596) (lf 466981)) (node (lf 13356277897) (lf 9298276000423524368428) (lf 13356277897) (lf 13356277897)) (node (lf 16577781927) (lf 91266445205542) (lf 16577781927) (lf 16577781927))) (node (node (lf 13892706443) (lf 3244369) (lf 972870983906312228) (lf 13892706443)) (node (lf 1071961176664260750) (lf 1080987066810892384) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1513271053890756686) (lf 963883575726997582) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 7584194641) (lf 1004413780866187334) (lf 7584194641) (lf 7584194641))) (node (node (lf 14563942549) (lf 3506557) (lf 129749620686884) (lf 14563942549)) (node (lf 93696104730989123407855654) (lf 927820693713305616) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 66526426882133) (lf 1004406080123928584) (lf 66526426882133) (lf 66526426882133)) (node (lf 66528306077753) (lf 630578717038575624) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 221207) (lf 1080971123422527516) (lf 9003074055346641010738) (lf 221207)) (node (lf 106115557187757) (lf 8043744272225569259548) (lf 106115557187757) (lf 106115557187757)) (node (lf 1843297) (lf 990873288258060308) (lf 1843297) (lf 1843297)) (node (lf 9445872513900345131228) (lf 76971182948364) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 5033385995) (lf 3490079) (lf 7748515297854340235284) (lf 5033385995)) (node (lf 102816082665643) (lf 1008913531800387648) (lf 9003002007648207601732) (lf 102816082665643)) (node (lf 14698537163) (lf 7600923349557583544374) (lf 14698537163) (lf 14698537163)) (node (lf 15906726059) (lf 1004421476105519154) (lf 15906726059) (lf 15906726059))) (node (node (lf 720655664502898824) (lf 3277145) (lf 882806686598234148) (lf 720655664502898824)) (node (lf 4362444817) (lf 7084252365015470014480) (lf 4362444817) (lf 4362444817)) (node (lf 133605361344659) (lf 9150593980134220103758) (lf 133605361344659) (lf 133605361344659)) (node (lf 16846332147) (lf 1004418179181199434) (lf 16846332147) (lf 16846332147))) (node (node (lf 3959660571) (lf 734172510832263184) (lf 7748515307749944885286) (lf 3959660571)) (node (lf 4362543159) (lf 9150548910053085855760) (lf 4362543159) (lf 4362543159)) (node (lf 1794139) (lf 1062924286098661384) (lf 1794139) (lf 1794139)) (node (lf 1153058410315284664) (lf 765686706262540296) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1826959) (lf 981891932693938220) (lf 7969903268128231079992) (lf 1826959)) (node (lf 516155) (lf 8855220876281263800364) (lf 516155) (lf 516155)) (node (lf 876645) (lf 105015306240036) (lf 876645) (lf 876645)) (node (lf 2105583) (lf 6936804511016068513804) (lf 2105583) (lf 2105583)))))))
set_option maxRecDepth 524288 in
private def p36919 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x76c2a35403904e158c2d793f30412247c0d58879916221e2a00c1850f2213ac2c6514d8f320ec2896d14d225240ac28b912c8be7173c2f953ffa4ee429429692bea7fb1b0435f862aa7f710240a1836ca7f3061c01453f7841216bc2e78827272a1d9c9fac917129725344a553f38b9e08242d785eea7e3421c93c851124e54fbe855927f0a364ae2282c70d0a094fb60c480af03994fae2ed875108aa155a8c7c5db25e24f3c3a88556a30b41248c7851b23094fa66f78f330a363b6a9f3d0792492146c91553e5843a15e40b94505824614129a7c831269e4f2c31553e3830213ac2c553e18c36007412343b3880e0eca9efc1e703e205ba9eec579043a17e2443c8a5110d4f6e0f781fb02dd4f6608c8506a7af4f2c9e753d58a22146c71584631c214f4e7188e250a1638aa9e8d11f2236142c88e53cf80b6091a9e6c5d90bb614029e5c65f0cb620629e4c27f07614f16108816ea48b10c408c8504a447488c296851b2489488e91193c4a78f1e641d953c5a44e491423185112495488e29185170346488c2319242a29b45348198513206d4536296851b22994d3e418934ea78710c4282525fa4be4994258926a876b101c1da53c1880e1e641da53bf8316074a9dec68701260a4a9ddc81d0e3a1ee29dcc21301720412170c40b05c14ede2028215082d4ed616e93b38d9a1b2431553b18a7615a221bc423086d09f6113807b04f917f641e85fca73f0aac9cf441f9082107a9d7d30510bd4eb640287fb0f093e7e7cf82571f894eae40f87b8a75305142aa53a7880e1bfc38183b6a74b00dc21e53a383ce07c40b853a1844e020413e443d8c7210f29cfc6390ce6108c113807b006e09f4441843c9177244445d539d8c861f64397539b8fb61cc29ccc8bd10df229443752f18cc24bc29cbc12d035508fe4058807047e0b8a9cac5630bdd4e4e41a87e4a7232104111841ca71f0364082538d87de4e2e41a841ca713208c20853878b9e20ac26e85f0a70b087c20e5383884618e421c538180f624da9bfc795105e20629bec42d0bba176c22d537b84424d8a9bcc84102f12226040827a8213254c4444103821207ac081537785e20c1c59541798bae088c2fe417582ea07a40bc4509824614221b0c40106c12166018843900d6216445a5375806210e29b9c42d00c2039422d5359885a17749ac8e52a6e30d94978536f8052052c18d8370a6db00a40c38200a6d7173c2f881a926d324549b3c95b10e51e563ca87930c554d9610f936381b2041a122c22b04894bc611592f0a6c3101441d838f083d4d7e202841ea6bb087c084535b8302163a985c5dd01ca4c2a268c42d05c213449acc06708b54d5e456891b923a246a9aac045022600a29a9c14304360e340bb53518f2206141cf534f8d7e20629a6c5d9080e1e8c40c534b8e1a048c19141d78dfa18ac3a3873283ab07540f381d6a67f182c99f8698a693195c02a844ca68f0864080485992aa216290bc6c50dd544268849216a68b045c3c3c045038a04d23c1c7870ffa1e0a9a1c7ad0d3124de01580ef0141213642689370d294d0642388b2a67f24cc4a98920a67b1b6c34a533b85764ce636c86710d294cde3d78696a66b08440b953338382071408980fb018d4cc606381b3037a0802997c3a904014cb621c8699265722dc994c945126d07060e080fd018d4c960dc8200a213098c8844883a64a220a993c755029e0dc2465c8cb264b254c459532382b6054410053218c7a00ec298843ca63f1c2c3d18324a63b1d540a78554a63708240f285ef10f62594489486d927a21b298cc8cb12a6217a98bc1a1014d4c5636186eaa6271b141705311912225944a3530f8f2e16627b4d30f05620abc7b4530f9ebe0adc7c846ef810e031a34dc5d70bf91a5e34d85ff0d2d1ba637487ff0ddd4c36338869882270454089820091db0a7c476530b8d9e1342984c40b05bd1fa62ee86cf09a91f9e3f387fb0fd14b9611792e4a5ff001c00192fea60f177426848c79222231a97dd2fb110522fe4a988ca908f211c45f530592a6220a981c8c1119923b600280030ce609ea428c85111d94c060038001125b1944225484b909624b2460c84b11814bfe338847a91d7233c4a288eaa5fb1a6446592fb92a624ca16dc40b05b54be608c813490cf24644a08866a5ef05240a680288297052c0a38028a5eb050409f8028883b101420e52f38f2e06342cc52f180ce091a977c5d908fe1342976c3e1042a1072975c89b12ca255a39bc11706451cc639b86110e613fee15882af05323fea974d163056e3faa906cb7516e215845b651f3a3e6142c28f91f0a3e747cc289920ca5cf1b8436f921ca5cb045c3818322a5c707a40f881d2a5c308440a18176a5bb07ac0f981d2a5b7486c1a5910aa5b34b6c96e92d8a36746cc9708329067a43c2970d1bf0656446296ed2dd224a0cac8e452dba5b60d04194833d21f54b7e40187fb03160eca96ec32f068a43aa96cd2d925b74b6c19a834b21d14b6e888833123794b6687e91af067247ba96bc6df0dc249528edc6df0dc2476a8d9d1b3220a0cc48f252d590062004969c05f00c60802968d2d10ac6157c69052d19a66157469252cf808a04d2966c50d0a3e42727aec4230a4e10da017d2cd1eba00ac0178fc89ebb4b347b680351eb94b36016803300723d7a965c20f0821) (ReplayFast.packedGroup 6 0x51c60cb859aa8df1eec4b0c87912c151b60f581f902e151ae0a18372a8d3016c12254678d6e1baaa18d4310be1171e10b85c70bf551962e185faa8c706342cd44bf8d7212faa30c78b0b1d517e2308106a8bb22944af545b88fe166aa2cc2230bf5515e23f930aa8ab02ec0825453842e5052a28c47f289f065c3d1859aa89b20342ab544b81b24c229b4d3690359512606c943ea88f05d40a18394a88b05fc0d65443844217eaa20c1810f1613ac2c6543f8d8a4c22a1ec6cf261150ee42888b8a8730f7c19254378f161632a1ac94312c550ce0fc8176a8631eeca15c94312295096202841ea84715e4a0bc21d0d3550562e285faa82710e445d887ea80b221c4405401924a244a9fbc05700b20802429c85310fd4fc610d935ea7c7079449453d78d86134a9e4c44f0aad4ed63569216a72b1b1416e538982461c341925381801e006c09a5377881650aa9a7c22b269d134620584d0a6eb102ca0a5331808a4cc29b7c40926dd4c6e2e7931aa65b108c9965333808a4cca16fc22b05bd4dae1159424a6b71cfca02535988164ed29a3c22b27ad4d0e104936a90b3108c42c531780ee4d1a965c22b282d463e2b193f6a2ff08ac8c74f5da1024fc24b7c5d127c525b6413939492d700cc98b49698c6e4d0a4b2c4072845256e17c917e92b31744a00495588164f224a9c30926ed25361fe9388887b108c21e49458bb64d624a0c42326e9222633b8888925b0aac9c0491d8ba24d6a488c4251259070601f81c084f7089c13d45f18b9e17c2223c425088d1136212844c86c710041b1447b884e11ea1afc40106bd0d76200835c873b0ffc1ce431584520c52484c3fd259510461fe84108873108c21c48b180763d7221ac423086913d621484f488931094224444b884a112a279c42909e5162e2e8858a8b1f17442c744bf8baa12fa2c4c5d10b1121f6458887c915f22c445748a39162228a44cc8b11131079648e81e490ef247443b48d9923a2362452c91d12110036452800c90cb2294432485d914a2172429c91110a52406488890091c7244447148639222218a49fc941127d235e4a088d691df2534477488f929a223a47ac94d11e9250e4ad8958920b256c482489d92b62272446c95b111924964b2892490ab259442a490392ca240a478c96511e123564b288d49137259444d489192ca224249ec93d1285243e49e890e91ff24f447f490d928a243246fc94511bd233e4a288ce90c3251443048fb92aa23ea46ec95511b924864a98920908b254c42248e792a6239a3fcc96b0ff1259e4b787f892c7259c3fc492992da1fe2493c9690ff124964b187f88c17249430549239246182a490c9210c152206494860a90ff249c30541e590fe079243ec88103c921ee43e81e490ab21ec0f2400d90aa0032429c8530019213e427800c909321240064845908a0032439c2090b9e17c448a895b10e605fc0d589590f1a1ee4489896511360cec1cf439b87fe0e6a1cfc3ff073d0e861ff83a08b1b17442c645438ba6150a2a3c5d30a8d15162e985448a93174c2a444c38baa130a25ec5d5097913062ea84c088f3109c23c447d884e11f223bc42708ed13de21484f68bdf173c2f745eb8b9e17aa2f6c5cf0bd94b3629392cca303083c8c0514d880e4532987c5d9261d17f62eb85fc883f088c20f53dd8bae4f729e7c22b279d4ea62ed93a8a78f101c9e353d988624f629b8c66126e14e1e1069386a74319dc9d0538f843e4e3a11fc0e1047d14263868508a643108c990531f845e4c7a9a8c3ff26a14d262129348a627102c98952f38b824bca16ec40b05b90b8e20582e289ab177426a428d845a0a32148c22d05210a3e116828e8b2b17642ca448d885e123239bc22f0e6d133e2ee84ce899b177426644d38bba134a1b7c40906dd0dce204837286eb10241ba4501886214021dbc407076d0ec620383b0875f101c1d742478456091a121c22b048509261158248852708b4149431f845e0c7a191c22f0645140e2188502848308ac12045598bb615622abc5db0aad15562ed855486db10241b6437188120dc2976c40725d90c9e1178326864308bc1904325845e0c9214ac22d0529116e216845a8a0f10c428345518bb615422a9c5db0aa5106620284188837101420d4417880a105a2fcc5d70bf116762ec859c8b3317642cc45978bb2165a2cdc5d90b3517de2eb85f68beb175c2fa45fb8bae17eaa06c42d282550261c8940ca7c315cca0453cd88624f329dec22d277918a631493e0a71b08549c6531d8bb64c729a5c22f26954c9e2049326a85f1b1437642df8482091c32d82dea85b4bc4235542b8232044c9d49372a85300ec21d54278c321cbaa12c145231e05c247bc91d11ed22564a68894a84709fc1d7542180ee507e06c941d8432041a8c2c18b0399410e8219184a837085420e541984361072a0bc05f28220912a0ac81905b20802a09c0670cc2116aa08c0e101ba00a221dc4230875503e30d801d04895036204874b02860dc28c0c5cf105a17ba8bfc2fb05fa2d62840d0810a1e14a4292907ea10345fc28e8519210145fe84d853124d914162188504a08341048c085312089410629485252081410ea0690430a6245faa06c51d0a324102a05c40b01b24c4aa04c14527d5501e298851d24e1501641385d3280213ac481890512ca256c48988f3272a)) (q (ReplayFast.packedGroup 6 0xe8444e88a8aa2f021ca8ac67f052152e61f494b8aa270fc43599511818a0b32a87c18b278d2d0e1bc8b42aa1b1c0c399550b830216a49cb5471a9ca065ca3883b495d705fc3c885a507422bac0d65509827a1d0c0f2889706c1541e070823b05c1541601f80c6a91b52340c8831eaa070b041da54eb8d9e53aaa80c2db29ff07e41ba548da696523419054fd8d0a0a4a20fc78b0f75026604c841f19b60c245ad548d8e16166298fc805263e0dc2a0ac2db0512052a697c3172821325646b8918970b03141f293be969b074406283f4883f1e9c398841f171e2dd440f8725169a0f840c592ed25be105c9c8830d06ee2e2c2d692530b7e2e143c587b912ba223c1aa82fd024e2c8c06281cc969b2d345c5884128292d365a6878d0e4a207c2d687b912ae226c64a83eb082e494c1c685bf16862e14658c30f26a1325617e8b22883f107c18482fb05de316ca708c7a883f523420f838d06ee0c2469d8cb11a3a3254410878d0e4a16b41878d2f0f721ff44ae841d111e0fac1a9823118b553ee08b831ea9f3053c2ab441f880a105c20f935f07d6206c3fe8d2f0606315c6208c1b0e4a16b43c687b928564e1a697cd3b19623474106878d0e4a16b43dc895f123617c42f784d90ab61574681817d1a5d53de0a28556a9eb17bca79d42b0f7153c644c8966a8632084a1854efa8220b82a76c431085e165aa75c0e505c1527e3a1836097d74c2c9de943c8f7b0cbc9a8409981321ef45e28aef17d51ef604c87a70f7a2e2c5c78b5b272221049af873116ea16cc392812d293e2e142dc94e302ca17e2a4fc3770f164eac4ae888f071a0d541ab8b43061e08c4a4f8b4c8f7b0c243de54e5890e06542cd4d3788fe34daa71c725025a42aaa37c13d0e864f8a69bc7fb0ffe2fbe2cd8bb183e64c1a585c96103592bbe2bc937895d721dc450484f82fe1e34a3781ac8f7b081404c8cdb1a764e4442783df18b6101420f8377108217ec2cf85b91a6e34740c0878b0e4a04b49cb887510ee223c4af835705621ef2427c205196205fc42093790bf6167c2dc8d371a3a4e5c438890312b215b469740998132213c5e28bef16162bac17b8bb095d753841818ba8909f02644278b8f16b62bac577549f87be2c8a577caef166d5176319843895df0baca4f8b2295d72e3c2d8820910425384591869115d62da426b94a5122a250ca724aeba8ae4c2c5c284710f162474a2e87ba909f0c242d882090132336c42794a5122a4d9ca71484f89b2340c42787890f1634dc0cb847f28ae167463d8aef071a4d2c57583b2993b01143774aef882e2bae1ef82e918b5213e26c8d030b620824410884f06ee2bac0bd81811a6e1e8c68e8725025a1ee44ae895f111e21dc1aa81b1061a02741d983df18b52bae2d8820910423474392939712c21ee2427c5b10412105c1ef8c5b013a213c1748c7a90e70114063484fa8ae4c2c69b847103022474a3981ac8133208404c8b5b19b632745e284dd027316c4439409981322fbc1848b0a81370a0498440999042173c10485b101322e3c5a683ff02fe1e3443984d716d2026c59b86bb02720e345a1830f073e228444e891b12c617bc39c884e827305fc1ff82090b9e4d7c3fe87ff02722d0c187839f1142227448d89630bde213e3a1855b16fe05f60a293c8827305fc10485cf0272244c43885ef0356156c09394d0827305fc48194ef01924c1c238847f123a2e1204dd30b287a11c423f8273170a0e84a75858e813316c410488210b9e0c245778aeb19620ffc0bf878d10e6136468194ed18f6032ca78838d192a0c3c1cf88a1123621dc0f285ef02fa06b49cb8139027a026404d856911fe213aa78ccb10f1a05fc2d882090b9e4d7c3fe94f110e24e5c68e54f1913653bc1cf830f192953be1ff889b10aa0e7c09b830d06e153b60bf930b287a11c423f82731a6e0e8448e94eb914a2282a74c1810b19539e0f9859aa9cb1efc3928b74a93f0f7ca4f82f1166d538ea718c5b013a06c40968d1ca9c70f7ca4f82ef18f553861ef949ea87b0394a1e54df8142219445e54dd917a10e20bec12902f94fe62ee84d30402114c9fc5499842e5262a6dc44f09a54fde02093f70051536622784cca44b493c83985312449535ea1585eea9ab07cc083545b8f2e516aa69d2f108d953460a18172a99f183c30f8732a8e30a44146868728e1533622984d2a997113c23254c9920a24522c4c4eb0b11531e0d694c590ee22b2a50c8310d56485aa4fd4a104fe10740f381eb293d530e4039474a98308ec18b8028a97f20fc9c2549b82fe526aa5ec187031200a2a5dc18f0401526e1e5949aa717087c9c554b983164f02a5bc6470e6552d6432893aa9671d3440c54b18e0e2062a57c215295b20fc20e54ab915a246c2f954a98dfa1ccaa53c17f077a06b2a52c5b1104217c2a51c8352831528613f87fb0ffe0ed40f99474a93f51d440383b4a93b05fca4dc78d0741526641e85fa9fef0abc7fb5497907a514aa4ac83f0dd9524e4a188a8a92304cc0988028a91f09d41d045c79066171aa46c5c5042e522e42085faa9130634a2d54879066170ca21548585b60b843648292a8b3170c4199458a90707e40b7548182960dcaa3fc7a30b3905f60be81aaa8fb1d0c09e8548a8f71ab4374547982860dc2a3bc79d031e0c741db547584fe4c22a39c90310e1) (q (ReplayFast.packedGroup 6 0x173c2d6871b12da56c69fa876aab0320dc3c2557581e202827b8cf7106720cec7b64f719ee20d3c7c055738cee01ec151847d11a6221c432827b05de0282a94c75d0ac94bf63cb85949d0718641234e418522185c1224e3b895e138a716c07d0141389e0b58159040138860c6859c9c1b01f47064e178ca201442254e0d8ce211ea6abc6511aad381e1b282469bff0d941914df98eaa54a26dcc45b00ba11ba639c07d0ce24bf423d42798b224f6213bc41106521daa11cc27904ee08e205cc0b918e636e211cc225046e08e44294de38ef64e6a6dccdb91bc5361e0888d869bc7231c1288de29b730cdc46382511d05361e37d84f69aa71f5c632c6430e693186320803d08712ede321957491d71dec3994329915e254205ccc731bfe23ac05c8db90666381a05ccc731c1a361c19488eb1c0e380c6ff8409080a05947138c6101720c3c1dd8c80817338340b28e2718c2381c203840b080a319464c83cf079a2edc60a80b905e62d1a630c0450a1a147c70b48eb98e637fc70683291c0638b471081110df6361c6308407080a354cab983f507e637e40e281cb1b7239044758e3a9c8300ec630880b10061a2c31c87df087622ecada4d539bfe0ca47018d8718c2101c2028d531b72390406283f69c8300ec6c38e412b6622ecad84d53918e058412a8d529c5b361cac08d8718c238b4ada8e4186763902adac939080e1014ad9957307ea37e43d387d91c7618e4339829f0d3156ce49c8407080a0a5c16182bd1c7637e431c8673018a0fdc3d386989c5b00ec6c38407080a22ec19d8e412b620fd41618e2cab631f64716c43d1c7531866308e21080e1014ad88e2d03960fdc3ed8e410a6236e4ad6c119259d318628d850d1b72059471343299b0e101c2028c612b5a0ca4ad98e210a3636e40e283f6ab670ca4ad68407080a56c41fb81cb1c590ca61948dfeab5b37fcad683298652381aad6cdff2b5a3884ad88e2d0fb60cbc72055b18a5a56066dc80452b0156b628c85131c821f6c7164e179c4238b408c8e16ab57183cace5581838a4be270bc1c7026931866ff8d871c2e36e4463835b080e102420584050652381c0e283f3057a37e41688c609c2f0cb46ff4c73ab5a56c46398d8691d7128424c8e2d1c2e020433b858109ee23ac23e4c73ab02383420384090816101418f94fb0642007c6dc861f0e060a547208df92b6631cc1fb83f503960b0cad58e2d0f5a38ea639ce411c4238346dc851b1016101c40b8803081610143d395ab07e6072c9798e2d0fbe126470b8581194631cc13a8c3aab570a5c1618e3b0ce656ac49c8698ab6739046dc834d1c0d56c6ad695b10c7a3832ad8d5ad080e1024abe8e40ab5f19cc34a55ad8496231aad5c8bb264156a600f831eab4f19cc4b44d7980fa160423e4d5780a235e2463cd5704c6231a981c16508d935e6258844a9aaf355cab68d78a603127c2344d79918e09846bc52ff89624bfc9819300ab4b0ba417f8c6c910b1bb408286e101e22d9a13ec27d110a218cabd48c79aae55b471a826f1aa521fe463887eab470c2c17b8c6aab43190c3eb872cab3f1644280559d8c3e1cba922c7012489566e3ec87349c8f10242028e46ab330c8418f861900360922acbc0870529565603d80a0ab271a1c0498294ab2319dc23d558f89ea231642888c4ab1b1024205866100ce0922ac5c1c50fc556263288446ab0f1b6434a5585810219dc23e5583839a12740e85581880e1024091870d064d55ce203840b2ae555fe317933caafb1c0c190557b80f6029213ec3990ce609f2abcc1c7259d55de3eb8730aaeb1c043eb8734aae7021c14655718ca20144226556f8a964912731c6fb022213d2723ce47072939762be87809c971c049ec4e47900620446f9c77f1b7f05943be4d579cc6391c6f9832b066e392c6df81611cba355a731c4070812398a72ec2691cb9398e19094fb0e0636fc731834f1be555b6204840b2ad7016c120556987a22532ab3c3ff0f1a2492ab2c3bf027a1d0c187837906c2253444888a6aac708b411582dcaac320dc37354b18e1652c2aafc741061e0df41af555d8f1a1eea905d06324160d3c882409b8052504404d555b840a06b2aacc83d2885555e9fa8770aaab05140b854f38b461e2c4108209294a0f6ca795553811a020c25355518176084c0e9554f8436105aaa6c1970f461662a7ac82129e9552e06a80d70051552610e946590665192aa3c17f0f1a0e7a9e0c3e72781522e111948aaa8b20842d185f0aa870fac20e52d58ffe4b5417055418e8604f41b1553f85c252143ff92eca93b0f7413a949caa7b0f741e58c18aa7716c40d65539912a227a7d9d12304c23ecaa9bc89d12c554d6a1587be909f0f2c4275533aa6609bc130910caa673ea41318f82aa63226448f5355810e08b49aa552f8b5616a468d552d841206042d29369a6d217ba575c20915d554ae15b82b11fcd406e8af82af203554a60a78558aa4f1cfc3b55525830e0732a91c121023a0802a90c78b0b4e4eaaa8fc40703160802a66c0e30d865332a8ec18b0769546e0c69519890a166a69dc7fb0dd9163e3c5882d030a163c4858903115e228c4ab890926a20cbc3dc4ce799ce13645ba4d038176040a5b4cb691a762e3c26c8d0296d32da426e84db19fd2da65c584d716d1527e36780e509a522a609e949e8743) (ReplayFast.packedGroup 6 0x379a6dcd32d2ba609f47858f5700fa17646dc8ed30c7a14ac21d88bd10ca02940d28eb3057e5714795858118754cb601980371bce3b4c6dcc27d1eae5714795851517bb3c2c2c085d70bb217746878ce11e3a17842588f3b08ba3bba59fcf5704fa3c2caf68de7167e00d471c4b3fab8a3cac71c85812ae50b2e15595a684fb176c2ec827d1e561774165848d003e140a165c27d1e56187c9e6427dabfa39a41ad85d90bba09f46d8849901123d4c24b8493091a19cc7a38ed30c2e183c30f86390a2625a41658de7007610ec45b93291c720d0c152834f1d3e1a647ab877b0f4e1cba165c35b0bba176413e8db109260224246861712d2125c7a38ed30a2612647a986390c3e183cafe8e690ce6058c6be8031270622dc99482cb0f4e1a641528e3892d3176c2ee8f3b1b722cfa165cf530596217c3d687351ead217e2eb85d917ba34542d28d1a8597071439a89691c7109f6afe8e692be6379caba8f530ce6025c40481f71c7218ec15d803510be0b2c1da95dd04fa1e9c247932d1da509f67a982bb2bba3acc01a85d70bb2172c0cd813104fa25a4afa8e86abbb3acc7a98097101220040f781f71e8e1f940e987b3034a2eaa4b4ceb306963d5a42fc0352be6379caba8f53057618ecafe8e6900f619cc1ad85db0bba217c0cd81c9014a3d1c432893b0d3225a43d38f570e6257c43bd81611e7635f429d95dcabe320044078e9f0f0a09940b18d7c90bf55d47a982bb0c7657f4734807b0ce657c442f8865260a24ec13d82f10d2957f62ec85dd2bf7024c343848cabe300d4af98de72aea3d4c15d95952be23b4cafd8d7d01de3c72afdc35b02c63cec29d845f1ddd57c621485d70bb257ec28985192be23d1aafdc07b0ce60aec9d288b3260a0bbc13d55f7822e57d63818324aaeb17642ee867d0922125478e848d1da63d1c03c8093006e144c7348437117a2194aba82a31c7157ce08780332be63d4c24884951da63d1c28d81a1025e21b445c8436abe757ccafa95f71da6049c04b81ff03de07dc2318d7d091e3d1c0e78f1d0202145cafcc0ef160557de019810f0852146c9cc93a4abeb57cc019810f024e10a41ad81fb03de3cec0b8853b0a223bbc097886d08be22e49d28ed2abe7175c2ec819b0342067c7a38eb32bda57c67ab95ef8fb6172aaf6c34f1c7157a600c80c6abcf1414af1c33b1d0d573622f810081a3033c0688844ab9724f439355c992961dba5bcc5db0bb256fa59fc53b1ddd1a3e1a28e3886b72cfc74f88131002175c2ed85d92bc60d6c7a38b791a425724ae28f2b0b02144c7858ed309221b9434755c983f607bc6f3817327b614b42318ed296f33d1c2ed85d90bba16842d78ceb17be572405d8b7909b23c72ae4c5db1e8e16842ec85af17be57a4af381ef03ee073c0e995c507de3cac664850b070e3cec2be8d24985f15f4398435babc6572c76995d11bce2cfc40988010bae176c2ec85dd1e3a1a3c37286ad0d52128424a85cb1b623c2c1ad95c9185e33cc0e483d91d65572603e80370336136404f8865117a10e43208e3886b73a7c0fd85d70bb6203c2ec85dd158a33b42588eef281a39841b98c9106b63a1c2848f2b0a3614646f392e51ead1a3e78e85d70bb617745a495c90d1e33b46948c4709b602f45bd4b498bb617745a455cb902620042ed85dd093a126c78e86e51693572cae68cef169213645be55e3abda3d1c2ed85d91a0e175c68485a517a607fc0f78f1d28aa578aaf6c5db0bae34242ee8cdf2bda342c26b8f1cabdb176c2eb8d09102607fc40081ef1e3a1b94af184a12b8d575eaeb95d11bcd575e0b295c52bae3ceaaf5c6a90dcd57a62ed85d90b4616b468355e78bb6176468685a11a4d4e669cc812eabcb23ec45a4b3fabbe2cfaaf1c5db0bba337c26c8b6cabc3093c71c55df9026200437655dd9dde093ca068e60abb7204c40086e6abb31dc49fa85eaabaf143479555d18a62146c7ab95cfab863caa42dc06b013e218442d4b3f8bae176cae78b3f2ba234a25a4c1ff03de571a59fc3091a8e575caec81ef05e20e4c1c6882b03fe2d2459f55d9860e176c18481ff03de2d4c5a4c0bd02092cfe40981ff0bb617342ec85dd16c22de45988b3f16fe1ae417094750e8208cc5a4955f0f2253c2aebc5d70bb6575c1838ccaabaf17742eb85db19da1ae42ec8d21100207bc2e6838d072610741ef8c911a560ee46568741104a57563c895371961573e2eb85db2b9e311c17e8d28ab9f573cae8d5d11e39574e1578e38aba317742ed8cef03fe07bc26c95c9020a2df2ae7cf1d2b9257360ff85db03de177426b84dd2b8e2d82ae5c1ff0bae176c0f785dd19da34a426d8b7b2b8f01dc080468f9e3a571c2eb85db0bba57246768d2909b62dec03b80bb1afa34245f085a91e8e128424e8f531da611a434795caab933c742ed85dd2b923d1c250849d092e3d4c7698f0b0c72573c26b84dd16c201dcae68468ab975034ae555cf8bb6177467784d909622df477780772b9b50346be95cb9cc2013c42c55c9ab8e176c2d08d0b0bb6177426b8cdeab8f175c2ed85d90bba348469184d719d556f6ade8db0ab8b176c2ec95c0ab871c049e655c18232140aadfc4310a1156f61318d8a9b3b1f740e485ca9b1b3674a068d8c8f7f20843df55bb97ba56e62d18bd4ab6f1e8c0cb83b4ab6b086c1c9935eab67)))) (q (q (ReplayFast.packedGroup 6 0x33b22f2cf19012e07fc2eb85db03de17640808d7701de2e042758b7a8b0b3c6479b804f0bb617742ae85630bca161477545e59002176c40785dd088612c42368cf102c21e122f1cf190bb617742f186571dd5178e2ed85dd0b0b503422f8e5b04ba35da01ad5c3012e013c0ff85d703de177401a8f251e2a17842c28ce309623b8c22f81010d1e35ba2c2cf15012e176c2ee858509623b8ca06845f1caa09746b745858bae07bc0fb85d90bba33d42d485a7179e34043ec81d2806b025c2eb85d90bba16042c1850b1e2e00d40778d7308be3b9c2588cf50b5a137467d86a919ed00d678b807d012e07fc2eb81ef0bb217742c2810108be3b9c71584b1006a33d423c85af11a6219404f45858bae176458285af1701160e2c081ff0bae07bc2ec85dd19c2343c2c185e10962136477395cd16dd160e2ec85db1a0e013c2ee8f170a763b84a06845f1ca609746b6453f812e07fc2eb85db03de3bfc7818f071df6142c2f08d090a763b7c22f81010d1e35aa25cc0970952570c0ff85d70bb607bc2e685dd08c611740808db91a8a3bfc7838efb1ad63b7c6bc80ef0b0a160c6e18b7116be2db42f185e5096e12e429e853f27c5370e2eb85db09d616845bd4db9812e07fc0f7846302021174ae185dd1b723c9c78c887b9aee21ec7754db9812e07fc0f7846302021174ae185d70bba35e42c08f151ade3b8c07784b116be16845b24d79812e07bc0fb85d91b72379c6bc81d31b862e8a6f3c5d70bb2379c6878c3b0b621acc68a4de78bae17642d785b3189a1acc69a4db9812e07fc0f784630202175c2ec8db9013a2e042d78b6e9b73025c0ff81ef08c604042eb85d90bba36e46708d0f16de13641578e1e9b73025c0ff81ef08c604042eb81f70bb217745828d7903a62f345f284d91c3e0ae47564d798fb230ba582c5d703de07dc2ec8b051702074c2d687d9170d2f56ae1809703fe07bc0fb85d91bc237540e78dd90b0235e46dc8bd50a26142c6e78ddd08c635446eb810101de2c126dccdd51bc2570c6ec8581012e175c2ec81a5013a372c6dc8d0f0b6234543ec84a89b73570c6ec81ff0bae07bc2ec85130a1616bc6e78ddd1702118c0804d798b02175c2ec8d7918762e8c2d78c4c9af316046dc8deb0c5e19c46bc88bf12664cf26dccdc3034a372c6dc8dbc9b87175c2ec8bd517ca16b43598be69b7300d415f95731b8536c62c08d869afb212c3344d47822e0c925eec94b124d21ee07784b104fa2d7a347c0ef16e1195e29d84b119bd181602a8657089513c62ec85dd096216045e6435b8bb6176428193cd003618649be427d8bb617642ee8b6109d62d8a079d3f50edd03ae47a887a80ff01749be404f8d1e1a2c40988010bb6176478e86e501d618140798bdd0d1e01fc769863906b613c4277804f1afa09f4239c8b3086909f6347807f1da618e413e8f0b0ce2109c2ed85dd117e11ec2588eef281a0174730937d044a192c490404f8d1e01fc769863904fa3c2c33884270bb617740188941116622fc23d84b11dde50347308225009e2112079c0eb0d1e09f478585dd08e61b7c67240eb80fe3b4caeb95d11d3e379cae28f2b0a1a3cec0b18eb31af901fe079849d10261a3c34588010dca3c740758f2b06b601fc275827d1e1607fc2eb81ef0bba351c6718d170962136c77795cd16e1351e409868f0d1620043728f1d01d63cac1ad807f09d609f478581ff03de351c25884d709b23bbcae68b729a8f07fc0f785dd19ca1374ae38b5e80ff03cc0758f2b00fe3d5c347868b04fa3c2c40981ff1002175c0f785d90bba181428e850f1bce3cec0b1845d1dde3c7437284b119ea33dc24e84dd02022d8a302c5dd0bb233842eb8d0f1026200478e86e510d903ce0758f2b00fe3d5c347868b04fa3c2c40488010bb23d1c3ef85150b021eb468a40eb8bb2176c03f8f572b8a379c215957480ff573c388868f0d1609f4785842706b6351c40988010bae17342ee8db91e76118c6be8e391bce4f6c087802d06ee1dec22e8f1d0dca3bbc29f853d096201446d888d3119a2174460806b089603a407980eb0c0a2da4006876d00fe252c43d4db19b723cec78e827d1e16117477784b10d1e19c423b8e0d0b0236c424e8f469c73191c0b28e9f0afa5434743832b1c713ace1328e389b730d6c2ed85dd0a763bbca068e6108be57846be468f8bb617643478bdd9e5610c428495c52b863a1c6f3833b1ead21b626b8d108d1f1a3c6d88f5304fa3c2c2eb85d909423d1c2c0886d1e76142c68785e11e3921b67a9868f1b6209f4785858110da144c24f8ed290db09f478581ff0bae07bc2ec85dd1a1e338478e84b109b23bbca2f8b6e8d1f3d4c13e80970d1e21b4252886d1e8e025c13e8f0b03fe07bc2ec85dd1e3a570c795858112d2379c5ee850b1e76058c22e8d7d02023bbc59fc0ef09622d8a4b4c09703de07dc2ec81270342073c2c0851717a921b66dc886d1bce1f5c1ad84330e62354c30c87010e063cac7438969065a1dec74f486d8fae0d6c24d95c51e561cc46a986190afa25a2347cf531eae2cfc7a3886d09361a3c74f8e6982ca0584237486d9eae379cad38f2b1d6621b445c8e689d67043c99680330bae1764097834d03363acc3ee85caab4f176caf355758a12578a996c5311b7139a69908db989363b4a59fcf571ea62cfc7348db92bda) (ReplayFast.packedGroup 6 0x10a408b8881110e1e1c6fe84991c3620240fb8e0b076a53ec1b28df71b73089c14d82d1111136c640481f705860b041da94fb06ca095c6fb4d9d90c60004027880903ee57140028e251b16126424f84a11c36384471886330a2610d445988e71b623804afb870325ca36746dc8dc30586540a6e1c80903de07dca8b83b50fb207149ce936107f5370604382909b734b941b2881303fe0b826cec04f04da38126c3c6432b3535f61348d4c9af333842d68cfa96c70d94190492d8bb21774044848c90c700146de47b3925619a2226cf5b1e9e1ecc75c42cb86460eda052cf0f0b023cba000c0012bfa00140528491089a0b2c6fe444d806e3842165ce1f0922013c708945d117a2194078829d2b2902960028dbd089a0014000804f102620042eb8b631c6257140528e2b27a61b9470f86d90bc2345a052c04f2bfa37f45b18e31014a384433982ab0c5e387cac3893910c624b427640a58ce60aac03d862f084600dc1658e452b8a389428993a5273e22cc45e88b7072e239c43293292bee029434c8e010b56361a6b6c5ab1a8b16c46874b63abfa37f433982ab0c5e123c7088037087222dc99495871c3d24de3d6872690c300dc21186730556089c3058921267e2184459957b0b664e92165c4230a560b2c99593a490931c8c68f444d800a38fa213c01f026900d62758ce2800f1aa41fd4001809e098c000400584c6013a000c035084e212401b80012bbe571424d8ec7009e025c0ff81ef1d8604143708b62800300ac01b804f102620043738001000a3b5c2318d80800b571401b802b009e204c40086e70002001c226800489db118c6aa444d8056025c0ff81ef08c604146be8d6c800f3b1c2318d6e800300ac01b95c5012e24dc0008eff1d8e35bc22f8ee325fe3c52000c09703fe07bc0028001020a35f478b40058c5e00dc0038003000a176c7608d450ce21b6c15b933d126622fc490847d09de13b4685400180021b6c6bc400183de07fc04b81050c5e00ac00085d70bb619c46be8d6d0db60adc22f933d1dc2194429d844d1a5135f636c8b6381e2176c2ec8b62926f57147978ed71b023cfc22f8f1f1de614ec5a44849926e38fc01a84270bae176442482b31b3a382a424c035084e126c4248e11009e18c4ae28e251c36146403e843b1afa387a302c4b10c09212601a8427126e38fc6e1804f1b8236e44248f129b870acc72288851c1536e66dc8dc1893638426dcc07d009e18cc4248f21087235f607894de909318cc2f28848926f109c15b89371c3535e604b81ff0bb607bc2ec8efb020a03c45b149378d16571449b4d6b9afa22d2582c62f1e422c1499c8bdb89622f5649988bf1c1924de027862f1026200470f86e5267224dc59f8933127222fc45d8e0d087212c47088b6d88be38525b1cb73170613ac5be493780fa18bc99c94b5126d2cfe31785d70bb635ac6b78d6d00fa19c436c9339126624e445f88631c1a11f471684d91a2e13ac69448858392175c2ec95ee90f719fc14948498bae17643eb85cb0336029403e8e1a8bc7194c328853f9bee503470a44b98e06354a213cdd5084e375c2588dd7012e013c40981ff100207bc2ee8884889b24cc49a8847109611342b08668884f374402785dd0bb6503412b8dc0806b025c02785db03de07dc2ee8035097237846ea81cf084e14fc2f18dd1281a11846e0825d1aa1178e6f78de10bc601f46f78de11b9e14ac3188037087622cc45f84790962375a2f1c5db0bb216046ec84310a12160e6e283391b7914fe6f78de11b9e14ac02788010bae203c2ec8ddd0efa1d7429f8d12884f37bc02788010bae203c2138ddd0efa1d742908bd50a7f34642d28bda884f109c6ec85811bae025c0ff81ef0bb2177422e84631ba235440808b3e884f10ac03e84270bb617642848dc5279a140c11486190216006c231937d1aa237446eb802b0962014442488c11c2d12e601a809703fe175c0f785d90bba178c25c95c50a7e160c43d845d08c604045b68f151dc635bc25880ef16be2d942d08b6296db00d42f184b90a7e160c43d8b6d0a2a3c8404b81ff03de11742318ef90202361413ec4b101de09f25b6c0350bc612e429f85810b0621ec400880f0bb235e4689487bab8a200440785d90efa21ec5b685810a16344a5b6c5d71e66148468c85e11e2921ee2ec8f431e4a145443d45838bc600d425c853f2b8a36e42eb85db0bb2160c7a18f330a162db22c1c097009e1d7479285150b0536e6ae28097009e07fc0f785d90bba05940b1845d020236e47998d851e423be42c08b3e9b7317642ee875f1d323a5c74985150b0212c4670453f809e3c4c6dc853f0ebe1d7474a81651e0536e6400880f1be535e60b2877e8a7f3c4cae28eff0a2a025c0ff85d703de177429f8f031a323bec0b1810119cd14feae2855b0a7d35ce0b28e049a8b176c2ee86530ca2393ca068ebc97ab17646894b6d8b02343c2b08d06960b176c2ee8e65281a3be243dc5811a25178e01a8f4f009e57147938f07012e07fc0f785dd160a3b3c78c85e31e6e118c22e810110f5178e28785e2960b025c21984a4806b013c5ea80350971234e13482671ac61a3e0b68e908caf00dc05285e590ca53722c2c67f0d6912e604b84a4806b570c04b804f0bae176c2ee84a9097214fc01a8f371e4e3c642f185850bca117c775853b0962)) (q (ReplayFast.packedGroup 6 0x1b642f08d309b7f176c2ec853b0a16341a67bc8d3093a124cae184751afa17642ee8f031e6e3c942c0849f2bb63cfc78b86d9096233da6c0c8e709e935de29d8e629247071404382bd10e5234e6be844308ea1192464ce7f066e38aa347c94b0ed513c6381872e89db56ec5eb4475924607fc0f781f709da35dc093802f09e211d434784630202098c7028e171b16387c6aa877b01de4e6c0e78b028d1f098c7084475924611d44698e1088eb248c2768d7709e200bcae18d591afa124c231849f11921a3c6c0862f1b7e389470d8e1f1aaa043c97f84749b7f09a419b8d5a9b0338fc1348d809aef218c0b288c889e3248cae18d7d03de07dc093802f1b7e098c7088e250926127470d8e1f1c6207446bb84f09b7f36fc1348df308c60d247524dbf83de07dc09381cd03fe38447058d8b08c6067c6aa81012bf2387a276c26704e213b470849239b8a36fc4918e390002362c19e8d949c730d0c19f8e0a9b8b248c7248dbf1b8a248c319802f0076043c21d88bd10de0d0c71c4e498866218c6ce8885095938e60978e178bae17640cd95ef1c2d36fe4648dbf02ca218c01d8633005e10ec45e886f1b8a043c491877b27360594431812f04c6385e6c581a11c611a3e381836506460c8400d868e9b7f36fc4644df38692357a6f5cbdd2a4d248e4918dc5ab86098c7124923924637144318d9d02ca38fc750832b067a3a2c9a28eb69b8b248c6e282631c7d371601d8d7d0c6600bc21d88b311ce22fc08782631b8a12847184dc58932386c2c084f70c0e11dc2588e1e9247248c0b28863007618cc017843b117a21bc08780971b7e0ee4097868b10262004373803b0c6610ec45a884b0db6156c2f185d70bb219a468b8d111b87209ca964dbf82ca218c3bd880103de10745458dc51ab135de71881a31c152a2e5458e01069239ca545c3370666382a491c26d1193098c70244ef99ca345c26c8b7288eb014421285e30bb617642ee84b11516337c6708e1709de2324460800d08ea248a6b1c55b08c92f562f086d9096233f259fc5e117ad1a3e1b2881703fe36fa13ec81703fe0d3c1a48343066e09f47328eb91d463a34284c05b06ca381c30c8dc284fb0d0c13e84630d1d09f619b83430692142459f8e4f1d4a3a4473a870304f92cfe6be833706860d24400880f0c8e2cfc7478e6d0f0a2de4381872f273a3a643ed853b1d3a3a8440988010bae176c74b86e50bc21b646944b3f8c8e0cdc0178d7d102620042eb85db0bba570c59f849d091e126c5ea86e50a76342c66f8d0909ae39ec72987031ac61cd259fc6472b8635f419b8349005e204c40085d7167e1c0c39a8d770a763abc7938f150fb217843728f2f0db2345a6bbc5d70bb634246b18e5b0bc2394a6b1c5db03ee016c1b28321048208c461c827f278109f640981ff00b609f259fc1270bae176c0f781f71d0239f429d8b3f1cf2124c0e78d8f03422f842f08e7a967f176c2ec85dd0b0233ac2588e7a8a130cdc1a18349102607fc74d8e591d6239fc02d870304fb0d94120832107464c22017c02f04fa1424ae183490686358c7638e91167e14440b68eca9ac7570c293852d0a363c947938eaf1bc63a6259fc2691ac5142613e802f0a120d3c76d450984fa00bc09385db0bb214c49f484310a12392213ec02f04fa38442988e4484fb09f4582d5c31c4909f6017851b1c2100be6be802f08c637cc24d849d091e09f459f85290a222f54ae18f131b6e3d6c15d8b04967f18d47818dab1e2e2cfc79f4bd58c6a369c77f8f151e5e2cfe2588bd5267509f69ea8e2b1c4a14a4ae18e44805f35f40ff81ef0bba35dc24e848f005e570c24d95db020209f41348d8b1c3638fc6f58e1e84fb35541a78d84805f049c017848f1026200413e8d551a9a126c3728d8105762cfa13ec48f03fe07bc1348d8b1c363894080827d1c3d35de71c8d770a2e38941348d6e9aef38c41348d769c7310ac2ed85d90a12570c71c852f1c9b3914724c3371d1938e67188f4f06723a026f9cdf32b8637f47a785291e6d37f629785231e8537ce6f985230a2e3c926f9cf270a223cda6f5c0ef09621b645b34de7803e123229fc5db0bba14fa6f0c1fb03de05c26e7c117026937161b283949afb35f41318e149b870c846dfc3a305bd35f62ee85db281a35661318df68ca7071443945e38c96194c3288dc51ab201fc2f188631afa36c46e781611b1935f632586530ca237146ac807f0bc636fc6be8d8c9b7f01fc6e145e38ca619446e28d590c9639442f18337068636c46df8d8c9baf0edc1fa4dcf8656178a6d8c5db0bba36c26e2c2690bc535f632886530002218c6be85e306560cf473b93451d4d370e7288dbf80b6381a6d8ce77281a39226b3c5db0bba3954a068ee29ab3176c2ee8d67281a35626c6c5db0bba3a4ca068e4c9afb176c2ee8d8c9103013c44088631b3a35f46d882511cc936c602783650e6e18649e782691b0935f644088631b7e0d9439b8619279e218c1b294fb022e20240fb8db1076a1e1c0008d7d009d36c6431836529f6013c1d182691b6136fe4408863009e05844434db18696357a443c25104d23562440c8631b3a0004027881303fe362c7228db10bc6220433f951705c2021c14983a3100207bc4078365083a36fc1ca45e38bb617742f148818932386c6fe8677044e18c45bc8e250de6) (q (ReplayFast.packedGroup 6 0xe9408d8200a83b036ca0e551783f24bd4a84c08705b5540e1f18324a9f30c2459154e3860e0bc45fb54df8e821daaa6ec1df034d530640387ff103a209c62e8c550b861f7aa5ad3f1184d4d5e8c09357121152ae41694ab1211529e3918c3ea94b087c9af5489860e30a2a38c7912801026604c8c5ea8bf183c306936528bb1b4406d8106a8b7310c38e8c40a883007c06354298e462c62979d2f305ee0bd458a52f397ee0c2c587509381760fea49cc3090cce2c8a03dc07b21261ffc89082b527a64bcc49c9120a7d30c2457d53db8e821dba9eac7412b91029e3a08c108147029c00180a2a7a71b7c8a253cd81ea44629e0c4d918694e96184830716294e7e9fa85f2a6df0c24592534797ba1dba9a1c0d905b5424e8af807ba1264d0c9a382b500f54d6e66e871d19b54d1e36d87ff0832309c13690fd12730f4449c8c5ca68b0bcc5ff5343a12609b4887533f8dc2451a99ec2d50da14cb699683d107763072996cc13078a30aa97dc8912619450e08d8322a127450c849807b056a1b849968939900e1ffc3f285c925f501ee03d829f21a64bfc476c257217101ee306825704de42e47c2807b25fe51a486982cf0ce655fc4998939260a22ec4768889222e124c9c19112a127448c849829b21ca4bfc8e6c2572195424e89188070ffe095c13790cb2126473439587e0a6771d643985339a6720ad41598fe8a6733f5c15b9122a5ff183c30692fea5f72e9c1e792f3a832309a8e6c60f0c1a3e4402d94691c0e0b5497990f921ca0e6460c86671835424e307860d0ffe3e4402d94691c0e0b5497990f921ca424c8e68399060e304a03dd1231fae09bc7c29469059e0b54869867300f64becabf5333860a309a8a1d11922860ad48a35143a232201c3ff91470db64ccc3f087e522861cac2e485c3187e316c5d38c550ac6067c8a0816520614cce8a386db22324cb63ff8c5d21260f441ed8c2725da2e9a986c9470ed5424e62e8c1921260efca0d8c26a5ff0b54122801905214bce40383b107660b5496ac08f0521473620e941b21260c2410f8afb16260f2c59251a184ae43028a1c8070ffe1f843f2872b0b3e17242e185bd228e446436d82b5174e313c61f8c5b18aa0604413812d2685424e5d3953d18b9414e0c3812489a34dcc268409baac6026a80dc5d32a11163e1e8858e9a77201c69d4f67845e53027abc62526dd3d4e00f933297a716845e949378c6e24da430c63910c13d3e01b84389d4320747504f4baa56406a7a3c2092a753cfe3d194709e7716cca714f378ac24d6a09cc3c502713cbeab693469d970bbc7654f2b8a4a3b02724c2091c9133962d28ce49e4f18cca144f1d8c724c3278cc62f26713c5e2d2952e9e17038496a496f8b5251024b6c5a912dd0aae2e7896c80f70aac03d4f07907e4d7a781c3cb2a8d3bce2df951a9ddf0824a524eeb8b7a516a773c5bf291122261138888921320b44844ee18582545a76fc0db27ad3b5e2ec92f29cc335647304a5594aa3b5c53883bd13c53b5e1df83d51389295652a8a8707962722769c2ad05324682767c2ed05ca27c2765c2e513053b0e1fd818b076d09eea99825f04da3e3a03dc07b0ce609ea760c63d08753af60e481349d67044c09a4eb18906037c2674ea78eaa53e2752c2152a853a862b195b29d3f1d041b04e9d84fe56da74dc08701064c2264ac5f1192a130274ac82f0f093a4e374849f02053a460c685989d17085c2fb4e8786860d1c7c94e8183e207a40e746818d02123273ac061040109ae034826b2a6539ae07a80f11ecd39967329057066240d2732c349066643ca72dc52b0a6242a272cce59066e0d3c8e94e59a1320ce482a4e559caa0ce419b908a9cab414c1a791cc9ca7394c8ee834f20b1394e19c8337215d39469e592d3048d393ea5883249c9316942f748d38ac2234a71cc5cf0ba634aa70bc30f06a937ce8499143069e4ab26f0c3ed27151b1e363862a9b8b16e423f8d370bf6079c0f5859b100e4c1a2fcc0cd09b61ae42604223844621042fc4dbf810e0a4a6bec82f0ef933de41d95b499df08840824be3842a106a5e5cbcb09ae2f8a672c181167d2f565b084d716f92f4e2ae8959299217b25a4c20d09b2551259fc209035925a610394a691a7209ca9344759e2657f4735427d869e0cec700402f9afa07bc0fb847511a6570c5ea827d1b563c940008127005e2cfc0e780011e6e068440988010bae17744b48bd717923c0c2488f170dca135c5ec4b3f902620042ee848f09363c0c79f86e516923c5a13ecbd511a6570c6be88131002177459f827d1b4e3c9c000848f093600bc77f8f2f0dca3c545a4c4b10db2339213ecd7d17aa14ec13e812700023674aed8b491b4509f66be88d30a76175c2ed85dd10c600bc13e849b19be3424aed8d0b09ae1b6c78f427d90c611d44698b3f0866378413e8e30967f35f45ea8b3f0a1614ec2cf85d70bb607bc0fb8cef17a6073c09380011a1217846d14cef8a1614ec2eb85db1b7e16946844b3f8b3e2f54ae185d703de07dc6d380010342049c01781cf167e3c525eac8d32b8635f424e8cf70926204c40085db0bba127c3728bd51e323c9c7838f4b0db212c429d8cee97ab204c40086e50bae17746e280a51be63bfc5ea8f149be7176c29d850b0b02342c36c8efa9b8b36fc40988010dca175c2ec8f2f1e2a) (ReplayFast.packedGroup 6 0x6bc0ec81b0986b0364309860d102a204c10981b9016a4674a8b820084472054409814b2a3e0804a428187047600a204cc07b0132092c11182b11ff60abc97f8ff284474ccc3ff93f128522c849d286cf186a092c131825f26661ffca988ba728320ee4b058c5519ee0e3462d8c0d294e1d04a6e876d0ed2156c40e82230b863172a6ec0cd0d6e20344a7894729ba236444880f106c6550426081371892110c2b78556ac171ffca0c8205019a1adc40684d919ee0e3462d8c0d104e10043a0961318ba0f8c60c817f061e557c80d8897189223640a285730982110c2ab5531a74a1b3c61a85d504964ccc3ff86b725da4e3460c8c5d07fe1e3467b838d18b6303440e960aa8534e9436793330ffe58349f893e905fa0c2458b82610496098c12f86110ffe50a43888cf7071a086ca7c8b112c1e1074412874107c60ee43b4936f129e585448d8b1f09ae3bbaa14c30905fa098c1258b1727d2097c3ff8cf7071a086ca7c8b11083a20943a083b92a622c7ca149615929e251c43b88912a820d7c1b18b1b066e076c0ef856f0356167c11155318e82209440387ff0412135cb09936f07c61f7c589859f2abe54c42f856138e3a3bbc9fa8768ac1b0bf49d286cf06122c5c2ea824b26661ffc35b92ed271a0854589936f26be1e3440f960cac230cdc7d2560f9626201c40987ff16220c84187916d1e5e3e92b06c3ff19ee0e34a7c8b112c171d04b04d4f12abd57a60969402aa7b33dc3984099a6661ffc9f8807b012e4e9499983772a7a0ee4209960704c6092c04c87112bd208c4b048ba719ee0e3462d8c0d0e8253743b4876d103a209c2ad8c5d18aa1f6c11156098826184430683e103724674823833722da0e3419055e98e22092c13183b906ee025c17e83092c124fa467b838d29f22c4441295e8ac130fbca60c3930e61467640388130ffe20341b393748133098412582632a7a4ccc1dc8377012e46741188099174e0e4c62d94c1294e0e3460695e98e8253743b4409988260ee420683ef07260264a538fc72bd2466a8cec2610496098ca9e83b906ee025c999861105fa0c248ce93e9072653e4412838d16221d04a6e9429a8521da2a6ec94f128e21dc448835f06c60cdc0ed94dca33b4e9499984132c0e0fbc1f0936f072653e438e8fc72bd20e34824919d06420cdc36f91d2ac0f205440981c510e6054c06e8085040154f699987ff28314fa617e93e8a74b1924a9e8b2105de2ffa999c95b274a4ccc5904139904204e2b02c46908de15ccb01d40d26e60b6ab00c093094d57fe1be8b3aabdb0c041818b5084f7036498b407b80f61ffc9f8827aab6743a419d902684f709ecaf695b2abfb09b412990c8abf30df464155b380f656ccafc54b5a2920d1c81852e7a96a0c0418182eb1655482697392090db6481aafcc27b12b6507c95855f380c6091aaf8c26f04aa45caaeec15504013fa6aee8fe8abdb01dc4ad50ed8676408a816d139205a0cec876553b9b7e0f8437751cd8312064c1fc464985fa54ea03dc07b00ee192203dc07b04f6192499f895b2a760e4caf68f4b239a57a44ad55ed8826205440995e92a5e055410080dd2a0a0fbc21f9546abd3201c40987ff071a3cba8e6d1cd056e095c7e752b185fa4ac2324c6490c1e1834a0f95e7a83a1b42af1c0670489550e7be82571f1d0d9e0318366a18b3e2c12a90c48c9309ec03d86492a8557861c692f0aa8710fc2375157a2ae0a7c86f5509aa8608027f4d0e5053a3fa2449c88d1125192621f86489f0f0374a844649abc6256c99f953b0826183432484690ef605949cd95e11f0d578e99f953b0d9e10fc32484690ef605949cd940d2bc3152c89695df85f62dcaaeec2b7053e3f42aebcf711f25574e23495d18ae65032ae7ccbb09b2335aae4c41106521dbaad8c71d2b6156d63a087232b6356c42f948498e3a2122ad2c7411d4154be0f9952f05b554ee17d82e5166950561d283249a5f34bc0fc94149a5f2054409880d040234bc1ba54b5ab4a2d641738b34a5630be41728c6ca5534abc36d92b09f0f1b3c40a881308b64dcc00c953a8ccb3e1c33252a7861e3a7a856d2a70db64aa284bd0851cb642ba7c3c6e10dbe42b2332d0970db6425213dd33f0cca1ffc9f88f870ffe56d4a5a426b84d609eaaddc81d0e3a1daa332d33f0cca56ec62d8f87100e204c3ff838d02da3cbca8d95c92b9b158c61f55c9a6f23152ae3d39b095956ee1c98f86aa37455412b90c49f0f309c18280771641199699f807b0cca56ea430c30f21f519962098393071a517c6068c5b0c1a205440388130ffe2c841778bff2b8e19947c7825501da43247f382471ca206e400795e88ccb191c308860d102a201c40987ff0cca095c1378f911f0e3df497f824705b239447bf800f0032546caa1939b1f023d7c7c6831310c1571eae3826f187e1c8c8b055c7a94e3e4aaddd33f184e56d61768bff060a507c5904c738e3a31caad9c7ff27e1569e19d90f0ab0f0e8c6df557b867643e2abac309163d55ce810833b216955b61848b18aa8f1cc432455438372031aa9ec2f106122c3aa9dc065290a4cbc16d53d380ae54fa1b3c367048d4cfe99f93d322bd4cfe36d933ea957083ca5555338ade53daa2ed10f0db644329bdc2210c1e18349bd945caa5f0ea40479484aa570df41c38c06aa37205440983230642))))) (q (q (q (ReplayFast.packedGroup 6 0x4d928cec22d04564d0a7c5c80710261ffc7c58f2f127324e4a8d5191a5ee155a49cc2631271463e2a388a909d20c343874939849646423f6c7010e651dc6362877115de55d23b8c7ff04364d7c1c683770d8a33dc36794452ada53e441385630fda2c843b88c0c8fdb53e42b18827061224e458893db0e461d044a7918f12364fa48ce938d0b5a4dba3b8c20d2b691db63b887ed0ed9511658b9444aaeb55d462a54f9a9f2316aab6d56d187d585610e85fcac270bb45fc5611831a073ab07c71b0f7158361048afeac1716f42cd55e781ae116aaebc30f0e820d4caf3888b03be575aaf3c3531116223444d8949073e1fac3b455d9825a14daaebc8911d3d575617d82e5166d574e0b68fa0a8b71c8ca2d45fd8af217f2053c91712961c8c3b595a7014d500e4308c030f7e04b4a01817f05de2c4aad3c917122a252c4a1876b0fe24eea601c2ef16312fce2e787ff0d6e2fe46008bf30ac61c8c41384010e821dac4a78947123624949f98b9525da4e345fa878d18054a4e2ab92930aa1555e0458290a35316740f88558a2af46a48ab468f8e821a3aaa0c78b030254d63dc8961035554c639290b0a86b1e2ca1a841ea9af535caae51a985320ac48d44fc198520bb46004f8b9f16098c7e0551797fa0bb4612534584c6092c7ce51a18f164d128c5d1a1228a092c8c54fa382063e846e082d11f45468613191a09ff709bc12a826121913fa67fd8fe8a9c71704a31530daace4c329b5c3a3051d2fde41385f296571a9c3744b0f97ee2c3c17c82e516552c3e58a82ed161d2fde17d830505de2fda0a7c14f06e901ee03d936b0dd150761309038a6d71a9c03d4ff3963e0bbc5fe486196460bbc60047bf95f60bbc5ca41af964a0bbc601407b9fe606bc03d417980ee507203dcff30ffe05e4a718ff3285201eca9886450c861a2c30887bf0d5e529a3dfc7ff04364d7c67b90d10e3a4e94367841d07720e343df944325da0c8417d8231169621845a047bf8e3a20741bb85b12a2e1efc17d895d1cd22d044a582310e821da43b588d304ae156c5ea936b219954c63ff817919ee316c3ff821b26be0e34590837718aa08343578c0d0e8231747508c3eaa5f04f42a355178b623bbc1ed953482f315e40bc54f19f0e5212a71d4e3035e3fcaa71c2fd1fe61ffca7893e9042a4d7c03d938d25da190c30894e3071a049c190937aa9e30bf403d86af29c604b4ab654e39fe61ffc10d935f19ee505403d864326de538c38e8667215d538e3228e68a9bb059423754a785f62e427e6d03d055e3f32a44c4012ba92c5e26e8b16a8bf0e3c3bf50e7a1ce0a747f55445a7822c82a21cba705f62c22a14cb8905f6315258bc4d7162d505617e94f8a05b09bc130902ca6f739643708e539ca640b6816937b22c1396672c91492b4e40c2111c2232bad434617d8b8e9feb43447ea82991fe94346157829d21a14dee19d834f21ed4d16200874329e255027d2cf8f06723e92992c8210b5a17ba97fc5b107aa4d5a7f9d33300ee3fca949c1490a0d3e26949826f04c63e227f9cff3283e4cca979c1f106e94b9e10483c728894a862cd859503224f0a949d14504c23eea8cec82b0bd540b672990389cab3954816504da09a0a6481e51778b76166a7f9cff3184f4b9c9798b21268a309a849d2b129c6309c1768bfe9fe7183c30695e69f4f54bc1004f71816e052a03dc61500f53d1e08f82009a5f0f3c9ab4c35832e063c2834373829e0dca59fc33723a121de40a88130ffe003c00c805f00c6031ca0d82152649219eae9846e81f3219c07c4099823e505203dc07b013202d603b810280f701ec11880b486bb0604585841e84473dc47bd83371f4d06c6b088f78816b026405a81af80ee087ca2f40b580f6097c04c80b5035e309c05d8ba70362521c62e41b1840e025c3ff882307aa104445688772886167c2dc81ad0302313a0d7c0b50132521c04c807b04be06bc13180b5060e538c3678c1f186a30ac05d8b9b07f60f6c8f240b5835e01ec131825f013220340d88c2718aa0bb4107882d17fe088c8ce83b9016a24245d388ad25fe246c8c0855b1d2a573462d4223984e0984125825f21260d720d8c30729c6309469783b921262cfc05ac0d90c26183440a8813042602a405a81b907d2080411181b09a5f0c1ca7186cf183e135c125826304be3d1c61580bb1fe62e6a0d7c099035e08843ff937b02da1a6a61ac2210ffe1b7c9bd85fb0d36125c230929309624a820d7c07b04c6097c04b80991a5e45dc6138c5505da083c4168bff233a0ee461a8411174e22b443b92ff035e04b461f52ff8b5e30fa8cec8070ffe1f843f287110e56167c61f8c5b0ac6555c1555177860e538c6128f47077230d459fcb9b0412538c3678c1f09ae20ac06c80970c26205440980ad016e30842d785f1122a086497a9367040205ec59f4f47a9c61b3c60f84d71056201c3ff87e10fca1c44395859f184252242b195d89a5f01ec130824b04be02648bb8c2718aa0bb45ff835d186a0fea1aec2ed17fe20b41078c5d012e184c40380bb174e0f542d88411115622b444a887712d23d1c60c81df02f60ecc1da80b7061a4bfc1ae8f97181a03f4697517784960c1c6128c2b01762e6c1fd94e30d9e307c26b8ff387b63bbc48a9367012e3d1c672817f1846304cadb92ff22ed06c6af99484835f) (ReplayFast.packedGroup 6 0x647cf84688bfb1ffc05a8b0f04364d7c05386490d820e34121841d0d7e17f449381450ae6261c7f4846f09360b9417d82311f123fec43a8b330bc23e324c3c81510263044aab932e924f02d40538649161e086c2fe807b0ffe4d7c1c683770d86575435b82e505f6262459689871bd62ccc59893fd0baa10043a088270ac2463c48b8927183a4fcc609938d25da305c3c68b28874b047c1d2831e9f3f0184a8441799ff63e7c1589542816b01dc05a941f0ffe01dc10c80a7102a201c4099093294a0e34118810703e639447fd9542816b01dc0bc82190d8202d408380d720931ba424f901b88d211bc2b9845a9fe715cca7b4fcba79609227e0ca8914ea29ec53c89cb14ae207438d85d50e7e58ca61bc561027a30da7d1c6270a0d3e660f394d49f17009c012947727f93b4e76991190536436a6f5c2fb164d317e2e794711c9106ae3c585ab030206aa61bc5a503024c6a616c4312a9a2b7260ec2fb165d306e811829f2075305e17d8b3898270bec57e4c118d060a3a605c2b1055e3f2a602c2b12161300e23184a29803201c3ff87e109421f8a5ffc2b10532412a5fcc32912112fce17e82f915052e56116822b045e54024f8d3e928852586a0a90d091270bf4a5347bf85fa577a3b8c49f08dd029e44986c10d7e029c3b8807b19ee2c3c3df82190d821b0c2be807708da041cada95e68f7f1efcb0f4893814e1dc467b909290eb51141378f8a86a3045cabc41af840e0f3c20840a7ac4a1dc40538fc1014e1dc40d783510ac6545a430c49f0dd11efe3df862b1d9e279a3dfc2ed13d11e1e2b993a886a3029c3b883512a2d1a3e10684d90be50d4605383510ee22c3c1cdc0bb01690d465ff80a7035e209c3b8872307120e6c2d793f306a234bc48b868f180d0e6e5ca82ed17350d4639188270d7e1dc403d88070b5e04b49f98d2f122e27c44f9888f12964ff43b68c1304c60d5a0d7c7712c25029e5ff86c10d861afc3b8807b0ffe203410d935f083a0e3412180a718ae310461b961910c206bc2ad855d189605149d480b500ee05c427e8786835f300410d935f071a303c11a80d308062184620841d035e2ea49c68c5f0e621c94866963f04c2574a0d7c38d181e31041dc8377041216bc09681af07c6306c0bf830f2c76406c43a8c4b111e01dc2b9835106c709847cc41af9882317c398872517f1029e10d87ff26be0e345ff86c30ee21adc1cd80a7271a4bb40d7856317fa30cc6058c59182e100c2ea8741046a207460141af84361ffc9af80a7271a516c9768bff07360e341bb86c30d6e06bc6198c0b18b2305c2ea8741103a4c320d7c21b0ffe4d7c3b886bf25da4e34398945b0d820e34121963f02da10741bb86b7104e2fcc0d78363182230743a0823525f6557a1b1c5ad02063e8c0e58255232d06bea2d81af0ae62582053cbff0736086c3ff935f0ee21b041c68243083a20343df80a70ab6158c2af8deb188d029e1c68377014e2e945ca8b97104e08d43a087230ed6251c448955f06c62e640ed83e31d422eaa053c3b9071a0ddc391812d014e0f8c6028bfd1816305c11a8e171126557a602c723104e4fccaf4891702fe252ca6f8c04814f04b439183770e62029c5fe8c0b046a2fe682481652325029e41393f30b5e029a3dfcbff07361ffc10d841d07724d7c1c683770ee23fcc3df882717e6158c2d7940327e60f8c053439b84361ffc9af838d0ee21adc61e8bf91812173c4138403046a1d041cd938d25da310c60a8c038f1a58221cdc77117f2086c3ff935f071a302411a86c3185a034c601807b0d821afcb0b8377083a20345cf839b0ab6158461c8deb816a01dcaaa95ad27510e6e1048c090e821dc45fc8403104e173c1dc88070d6e2034ad38c4307c630540bf9489061e557c1cd901b187622442f78c39128e167c27c876b291a58825ffd62b0ee21ffc5ff8c5b18aa30fc6f59092ac8b158c2d78d2f870e34ba6f5c563104e086c9af8377071a303411a87410e461dac4a78947123622449f9955f174e4bb460c4b1b840e0f544a683292c51258640e8b1b12c20ffc3c685d31bd52fee30c861f0da12fd66108bf905e62c6258dcb1305de2fd24b0cb1b05de2fea0d5c1ab12c24eeab21c1e90aa94b561e783bb1731304e1dc83c318260c641d892d50765584eb098c20ac8307e40835049a07a092c8244deb8e7e37aab1fd1590496464ab1ec1e7083954d62d995349807300c5fc562d903a58f2b15c7710da658ac849439b861e245c48988951136557c168839aac5758943ff962b0ee252941c983772c5a0e341788bf2ac7b0824ad3563b82fe0f0c9cb56398cf21ad2b1bc22b045e0dbab1ad3f50ed9569e1ed85b10e3a569c2f75633aace1e341e5963192ae1ee2b17c5d312de1e2c4828962ac5b0bc45fe46c78d961b1ab15c7710da64e92b14c81d0e361daab13c3db17354db697a936cac4b1ffca11518f9296463c3889526ac4710c421689fb1bf227b2b10c7110e1d587e4f889f30c555876218842d0aa1586e11784310e1a18aab0cca09141618aa501ca01140618aab0bc9f713f218aa816d02d044556d63ff880d028a15d43be87010aa91dc6362877128424cca8c7c743027a201c40688f5112a463aabac34d22b143ce19d90f2aa371e440c2858ca6df411c12590388ee34dbc3b854459f1609848aa536f80ee)) (q (ReplayFast.packedGroup 6 0x35f2b2bc7490aad595627f859caca7155c60980b125c5594633e848cac9f197440c564d90823a92b25d3a3039d592609981310816504410081892921591e3338e52ac83558c014941100b60b828b9c24b04be45ca171c22b05c532661e283d1193158fe2d384eb257158ce0a1816eac5749ec28b9270ab3b190cace86b4ac4310bc21586210c261ad4251561f8e021402af6d61f2bda0c2c17f8c3eac3f2d445b98301163157b661095ed19853a2e2e28e8aac2f171410b85790bed584e30686170d6958262d3871b27dd0d7610283dd013a0d72aeacdbf2baa0a4aa53c8ab114e225444d94a706c1581e06281d4ac0b565c16355ff900e1fec37555f182860dd2017c02f009d15ee10e857b2bcf20e434d55e3906e1bb2aefc3930e65575604781d2aba7031405d933097e30efc5f855c985aa501aad6c6391e9d3cde2d08f36a13b1a0c84e46418c8256b27d3c8251f4d45de3cb91769e5700c479554e38f2e538a1b9c75506e556c633095e29de71e7c779550f87d2543aad1c8270bdd5646349932b086945d68ba82512221550e24e82ccaa2f2b2456b84eb156d4d162278ea6977f33045df85a5197d4aee9a292baa80f016c7dc490d921a22da153cfcf054e42ca95dd2bb0a3642ba9a2c5190a624d14128909ea80b4d14ad1903ca68b146429890329ff7495c8be825122493e6e7cd8ffb04d2093c8ca42438cb6090a99ec677280a222284ec65b2679419604095909fdb144429192b8857314a4290850f21390a8615c82a11fd93e6e7cd8f8d04a23f0a429c05510a53fee8ad825d218d3ea6821824f280d3e7611682c69f2b3fec9a295429ebb42048ac8f5d210214348a84f8fa0c241b428c90649efb12743f24271900e1ffc24e87de84cb20544038813101a00a4a8b93b284b309641328f8f1efa096c7c1426584ca099c1268f9c84cb3e547d44259abe209c412c8265219156b631c863322bd4a0631a863b0c824a027dcc65b04893e561288f949f6f153c2ce4f7b9ef614c428d92129ef747e428e91f09eeb3edc7ba8f770a323dea7dbcfb70a62146c7df4fb79f7214747db55a38a3645427cbd5a31f623e141288f96ab47568cad3d12104ba42e2ad1c24f04d245eaa03d04304ba4584a039038a25344a4815851d226528a65148a8305e22862514c30705da28a2abdd2f502ed4bee11792fa8a0f1c34283553b902a204ca918502aa2f548c3874f71815a3dc2a84c73f0a8502ae14080ab0591540605e84a6a9ef09fc0c583e50769537e13f83e7058d535e3c581810b561632a6ac0bd19dd531e32184f0a98b223c70b539f904e56c2637c8270ac24e7c4694bad87ee0b3204ac1f103f2025497a45fd98de17f41ed8bac983b0b24451c81510261a0c14a8c1d0116080244cc3ff0e820df418789671132228c74fce9f294f077c1cf540385920e8c1664c6fa8060c2c637548d8e36158c2d694f486530ca4add5471845a0b12a2dc3db16b951169c48df8a7d74fac315544387860f145e34877830221daa0ac34921314e4ead193931985500e63782f318f94e4e1798c74a65f417c8d7833721f94c6e10785f2a5870fb4961530d92861ed297dd0d100514b0e359939281f303e42f8417d8ae605f28e9c0b30051141e091850696872d0caff8b5a96870e1c5a147a9924a1ea43b34bad97860bdc5d64c6f99ba0bdc6374c95904232528d4c71d0e462dda586c3d1079e2c328cbc1e70bf5464e4d782f5132946461dd8b4aa31f201c40691a8a2af16c4a6b50d1902a204c08d8f46983b023c60e50ad9052104282dd1d306624522825d119237e0ce492050498cb2116a7e2d23f0db648f27ded57b20753eee7dd86e10db63ef27ddcfbb0dbe3f127e6c70306453f2e06d84ce8d7f1afc64d83c317853e9e413882919ad3e7e19c905a9ed320a4ae44f4ba15a1b8436f92c29bd733741ed8bc2983b1a0c14a4c1799ba2f0c1e58c9a982758748c84bbb87760f3c1e88bba982307a4b204bb3845a0b22596c0bd0205261e08b92ce835f0b4482141a7840e0f3c0d794c5034d21de10383cf298e06ba35fc3cf07762ee22fec5fd05ea0f3c1e88bb28bfb0f3c1e88bf082f3205440388130ffe3f2a05ac7ff00f6029c05a81790bfa1b14366895b12c2086c20e935f071a05b40aa8161279e1afc16d80dd10ee54149c694532c72455c17e94290ac61efa43bc7ff014e1b144ad841d00f63fa4b1c938d0fb227c43df8723025a3f3243ac81510261b060428083040117f605a80a7161e086c3ff817926be05b41c695d50d360b9417d88751666158c60e4179816a029c3ff85fd0d8a1b34364895b043610749af838d0d82581c43b817902e207e416d953b008e11ba0bcc6c10ffe02d405385fd0d8a256c10d935f083a1b3436781590d7e05e424f960482f302d42fe86c5014e256c10d87ff26be1b04366838d10ee05e2493c047018d21de43b82468d831ffc05a80a70bfa1b144ad821b083a258403d86c1124e58e43ec846d0d82029c36287ff12b6086c9af838d25e208c47fd88751f261d747c74927814e1dc67b4826f1e951b0605386c50ffe256c10d935f00f610740b281590f7e1c8c35f8fe92c724e343ec8fcd025a27c235fc81510260b5416b8fa68bfb02d40538649161e17f43ff821b26be107437487710dd21b04361881510260564824849f001e) (q (ReplayFast.packedGroup 6 0x23fc2b54d7f8c62128424c8d7f0aca3b342908f4c9aff3b246c48f0091fb352c472863111fa3b246d480f11b0523f66a588e50c6215947ac8d972d2623f26b4cec91b52232c7804d4b9b6635fc24f84911a9636a47808e37119a230446e966f1ae2117c9ec4d4b9eaa236c42388bf1ad238dc6a54d6988c6174cb508d689eab118c7aa88cd1182352cb37845d2b1235926a5c4630ba6352cab8845d1b353d562318f549aeb36b4b378d749eab3d54b378e371ad13d562ea85cf1eaa352ab50d57108ba3b72b37c5d50b9e59ba6bfcdb31e7a17542e784631afe117477896a12b1136ce47285d50b9e5aa4b5385211e9212742478db31e1a38dc46688c111ba56242708ef101de117c6bf56a9893e126c24888e50baa173cb5385211b5a3c1471b88cd11822374ac484e11dd203bc22f8d74ad4f23947a6c5d50b9e3d347ac56a5907217d26efcddf0a523cd26edc5210a5e376a33ec67d0c5559be07784e09b6b11c46da4d898c6217542e78d891c4610e26c4c5d50ba2173c00184791b122332754c5d50b9e388a465c0371c6e232c21c44e58c623aa46cf803709ca59bc21c4ea9858638641a58ea8ad47149429885192d2d5a7e6cd8d4b08c236a2b4ecd691e02058c6e956978c3e19f477e8edd1e0255bc6e95695ab12230cb49c8df09cb17542e786e101e21392b38c5d50ba2174c2e78d21089e33d2af2c5d50b9e5a8c26f88dd119954a62ea85d30b9e33b471c86c32ac150ee41b87490ef94f66ac48ee49eb3174c2e795288f671944ac4875d108e1eca026c43f009a3b4402682789e9b23f446f96968c5b562475d427984c6383a026c8e5009a09e43164f318baa174c2518f2388fe337a77bc5d50b9e5a52316c62d0baa173c4288e23916a362646e969690a3318421a852b1c5d09e602688e50c2218b477b8279006e15946f684391166211c45f95891c6e388c7098e191c5216442a5850084f3239431682790a3213cc42888b9086909e677b8d89094209e2788c8c3108e233c4598479000610e213cc8e5009a3bdc6c4859f0c2218b42ea85d30b9e3c44ac4856504f214c499088b511ba137c36c8f2d1e7a3bc42a585011c8716e468445658ba6173c292875d086a57942b242798c2218b42ea85cf04f210d445a88dd1c853c4631685d50ba2173c461884711be233c45984df08721b6400184791b6909e630885d50b9e09e4721c4df0db23cb46f48f3d2ade3bc213cc6110c5a17542e888db11ba22fc45a8439000611e47218279092e3bf4ab78edc9def013476cc6e12ce138de2ea85d12d3d0136472804d1c6d390e24b8dd29c6f18b46bd8e371e8a14ac07a8d829c6f18b40188ded1e5218446a493d91bca14c44b54d498baa17442c88f09128222cc45f96a308f23d4403e84a11b5d013602688e492d717542e885d30b9e33846838d0f089e15b423242798a4a14ac79a8f2304f23c02224c5d10b9e25aa026ce3718c222cc42385d50ba60d3c6f28d49009a01742248eec9a9318b401e8ded1e5204640208d4918c222cc45f86150c2617542e885cd005201e423c8f09012202349914ded8a3210eca1d84f29b6b3d246d984971e1913ce2e885d30de613ca6c1c5d50b9e1384b37843492d71eb42da48f991ce23e2044c08301124c1a472d6931db23cc46f685d50ba23bdc6c1969d11b6239445f88652d4a36d4077896b2d3e3c424b5c48f09223d347ac896b0576390ab52c49f1eb25a8c2498f10ad4717542e8867108ed5a8646188df1eab03d42704ef79eaa5a7446d88472d263b64ac4845f1ded56262ea85d32b115a76b4e8f54ad3f01f423c4f319e623d52b4ac6d909bd3cc6b498ed91e623c44b4a88db2d3b17542e796978dc2137ab4ac5d50ba222fc23b84790ce201f47ac849f1b693cc6b498ed9091e3cc27a0c11900513cc6b4a8f4d2d263b64024842b0baa174c2e79697090e121423f969b1532338c67692f72d3a3d042858f3109f24fae215843f27d55a767ac96931db217542e985cf1eaa1b64231845d09be360c77b88db108e55c2b4dc57921cd5a5eb4d90e72d3617542e885d32d2e15b46755697ad2a3d647aa86d92d3617442e9856d2d2e348ab4dd6951eb217442e78f550db21ba46985699907a17d2b4bc83d26295a56b4984911db15a4e72185d50b9e3184b3888b511ba0c2427056718baa173cb385691906a1062b47c0a705c25452b46c67108f95a2e2ba9656ad1320e49ee533d905617c2113c22726795a1e394872b0d8d5a16204874b10315a0e1188691221d5a0636295e2a1cf08742fb4ffda1ce0abc14c8ffca5a74b4c124567f8ea2155aa7ec3ab29f959ce36293132ce60b72b3ed4b1064159eeb3d8abd0e462be2b3dc7250e3a2ae2b3cc2dd2612038412356778032037412393128e0b1c243828818aceb1d3440c87090ab159ce06e8292ace33184b3784dea5d720743c6949b25d61ee2b37c8df116d59b637f86fd103159ae10283dd013a06b2b34c799076d599e3c585a70f6959961d981250f461e7428056638e8e1d14315566187724e42b2fc22110824d7ab2ec39128d5596e3a49319889e4f24716c1f909a5383671693191c191e4e3cb8793100a15c46be872b252611543ca50cf9056433a876c82f0fbd433e10684dd0be53f4e7e4833b1fa5202e87690ce8173025c40580b9038e07143f256598e52) (ReplayFast.packedGroup 6 0x4d2432594691cbd122e47e88e5009a00c4030802b0916000c5738f390a523792573c47f0856174c2e7804902322b9c470844f08a62b0c014856b29c92b9e08c80490b7e04d24b5c44f02fa203426648fd91ca000c573803100063ce2245c02b00c21144365847f099900ae2ea85cf000600c403088fd12d6122c67188e51e7235ec78485211e8a127424d8daf0b7a3d44077802b1a0257943488e0c95cf143c794448b8baa173c2458ce295c70644014448b92d623f42ea85cf15362a642e98ced00c200c4001804d11ca3ce4236850f08ae115479484fb09f21644315848b005201246ed8dde92d700c423788fd91ca000c018806111fa17542e78ce302f305e479c4485890a16f435084a291fb17542e785d319da117c79c8ce30a423d142de8d01028a5a2c38d8cfe88cf1b1c26684d3091207e4b3f862a829b07cc263859c80c300c42ea85d10ba6173c0a680611a4233d4b3881e98aa615440fc880d09a501862e885d312d601845718d2680c325ac0a6803111ca07a447e8467089e0182233d5e70e92590a0f4cae7006205342aa81e92bce15444b588e5089e119a573c0310baa17443fe880d0d3607ac573930719c12b9e018814d0ffa1a6c0f48553085a1d443a4874d12d6013447285d108ce2ab4080496b806225020a6c0310ba2174c0a6896b15ce25046934ae7829a174c2e8896b15c72394a1188391a4a1c6c683496b8062053447285d50ba223f42278ce112d61c9467d496b806205344a0c8330b8617d247ec21d2bce1a6c3fe87ff1066155c716846689c3114436584d288cf17542e8806119c105e62928ed0829b173c2e88d0f0062013447285cf0ba2175467a9671293e31dc2e98d211d4e324c56884311d6209e40fc92f7029a134c220817908ce010411a904084f359fc9e4880d0e9a1334080c4810c5500c647285d10ba6173c08084e1006209e46904851899a133c406844983f21562018c4490006239442888fd006213342678807121f07cc2ce48fd90a2112448784cd0892214448788e10b7a23f2487c4e10006239422e84611da235ec31e852b1a923d1247ec85109c2040402688e50ba6173c47e87251a5923f621884f90ae21b1c571871b15cd238626684cf100e539a468c5950b2e201c5d848cb832e51fa428c10109c223942e985cf0baa33b42b8872319fd1ece2de859489c30404224804d09c217542e885cf19c62ac46878ab3089e18b48c784f90d8d138608085d30b9e3422080c5770ada23942e885d3020215b422488e50f6637142ea85d309c11ece41987b280c317542e880608f6716ec8cb91768c5b1334983854b08b207cc2b5859c8b6b463c266456b8f361e7c31544e583463da2224c44908fe174c27285d50b9e15e467644e589ca112423f85d50b9e15b42b88cfe89cb112423f88e50baa173c2b6872319c5112622484e48acb036c26944e58ba6174447284e50203349408085d10b9e174c690871b2a92349a272c5d10b9e174c2bb8d2089c3337c678871b19e500c622e84611af63b4479480310c7a37b2224c8e50ba2173c2b68d0f04f315c43918d32844320c4375406199f21c6c67d4003889209e411088e500060184230826f1ac1112613c845d044109e6472800300c21b642ea85cf089209e475d444980061b6411085d50b9e118c26f88db108e56246b282691c250886472800300c21b642ea85cf0442579422484e109ca09e6ac482791185139675d848f1db9112636c85d50b9e137c46d88e1108e243cac484490a423b92270c6311e6a1ecc774427991be137a110c8e500061b6411085d50b9e137c47088ff0eba174c2e7856a8443239400180611d92117c6b882691c51018636c86311dee57942b288db11ba211c45a958926424e0c4a080372d3e5a7424b8850800723943188d4b00063b542b28f3d044214ac29885191e9237a479682790a963bc4ac4884700c222cc7868439006e36d213cc1190ba6173c28185b90b7a34b42be871b1a5508863188ed50aca3cf42e985cf086a22cc42388e72b1213cc7788f2d0a9604047218f30820317442e98d068007352c00188d104f21264250855b11ca18c402685d50ba2173c0808435116622e445a884711ce243c46e958909e6137c36982211e0a13942da87a70d6a5a5c1a78e188443362447241018a56362478240618baa1744788400391a2352c47286310baa174403084a50442138431681012b12230c42388cf116610e4001803708f2367a316c8e50c621464316855b0baa173c221854b11961b4c26f88dd116a10e44a080372d3d232e47286310a3218b46c488e50a620134b5184e51ba61ad408c85bd0a0518b66d288cb1df908866a5806111a20884270cd971d7e38dc46688c111ba59bc6b084610c59088647286311d5210d2080cd9b11963b72030c8d11a96239431885d50b9e01840808e23086904064728d4b11a201842ea85d31b2e5a5475d84611ac259bc46d88e709e63b142a58f2312d5018624a88fd1d9a1454762852f1b9a04646cb85d50ba6173c07884e111b6211cac48ebb0a9655bc281861908fe11845b08ced04420404030845a91fb18c42958dad006e10e445988b5108e2374ac48d7508c23ba2468cd4b11ca35fc468849511fa35a4764852b1e6935a631885650a423b32468c6310ba6173c6b4875d0aca365c75f8e3711a2)))) (q (q (ReplayFast.packedGroup 6 0x2a642e88cf515363bcc05880c125ee03142e6817d0f46553427d8ce303d238bc707852d1b7507a620380c1018a02c4ae981c52822555ca8e417d8baa173c619819b0ba24ef47178e0f1bf60aa470481c51b7614b401d85b7121a10f208ec5cf0baa00ac54c80030ba233d426480b915363bcc315811d0baa173c0628c33018202c42e88cf51de6063454d8a990ba633b471e849928c6165ca2784fb19420a4c0148dfb047e09d4638411d800600ac2ea85d10b9e33d426480b915362a64779862b023a1264a718734823b00ac76a864b0ba6173c2ea8ced18c211544598ef1108e111a05cc0030c8e190c05c8f511daa3b6471e40b98dbe00ac00186430baa173c3748cfc80632c2c3dc402b83d200ac02681e9023a00c401587ff0ff6000c0be8d3708fe1f3c98380b90e5a07ac0fc92450ef205ca13bc83710621cb20bec1e902fa047401580030fea07840ee85d30b9e191c321846f0ffe1fec3888d3708fe3b9c3e79307094e34b406d80df2a0a122ca3d8d2883d3047401580030eee34dc3e7873082fb371408e414d843e105a08ec02b0ffa17442e985cf023a05f4690411d8ba600ac41e85d1023a348c36f8003029a190c279414d805620cc0a6875900621cb4001414d805605342e885d30b9e348441c8d24829b047401587ff000617442e78d330eee596a08ec02b0ada0132018c02b0ffe1ff400187110e061c0408e814d107220cc42081e90ab600c43fe87f70ba207743f785d31a4e3324692846704ee174c2e88489199107a6015814d108220cc41c811d00061c0c3fe87110fea17440ee87ef0ba607a46938cc91a4a439c2cf8467089212261bb838128f2323a233c5d10ba60ee41ea83bf17be4b7c65544498f72524c85641e98056000c38087ff0ffa00c20a6c11d00061c0401587ff0ffa17442e985cf1a4200c62278030823b000c380802b0ffe1fec23f80b9899a053498340318892134a015c003017200ac3808031089e2142018d423006217442e7847f1a1d00ae05c94230062173c30e81e900562ac408e86c708fe18b208ec5cf284600c400185c10c3a190c98a8d1708fe000c32186470b3e1c443fa81e103ba173c2df85bd094e2f5c68d809707b60472015c0b9000600ac32394ca805702e430e81e9284600c42e685cf156200aa0f4c431085e10b42da402b8d8e00ac233856b0c56122498381fd03d2206230ed423006217442e78d0e8b83174401885cf2846343c05c847f089e23822a6c47f17dd02e6a1185d30b9e3424018c0b90062170c9ee803089e71b847a840b980064cec05c44c98dfe1c04748448b8b3e11fc2df84a717c2025c08e83b9079632b40fac19711961414245411d96164eaa018c0b90eb2000c39885d10b9e174c0188d21000616f42e885cf0ba634843cb847f25421c0446840b98062000c38887f50ba217340f081dd0fde174c2e794231a422b145618e3901722f84096811d077254d469687972d0e1ca439587db03ea4a8492284891a8213220fac7972d0e1ca439587db261e4a840fa84890993075c40c445983c21fbc1bb8167034e03bc6a7411da846174c01885cf01722f840968e390ba2348400185cd023a350c6e492450992502422c81170432056c9678b7b1aba03bc6c944c98ba2173c2e98d2119224b94738830f195a065c245c7a3076511663a5940902861c0c6a3819711964d34264820084f30e4c20c411d87b60f3c6968ccb0e521cacaef84188173508c01885d30b9e173400185d11a422b145618e39042202e4696818d023a1164245873504f20f44665839317c5122e2e985cf0e061bfca0483b3192232b41e2830f1ce1116601894230b9e174c2e680030ba234845628ac31c72084405c811d077209e439a86ff0b9e174ca1180310ba23b9c69042798006174c2e786470c861164a948d290dbe3cb428d8ed4823b08442e885cf0ba634840c68e3900061734380850527861cd4a04811d0c1e190ca948d2904f21e8c1d983b72a3e0f940729556817306343cb96870e56538c76b85c1091249140eb81d1039e20643ec84930171116600185d30b9e191c32195291a521b7c76a8de91d6a49140e48f2d0a263d2213cc5d30b9e32b46488321061e3a1436c8e8882f31d242b893c8806305e401881f9000617442e7845915a62b44227848b09e6156c13c44f38b9e1744018817908b2113c0728c7703fa07ac0f985cd0ae64f8475392d3192608d472b448b8c8e15cc2324459806207ac2b6869a83d320142a6814c82f305e423f94d882f300c40fc880d0996155c2b8880d006207e4265855909f6000c38084310992238407180df03e6568477581790e5a00a432384a7007e11a20bcc6150c4e1cb2018c573000600c4a6d81790e02113c0f44179901a113c9494101885e0402030c42f0c8619f2018d2ef100e00c40f8847f1f6e133a018c80d2791000e001803121ce01842dc8002809b1ffc3fe93188057186430e845908cd000e018800311ca122c0bc802b0ba6173c47e804d005600c42e985cf16c101360158061006201342e985cf08622b9c01585d30b9e23f2245c02b00c200c402685d30b9e122c27988fd0856174c2e78ae79a1213e4558846689e700c40158003091623942798ae696c307a46844ae78ba6173c23688fd889e3422279c5d50ba6117ca4f8eed1e5213cc47488c1088e) (q (ReplayFast.packedGroup 6 0x3102327c45f1a4612e4864826d19f6118449c82bf0c9e029c65883a3216a350c866833b1a9305848104d43857e19fc32187d90d6a34de37688370e61193e15f83b9219218cc21a88b511ba212c45c893d117a219445988bf23161b846f880030d160bec27184e70bbe179c2f090c70fba128424a8fcf1a4200dc03e84b3013e066c23e90cd176e0fe446585ca88fb1d7433486010c06193c23e94350e4d12e622f8d232316118449c8263049633cc63088b511ba12e48b38d3705fa0bec15784e71fe2178425091949a6f350469b917a9a830d246994d37857e029c65883a322da0cdc699c161208d32c633f8cb08973318445a88dd117a219445993050496098c01e82991a563fc424c8d2111124e8417882ef072e139c2f09195097245ec16187dd03960fe225cc399069645b425c919a9a5703c4aca4d25866643da691cd232176095c8974d2384c6092c8c14d219a42098c12591889a4344ec12b90be976b187c5da4cfd84ae3f9a636cb570ac22d4a4a9c95319fa31b267fc1eb05c133f617782ed16b131b659a830518d933ee67990b704ae443267cc8310dd933ce131917299df44343ae911080c31c040304ceb859a021c16345b78c6603c42db4ccb8ffa20343764cc98d560b1a65bc05d085a08442644cb190f60a3c04582e0995b12840e84cab9d365902650cb1f26f22c52648d5b125e250f4993940c991f09b412f915498ef1b0c8244c7181b20b822bac1450e9215d42aa4c378cfe0b046df4bf7841a2fda609c6a91062485a602c1432be51d5605386e6829f1d540a74be38ff610543e98dd697c32f8419b8c0497c30ac48ef4bdf843658ca3d0c2870f420eda5dac28326b12ec61e2830f196254e445445b58b6a50325b0c6470e692c2e19c834b069e4142573cae7066e0d248e44ae7a0f20cc482e4ae3a4a614c49134ad18e965972561c55f0edd06b60bf83cb035909e641d827895635114993490d8c1e187c39a4905860e0c245ae48fd9776510c5da48f38e021cd2472c5911c952346017966c9177176ca59489987da52b2445c0d910d7084ca2a485381b233bc41e955909421baa426c0d929a909d610a82748fef4b8c96e82112a3e57523fac0411e811fbe00f8019064a0c7c9c48619263a4c2c22d47b78f6e14bc29191588f6f457429491528eef209c61b4715907e1062389c4d91ddd1bde1f696908dab36f413e8e448cfb03649a1930904021b34af946738c1a186439a462d878a00e230ecf7b1f1d17962529651095917060908fa3297916ee0e482cc8a9f0174a5e854f040116de2f280a283c3078492d42e3845a0b8a2dad31d25e10d561c383d10e3a0d520a3c409028e3d1c279c74b06e11326a5e81cc89171bdc494448780823acc0db9322873f181c301839f0cd21c4c38a9590873f181c498892f11764ca421a87190d250e76112885286bf001471841e1a51e146494441838322049201cc37d061e1d043c6881d0e3a121c445894712ae385c1a995bb0ed21ee43db80390a4618bc1af889f1e060e7c1ce81e1030619cc15288990daa04bc426886a86bf1c743c6881d061e0df42438741128e1da44458353112a09441af4489907e1b9a243c89111363a7a242c30f1e0604b4a62889e88cf16c410494f488b3169c4ac44558b5253a221ec5a92a1651cc4ac42a9920a23ca0eec40b0d9a206208ecf631ed60ce47af40b9a7fa1bb2015c20926d1000e00185790171000e05c93790056000c38887f50baa17440f081dd0fde174c08e8ceb196e0aa42cf843d19f60874af38cf919c217145e683d52a6a11240938377028a4f9221ec5c301710aa687380b8823b02e408e80030af61cc208ec8330b7617d205cc5d30b9e17540158ced055215c43a4800301721c049d440b98baa173c01585d319da0aa42b887490ba233d408e93a909f602e411f846f009204d211fc041026902e62e785d500560aa411f8ce3087a117c2e785d500562a642e98ced047e115405c8a9b0c56174467a8003090a1cd221ec5d30b9e17540158ced028a15c408e8bcf02e205d410d8219025a32e422c8b648553174c2e785d5005633b405c8003055207c439987010dfa15cc2aa42a98baa173c01580b90ba233d454d8a990ba633b411f84550ad6000c15485990b7a1cc2154c5d50b9e00ac05c85d119ea2a6c54c85d319da08fc22a856b00061c043159519000602e4380872d0b9e175401585d10b7a33d20cac19515c508fe2e7802b0baa174c6768003047e1bf47f9423f8b9e00ac2ea80b90ba633b4001823f028a595c399423f8ba6173c2ea823f19d909d61f594ac823b00ac2ea85d10b9e33d42df811c83d305140bec21102e10476001802b0baa17442e78cf50ba633b405c811d15322a6c0f484c91de618ac3a8844108aa09d46099653090e05f42544275899208fe2b8873283d33bcc2648493008e02c4a7192f70e5a15c49f5411d823a000c01585d50ba2173c67a80b915362a642e98ced0b9a12b40f48ca10f46101c2648ef30c561d440be87350f9a1acc40c93b31e7d07a62e985cf0baa00ac6768a990006174467a84c901722a6c779862b0ea206342e6817d03a655440f6821516ca32e40f48d010f9a1e5c359881918664ecc1738c7083d30efc0788d9282fb1324acd411d805617542e780c51866047434584a30562174c2e785d519da) (ReplayFast.packedGroup 6 0x30148e68200873f118403a835780ba19849be92f12b6208ac21680290296086c9bb817286a70844b248172862b0c54184830716b50c565c7830519b50a3e1829190838307045b94265a44a0994837852520f109962938529245507061828cc282130c1c084944311fa06761ed8c9e821b1ffca254109a5ae3f12068d1f10a1e47e205cc3ed2945003622f8461001a24e48c58d230c8208dc05c80d104a6092c67d8109086a22dc994810d0dd21b7c55a805d085a01dc03a87bf033a00a46758c3e821b117c691810d0076462c00682370c82118449c80b901a2092c1298cfb021210d445b9329117a21bc36f86e9021601dc09787bf033a1a5c1ed9120833b1b7c3df8b732b5e30fc07890e3057a3f9a086c0b901a2092c129819d19f50426293819c81a302e48c5800d046e1b7c22f8d230c82118449c90c90562318445b93290d2a19c469080d10a1a149c28f8525231a411c8ca88e52335034605c90c919e6117c691800d046e0ac48c58c610dbe190445b93292b5e459c6a0917b0d2a19c4690866b0c0e22d446e88b311ce34cc049834f066e466c8b6870307460c949c493bd0216463415e84f71fe215fc0788e3b091902e612b826308c224e48c5845f1a4600343208237017243341368cfb0dbe034485c82b5021210d445a88b710964ca434a86970c020432068c26d19f6098c12b845f1a46118449c80d10213149c6a440d18772118449c918b08be348c0068641046e02e413182571be209b436f8443086a034422f8d232316003411b8641086a22dc99488b51096095c1318461127202e486686df0212181c3018693021b19a43d3933a81a322dc99488b511ba212c459842300061a5434b8f190c021824337866d0cd21d8c3ad87f912c6235c446894306ae0d4c3dc803b021a178426f80d10985042622f8d232316003411b8641086a22dc99488b511ba22cc473810904ae098c2308939017243344638d5904da1b7c001805d085a0a5c17d82b7053e139c2718fcf2166179c2f0803f010e08b4863802903821f6c0e5810b0dde125c1fc80fb1a420e5c1d195230ce212cc85a90c30d260c5427a91a109ed02e612b88c71ab2098c36f805d085a14943ae839f086a22e445a88b7127a212c46e9329126e1c9c33480b9218e1e9c300864b217255fc14b82fb056e0a7c2718fcf216612bc01f81cb010e08b422d86ef07f200a40e0814901f652ea11bc23704ae098c8654237a2be092c8cc40b9856a4cda050d3290d2d003622f8461001a24e4691850d0a3e149405082570496453c8ad8bb722c1028604f8263231a46545db919a813f43348618bb7218d020684285292505014e41b80b8801b118449c918b09720204129825719f6003402990e305a20284161809f05f608dc03b84a122b6439c2f08b32846f4d0c16e86c5016a06961c993328143020425c825708c224e41298cfb001a014c871845f1a4644840b084992072348445888831b71027e05382dd0942456c2f08bfd26f217d441e909280a700fc02e842d045a3b8404382c1186e00a40c780530c9e063c24582e1278e01ec18e93b280a710b402e803f045a021c0148c3705823b8471a804f03820e8c7a9805309160b843ec807b04c9014e61b83a3013e3b82006c08104ae12e422f8d232316118449c8fe7006e03c421b88bd116a219446e81a52242014c87182bf001a456c2f084e7060e0bf40508ca100f2545406c968e801b020412b84b92316117c6918fe7006e10dc45e8865034a448402990e3057e08b43ee800d0022010443d95150746122c04fc2d71a86394a029c29d1a55003604082570972462c22f8d231fce00dc21b88b3117a21940d291210fba22d446e80f104a633ec211800308c224e402e842d001a00a403c80a1013e0a5c17e829d09c6139c87185e70bd219fc049808b1a4212d4259848b00a606760b0903880a74dac87b81091c6608940ce810d108a014c11b81e5051d122e170931308fb01ecb1c428f9c664dac14790f7072e0c5437c848a801b020412b84b92316117c6918fe7006e10dc45988bd10ca0694890810901e2094c67d8423085a042c00f81610b6e095c1128297053a438c43d9515072e0e8c87b864d046e11f4006464d862a394c37886432766350a2dbc0a108fb01f46a741a581e200dc15980a1014601f40d28d21092a456a040c4b908be348c8648633086a22cc45e88b5260a219446e80812172462c86486e108c224e423e82fb0566193223ed0b9219209b467d918b08be348c23e90b31a963f3c01b80f10b6e02840d2807d218e353e24a8d209a9700fc770808705825a3c0f9864f83d603640b08cad0ddd11f622f8d232316118449c8d2b1f9e11f417788890932348223ed0c90dc211f4273408188be348c25c90c90c6610d445a88dd117a2194459930523161b8423089390c9e42cc0408d4b1a9e1f6486486e105861264690888927420bbc1cb84e707f217840e590c69a970bec14e864d89ce3f3c23ec5e10942431a040c4b90c9e42cc1dc845f1a4643243198435116a237442588b9127a22cc45f918b0dc237c4001846112721a2c866875d0cd219346a582fb053a139c7e785e70bc21264690808108f9352e25c90c908c224e4866875d0c9e42cc22f8d230c6610d445e886523161b846a582c31a9f3f3c695c0371a55352e0538c3f2bc6))) (q (ReplayFast.packedGroup 6 0x190699181ce8bd316c410494308b6b33ccafe8cfa8b27164c3d244fd89fa092c67e44fd9fe2098c7e744fb99ee2c3a1dec6790cf62062132c265212500f667f841c801b00f40064265a66602d463841098c8623ca02ed0a7206a0ce482b403d807a4bc4ad880770456117c2308075077a4dc41c68161072213ec02e827f05820afc65b86ad0d661cc49bd826480bb13ec216805d021208ac03a80290cc256c401e8461287a16d4a0684fd0bcf1ac4351862a89f74bc41de839102ce05841c69371085a0174084822b00ea00a43308c0526fa56c403b958d007a4ccc05a86ed0a9e50fc0f98be309f632b426444fb88be042403b950508c256c401e958d00ba19849be8c05085a08ac03a8029077a059c2a7943d0b6a503427d92f1072202d41c693330dda20c4b0a85cb0bc9153e16994bb10f50ef63308c0525e201dc115803d085a0ef464883710cfe57243fe874f0c561bb435893f126650ef6216805d08c208ac33095b1180a042403a802925e200f408b831b02460c5c0b985b503d62fac35883bc84cb1afc13281c089a32584a7c43d597220c1466e43578ffa4d7a084c66100ba3014ad880dd003e4df4978958d08c2042498482890126023c1ea832509a208040b39326821310b401e822b2b621984230880d0cf204241ab86b127650e7e1838b5086af56c4367940d08c216d4216803d04561984406867902120b5436287ff00ba4bc40088077180a03749be958d08be1c0438695b528f20d5c0b08167062a1a6c2a782010d82064c16283f70fba0e7c9bd81c10ac6131e5c48449860a335a1cfd37b073e07021eac74f01ba0a24049808f0fde08040b39478877b4ecc315867f26110d5e02e866126fa4bc4ad8822b08c210b42028075043630141c6817306a64d7c3fe835701ba3aca1d0cb5b05f22c8a109c7fb0e1d02a6a5e821304020414054814a873f4ffc13187b720690a3e33c867f289504263ff86c5016a01ecb1c84b90ef903de98585b4807b01dc07b933f021200f40b08665001a4dc419b91da84e7305c1398bb907aa32ca139c3bd17e1051e59093c118a903de01e800d0cc24f3c1c684610dd200f4084800d0cc24f3c07b805d26fa0d9c2f4840b06ee051c2169333073e11245ac8b8900ea059c1c8831504e62e0ca2b8195281a16d410084fb282109ce41682730592025c0628b090b4a21da139c40b04e60b4c13f820116960a3c0bd8791074242b2224c461007a17a40068661279e1ba408480f7073e4ccc1b3840b028e10b418280f119ae136465d86cf01ca4c2ca1e9457090651d41398cd1193601d40b393f917861afc575439f8dd20e7c182894119ba0e44873961728464d6c2cf85b91786206c0e08deb025a5504668439f8dd22d644a08b9110460ddc1c890e72c2e0c542cf85b9161a46a4224878b170503de07b838d16b2083c1038b892c2e2c22084c00d021200f402e85e7002605540b3839f0bd2102c0a386e908be10b4119866126e24f3c4a28369071a4ccc16682c9098e0b4cae48201297a0fdc25687cb0faa2062084c03d072204222f3c39f0bcd1826a7e84151031179e0068661007a4f3c2f481470dd201742168075071a00a499984f385020b221cfc5e9007a051c02e842d007e059c0aa839f005221d474d439f807a0584374800d0cc24dc49e79409071a0c541cf933f0cca199c59f439f88be051c2f4803f007a01740b0816702aa0e7c006866126e208cc4a293cf2812131c230838d0dd20da4205842d1cb213cc1009523297a16d435f86cf260e50f424b82bd2476488491c851f038113ce3308233128a102c16c82d3058e13cc3e287d1103113ce3988e58898f10b40c7827f29be1e84a3b95470c550e7e01e86e926660e34084d2f1001902ae03b8648807b118401e844f001a16d49789327024656c4084839f028e1ba402e842d2712131c039802901560a2405a944a898f0174216933304fe0b2401f91d2807b017401e90490d9e17a201ec00d281a00f4050d30b2b6100f6230803d191e442201ed40d2b6250f426384f3241256c402e866126fa04241cf81470dd2117c230842d00ee30141a9895b26660c54a3a86bf0bce098c8fb91eb243a00f41fb93830f4e028445b45e7a4121ba467786bf21fa0fdc15e85b78fb612b2279c109073e1ba403b8389062904262308783001a08cc01784f725e256c4330839f028e1ba402e842d00ee01d4602940926660d4c04d811702e607ac084414784560032084c46109ee16dc2f3800d0cc201749be846109ee4eb41cf86e9085a56c497893090e965a14343882f09e651d40a38109007e2eb2084c39f0dd2118402e842d0052052c1fb8371059a048c24b81090d7e07049e8825f0beb098c8f5414788c213dc9d69685105e017421680730052051c1fb80fd059913ce999829300e63d9c0a584f28bcf118427b85b70bea179a300c785105e1cd22fac6610019179e23084f70bce4c242f4d5b10019179e23084f7260e0e7c374800d00ba116c2308783085a56c497885b5264e048c01480732bea09fc99945b788be10b4008801f001a1984ad892cb1d36580498444f7901a1ffc3c244c3a5021904898862f225d12e6394872b0c5512d61f593b688473a6ca82439f801a0e7c3fe93f0873f4fc402e866126fa56c4202842d0ffe20d41cf8011003e037404d954f0436) (q (ReplayFast.packedGroup 6 0x10bc46585df07c6172a6acc3e3294506b60d68cf7136906b6415859f01e626041048cfb133a135c2f8891b0d7217542168431035a26441ff82fd130a356449487410e7e36264c68df91349356621784310f121e343c889b9135220d41f6963d0b3906b6079898129c22614218842f119626a40c083d72bd22682079ccfb133a17542cf842f086203cc4c68401035a26d441387411ab226c435c84d71afe244c49287891c4226a43c585c9137135fe41385eb0ac235244d24d59907e4e34976941b1b1226e20d6c59f01e6188441d8629035a09d49769672835b20ec2e486130046188475292ed2836261435a829303963fa2079c21501e64d844da40f3885a10c46fc89a50e7e15844138cfb133a0e2445889b109ae199c07985ea835717a40d68d7f116226340d58cf7136a1d046bf9615135a209c67d899d0baa1894013842d085e4e346ac8981135216946d283b92a060f8c4c8830f2912472c25d91ce9b4b20fca0c41ab9afe20fca0c89b919ee26d46bf9615135a20fc31280270c2610bc21883b91b12232c97689a91a962604191872f04121c740d58d9fa2ba0cdc8ec4d898772263401c89909aff33dc4da89b10cce35fca4589ac9aff26843128613085610c437b92b724f6146439992c68def16bc2d08981194226a20d6c5e90dee06b26aecd5d15ca20ac5784d5d904a209c5704c718c5a291a5f0c6130c421ad44fc8ab714822af41bd96828def1bdc65082150c4a007401186210c364e345f086c5107e4bb49af82930f4a59cc1b39309048e07cc0ff8d5c97c331c49c686f7042a189400e86130c4210ac30d842f0d6a35fc12393610e5a12ac5f0838d082d2f863098621271a1ad46508625004e0f840e2832517c135fe37b8215004618846bf935f082e1ffc1f08d7a9aff1bdc011953f0c2618849c686b518e232843128027085610bc39a8d7f07c20c945f081c5095535fe0f98215085610b40e8816102ca11aa6bdc29305b931c69c68cf72cf52f86215843118e244b49f78be1141e169c4ff4bb78d6a2a8636294948def031475287ff042a0fac20b801d0c364b74170838d048d06b62f48cfb0046005c5db8097018e53846c4948b154235ec0d686f71b3635fa37bc625003a184c30d88350d664b0c37b83ed083a201c3f381eb05c2091c1c787329aeb35d45744d7f86122bd20d6cd4b1b3606b26bdcd7b057a35fa6cdc83f276906b61028d9b035a0c245364d9ba6ce2454777830915c1365e1878f02954310ac21784a30d5a2a8457084db15352a8626c84dd154136260118017176e031c215842f1b12128a6c9c9c31bf227526c4c6ad1b070c244ef4d7f885e10c4a76859503e6201c9844d7b885e10c4a76859503ce1fec20e4d758b4a2b726b8d15d21ea0cbc8854d698612281a6b2c0230c42201c3cc829326113586013801d0046188430d967305260664123943f03d607fc0fc935f1abb0da49ba4d59885e10c497e4d4f906a0f8cb1e93c69a97352c2d585b115a5352e4ed85a313b133f667e85b30b622aca67ec9d10b5a276a2f4c5e90d8a34aa38cc1450aa515c62b887492c39195621684310e821cfc51c8df914f517a6695899919f629d4215842f0caa29fc26c87190946083434586ad0d5227cc544882119fa24544a185e91396328453e85a31a9517a62d885e899fb3bbcaa28cfc8e3333ec53a89991a56195453f84d9041a167c38c868b0d5a1aa44f98a89104217c448a89430bd2272c2df8a7d1a970f6420f45e9841a20842f8891526ce10bc21883dd2cd60d742f4817b14fa1e242ce484f812e129a38cc7191a5655842e48a890caa29fc4cc820d19f629d426c85bf14fa551448a89430f16208453c8a850e365234b33842b085e129c06282b513e51c662cf8cfb14ea2664695865514fe136410689cb0e32485ca50881b151217c448a93671a951c66011842b002e10bc06384a68cab266441e8655242e170c54485b914fa525c4e5859f0d161ab44f9835d103a15ec5424655a92e008c2158017085e128c25286ad018d12fe09687252a69089e1e5817f0f1a0ffc40f86b909b603342ea85b3035a213c01888710d1a226c46a89250e32526c25f85f90caa089a6a5c5b1085610bc21884a7012e06b452b88cb14fa0f6c6724d49885a10c40a285730aa5350e1e5955c9a8310ac21684689a67585c4e54d2b95060c244cc47b3885e10c43cb87b29a4316fc6504cfb8d9e33ea67fca570f16232c53e4cfd94fa32844e54cfb885a10bc07284d499e710ac2188cba99d74adc28d90a899774acc93a8519258132de06284aa99671b0c2664ca1831a53b2648c99913e60ba450c4c8f93a22fc65db8c8f14f22fc406282ff13f1323ea5780bb13420314638cab7060627e25c1c42d085e032c0668b82982f525c5fec0c52c412fc605d89a08fd303943f44be3a5be506a5dcc68b09452ede215842f09492eb65208df915552e0e54787e9143d2baeafa9389023e4c3a4b0c78b12de207438d89032c6125162b8943a926f0e44a6848eda5e253aa472c2112a3d235e5cd830515f522c610d883f111b0e349af48838422584243bc3bf291921d689991f90686421a432c7f906962b9a3fcc7f9207a0cd481247f986660d3487d47efa0d647dc28d92108f4323b489046f987ca4612327d1610496466a326c5b502da24e2325c38d27f5) (ReplayFast.packedGroup 6 0x1a2c2cf87ba81a7225c0cc8a85103a1fe43c480f31432100c32a857114fe243c4b1889d1e060c344b3817f01a610bc218887d026e214c53d813d1472254453e85b90b2a2014a07837492a303cc50c840303322a1432a881d0ff21e242b88a7f121e259c44b817f01a621f44a88853072e066c3d385ab1f8125462b88a7f10a629ec44b83cb03322a146e28a7d0b56258453c490f8ba2175453e8dc514e9225e2b88a7f112e29ec450c145121d225e0cc8a85103a1e240798a1908061954218842f14ae232c53e962f14f1214e09b890e8ff310bc218878d19fd15c63c48199150a207432a80f31432100c21784310b9e08242d885710bde244c48d89292ace33fa3c4c0f3143210b421786b70d7a133453a45718ac2352453d40d381e62864216842f0196034c4cc8fcb14e906662bd8a7f04122084217843114f206644658a5704eb05fc1e5878d097d066653c857b14fe29f40cc857114f506662d88209104215744b794c90bdd043605e82c481e703cc13a8199021a272c218842f0f12232c53e818115121e2c3fc8a7f10420f6c10484bf14f11fe607980d910a653543fc48538d8a214a3fcc0f304ea066408683fb13e610bc4e58a8907b633ec53a86130c4210b444b478984ea03cc0cc810d13962a241ed8cfb14ea184c0118621085a10bc1fb87890ff227cc1499449112f2a0c35a8691245e48d4258923e8ff32134079478981e609d40cc810d14ae2a244e58cfb14ea008c310842b085e29fc09c84d71506512414986ad2a011c564e389e50c5a270a086c625004e0434a70832501b2007430d8357048e4d0c17087ff270a0af49c7410d890a512c06c82e1021a087c00e861b048e198e1c683570746105a2f4cd4b1aea2792242ccf70169043610f80230c420fe4149810d0839066613a80f3090a1ecc9c583e3004618846f082932896204c06c9485106a529410f840b004e186c0cc83670401121624286b30d522fcc4f9448581e6521c53c8629012e29fc13a89cb0b5e12141048cfb14ea10ac21784a30b7a29f42f48ce526ce24541558a852d022a0c26b933c8bd327cc13a83d713951216079839d885610bca804275911603ca0d5c42b085e02ec2e484aa81e717a40d5848504ea2a84079871486230f845f140f3803a0d6430d82470c261894013832301e60c441188d6907d612d4752883b1f2a05849c6872f06272c2c573431186b2184c312802706460c440e381cb0b921cd43fc92d9072659ec8924311803a0d6430d82470c2603cc31285c90e6a0c44752883b2cf6462c0788fea862318942e486130e6a16fc00e83590c36091c01383230c421084215842d085e10c435a87891a9259ec261916322a244f489c90fb22c244cc7f590cd2a2e19c418983110cc600dc03e839c8f1318942e486130e6a10ac218839304f215f45f081c91eb91c560798aa11b051c4e0b08e528adf031c7f44275890a17a40d580f30b3e184c01186210ade1c4c38a827503960f841f582930f122edc7f4485586d2091a13ac2750f120e34312861314a60f6413c872f149e1c74118912484eb0854a70841d1076593413a889710aa0e345254897871a291a42ad387122a250c1c68a53146a293c3c683c527751e261c689ec8e2b085430986211e0e12d435a8625004e008c31093b703960f8414983251fd20d5c4f647138c4a009c4e1821b071a3c1c38994e1064a0d5a389c9df060626f22b7c835271a270c10d888c890b17a40d584850e2a53840798cfb0ade03345538a5b19ee1c4c3168aa28adf1c54a7080f30b3e15bc389c2050c4a009c67b83250e260d5c5278a53146a20743c683cb097e29021abc21b071a050c1ab83708e27009c217843102f606040bf8a67146a16741c68143263d15be67d856f29c2007430d842f08620d64200871302f606040bf8a6714e6296c2ce8cf70f121fec4038a6f28320f6c40e87412776091c4ab82dd124a0afc35c921714d915be21684310b9e174c2ea8a9b152615bc38c4713a9c2081467d89b1123e254467b8855026e04f444b898d19ee26141e5803915ca1c4c5514897885a10c45398a6f14c60df43a095bb0ab6154a42ac40110aa079443888971142358453983db272e297a6b0cd9715f20df495349b188025384102887d027a26c44c64d4f901a0b724d8ccf71a92298c3168aca931b3524567498599ee04f409b93910772243c53180391595243e21684310ade154a38acaa10336008c00b80c70c26188435a8629885610bc2534485833617a40d58023002e121406387150c520e3441a8625004e007401186210c360c8c1238d4f290a0a4c0f58fe90fba1072314c0f3033618a46b44715906a4fc2314c0230c4218a4783871503d60f8c149943e8c5320d40118621085e10c4314841d07c61f2c1498d61121e50fa314c6c5081607ac0f78d65262620641b48628890b02e42f441ad948e37e456240f381e626b4b0a81ad090a17144c04485930a4e440118621002e066c063848513720f8c3ee82931fd1121600b819b130a26c431280270c2618843d386910d6a268409a8735025a54c20d6c0f3135a4e441dc942506ee210475294e107da26044c889b913421c94242838d131903ce0d689b11b3606b44d8883f01e6008c3108017130a031c6d48293287e07ac20e8fe90fba0fe26d4c1ad136220fca0c80f30862)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28f41c09181122e1b5c9ea45599aba032c17a8199085a10c42ac84d70bda1a3c427c73f0e822eb2347c7910ba20ffc507892518be244c4e8931b0b922fc41f780d28bdb357406582f50ab2135c0ec87910ba20ffc0cc8a0f0b4217ac4898915124a4d9c2b88be1041258ea2acc1d907fe06645078a8f1e6e28f43a08c5f0ae2273217ac7910ba20ffc0cc842d085e10c44d08f370b4226945f1874105ea24944898d7f09ae21444ce42f58d721aec4ce8cfb1311032e0c287910ba20ffc0cc8a0f041a1374867891301961cfc5e982f48197032c0cc42f5924a1ae435d8a19151d032e2e88a29141e433c48f8913041a10b421882f50d1e249439c8559026e21f406580cd0bd91a3e35c86bb0bdb28f467d8a1285eb283c86789130e82249435c86bb10a610b4217843110a2286a0ccc2f5145a06641788af085eb0664578830701e5066617a8ae5157210bc218819911961ecc5378af90f1a20842f685bf13c208241e5817f097d17b617a8ae503321ecc57c8821086210bc4658a6f141e10ac65089e104120f2c5dc91568333195455182f515ca2ae45078023085610bc56c85a10bda066457c88210f161794251868b109e257c48d93f30d1e278405d89b4909f0bd45728821112e2ae20ccc1990bdb2b6431286131416172439989e103020bd457282091572168432a8aa3141e2614096884f10e24d9c481891527e617b43f58455123a12c44b1484f8d5210ac217884f0351282e17a8ad90c4a184c3968af90b9628e457c86250c261cb417a8ae51572168450780230c4210ac21780bb094e1a2c3568a0b159603cc148967b1ff92b2e41083d3230250ac20f4a3988620bd45728655154626d426c8a3925461c9455c4a398caa2a8c17a8ae5169224544a184d90f16208455c85a1085610bc51c81c7094e1a2c44b4a398caa2a8c55c842b085a10bc51c851d0a36497a51ccab9085625be84c851920f9258e215842d2116146483d484d885a10bc218908d212212c484442f5ac2a2fcc2e18a3915f20bd450583dd10990bd617a80d326f2360cb2f80bd02da040a426c2f501e628b42018bf30b862be42dc8ad90f1617446488a390b3e2bc44b18ab9085a282c348841f12be255c452892512de1ce4a998aca85eb2bc417a830114150bd66c18af1109a0bd45164d8397e628e44da820515e20c2c069966117e628e42dc8ad90302170c57c878b192212fc55c4bf395e210ac217948b01a6128c25285c717e60c2c4da45c78046005c2e394870d66031a6b0c42b085e02f46b04d75843622626b4c8271c91359641a94a49ac31acc2554d4b904e392448a9367041216940c08dc3067e06a24dec3e1137934ce1c68a069a570f4467fc3871211281e3128027140d29e62178431124a559c3c58a7897f32fe4a934a0786ae50e4aa749e98c4a184c310861b2c3227a45034ce58ffa51aa0d6c42d08621cfc3a081ac9923207c40e8af08ba7174c2e88ac097e710ac21784a5017a588252bc0cd0196295a51ec42d086228f46fc8a9297c710b42188d8893d327a420186bb12521cfc3a096229443232c5394789904e283c21684310ed6234c3a08788942710b42188a131bf228825f0c42d08621cfc3a08d92976f4c3448a4b83a71a034a544c51124dd2a16285907e9507091c1704a7f85c2565a47cc9db12d229a2068c0d10a4a143490946fb842207340f8c1f102e504469d8853b02221bec47c84f494fb0ff420180f3144929ee0648b8294f32b4c4658a6894eb1ae435d8a57953633ec5124a2986160bdc5144a538b92276a527c3d101a528e62e289e0945303cc5104a1999f6287a507c55b133127ce56494bf134927b653188cb1581277e3c588230f71272e14c82af1ff10dbe3a5836e938f03cc50f49bd83160eba207c3b9081d26c61a58349214d2666215842d08c9261601380170269259e06284a4881f103caa780d2883320ec20c4363a18a092c1b149638d761ae45518cfb14592546215842f0862498428c9296921f4d0421d489d935a0bdc5124853861603ca3fcc5812b091eee2158431210249e4853851b25691e265298df9159d18a6215842f28f61e2431486a90f6b17242514789804610ac00b842f018e129c354862985fe283a2e7c8352bd515c63d980230856172405d85e481a7007406981d90856186c03b901a83b310b42178fca81a734ac0698a89085610bc35484a701a62a2400b802303b21724a3d80c683b3034c54481998d5210ac21784a281a7034c4e580f303b215c40cc868b0c5107660cc868b085610bc0ec84a68ae3031464841d981a602ec4e5419994f2066453f80d31396214c6508a7d0b4615c43c488210b9e1fe40798a1908061eec4948925123622944ab85f10bd61ed40ec850f0b191eee0cc8a7f01a6272c4298ca114fa168c2b888210ff21ce43dd85eb122a250c44b4853833229fc41087f90b3e29e442988978e4a1ed2429ca790b3e15c43c4819914fe20842e787f901e62864201895f12ae246c49285eb0e721eee2ad855d2c3a29ea2b8c5711506066453f80d3139603cc50c842b085e195453a84d9133202ec25386ad05ca27ca32ac42d085e32ca2b8c6d301e628a20cccd3301a71fe40798a19080610ac2178199150a195440e87890ae229fc44b83cb121e24944b18957113a52744f980d3040a266405e9501094a) (ReplayFast.packedGroup 6 0x184c39681990a360f4c1ce84eb06b10f4e2e2859f085610b421784b11dea422c0e381c9094e48c4345832715ba2b4c26c84d713522b5ca5f86ad01a60f4c4ff43278966161c275898d0006283c2168431103a599c4af8957123624943a081ad09b2135c8c08be301a652fc4f98df914950a9e15383270b7e59ec31286130e5a10ac2189273054e0c9c217842d24be0e7427585c506b30d6432a83c886b30d641e4cd4915250d66216842f0862076442889a506b22b121cec42d085e10c454b85c503b219544288ad313520d6626e9516864f0a9c17a86250c261cb4215842d085e10c4650967b24fe497c9398581152e129432a8bfc854f0bd431286130e5a0664215842d085e10c4153832706b20e7438d89e5185a16a4937925d09d612c45678851154d0e76215843124fe49cc2c089d90b6630b21acc6250c261cb400e8199085629cc533871b0b4e49fa193c6250c261cb400e8199085610b42178431119623845398a5b0e36497a153c6250c261cb400e8199141e10ac2178431054e49cc936871b14e6232c1ac42a78c4a184c396801d085610b42178431054e497c19385cb1196296c534839983b219541cbc99109ba29b2193c6250c261cb41538a0f085615e493c42a7803a066421784310e3629cc4658add0b9613ac15342f58c4a184c396842b085e0bd4b3d926485eb1894309872d085e59ec19384312536144c17a851b211e072491b8a0f253a05942079202864f1894309872d141e0c9c1cc852b072e25421ccc3270c4a184c3968a0f085e10c494d929d0a260e5e17a83598af2172a193c6250c261cb400e8199141e10ac216842f0862232c539871b25364a7428d908f0603058c23442f5885610bc21892632532146494f4039904e17aa015c625004e0c8ca87401d805600e418082f5033200744e8871b0c4a184c015872d072e009c2158017086204d419283c50e2a4f9c1ab83f680730bd400e802b072e066431280270072276c4e883c901a60c941ab871480730bd401c8ca1064e2acc56985a707390c9e01c8ca105ea06641938aaf0b460d643168a40864f32840cc82f50c4a184c015872d072e009c0118621085610bc218871b0b5a0f249f7835901e60c9c14a91d923560e6492981c5094900e62cf85bf1a9200e21e4c78d041e21da1cec2f503320d64638403986b20bd40cc8a0f00720e7456281ad15a6291c154c559055211621cec2f503320d6401c839d0c5a290a01cc5d303320bd440e878d07fe283c0658ab3155e2aac52083c7030a2a3c1e488ad12521af450f80f3077e00e21acc19905ea20743c683ff141e10b42188df90ba60d640658ab3155e2aac0c283c7151e0f2445689290d7a287c07983bf19fd0f2648d88f7114a17bc2f5946103b612c42a443c7941e33ec0ec8655143e268455b90cf0d7650021acc42d086237e42e9819905ea20743c686250c2600ac39683ff085e1c6c1ac8ac5035a2b4c22c84eb114a4a6c9468929097629d454d865515c10d6617a81990e3610b42188df906b220743c6839d158206141e383c9291a1ee4107895701e6226ca478a12878f0bd43c6819913f603141e2948d041a083c4d280d300ee4d721cec5d305ea06641e28f370e7e1c6c40e878d291a1ee4106820f12ae26a4079956703b2288c35e8a96860310ac21785c5292e0c0217ac02b003a2794690802b003a279417a961715d10c064b3962085eb00ac56e8199157a3cdc4c640398702242200ec02b0332283c00e8abd007206bc5748827041215c2153c8a1159d06be2bc8998807310bc218859f0b5216bc56e803915d100760cd842f086200742cf8cfd0b5616cc5578039a9da16540f387fb0bf500761e58199103a1e340158397141e1894013801d019659ec19287b900722574520894b0ed60e1c1ab80d2803b1894309802b0e5a1e340cc83cb0e364bac507846703360e5c00e842b0c3610c415393e707ee0fe420680f305ea281ca128249035e289217ac40d01e6283c3dd842b086205b47ba940f1f510a9e0cd898480571ecc01541ab885610bc3598cb6819706642168431109d00ae015842b085e170c25285c7094500ae0cc80cb05ea2b4c01589ff03561e9c1538d7501a50a9e31489a883571aac1ce402b904e283c215842f0d520a9c4d484a70356128c04b89d90b3e05fc1e3802a854f0bfc07982e914450a8615082a685eb032c0cc82f5035a1aa43c885d110620e5c1ff842b085e128c253859f0b92025c180882911f221c4a3389248603034c6ba80b50b9d0bd635483970332283c0118621085610bc41382f5060227446b485a5122a4d9c25380972a5a4b9c4b483b913f203cc14a82c686031aa4215842f0f690bd6354842b085e1ed40cc8f3705ea35244ea42f58b4206645078209060235a2065c19901962adc5708ad71e6e352456440cb9aba032c5578ad3141e0bd44ec82090b5e15c69f98301922a4d9cb1d42f58b922e0c1858301135235844ff40cb9aba0ffc0cc842d086217443c880cb035a2acc53a8929114a0bd436b8a471bf22b1427584550ae11b5e2e88d5d14ea06640d6892911ee2acc507868f8ab217b66a48ac48ae3294c4ed86250c261884215861b085e15c425189ad0d660c0c501455989d654ba17accfb03b22272065cd5d0332283c06582f503b2156435c86bb151e286c79b85a101e6)) (q (ReplayFast.packedGroup 6 0x29a401b8137060a034a077ca0f104e0aac9f9820d1301009e0d78199141e2abc4e88d691565005e01b87b3035e06645078017019603bc01381e1155e26844e88ab314f61ddc52081371a5e034a09bc21b071a04da013c0ef002e032c01b87b3033213ac4ec8723033206bc01b87b315a6245c4a58a0f11a60ddc697802701a504de41a83e3083503be00e8d4907322aac6a489a513aa060409681af0bda083448a9367006e10ac21781a9012e02744fd86b3094d032e01b87b3003a297c53384eb1a92298a03ec723129623bc0cc8a0f0842032a013c3e32d21005e0cc8017122e352455589d50e46009c55540179226240c48b894b11de23d401b87b3035e066450784210e7e150c00b8ab312fa276c569896d08aa19d43f5878f00fa032e3b385370a661944319803b282501f60d78ab30e46066200bc199006e1ecc00b8aaf13b21c8c01b87b3155e245c013c8ef141e576200bc0cb00fa245c50788f503321cfc2a381df042e14c438f88270276076c09b891526ce252c215842d1332005c561830103b1005e0cc875f0862005c0b1909e802f0ddc0138017026a10b42178431212221347bb816f10b207ac07784cf0352273210bc199141e23bc215843124da14d4093927103b31c44215842d08621d7c234816d0c3901f64898903141e245c47a81990e7e151c0ef858d0f1e162c33a8543129610ac21889a113a201f493384dd09b22adc32a8a8e80fb25dc0cc88270e7e283c210863d086a22cc45f89210ca211143b7847b00fa352a065c9131206283c48b88f503321cfc2a381df0b1a1e3c2c58675104e150c4a584210ece1944065897703b218cc10b41d98c4a184c21584310e6649ca065ca0f03321cfc48b894b104e23d42a187670ca2244c481854703be16343c7858b0cea23bc21085370a6600ec3198439116624840968970806f00dc17a81af15d100de0d783270196066438d881d05ea07642ea80370c4a184c396801d085a10bc2188a6914fa06b44658ad32cce4a1c4ab8a7909764a52193c42f08560c9c2cf8bb8864f0c9c0d78396873310bc21889ec872f032c0cc871b103a0bd40ec85d5003a283c217843114d229f40d688cb15a61e2c3dc895d12ae252c53c96290d7a28941c380f2864f0bd43d58999064e06bc5238a4f05ea10c4217801d14d2232c5698199035a29f440e81d90baa032c507840d01e6289435e892911ee1a3a193c579085a10c46fc80cb03321c6c17a80370c4a184c396801d085e29a456288cb15a613ac95142f5941e066401b80cb05ea16b401c891f115e245c4a5967b003a1894013842f086234ac069832706460d6451a88cb148a53cc18889c286b31d041be9628864f283c0cc803701960bd42d68039123e22bc69580d301e624544a189171296246cb3d882703b2175419387f1071258a2193c38d04361ee41dc83d9083620fc69989e885eb59ec0658037003a0664507842f086229cc4658add0b4200e448b894b07121e22153c4eb0a8e077ca1b41d9819600dc31286130e5a283c215843103b249ac95192ab0a360c9c4b741d98196066438d8aa719f6076432a8a3113720bdc57a40cb803a066421784310196297c55e88cb103a2abc2e8878b03c20a9c54783c7035e2aca153c1af03c22af4218842f003a297c4658aaf0f1617440cc881d019600dc5078ab30b4600e4489891f115e249435e8a1f1a5603ca10bc92108e507861fe8403138d00de00e8199141e10ac2178431000600dc0658a5f157a232c40e8aaf0f1606bc5598217151e13640f089a113a2172c2528097017a54b41ee89f8842f33ec1e38403143d0786218842f11962abc2d18a0f0856136426b89a1156e02ec253868b0d5a27e456580d307c252fa01bc1af054e0d6428d839d042e00dc17a86250c261cb400e8a0f085610b421784310b96232c534839914b612c40f0830121150d661ce8217006e0bd431286130e5a0074216842f08624a3425883590b96232c5348a5b0caa3f2c1cb4359873a1894309872d06b10e7601b81990e3610c4217801d14e6232c10b85cb05ea1894309872d141e10ac216839d096215e40f0439d885a10bc55396250999085eb3d8037054e1894309872d042e0f24218839d25710f2600e842f086217a467e8a20873b0a9c31286130e5a144c215843127de283c679832782c6350210bc6250c261cb4507832706b2144c10b4359941e10c42bc92b4864f1894309872d141e14ac10bc57919e500de15382f50c4a184c396842d085e10c401b967b064e085ca4c85fb0ffe13341ac84b1251a144c9484359803a0f2452d4327806e0d64b3d8ca105ea1894309872d033210ac216842f08620f4c53e8ad3094a128c2d396092c7e071434592b9158a0c9c428839c87a700dc1ac967b19420bd431286130e5a0074216842f086216b494892b909620e7432a8fcb099e2144a8b81eb09ba26441e4cb852c410e761e484eb152d0d66215842f094a02ec0628c171372588457484d90caa2a9a01bd67b054e0bd431286130e5a0d6401b803b024e10c450792b5033610ac1ce8fbf02da18741a19150873b10b4218928d00a20e7480784a1257a18e407a8858873b01f4077885a806f0a9c21686250c261cb42188359251a283c95a819b05ea42840e3900f00fa00dc0b18fbf01de014442d43598b7e171415382f50c4a) (q (ReplayFast.packedGroup 6 0x8c0128ecf03b2008c095819b14aa089c11a8025045608b48bc82d1234508d62d9821714ed089e1168f9d09420b1210bc2ed004904ae09581d9804a008c1768a86825708bc11683af0316008c09581d907a227220ecc3db0257008c01281d9046a04aa0ecc2e3004a0bb451b412b845642e4117916b06f60cdc8b8812b207d04367678024804708bc1168023021a0aac0ec83b10ff6085a0ecc023021a0aac0128227046a08bc11589ef03b20c3c8b54227804652fc0868239044d0aae1558023297e043401282e514090b8e117822b045a0ec41d7880525e50aae1758024844f009452482eb13d5008e011822b1f29008e154802304f208e430a86270e5e08bc96c822702c22bdcb238af2844f0094117822b25b205844328ffb0e3a2c2c1138a4c85533b2c0124239845e08ac3254227846a42e210bc0250c4e08bc30a822b141a086c13c841b14121cbc1c6871d13d608d48b7917d06624332011c22d004507660ec83c507b227ba0ecca0d078229c209ec1452d150096012822b045a4e5401281d9233a04f41138217135e136454f42278456462a09ec025233a04f456f83091355085e09e802503b2085c0f2c1e51355085e09e802503b2081e26e84db1531079626b899a83b3039436782e2827b0094ab187ff28a60094ab1822b045a0b6c0f587ff0bf600948ce9563045653ac116939505b603240f5880d172a08bc0f98807076e1ffc35b8021002a167c34d855b28ca16e42b682170552076404b80c709420a5c16383b9027a2aa45668a6112f2274c1138ac6827b0094ab1822b045a4e5416d880d172a08bc0f98807076e1adc09e8a650472271209ec2970baa0094ab1822b045a4e5416d80c9101a2e5435b83ff040e278c5798a5115b608140bf81e50e8604f43c886dd27c5081e1ff85d5004a558c4068b95045a08ac16d80c90d6e4e543c68207155a2ad44e78a3f030a207c102946e840f0094ab1880d172a08ac1169395040e25ec4eb8ad5044f0814113420792b2081c0c2890b138221e4aad42a9936e262c4c789a7133e081c4d14217954a28ec5468a9114b2081c54a41d983b2085c4e089c513ae273c10389e2842f085c5328239946629745358a7108021d0c40f962e842f1854311822d042e1a2c35a82c5077207945248ad515e6081c55a41e5840a079455d843d15b507960bf83ff040a17543c6881f1a86257c4ab88d903ca24942a085f8842f08b47f48bb313fa28344f589f7040f1d0c15441d995522b3453089d3158e2afc3c583cb103e05fc10284be804b07644f3802505f2285a0f0cfd7053a434a0ecd47b004a285c1838a2683830314a3841ada75e22220d5c3ed045a3322094c22d0d660b1a012c22f045600943258a10804b33dc094802503562854313822f045a28ac0d6830f0c5a0df48de91af233e43a4517939d07da46ec15289e6835b28ac10d8129004a06ac50a822f04560ddc187862d145e06b4513889913ce08c4aeb8257216906b60d58a15145618b4517830f0252009411786672bae471411883ed13cd00960128129835628541e183c5025228ba086c22d021900960d68a2f0e3a28ac1c981ad145e1c745158025137e085438881ab142a08bc30a862304560dbc96c8a1107d60c3c4f38f07144e1ad434891bb068a43e20d6c02502534e344df4025835a28bc41a821b26be00940d68a2f03562854117822b071a284418781290462279c1f68b0b025705847cb4129845e08ac81290b502c209547c04025804a28ac0d68a2f0e421c5c0d58a1512e608bc115822d024e04a41a7812b06760d1c875880b216a43a41f6838d13ce08e45084025845e00941a7833b068e0e4c8744025833606ac50a822f004a08ac00a813507262b44508830f204a0d1482741ad99ee1c7451541ab845e08b44de89bf0c4e18540d5914d075e0ec451781e70ff60f6c20d81ad03821cd41178ae72249070651781ad137e0f6c31386150456058413c872f035f45f4892824f1f6906b638e8393145506ae1ef89e707c628bc117822d137a26fc31380250c2a005450e8735026a04b4392904c83530c5c1db4199904e4f6a09dc3b3075e1a146e04137901a1ffc3be40f38076043c9cc843a81df07ac0f981cf03a202fc1fa40eb8a4a143c93740d38a42147c2859272819716a42d985af1a6901f61048207040a2d5a01bc1c106120e7a015d0431a46095c95d4027857a53f2011c6ad058d005e00b857d1331007641085ee802f005c215842d00ee11a200bc0370f6606bc00e8199141e008c310842d085e10c400b85c90356009c015897514d2299c4c880cb0526209c2d0820d1a924a6494591a70556298c33b891712261cfc47a89030a8e077c2c6878f00f900ae00b80370b9206ac0d786250c26008c310861b29720a44079802b135a0bfc501402b806e005c2e481ab01a60d7c0118621006e52e4148818b07d21e642038027141e1894309821100561fdc0e881430e664cc467987e305a6059467240d3806e005c2e481ab00461884a5c829101e6009c3d986f70b420bfc4ff4027833600dc00e8a5f07d2323a00bc0370f6606bc00b8027155e27442d28ab2804f009c2d085af13b1009e4ed85a915a5005e01b87b3035e06645078017004e03bc53e81ad135a276c5698a570bda060410285d101a6291c2ac813d01d5034e0d789ad003a) (ReplayFast.packedGroup 6 0xdd225bc0350b3e07bc0fb83f107de308425b81cf017614f61828b18896f00d41f883b907de30842ed8c390bae0d541ff882d07d230543c8820f06f230240fd880f024e12dc1b8830d26a2226c4538385121112de2ed8c39105a1e44107837918120ddc48488ab114e252c44d9351072231042b088d30672160a1ffcc3d07e2346a1aac0350772167c2eb85db03de07dc2ee85a30f1630f46718d09018a2e141f581cf194a330409395c510460e145d88c8906aa08cc314841107fe07ec2e6880f1d320dc46c6830d096e14f4a9b93508c53104474b444d9cfa14ec73b435583f6175c4078375061a4d4444f888f06aa2b4468c4411824e08cc1b2802f0002362c6db83391b1d00d62cf81ef03ee17640e980c50822113401a841d1886168c61d441d8b5a16846294035882200d42268ead0c5216b42d0880103de17641e6841d19a918a60f78411006a113475688010c52168c1e6841d198d18a62ec83d91a29113601a81f70b3e07bc0e980c5089a18ac3148eac8c57175c2ed85d9188e31342758c3c8c53104422683d90c49113601a859f03de07dc0e895c51e2900d6208859f03de07dc0e895c5024e074c06295510bae188c01a8eaf0c52113461e83d91a3518a62eb85d9189a0f6469a444d8bae17742d38d01171a136c69e95db093e3b1c2958d9d1e6500d60fb859f2aa2104431185d70bb617642ee844d19ea00d4676444d882207dc2cf95510c4618940f781d3016207442eb85d90c52343c5b8858103ca18ac24c844d0f5a1ec475b462b8bae07dc2cf81ef03a6031461e83d91d5518a63118625024e175c2ec85a70a2a144c5c084db1a62576c24f8d9d1db511362cf88130bb2177424c848d2ac256ac22646258bae176c2ec8d2d1a6a13ac68d46238bba188c2d085a319d213645bb46238bb2177431084d91af118865b785ad170d15462ec85dd10da3382208c1f70b3e07bc0e88809100215443f243798e860de418794a7082118567558e79038a0cdc6ea45c59c36160471245839c5635cc6de456f8bb61764ae28b792c3e1b522a9c1ef03ee073cade8127000115464048801024e00046ce958b2b7910de19c8e0485ef3ccc1a78e2485db09f42c18dee84fb09f472642e98c6218d472242a38ac64fca150c2a122ca3fbc15190b8854f257c452895d11ea0a9a154cfbd069e3e7a110c69f0d4e0ff2103c08f02ce57720f2c4d909b6345a0ecd5b11d4d06ae01d8436829315440a4855280434d2c46540158042005436181ab0dd61ab415441ab804220fc103802482570d3c8274021804206ac4d7812b1366076411585b483b308bc11586670e263e520d5c1ab004a076417b8239149106ae0958023004a076417b82e915da28141f683df15e618b4535412b99ee0762010c02500420bbc01282f1135d008609580150d860082095c0150d86578a094d0a3259a420a010c0230c4e18549ce82210e5d005617681e5002a008409496150256136401282e928f62802095c2ed002a00840f28129004a0ba4a3d89f482532a7c54084d915de2b7a010c129002b04ac00a89b7004600844c783df055100860108239131500863168cf7136500560f289af0046008411680150d5204ac0d583ef0add04ae0f289af025651ec4c1456f8ade260a0f2c2ed03ca18842e29549136d17162e286d303b1171601183b929164de42cf85c50b7215dc2b6899f12fe269c4d9896113450bb617682f10049188617b802485db0aa4a3d8023004a26bc17689dd03b20ba41f58a0485db0bb456f89af004600940ec82e9140a0fb41ef8af3027229aa176c0252c2a0bbc4d74207840e0bb44ca420785de00920f2c20703c9186e207817080cb019473a435d8b560d72309c57d2b0117ee2b881ce8bdf024c34382908bdb08449ef81cc8bd7449419d90ea8bd3038c01445e7841a52322a8c5511d4e1d3419145d590fe112a2e9d54d092e232a2e8c80d0ffe1dfa194c6592c9d014e1c383292ad1005e00b805286a7005c1a940a9802e02a225cc0170971173e00b85e68b8f005ca7745c3802e2ed22e0c0170b81163e00b87f48ad7005c2b54195802e0652264c0170991161e00b96408ae3005ca5e4559802e1e4a2a4c0172cc5151e00b96488a83005ca404535802e55ea25dc01725f512ce00b8f70812b005c04a4473802e1b1a04dc0170135116600b954a88ab005ca484445802e4d5221ec017276510c600b93f6885f005c9fe442d802e4d3a215c01726b1108600b937e83af005c0eb441b802e1e520a5c0170295103e00b92f48807005c97b4029802e00a21fec0170c550136026942287a70f4c14c8ff687a7436c14e8fde873b0e7497443c9802e102c74d936d2a090f1e7e98fea873f005c0398cab02090e7615782b1203d0e6639285ad0f710b8e46e84e28413082417140eb8a4203aa1cbc3b910c90dbe10d8662864f231c46842ab8c4e0aaa0d4c18f03510c063cb960a85eb0e345ef419183225952179c7452cb1009e04380268007000c78d42eb80063872173c017059e0094a0840f9841a03e2171c82122ad0b462d1858e85571d3c7ab42358a523fb2113c3bb2885085ea1e960283b300940ec82f305ee2a020ecd1930049070606d930682530bcc01240238046528c0128ecf0252008a095c02505ce0ba44ca402380460094767812b0046085c0e089c88257)))) (q (q (ReplayFast.packedGroup 6 0x36141ad82611c890d6e1ad83511ce6382c1a78dcb022e00d41af80012af236521adc4b70de60cbc1a8834b069a38046de856f1c2218f428c804f06b605843ae8d5511023cac71f88b90f5e572a2b7c34b069a00d41af849d0aa300046c544b7886e3894799834b1d5d10de27495c32b8a0bda197c32f086e3a8c1a88e6d006a0d7c702834f1b8e000408b95791b2111d608b8ebc886f0cbc027802f04a238121a8c32f06a20cd419983311c8a38140e7c04f10c600bc0b081ce86a30c341a88a8b06a20cdc1978e0506a20cdc093830d006a0d7c02782ed1bc6570c01788c91c4a144421281cf001a38521a8c30d06a2218c01a835f110a0cbc23a84371d4511d61868475006a0d7c442804f02c209a42084475809e09bc0b08d5486b70cbc2c1435186a20d6c7054351865e3a3c6e5802f1c1605841278d5e865f0cbc027825b005d0cbe19783511c8a0d1c6de435186860d146f7432f865e00d41af8127000211d41a28db706a23a3223ac127000200d41af8d8b06a23802197c32f06563912212c53b07de2314731435b86b63ae41988e8c8823361419c8d5a87df14ec9a4435b86720d2c73942f78bb2176c17695bf05ee37621aac6f30dea38945bc8e0085ff21bc49d4035806a0a96017822984ae013a0f2c1e519c5073e1198887014b09746aa409d9cf239ec2588e76806b073c2cf88091002176c2ec85dd0fbe0294b288491003e140c01a809d1e66144c76d409d8a2a104201ac8011012167c0e787df014a126435986a903fe07bc2ec803518763444181810516dd00d601a88011012167c0e787df0d521acc05285dd093208a40ff85d703de16946718c3d013a0794152409d83fe175c0f78da3013a0a960828b70845307fc0f78bd9173e0c0c0828b02839f00d411481cf10bd08a62eb85d9019608a42d085a717d908a62ec85d701962f9c2d68be4814b00d40528229054a0d5417f85a906b50a96789851505490d6e2eb85d90bba2f342d78cf486ab12c41aa85150a16144c77c8f4308ba3b6a152ceff2b8a0a921aac3550a4214ac15295c51e4a3b8c22e8ec686ab3ccc1ad8ef885ff175c2ec85dd179e16845e6422984523c54ae28f21054b14bc43142298a2a3c82052c035039e217c35986a9014a08a45ec82fd173d08a601a81cf10be1aa435985d90452169461d82fd1a2108a601a81cf10be175c35985d91a1e16042eb8c3d046215bc71240a5806a073c052885e839f00d42eb85d9039e56e45eb41cf8bae17646b640a5806a3c4c11485d7014a073c5eb42299c360d3c19c8dd5130e39e20e7cda103420002052c6a9014a16942a88efa814b1aa401a85dd17b22f2426b8efa806b171401a80a51e2617341a78e1a814b00d42e285cd0b3e07dc0f784b7039e0d5424c80a50b3e07dc0f784b7039e00d4400880909321f7c11480bb1c7e387c72287ad0c461892052c34f08ea0a947ad40358b8a17342cf81f703de12dc0e795c3006a145c2968eff09263b1a01ac59f03ee07bc25b81cf006a17141dc80a509321f646328e1b0e061852052c59f03ee07bc25b81cf006a570c2e680bb06aa17742ea8625084a18a417f82b1014a24b44868f1f07de2d4426c8cb48c53167c0fb81ef096e073c2ea86250b8a386c496860f0c3e387c39985e11c561dec027802f04b63812312c59f03ee07bc25b81cf01760d5401a85d70c4917562cf81f703de12dc0e780350b8a0d5414b83b90f4e24344968e1b1e1e0a9473395870c2917162ea856f0c52175431584710b3e07dc0f784b7039e02ec2ec85dd0b8a33845b784d91c3d18a62ea862b0b9a175c2ec8d0f0b0218a42b782f68c57173428b8b05045317341148dfc8c53175423895c30b890bfe1dc8343066e2424453889b26a20bfc5bb83e9168d18965b88d1b07de0bfc66045d584620d522e6c4b710c510962ec8b6f1a2a0fbc17f8cbe8453167c0fb81ef096e073c2ed85d910c614bc28b852d1e663b6c5bc850106b6124c24f84631d1a1bc477c8f131e423d6c6c28229084a01440278671096218bc2f185d48aa701bc01444b7806a07142cf8552882314ac76343ff800236aa1aac4b706aa10442d383ff006a167c40985d703de07dc0e780bb018a2c7c62c83ef184a0c2c67c8c54896f0ffc01a8127038a571425b83f10c56173225bd5c5006a071409383550822169c1ff86250b9910461ff8355006a167c2eb81ef03ee176462680c5170a0fac1f881cf199e0e142ec85d71a6a1c94ae28127082212dc28585cd8002369a25bc127096e00046c844b78bb2175c657839102ca53ec649830f1cfd10462eb85db0bb24b443988ea302ca3d0a1ffc355006a17642d685a108220ffc25b8c5307d6335225bc3f107de308a208c5db0bb2349c1f88c4487ff0d542ae882d0b4200d41dc85d907fe0fc42088c510e460e1c5fc44118bb217746188813070a52ac26b8c4f0d5255821ffc3550aba16842d680350772176462983ff070a52aa1ffc1ff2772188a1aac0350b3e20042eb85db03de07dc40785d906aa343c61d8d07018a2e141f583f1039e328c65f8d15041e559464380531a260e44a0495f71cb9014e10785610e7e014a1aac0350772167c2eb81ef03ee0d541ff84b7188603145c283eb039e32a46638385198e176c686882d0f22083c1bc8c8d03f6203c48488a711364d4418683710822) (q (ReplayFast.packedGroup 6 0x31a171c2ad05f6098c3319229247a48cc0068c61245a22d425882e28c53008c314443181f65084218466b863a0ff22e6c5cd2481198e131864b84c23ec21cfc087186e0b5406c840b004600fc07e839f031e0ef40a5811b2be64f1cb09462989160b8435780b5087a1ca4600458d881e0d52218c297055e163424f8c370cfe03ec314864b12b6198c25084308cc7105cb4881eb091510c623786630d6a20d401e84310ef602d2331d4eb0c1a01ec17080e12035192e157849f0c5203ec234866100ce1264985901a8c530a5c157858d010e30dc07d95050316192c3144655822e0742314c2972a0a256c9e986288c970abc14b858d186e021ca82818b00b618a614b950512b60854312c0232a0a11546564623a8964d0c03d80b5054358e432d813b8972300207dc13b0c4a03ec1508615856a3e44137915e8543185409dc62501f64ce414b813b05360ad431190e48277189407d9339052e448c14f90d302761e8207dc2a11dc21894314829b21c603ec1378f7e8c5303ec30ac62505cb44841378f8481f70a8477086150c4a0a5c07d800d1da60b94a5f938b2c2651a43d0829b21c6095c85942e59dc2189495893d709320b94304829b21ae12c486c4609a22e12c488a42a18c4a18a430a82a1020507860f0829b05663f42150c2970c9652fc9c5961328d2182406a951504ae0a82325c00d0c4a0a5c9588edf05ca192c14d82b31fa23f7c7ed85ef09623f72325c625052e44647eb9115053a12c486985ef222d19060b38155049d18fe0b38155009d18f6889829b21a918a689082b31fcd185630a86288c571d747f54629852e2c3a312c2b1055a0abc312858d1dc23eca312c2b1052e16347708623827608da2c6c299055a163230acda50c91182610f81048b1b098c8d242af855e0ab4131900c827700fc02d813a851b0d1c892413b9b82021c30b813b05190926ac087830c86152209dc023005209240c78317027515162b8804e8a87045c01441df922e244c47a89030a8615143f881df0b1900c60c0878b0061181632388f28c07005406385eb881e4cd22f1c61f0641177605984a901260b222edc56b0b2917666c088688baf0d0c1a391488bab0ac414f90e0811b024404681fa85cb0be41728c688b9b0d3c83845c5869e493a1f7c53b021e1bccac783ee8b83064c01445a980ba0d3c19b91d48b4b1694822824d20cd169619b8343236d160e0c9818f005115be0c685c08aaf1c942b185ad258115460f594828a9f10240a1804e8a8f3b0c1d8453f87221d2c28fc57d1d29146610c80d9009d0c4e18985eb205114261d19388896f147c2b3403b8b6600ea243c38b2bf1119e031805f009d1136091870d1bfd112e02c806d00ae0292222c26324a910ee0ff81b3009d10de2ab9657295110c63cc83e30fc510b6047804e88431d2ca2f44118f1a0f2c2334065842a062c1f081cc80030004032432980020ca2103c001040d0ffe000967c879300041e443bd8002153a1afc0010c810d6e00083bc86ab00044724353800218221a8c00106a502a600080a8865f000471342f7800219f20eec00103b90bb6000848685d30004b3a42a58002393a13ec0010a8d093e00086c0845300043824225800259b2100c0012d0907fe0008eb283f7000499141f7800239420f7c0012961073e000844482ff0004a914127800210c2089c00126e902960009330813b0004216407f80024f2a03cc0011e5d01ae000842080ab0004089405180022062027c001040100ee40e960e806b05fc3c68030805f08447408172805b181c301847b0012112a002c6190e650006197800102ca0a9417b80051b7a043c722851d06aa00bc21482ed000217642ee802d08c6073c0278e111c3e37dc2f182e900763c9c112805511662114490884700f219ac302848d1c3500b60028dbd054a0bdc722851d005e00d41af8d5500a200b4035885710ba211c45e8ec11c22123c0278e1f1aae386a035c06b01ea387a017c0010bb6177404e807f281a1184730824f005d02760008e150a7e1184052804e80ff0a946e8834f1df100be1528d85069e3542000c02f006a0d7c0fd81ef00fe05c40e4812703ee10dc15285d70bb2172c3d3809d03fe08a408b957906a20004292827d0aa100060008db684fb09f43798d6f049e359a1a8c0011b3109f631f8c61117224f4393875d009d08a603f82a506a23804208824f1b6107fe017803506be072409383510092127409a81170002363a04ec02f006a0d7c0fd81ef00fe05c40e481f7086e0a941a885db0bba110c0ff848f009204d408b8e8d1cfa113404e850f19bd07fe221846a83ef0d4401a835f1cfe07dc6ee81172af20ffa03fc32f02c201fc43141f7854a3d0c1a78e2a839f00bc197881703fe142203fc2a504fa00bc197881703fe08a42848e60805f0d6c017804f04a20cbc1ad84b702da38ac1a88e010e06073c21b8e25005e013c01a835f1aa601fc28881271c1600d41af88131002175c2ed81ef03ee177424e958316da362c29d8e1f0dca067c5e58d0880ff38fc3178e2502da38ac28885e31c22146401d843b00fe22d4306884b2a1a387c3ac86d90cd114667128e151c7e38441f786390076243a25bc351006a0d7c25b8d5f1aaa356c1a48d51022e55e40008d4c896f013c1ad825d005d0d6e197835b1c8a3ae41a48def02c2) (ReplayFast.packedGroup 6 0x10540fb90cc820b188c14b80d909160b54a4a829701b2122c016827b0816188c10f804f059e00949b29613279e12cc0824623805a0a5c1fa83ab07460fec13d867f059e009420586230d8a1a9c445862505f20bec5ad8b5d07121c7411882110c561ff431e8629072918f639891108c5701441d481f7072a16d2314c54f02860b4c1ba46258d8a0b3c012840b106e1524028462391164cca2eac07f048d0ad688291010962440a0a4d34b02910ac615a852f0a5a4a141589132856b175415a92c8853303c407a8f5f05323d82310c35b225a0a6415882b52359185614b8d3b0a8d018e00780628b5322ec3a883fc86fb1d041be939e83bf077c01c405d80ba16a487991588bff08342f387f11d4116362d38cce87030e045a8441f96a216345b842a796762d745a98b5b16aa2d443a082a7083d0e065ba83811679174e5bb8b75167a18b45a345d197d650322c6d3570b0318842d085a316ed146641e86ec89c70b3c01280b50d9212e42e844bba8ee0edc3d18500896f20d41fc44af843607fa246c40b06524dca23ccb5f09ae2dc2222c17f278510c63ea8050885340143ae900687bb072c21143c9879214b429791f8879347d4298921a877b14ac83443a98ea61d3c1fe439d859e009420582890752103c027428f8e620a3c1ce439f8ad60d7e0ca859a86b72ffc60d4271897209c215bcc0b1f920adc81d43038ee61de402842b58a6214bc93e42b384220d7a157c2cf004a0b4c144858c855b32c416e429d93963f8c14e90de85431f741fd411d81e203d408e429f824a0b9a14dc2972b3a3ff4147c29b051e2dd41818d1c85371c943918b93060634fa147d1a90606212213dc3a9011e21ea10ac7c90fa601420fec40b081e14620f6c1ed03fa041a104c08b01cd07be10881cc83c32c245a58b8904122e42076d00b01e203b47d641bda5e211a20d5c65f10a904ee2be878281fb08cc46381ef06d60d6c1fe40fb905e1f82031c01b0b0d00f60f981eb03a100b601e802d1f2900f60f0803d10c2018a052c2fb052e0e8417c8c6c80c7029407d81e109324c2c0168866807b018c01e802d055a04ec15a80fc82773e4412a90ca807b018c01682ad007a03f6ad38f84807b0784250829701f6018c07e868b055a0a6c09d862903e607ac16b81ab03a20a5c4ad89f1007a0f7441a8892835718a407080fd1f0e008c22a887281fb0364314406381f6508403180a5805a0ab430a82e480c700b40f082ad01f6102c14b80a51d36127c07e82d3186e06ac24c80c7261612840c5806303a20854234846f281a152c0de41ab83c2011407d849f005a0ab424c84a1261606aa0ded12d2bd906ae234846f281a152c89687be81fb0a5c0f080fb014a3a6c24f802d055a3b4c984863d093207cc0f580fd018e0b9c25081d10232165c0de829b21b23dfc87081ab21b906f67c29117223e446c0d5c0f50a2616045b740fd81f60784a1e82ad093e18f4016804501fa0a6c7bf80f5008a408c06084a121c2068c2968b0281fb1264869902901fa128488f40fda22e14b40d588b3117222fc47f90650ff2182488d940d0a72152c88e85e1096d0296011807b016a19e4150402d83c20ab407d8297005a0a6c15a80fd014a1ba4a05803f272a4c4c0f581f30dde1b1474d8c37094210c496f86ec814b01dc3628e9b004606f487282d3014906f6362828e81fb078401f80fb00460a5c0de8f8701fa06f4016829703c203ec7c3950512b64e341ec88928277008c87282dd00f602d433c86cd027506f603b81bc827704ecb1c41bd80b6078401f80fb00460a5c0de86ef05a60b541574207a04e0d3488841bd805a0ad414d82ad052e081c872402d84f61ba401640fd81b203f403694f105c200a40c78807037900b615687a1055a44840f0803f00460ab413d9123053e434c043805b005203ec16991190dbe102c14b862f056603a407e817f001a446ca4f9115085219441cf91170c1219c454e84e311b6211c45f802d12410e7e0438687277a174c24642b383c2008c156827b22460a7c869808700b603ec16a82d3052e5414157c03f052e256c10a83c884f70ab40f080fb052e09ea147ce9b00b6008c05281f3051d09ee3d0827b0d8a1bb43fd82af077a5122157c6c51d3600fc02d80232a0a15c41de9309051f07ac312427b8046081c147839f0c45081e02d93332a9e528c1c69613048d07860f0827b01f5078615681e10566081c7af82b304de3f9a103c2ad03c20acc0068fdb1fce3f7c3709339055e081c7ec42af9fce19447ef84631fc6124424d8fdd1fca12c42f084df11b6238c42388bf1262244422380090a7214ec23d84791fc217fc2bf86692c3e18aa103c2ad03c20acc7f3800d086611940f082b3055a09b40b68fd483c30ab43d082ad05ca0ab47eb933901f60784889912122321b8407884912616117c231911d2232126c248911f0c1217845b3969916c907861569121052e03ec99c81e11fae446431982d308161b840788f4f116a237427184af04da003487e8609040e59449de8495032e1e8c2cc844d076506f625d83b2814b00fc02d950504220f22031c087014a06f403181ce855b0abc15682b1088910c6011803f2a0a19542e342e3a3de0d3c82f42af88620abc3698499093e0b8a1dec2d3010e30dc2058023007e016c014818f0766046c1de80fd06aa))) (q (ReplayFast.packedGroup 6 0x1c8cb1a82a28563201c3f242a787a20f3c5d541d983b20a9c62b855f188d0a9e153855d1895076662081d918790aaea958c2906fe303a03fc8c700fd0a9e2b181d98ac230e20a7c1d9029d0a762d38c4c8537008c0e981d5008215c214cc2e92cfe0ff213bc6331ad610d2126c24d2335087e362940683fb101c02741cb90621b944038f7c837b16845f3416f8c1a509a02ac40f005201540b94105879a0f5c1ec8bc681ff1a74352841b05310366a5a85d7068a426205dc3a928f102de412876e816b209c40e8d3c815b089439740ab901a1ffc3c040a98f3a0eda00bc805002d01c62a4877c802f1a241d44007852e001c038801709f5001e0038297016a01c400b80a5a92a2c3a003c007002e02aa038c077000f005c0038297161e33dc0388017000e0a5c58780b5292900b62419306800f040c05d80710dd2040c03886a900e2001c00b8ee1005a0a5c1fc821f165602b405b8f991a76525408383b71f16035c1178028800f00b40388297000d01ce809875f202901c600b86490206029405b80bb00e2087c039802d052e304408380a9294a1ff441a963706e20fe418b8458815301c41c68072814b005c324409d80f63e52039c01700e6192203dc467048101ce7ca8071043e101400b82411f32119a038c017256101b63e58430804f4a84280401780e2009c016806d0d8a4e54039807b292a005a03dc83106a61f2403c40738dd201b200bc06d0d8a14640139449287e03740fc8071001a00b414b8073002e0fd4af180750b0e06a440282771fe605b4052829c802f01cc038802700da51243628519272a0b3c01293cf0c1a186400b93e1014a0a740b68ff505f62d0a039c02700da50fc06e80710d8a018c9ca800d059e009401f849f08ca05b4039823d05560882039c02709320a5c016806d0d8a512403883dd08461bb43fd9463001a127c23285730ab620dc3458519037a07f4410802d07720be417d8581054d01b614b806d00f612140388297271a009c03984231fd20e8404e407b852e01b4242802700e201b403d930901ba0b7414b8073005a3fa41ad803f08460f7432983e12c2e33dc05493cf071a0d5c301938908c61efc398862081530a5c26888930c1a186439780a908c60ac43df40a9852e0bf203dc027261207ac038829700da01cc0e5936105360a5c039930903d6072c9b084d111261c7406e802d007e0f7424f86530b0e0e341ab8123298e1efc9f788750a5a4132039d44b2686087c05a86cd26c24f3a036c071004e0b3c012840b005a0a5c99980d928964d0c0368073100e01ec36682df087a041407f8e0701520fccb3481a90b8101c60b78aa102de01c414b8381075602d41c780fe875701c40b78381106a009c98481eb11190d6e01682971fd2194c1ad43a1906a009c205802d052e1f243ec8421016a0b74984805103d60da49af438182de01c4013829707020d5c67b82f5016a045c98482e7008a3fa21c0c16f00e2009c016829708fa4d9498481eb01ba4d8417a8653053505be0b786e9004e05bca1f81f903d601c49ca86c52a0e0b3c012802d052e0d4c1fa83fb04fa4f141b2861486a71b14167802508160bde34e88310d4a1f2414cc3a900a109de40283a706e106f617c82fb16ad05be0388027059e009401682972666512c403807b016a10f429f810587ea0c642a34071852e01c467b80b5292a0a5c016802700e233dc05a930905ba017c123860d0c3203740fc821b020a102c04e8fe90ca605bc1ad84150f7e1ccc09689f107c20ffc816409d805a0a5c0e588350f920a3a038c027020a0b3c012895b272a50fc02f82470c1a186400b802d004e04144ad943f272a017c123860d0cbe186420580711fd2027414b802d004e04140fe807112b64e54a1f805f048e4f843628519014a186430681f3077206f424d849107a61bb413b82990ff63ff41d0859b0e360e0420f4071804e04144ad939525e201c2082c40b04320412147c40b05ba4c2402f85d48397584c23e96788373017c12341059f320bda04ec7c9013901c698086e8804f009c14b810519ee02d40388489005a01dc0dc83e1271a0a3c03b8893052e4ef4268802d039636fcad5961718060bf63df855705fa50a20dcc297004e01dc0828cf7016a108c038848913e2086c016835307f220d49af816103710d4e03b8cf7005a0f8c14740638032018a15bd5b32221009e08282cf004a00b414b8cf7043602d4013836f071a0bd40a1950726be09f425b402780e2009c3b841b98f7e04b415b4027852e00b404383ab0ca6009c0828cf7016a086c205848b07c206e46df86170c3e07a43ab805106a63c2c2a88a8283d315cc0f4448b852e021c1d586ef001e0a5c0828cf7016a102c016826b1f2a06ac1a943aba6ca04120fec2f905f62d72082c10500e21ba2082c2972666036498b82cf004a021c05b81fd00ee3e6207fc6cd09c501c601681050f921f4c14b867f0d5e01c41f1887b0032037424282cf004a102c02882e10752197c1234071820a1aa414b933301b221ac08286a9052e4ccc06c802d04f60b3c01283f3051208640fe80b700e203fa082c1051542188a082c623052e00b413d840b2c26161403d821b020a0f8443d8cb101ba30140274105820a224c14b862319ee134438e821b0b0a190c016827b08160fe41d5836f04620e248b0911104ae) (q (ReplayFast.packedGroup 6 0x1acc01582bf017a1ac424a857d04fe102c42180ad02ca581c0ce8712817b4c2c4338f948057038435980bd08de05942be873100550dd61ba873281c3040c070846f0ef61d42071c4cf099a038c7dc40e188de5374015c03712a650f4234877700560b6c16e854b01c241223bbc469287a574239bc57d0729085e2a383530c32085a389c037062a1ddc39190790a5a48aa263c5c3098d0a7e16d81f303f20a7a2c6c1f303d6073218dcd4f06350c2e06581bd0b1a2c1c1858be881d703ac5df87130e6e0c2c5ec478985ce4c223c0d3a910220e8218dc35305b607e418d82e68eff448488e875d22490cce1999030833b23f45dd819c89af135c26e8b4e89ab56c4120824300be135239bc5b10b5634c4667830b17011c2e26d8cb88e1319f438e8b688bd3037c2f446b789ae2c0219ad5f1072906460c8831e837f0cd482541b7837e06dc02745938f8e1c242c945cda9f61cdc385951c833f067c80b40eb998e347c1858b7681a7034c075452b9932331c1dd8ca881a7034c2e6852b0d6d173606985cd24f11d5e10887568aab15d498e8394874305142aa87fd07410ec6adb8507076103ae65d80eb24fe143495c43b187620ebc3848c348eef2b8c83a4597831a165a2c6c58d19b11dc65f685a717c91dbe3cc83fe8743201440683a08ecf074c0c484548ebf1cdc191813f02e11d5e0ea93bf1a8d1d567c9916104ba43323a9c5071d3a4e223a8c6b30e611d3e88b906521a50cd619a905a8e9b16a458384db179d047e08f83228d6f1454936434da23e40a40d08fd685f70bec35b9149069a40c238ad2f108c91a5638a86948e5b183430b86191a8e02ea2f6c72d0bd91d162b5859c8e8710142058b0e81eb1d843b2901c81db03b407880f51ec91cbe1d4946a8e5b02fc057840f278910b6045842c8e4f004ca2040c1818202c42074721849e21ca38bc7170dd51c7e4108bb7003913665d28afb09b22e7238bd3150d010f26586945b15fd0ef61e49061077a41b238ad32b08711c4e2c08b708e0b251c3b345019f560d3c7b942298452140237ad20d0dea2dec2af8b8a815302a415e83b28def1bd4378c4d90de2158c2ae8cf08deb158c2ae8b7e8de3339c26c856119bd1bbe900875d24051b7634f82488daf01240ff46d5843614d2367c1451d4e59fc12346c9a87e2c3a363c1eb28651a461c4837b181d03de07b846c8ba31744ad840a1814250321aec691103e0d72214c42920110b8e17190fc8d832034a7f46bd88e61332311cfcf033e40820dec0cb0b5a06f2094d2cd0252148c5424129a59a2a24094418faa9a188a0a5c023051200a40a5818e8d7746fc19b90708d6f0d2ca0a46afa80a44a2352c50f0a5240ca33ec67d0d4a2e3426d8d008d4b135c26e8b6a8d3b452c81a851d22b10e5e63b86e486270e5c18945418a824482080c45102011a3e26c8c1e8377070c0dd804e832b06542ce4403800e100a342c81110061df207bc0f72b61005e4068016854b0c945fd82a48cfb2e4469e84d91a09100e01282f11409046e08d84028cf320e441987308cef092c8c3467587d60752139c27311fa0f6c482462b859218ac166466ba05e44f419d90ee83fb3f34381811f823e046c0fe83208c473a441fb4585a12e188c2c246638972172a1bacbfb04490c6e18d83748a07164428146558a82349489044fd81e213f2329c26d04be451221ac11725b10d9e21a9026866b0cd41a590f083bb07741b381128c931f142eb463d84021752315c27f07ed10c621891048c53500c1924299a89a0a62312c7a104c6092c8bd4623a12e396c29692c68c4323b4a4f46158ea651a2301d277214a14c496245c38612170a2ebc8050ff61df22e6c5132569171e11a82b920f1170e1838b5680e320bc03845c18b820bc41848b388b832e441778c7c8b532f4458484d917d1166e2cd82f106122cda2cdcc7b05de2e3a2c3c47309a51616941852f24f515b61c58b68829f4c74283814e8aaf493c839852f2495151ead88661042d15062a08349066241622a0d1c5066e41da052c2f9014e02920cbc1970b95112e00c844a81e7146c079439990420e62264c023099109f6108827c854f0f3496a4105820a0a9a03cc7fd00f114f6ab185c689f7001c3aa44e38c1e170a215c0072afd0d4e25f842a84a7094c1a942fd8e160bf205ac82501690a8e41382a28443138c110404d8ada013213dc2bf04f506463cd819089c70be400a44bfa33a005203fc23300fd12de1ed84be831f063cb3244b38422592a053c007014d122e29e8c2089134c9c11e961a88470d241a5906c844f063c11340d981b2482a210c83d282d0e06381838087a310841e8842285cb198c172448586e258dc0a5447d8592500c14a443584c641aa218c263240d108e1ed8bc088432fb41e78cd8883f10bc100441bac6e15021dac3e70529089e01182270769100e08f804e84a7094c463435386a6231a165c01f03260b2a1eec00d08c90a1e7329073223a0cdc8e04227850e19ac1d9419d844e06721ebc4030aa9023e047829487a71cfc56143ab84c2456a1d0c5a900a10a9e153962718550e3e868831e87031c0409242f980ee507c1c095b100ee0be21c0c0771f2901e61158805075201e2038c54900e21f04028435b87120e1461443538496380a17ec3a706410bee2e6911885f33a4c23442e9904e) (ReplayFast.packedGroup 6 0xa04094840f0052060c3314227823a1ab4aa78952837f007c1138294827730bc0ba411d8d5a00ac0698731092231943bc849f058a047409d81611f2904ee06986ad0056127c24d87310ef231943818491058a047409d86ff2c0e254c4aa819d0c4904ee13c8730823b08cc071909d064d03f62fa90fc81a71acc35680d281c303f405d40d38276034c24d969b0922127c21a80e12832086c3ff811d02c2117c037829b099a160208ec13b086a0384a0c87ff04360e34069841b09365a6c2208491093e1ac435194d3066a0474056946d2aaa1bd498382e10f260bea08ec015026a046408b878106c61bd408e81be866b4b741708334886b034c20d849b0882127c00a81e1045210d409a441b81a6118c09d849b2d36124424f826b01c2059433a94190ffe131c2c040d38056165c237807500de034c0f0954f12a64b6414084ec81a7106c2cb846f00de00acaa78015058a1284059858f01a5165e01581e10056164e0b1826a82771ab409d426f84c609bc7b6413b827609e4051458188f20bea2bbc2d30411147692792430a3a41ca2abc0cb037904a689681290b490f6624a87450b950d0603a815b03fd0cf688f91c3065647a2114c21102664b8c1ec806f02ed081e114820706820cf48ae440988a2161a07fc40901fd02a63ce80a88253156c09444bb8a0a12ea1e0c3c12659150e02f865889c719ec2c944bf897e138a277c07716590ea634183a889db08bc2a144d7802a0be450242718c3209c221dc81d0f5103fe41880fe806316ac01840fd845e03f21ddc04508750de61dd8378891312241b942e98ac60ba2257c405095d12ee09084ba88f3079422b8f3b0cf906f627681bd0ee1079627781e508f1114e01684530f2d051e0a38b17163e136c61944c7894a117426644578b521d3426e85a90d6e1d320f2c4dd03c90f662b881d287830f341e083d9193d108e82f91e903423ffa20dc02b03c10ec605382dd184d0ea616b9556873f10f4984433faa0e08ec406841a85c701bc264428d84220e7c9f680bf0bd5081e88f834524a5078610381e105c60a3481442e386820cfc81e420785c6108c103439f842217b49f69525063701d42a9430b84fe0ec2139c20d2c1908a696d91e883c30d0c19e834520f106be37791fe835b209437140f782360c7a056c0ad136255d481a40ef8d4a4544288903c81db41d488f834f24a503ae22886cb099902b683985c52239028e07080a30aee03bcb5240a381ee02b415f86b30056124424d80eb12a650f433e80ed07ca028c9c480370e4a06bc2d684c681471acc01580f7015a0afc248849b01d603b40cd8953287a19f416782c3052e165c01b8725014616042fe85a703c1028e8d59019253e03c40d680a283c30c1466741af9b3e42aa076c0ad057e254ca1e867d0056126c07b80371e761c4a075cdf301d60f9472c9389006e115c2978515212103ae1fb944f1be60c2c07540ad81c215f4359802b093e0b1407b80ef2c0e02b44a980ed0ea60c4a077c49b005503b601b85c70aad0386076816d0056117c1ca8ea70c8a1a8c00a83a90d0a1acc24d81670bee210c021849f092203dc4a980ef057e0c6c1b2805b047a17ec2e7839f07ee1e7438780e1045103beb0382c5062602b41b2862481db1acc015849b01ee191407682bf072a254c8168365035e0c6c07782da835f0d9418c835281db1acc015849b093e124407b868b035e0b14b038953261609fc07641af858a581c873839512a602b498582fb06261c241b281ae81db156c13980ed0cba5a6c13981e1060e135c2e147138f1e1e4226ad2f10fd21352077c0ef07ed038e98595b101c5197691e826f1f5914f62399306898b1444294924887ab24141ea4457a1324a8c28b92ac854b428c960851d256503de0158645093605940ae816100921a8c359849f08da03dc0988b85054a0e4409b92f10a7a254a19ac08f05890a967238131009205840b2846d21ce054c0ae801510860e541d48457036a013c17385e92b620a9419a445782c20594236815d098a019c7ca40f780560124322816102ca11b435186b30922127c24d801508ae0afc1fb813528ee045c08a81190b9e0edc07b865d0bae0cd222bc16102ca11b422b83910e25115e0b28161009200541ca8457026a0ea407b811706691966169824088af012408c816102ba059409a846d03a613140c684572b8116062c086588f271bc40cb468588121a141ca40ad833a09fc05640e18d9a201c40682d91c0e0382015c02b02da1e4a3cdc40b12a51e4e3c984648f2f17a426946d185021b42016c0290bd200b23c9c00d00550bb63c98b58839b0bb40e6479586a651dc36843d18bc20f42010c02106411e4e26b8b568f232bfc1848bc28f1f0c141838b088eef0b744a940d381a600da35dc6bb06920cc482a47679f2a0d94816438fab320ffc16c838e805700ac3a8c38d08d21c4e9788f948da30b9c16d46598cb22dc21e4c309079119665c685a7170117f62c085ad0b420c2469c454b84de098c7c644c580461d9c25943c985de2eba0cbc30905de31e2070d53b0e1d00ae015857908dd02f69b982e0815b17f41e4408f83a64efc047402b965a02b405e846f0d6600ac33f82c1057e11a432c86d108a6132c26284a5102a05640b2816b065e012c45184c9032d02f601580ad05aa3e52056c95308de))))) (q (q (q (ReplayFast.packedGroup 6 0x3360989052818f00ac166409599de1d943b091608113054413e402d81122e7c5d3802d174a508c0168ba51082031a044cb9f005a58545d2402d813a2bec2ef8089005a13745d34089813a2bec10685df0112156c2b1855d17522e843a4813d028a05e42218b9d019a02545d5833d104232542f887f30d7224545d38943128a56043888393020a1ee204ac5750e92029c4dd882f0ab20804028934b172e10142038b9b17320a9c1f9830f1cdd02260448b97012a2eac04e8afb041a07045cd8cf706fa2ea20e0c09d081a0a62044c09d01120a6206fc91f115e34aa044c08911622e9a04ac089174e20c405395ea811302749f4402d85f22e9405389bb011213642208095299a00b4393837a818f0c1c5cd4095974a02540638089174e137404e8afa818f11fc5d1848f092612445cf80c708ba159457d84dd174e558467c931517522eac41f878b020a179a063cb9f013a2bec26e8ba72ac22ea42b180f1202102565d281c1260e133457d80df09ba2e9c22780891742110422e845f173e031c2ae8e6a81132e9417c84d90d8602245cf80950b3e168419e8ba30d5257fc2a640958afa2ea42b98ba1174a2e7c2ad94cd0d860be457d820d2b46244c4818cf917560e3c65980eb01290e3e238847f17461e2c2c440898112533436182f9137611942278451012a2ea4ab0804b0db902565d0844305f22bec10689bb0ac2568c48b88f528fa0c145cb8b9b107e0e341cb869f0d4e0252044c6c305f20dec044950508dd0dee2cf86c313760dec23f84a517de03ac21f856a86f72e8c2d08b9e86db47cc8fa920f0a1a4852158c7ff05610d060538789161d0c9e38d96352649039e116840f05260a44173835480af015c0734299800e235a12ed67710f5084e2e487e683db1ff410940fb905e07b43b780fa84474254957834f2289086624f849d0fcd027603b809c83db1ffc40387e0813b340c04e414d86da1854a3c41078c021e0a081c2231ca609a412e95730ea9035e31d8326813b13bc04e40d5870a0dec640409d80ee02747cc821926c60a64202810701ae52943fd814d0ffa35940818551008a035403d8258813b3e6410c936303da0a641c6809c8533086414c433d867a16bc2d68baa85530aa48ef9163066e42c219ecc590b662e9211cc38506f6301a002c60d0009035606a823928d6116472081a907f10cd690e8263221d0cce729826d04c60ada0c1c54b03050c9e176915f0c6e4582176c6350c6218bc8b142c5aa9a4ef4149879f0b290b0e7d28fc6853f456c963833923ad0a6ea0185e308f90a6617c9363212509ee13d915b0496465213dc26304ae431a129c6bb21e20ccc88c41499d4e0522113c14705f507760538c27081601420acc2ed2b9e1374385414b800e2fd2025c04b0afa02f61ee846e814350fc0dc82dc8097012c033c16d07b9012e01580a7009611bc0b58573014200ac23480bd0fa61f2403393a5091a0b82033d5b100ce151c0d5827b03b902f602580a10056528c99940a18056029c015804b08de584c2348573274a4cccaf080bc80971aa405083dd009502860b6804b805611a42378e690ae605640258f950cc24bc4ad885d1071a0fec9b98354809736941ca8f9506ca56c403380a10a8e17440a58499009503863478c2481a7001cab6409581c21cba015c6b301a60254356802b057e089c2be8cf70f0613dc3398d870e0650249e78776844f089c069809500560afc00a82530b6a0a6c87394170ffa1ffc14f860d0c2e126c14c429f80ea01bca348247180a1e24a3c811727c90a6e069802b051a16d412982270d5a0afc00a86a30d620a6424880e30e622da4384838904510a6623287152b62151c24483a0851b194c218422781a6025403a806f0d5a00ac2bc846302d2058c0ab8c2f0d621a8c2da80790536210c2da82c3057e0054113828d053215bc1f285fb09c6044a14dc2bf07d60a66146943d01b207945b4870908ae0e24096906c851b166c2e083890e3a08a68888263243d089e01b82178c3a097c3574193a8d21cb4ab5411da87a254a04ac26b0057034c08e82c3057e005404a83eb0d5a00ac05186450c0a064c0b281610aaa11b410b895283270844398849b088215f4259806f0bf50476355811c812b034c15f80150d5a00ac04a84412982361c39883f70afa4e9ca3b81e7032604d4014812980de186a04ac6ad0056191424880d305860afc00a80a3080a0f7c1c9838d04361054351849b08825a6c04a812902ca06de0b094d31f2904a600a812902da117c14c81b708f2038c49c84fd0de906de72c838f2315060e1d58fc282533e5426a84791f1104761f687d901450426356802a81a71acc08e86ad01a6190c00a82272a9e042424886050252127c24d873118ca19cc162969b0bb615f4381827f0452067401b8557067904a606981090c0a089c08e80150276010c0378463093e1cc463282c509ee1c0c140809b081e04940f381728213089c205811d01a6005409487310afa0424062813102660b1411482e70502103c0db410981a61ab408e82270252319437f870312aa2434321801501760424398857b0ce6553c2059381033a091ca758259068207cc1ec859923660cf422b80cb03c904a608e954f044e1ab40698643002a04ec0378075121a04243988c650ce615f42bd8703051a02ec9e7829f006e) (ReplayFast.packedGroup 6 0x29c16e80a4821f0734131825701463e54860809d00163f3c32080330ab60034003810f2a0a0ea424f8e8b0dd2051a087c26304ae028c7ca90c1013a002c7e7800d217a00cc00380f3805608dc1248493217d028e7ca800d1ac600ce3268f94801700cc04b825704c6028c1d0800a81473e540b085b4813f0844264400b9f2a09b41318257012e00cc04f800b000e42dc16681670145002e04f8033012e095c1318f95000e01040219021074219342618d230a4e002a04fc033012e095c131826d1f2a001c85b86250c9a05848108623021e04bc0218d230c66149c22380f3013d04be04b826304ae00cc3128f9504da42dc0b0862302ce001c19e80a385c600b2019c03304ae098c1368f95001a027485b864d217a05b40b3810f219a1f64097849b0c0a430486385f721861c6407885e1014504be12b826304da10d485b410f9f2a19343ae826304ae09b485b8161204214a4318800d217a194486086e10cd224c448093b10ad20cec86185390a0a42d2019c3b9012e095c131826d1f2a0034003809d216e08dc3268df1217a37d40b086db0c5e194481082771a46010c01990cd0a521d74334893112024ec419d90c3216a1c34091934b0c5214241c6834080673e5400383b9046e193412b82631be2003485e8df50db609b485b8161204209dc691864700661b6c00384530eb24e6c3f6830f218e430c30381a10a46043c21582ff025d114e328862f0cd224c4497890126521a5c3d38605218614449d8430f8c8e00cc9cd87ed218e430c0d08523021e14ec2ec812e84ef00cc328862f2b5a149c1878277116e111c336866f0ec61d743ad9329124a58c434b444b85960e52223c1a1001510e63ab8dce8753527c2f783a8852b41dc1319028837f008c1fe82950f3a06fa21ac09d009510c613f8794883b585457783ae883716e4b4d43af813a00da1c7c27f075e07cc1c740c7813a031a205c1090591101e01582c887870f0c5a2440582120b3203fc7c30f9e01fa1f9c5e9099d0a262008741268d068e2b095a2833f067c0d181a12019067e0cf9250846b0a2411a852f0a2e4ad21ecc305072d0926317824887af48b43ae9230877735dc29d88e911f6159a1dac16d02ce1a6a1d5c1cd0775073e0e6844a827f07340e740cd827e03321cfc05f0aed0e761238619045618341cf824084e7083c04e827281d303a43784371839a1c8207cc09701f10b2e16586e886ab2f743b442df80924be2165d4950d5a029a159c2110bf50abe003848a853b0b341da82c8814b02949d2428ba9d61984a4f4289846a0a92005c033087222f44378657001604ba124c6d909623c641048934846701dc01542098ca2230442588dd088e19a42b084de832340f413190ae8043172c247934b0042232c0c841fba006068483141f783f20dc40dc41cd813a1d0c40a8803081610144a9802b0dcd071e24f804a834b107414e8c58824f0164a8640bf82921412057c83d285d022e03282110afa24dc04e8779011602bc1f88127017e51b40be8141027e069400a82db050211bc2208028834b019404e839312a502fe0328393013a1e6c04e801500ea01bc05f82110bf601940aa808b015e0fc40158059018206941818c1d03770b5c16441a58dfe24342df87a4824f049c33993ce824f08cc46392f104224e8c23581f70dfe2d82060c211013a005403a806f02aa06ec2fd40bf818a022a057c08b042215f49f680c5011b084404e801503de549418d93a281170194042c09d034901ee108809d002a07440ea93a3010a061c01f855280cb15f40ba809d002a08440b98075081e33dc9998953005602bc27940598afa022c03d817500ea0844045857d00f605cc49b8783275a07e4060806509ee016441b809d002a103c14582490dcd0196108809d002a0f9437c93ed017e103a02cc2110afa022c49b807b0f064eb40b981f9018205d402c84f7013a023403286fb07d224343398127073a309a093c01115060a42060c18b075501ee03d83e5013a0e4c055c0a72bc64cca051c53b16f501ee108808b031601ec2be958307b901ee2be808b02fa0504a368211126e062c2038f9505be01ec15784412859023604e80150181022e04e81310266022c1c9815306aa0b9c587857d0116062c1f2808d2a1e0ecc3ce85d718ca5442046c39107260584108809d0ebe4b94383877d106e031405182cc811704cc098857d0316101c10880ab024e07340fd808d0106022ca04874b0632041c3c186470c8612aa045c407031608442be81310266049c04581c6839b022c1088407031615f40988133024e4b840e3c783275a4e9c165408b8422101c0c5857d026204cc09380ab010e022c159826a824f027400a81270a6902ae09981310afa062c04e8015039208241eb93ad07664b9405581c708a60f620e3c1c7039204cc098818b080e084404e801505ce0a240e6853487b307241eb81c70316101c10883d9039a09aa1ecc09d0d8e022c02b43d7831617341d74209826604c42be818b080e084404e801515a2153c23382e70bd208249d6951c875313341d484ce875707f41db43a18c4642e21cbc5c317110e3ea61895486fb4eb427b863c86f707ac0fc817286e743ec13191dc867b0274015430f8c721a52153c83510624cca14cd4cf0e66075c38083d684030dccad88ab08383409c87f851b220d)) (q (ReplayFast.packedGroup 6 0x1243818dcf0b922d8206cc621048100de10d935f106a33dc398803719ee553c165809d284a077407283df04260e8c003943d028e0362072c1dd0666086c9af87ff00c600dc190831f0c32187c00f80e5048e35ea01bc21b26be20d40a18173185e00da0eec0370596039404e93a481cb553c1ef822c806f086c9af87fd28f251ac41a8cf7059600dc072821b26be1ff4a3c87ff062e0dbc03a878881cb0b2c67b821b26be20d43fe946b28f200dc0a18173013a50949c481fb01ca118c11740e584364d7c3fe947901ca2fac08d81dc806f0274a34860d006e166c1c48228845f2da40f283890c3908b610d935f106a33dc3988333064201bc30c82470015084e09580070d2107ee10d935f106a33dc39880d883bb086c9af87ff0ffa0c9418f861928d651a402d80750135075e04183dc838f40d4298915883130d0c1a0412384c2095481040998772026435f8309060e0f0a04cd33304f6254a02bc47300ad005e04e87d90132005c2db411d89021af204cc70301320c84323853f0e65026604c87030c8e08bc21787d10dd5026638187db023a045c1f383e30746191c00b87c5007a08bc04c835b0e66075c3b995490d1212047f4802d028e0a3c0fd920481331c0c04c87db023a048c987801f0c8e005c11784730d021f6c254411d87ce047200bc703007a005c1f3872706461f443e2822f0312071c395841e838f06243818b2b0e65062601e801707ce1c9c381832307c61f443e2818906d607720c4c3e707c60e8c1d8411d8e060c8c323830f0e65005e01e8703064a1c9c15e8321003608bc08e86470926005c1ad8647024e3ee45688732823b00f438183250e4e0af41f687db09461f44575801f0e2e1c0c192801f0fb62bac0c4811d0d010626381832106b60dac3bb4127859e009421e403d845a0e6c0c481c70426190c01e81272a1d00f60c482130fb21f5ca89839b271a30dc197803d04b90cbe0c482110426544c1cd8131065e0544135432f808a190c3e6801507561a8435482e70bd2075c042832e8313084410987d90fae544c1cd938d25ba074c9df818910f60972144c15304f9000e001828886ab000c1aa43ff800610ea1f4c00312510d6e3e887c500a10bde2768484855b04cc13b428f86b60c3c11c425d8d924cca116d51307364e341ff4215845a091a109c21307d2544c1cd8015271a4ccc58780a7054e13ec3e482f7042a0ab4147865f04b90ffe99982a709f50fbe1828b1e8427544c109839b271a1aa499943dd82a605741d542ebabee1c0c6e7843907d2016439840038006098c17543cd80ea01bc22a85ea82fb0a54262851c8253511c0be4019801e006409441ef813a00541738281079902360f7818901190f6604e80150266054413b43cd881e013a1e1c3c315fd052e0a58c6b05960f320a5c40d013a052ca3d83cd98ea02741848b2e876b0f3c1e6802c850708b414142b99092347215bcce71a3103860708b14854b3fcc0ec4235854a08d415c819082570adc095837383220cdc1b9412b867204aa152c235054a064428a909a839b073431f40c1839a03021d4c1cd0c810df60e6842c86eb07341be40fb839a03ea197c1cd06e90ca60e686d681ef073407b42f7839a0bda08dc1cd02350c0e0e6844485ff073431e4215839a0852038c1cd00e101560e6805480db07340364283839a1752127c1cd060508b60e68466800307340004225839a0ca20ffc1cd07fd06f60e6832e82ff0734127413f839a089209dc1cd03fd021e0e6817e80d707340354051839a0142027c1cd009d00fe3988087007e011409d800b04d6016c12084ed281104ee01f813b04fe57dca04800b04d6150c02d815b027d00fe39882ff02760af40de890d0ce61cc4a04822d010e00fc207857d02e64eb427b93cf03ce07ac1d98a7e837b08b4398857d0e06027409d82bd2a9e0b0427b956112a60a0c33981bc8743172c24b8194837b0ff432383dc819706f478b80cb1a8a345209dc09d010e1cc44868dbf00b23274a82813a86830d140c84085810a147a008c011084d0c3e1c8874b0c260d0413c830e871f01046e7434199ee0d0402c853f07f50d0629f83f4861f027499942ff8afa05d217cc305060e2c9417c8c5c85c70c6c13542658022099213dc27f058d09de0e682110a89099600f86d0845313c41144237a83a3de20d0c48f21cd04be24e807a821f06741c7810482032dd468e84dd1a3103ce080853c814715cc28240378b361c742e0400b9f2a16d40058161006e394c7ca800b0b6a05840b6803726de193432780f30146003405f40a38496193c294800d01460fbc8a740f3869e4322033c5250a4e064201bcf950b6a00dc03340a38cee44da01bcf950b6a19340b6809d231603cc08780a329d600dc3ed8c13128209ec2f0812e806f3e5404e810f014653ac2da918b0c9a05b400686050e32068401b8679076900de0ac812f060a00dc2ae8bd483431b1469b412f87b20562087c5b51f2a462c0b6800d013a0b2c67b9379021e02e4398410f800e04bc1d4814681e716d47ca806f0c8e010c0b38161013a005431280a501e6528ca9e40f3a316027405180f3005610c411b86e90dbe1afa079c1050156304c13240a58ae2560a051c0a50067254c01586e8801716d47ca809d04ae002c1318fcf001a42f401980070146430408780f3025f) (q (ReplayFast.packedGroup 6 0x194011820700de04f41af961e81b313dcab096a50f06008c25480d901da134c3cb848103e607e42a48381020d03b60ea829500ee115c211834d04ce067a06cc295017f44641a191e4814b01c424d849d08320b34003830f047203f2038c625017e02941c8845f08c601dc011805b02c24f3c12080d90d9e15ec0b382950c1a185c30c865b2d0203b403880d30752249c163827f0a8603dc181820704a501c601580710d6903b624d81fb093a0b340038226817f118c021862500b60584097809e815b136c69440a588be118c0b080a5128210849bc8731062602fc0be83ae814b058414a815508be118c05686470fda1cc421b950d050e195405281d904624454875911b0a22044429d84250cce342c85c821f19f102960b080ad0c8e543412980230e62010c0b3806f014a1fb414a807700560b3422f8493093a072c15884cd040d02b60b0845f08c601dc076877f052a0c4c056834f029202fc1eb925724923fec0be86670a760d942258d0a81db0c4c05682fb017e05f468c8101056e1784659848f01d9081e03b8457244607920f6d23d2232099c8f241db852a4cbc1a1832d21d502c6058845483a31c0c00b8734834b0d9438a419b9f12058414641998c8e1fb203fc07f02dd04ae0a19142824f05849814089813a0222086c27300fa2f0202bc015087a015a01fc03f118503fe093930881cf11fc4b540e1869e3e82069c2cd00390336304874e815f0d241a581908027004c09280cd0b060fda050c3d9013d0226015801c80c30824466403f8ce2237c467932909be11dc2d18692805b08cc00ec03f19ee0274050800700c20c2458f86d309a2199c9d28403007e029c1c4821b01c22c9438e80af005a034c3b6894f128e246c448801d16220e34a838143011209f4b19401d8436001c3a0862d16264bb41f083110316105c1868f0b06c20a240ed81d10b3e0072069c00700c20c2404e80a1163e1b4c268856301a502be00380610612027436984d10712028458f8667015d038600380610612027436984d10712028458f8667007a00b4057c2e901a50286577803e80c30284070803f015e02740309429082a508a030c00700c2028401f8cf7015e02745908c5b07120f8c62e83b90bfe30fa070c03f19ee001c03080a118b602bc1c483e1005a0f8c62e942518aa5734b1640af807e33dc00380610142316c0578c0d0706029c0708c5d01ce0c44016809d283203fc9d287fb25e20ecc0f982e081ff001c9c88c5528321ff4b168ff30ac23122073c30d000e02840708c5d007e33dc62d80af181a0e0c9c88c5528324d2c3fe871d0f0e3124454931111a503860308d59007d02be01f80ab871a553a030c0a1007e001c030802d007a33dc62d8c1918ba02ac316838d181902ae04e800718320184016803d18ba00fc67b8c5b0c5a303426b80a7274a541c1358089811200da050c2cb007d018601f82cb013a00fc67b8007274a134460c80a118aa2fac05780ab00c102be01f8cf707121342055c0072b9902860cd803f272251641fc4061807e086c0038b21040a33dc2688c55028e209c2f98917112a252c030935f054e58b462e4061807e33dc2688007071a30340cc82572abd00fe04e9333007e1ba2025c563064d00fe9998b0f182600fc0259333014e1462025cb0f051602ac12a800701c20fbc1078305164a2c8c005838b047a2c44ad282ae807f1a2c055825526662c3c08680a7000e00fca8380ff0096124469d80af26160384220849b07de0abc1af820f034a0c145928b23163a1c6c2b1878b0e3d012e08680a7266600fc07f80070096096c3fe826f044100fe01f8b0f2666029c050867f2cee0a4c0558007055602bc609849109360abca2781a5072a4864131910a807f4ccc587800704421a9c05380a10cfe59dc14980ab05561bb4025803f00960434abb80612c3604ac96c81c9054101860f6831d05c500fe9998b0f014e0284030825b054e129401f8b0f00c21294999869f2cee029c0508293289e001c147825b107a0a9c15783bd034a248c1034061800e4ccc12d883d04aa2c3c05587fd054e0884147825d01c20fbc34f810d014e1264248849504f659dc05085e5058a0abc03084f909fe1bdc1de8251005a04cc073427b800e09be147947906320f041fa80fc84bb08843108beb063251e212dd333014e1bb2128c00704a20be212ad3330dd22c3c60980a72bc6332c0578d3b021a001c146804b093e110424d84911f12018c0b3816106be17ec065800d02da0a949524251a5fe0fba11bc2fd074a0a0a117c77306b61ca4395843c831308bc0c48500845f3e0c7438f6c8247048c7b6824b1edd08b6137823680a31f0c3e7805083e3079c0f8422997b63c62109d175243d064e8b482512371037612d90cc810700dc02d821b013a00540b080410106037410981f303260b4c173935f082e373c08c87fb106a0edc1fc83a1080d064e02d808301ba05840a88241071e053206ec1610392553a041c05b0082058c0b081510436027400a80dd055a0d441e685710326020c1f081d281bb05840a8805b071e03740a6824081bb0e3c02d804102c6058410d809d002a03742c7805503e60d5c9af93cf0ff620d43398599019635c4131829e81bb0e3c0a8805b04360df406e83570739084e02084ae83f701fc33941dd8b324c3c339856a81cb) (ReplayFast.packedGroup 6 0x1d1404693812745031e40687db018e0212085c29b05920a14ad440e58866004c2be87830216191c08f849d01ca502409c814a823f1e0c04e801504f2047c3ed890c829711b49788258827315f427b810b09361e0cab08049091e00ac2bd93ad013a0054037845f027a1334922845702b20654af783cf0045042e2be8783021616f424793ad03e218142ce410b8afa13dc0ba849b2ac201941bd806f0af64eb404e85cb105e0bfc170818a81df1d041f440b581de1a72040c16d00cf02d4131860300ce020205ac0b5038e44aa083c71b2a4103e629185210321039602480e481cf00ac07c40df813a0f5205fc04908e9026e0248132804b18ac1fd401383363e2400e810701be003404e947b00160a3402d808902da1b3c09c9031226a4cfc8a0801306ca0d5c87880e7227e14ec666830516f9004e146816d02724504044933f228a002c02d801d28f6010c1678025279e1b3404d814b021602248a3862f001a44d4328805b035602740b38155072a1d64334892b11ce02fc3bc808b0132008c1ad82370c0a004a05fd1491cb202fc226913e82971864a70839301722d8c0b78e5882730a340058167003a098c84a8139279e052c1c980b902de088a0a5c263212a0d241118337072a008c3bc823723a104e61b28b3e820f0074005947b1f120a34ab5838d01b1039e06f8391067606648a440dfa4d2098c89340d58ada056205ac067205614a4899408d87ee072a01acc8506fe32f2018c03119ee0eba018c01d1a3a0ebc01a8bd9011a347c05a94e10062329c09c862d1a2e041c64540b5813a2dcc177814a811b02e41d7403583aa02d404e8b732c2e345c10680350b3e023441085f1123e22bc0158211081a037c68e857d126e0354ab440df813a2dccb0b8d17041a00d42cf808d1042037c2f8408d813a585c68b817903ca00c4661803d1a3e0844015803502a216fc8c2808d1a22329c2be80e682f300d40a885bf1a2202745b985df03ca17240e181c91a3e001c61f83eb0df2330c65382d108e24c2c9c94035806a02d66618071003900d6b0b8d17081a00ac108809d007a02d401a8d1111060314af640b5807a347cb0b8d17105a103404e8b73041a08440f280b502f234440738ca7170a57b2073c5a31a3a02745b9820d077e06140d188ad03b2253205ac03d081a00ac1089451031a2d3444140359a3e103404e8b73041a55142d18913122a247c44d8943115e001c61f8b850a56329cab487bd13bd00c667b8d1d013a2dcc00e841d017201c468b81e5016a347c15c8bd9041a0f6c2d881db006200d46888ca701ce11fc1ef81f483b702740788b7282f3347c2be821100560164032893700f6329c1c98c8b07ea1e3466180c506f23a040bc8d0a8347246c45291810346156c685844f12d61c6423884e90b15039e04e80e703c907661c38d1c83ab00f468f41d386b60fda04fc02b013d02b62af80ac839f00ac16f41cb833a008a0e2c13f11d506d61f38954836715ec0f240a180de01d40504061805607a202fc6210482017c030419f867a02cc254411f9076047a000c0010996116a0c5ccf712a505f6015823e82a7124c266402f805600ba032c02b00c903a606d8132811b00ac04640ad813a1bd407480ad19d9022e015808a826b0b6c36082dc8267045c015813481e703cc2c341318592007208fc5490f09041e1c6942481f302740ae815306e1032606480f90b1901ae035845a811f1584a9393f50345006604e8015003101c61f58106805701c400e809d00560b1c0e282c880e300740988133042201c40f781b3036a031a038c11f011e071400e82bf00e2564c254408f803a0314108801d023e0b34160867f011d047e00e809d0056007409895790b7501c60c5811f003a0f94108815103a601c41664151818a007208fc11f003a12d4019411f803a0f940c581310266084417394f712ca153c3ce811e8067007404e8032801f003c19f41098c1a04220a6c76704d505263138270825f050c0a641098c32102206ec2130212099c06e40bb8456186405d82468223044485490850a26427a088d62b0a5a33aa05dc61f0e0602ea084c24d22c1041e06280c6820b027418a4101a3f61d748fe40fd81c6002a076d1090a4e0d9a06dc04104d6012473440d9813a254a066c0890dd101ae06d84cb002a04fc0358734817f1bcc287853b09e902c67e5801507e5029630686190e8e041a048c10507f6008a03bcfb90dc9013eaa98091009d01c624d810880c356c412184d2804700b403880ed01fa008c7eb82671ffd008e088810101da0364052807108be01dc0118493039e01840588c9c80c3001c0308267017d018631791152232182406686d900c1044607680712246099c8f6410181da0364038845f052e0b34249826d017d03f605280710086025c08081ed059a03f2080c097224647b41a2832b24b2471c072c0e505d503f607680770db21ba400380f1164103b691e845f245a03640528043004601bc0ad815101da403424e817f24a213b42c785e1238a491c28583ba81db025c06940d980e2118c926826d221102fe8f291ed23d6478412491e2814b01c405281e10c8e543403881da814b0a54038845f08c6008c27b80a52d4a02fc06c849f0922133436e80ec81b3117c0388295017e118c05296a500861e0c32393ad09ee558406c8493099a)))) (q (q (ReplayFast.packedGroup 6 0x9248dc40dd81fe047423880890252008406e83390136064a010c021095104a61b3834f066e043c02c819281ff001c23880ff023b0334aa7810481ff0334005849d00b6038c873843f031a051c3c18051057a074405d837b01fe04bc1ce410fa43e0aec114845f23f904360448334804300849cd40c18ffa1e1a046c08d0109023e413808e81430304050403b879600ea000c1f30001035e34580d682171e640da40d98c1e0362082c055020903ee015812881eb0ee4087401f803e06fa060c161018102ee30880ba81df55aca6940d98c3e0472063c2c903b2042a04cc40101dd01f603e827301f60432046c4eb012501ce21480f500e501c6230949e801f036c00784ec80af033400e80d9017206f404c838d00e2023402b82f105de002c081956b07b60b9204cc0572a9e00ca046c0cd00ae03649c8808d032e0522046c055033a036402b801d00e202e40de808d0132054433383db00c9023606c8057003a02e40de954f071a0ddc02a819d0612083463195a50061015e066801d01b20fac1f683df037a015c046815105e2040a046c055033a1c7406c80c705e2057c31680e5071a057ca1282010272023409d40c78e3a061c316814b071a50941008149025602362b0841080af01540ce881d06120bbc1e4820518ce09d40184055819a015467b80d880ab15f402a846f00aa003402b405580aa0e440638055019a0234013816708d9023602a8063819a05ac01340558afa033402a800d02ea0144237405589ee33dc066801d00ae014402a817506f6084403182e128ea0dd4417808c80370c7c190801b1d05076607b82d703fd07260e48093060e04ea0e4c3050612333203bc831242e01da07dc20b01f506960e481a5089107561f5812881ab056c64d85f9192d005600a831a813b027406a41b3813a06ca0e7c0150da9047600a811c821b027408641cb802a09da0e4c09d072d071e00a829882b302740ac41c3813a0e7a0dec09d0b8106ee04e8708837302745a141b7813a19f20d2c09d0b85068e04e8456833f02740f2419d813a166a0cdc09d0ba5065600a861a80fb027403e4147813a051a0c7c09d1209063604e8b68831700542074187813a2ca20c2c09d132d05f604e8992805300540144179813a2c520afc09d1695056e04e8b4482a3027457e414b813a2c9a0a4c09d166504fe04e8b4e827b02745a8413b813a2df209cc09d171104de04e8b5882570274598411f813a2cea084c09d15fd040e04e8b0881f7027458340f3813a2e3a072c09d1681029604e8b908133027459a4093813a2d4a048c09d16b5022e04e8b5c810b02745aa4015813a005201fc269007d01ee08c817c80d73e141318064807f0214035849d007e447403291190db2447c03d85e109ce237449a8493222e19c4215407b80464f347c2403f80463e1403d8fd72232127c24e84932246447c22e80650db218bc88b91150c1200fc6ab407b80f60216044912280f7025c035c68b01a5019603580652242058412f91ea80d70194011806b23d605b42a081a5001501ae12f912080cb192c8904035806a0e0c1c58c7e80b3191c0e8403b8f1a00ea02bc57d08c90146013815b02be05740248211043607ac0f380212d12027400a80510c8e373c0e7857503ba015c9d683b3076e022449184a92bf61a1c08484b907f609fc4a94057a702191c00a846d014a116c079872901960fdc0ce911f1f5e09a49284051804e057c0ae8782804f015401381cf0aea05940b0802b00920e4c028940900425a24219809d08da4bc402b86470ee61de409d938100d6114411286730c92004c22b8159079e3e5a02bc05500a25024013816102ca11b497881cf00560e4c04480212d1210cc2eb90ed0026015c0c780cb1f35015e7cb8f9b07a20d8a013c05507260224010809d0afa015c013807b0132008a013c57d0032015c021809d002a008401382b300aa00741c9843f011212a400a82c90d0e15244a980890c5608bc6be4027813a015402b845f027a0554021801d0afa00641c9808900a25024010801507520af4014843f092603144a98059279e06ac1ce86190d9a07cc09284bb004e074c2eb405980860b7421884bf06a6052404640578afa00740448021013a005422085dd0c35015600e80590afa015c0ba80430032008404e801506f6067c02a40598afa015c0ba80430032027400a837b00aa124c24880930261015e02b804900ca04ea02bc57d014a0144a0481b90015014604d857d013a24dc02886470e06021404483931f9a07f4abe875f003e016402b824f0f320e9c1d682c7012102160288703025605ca028c783126e00841c9934b046a0eba010c0e500a20e44010821100b20c7c19081870c320854005406d8866004a010c57b00a203941c8808900da00841798321093a500c00e40218af603940288391004101b6066805101ca0e4424e80210eea1dec1c8808901f6021403683a507ce06f418f83210376007c30f829c80a3027400a80e50116040c3b987790c8e014409f890d0ce60ff2081c433002603941c8811f01121d642478e5305520bb436c81031caa1944334892f2652001c1318f190cd5040e22f92f10205047e2be80e5072206da063d2f10015022e045857d026d022e066880701ca0e4c04e80150ef61274323848f0af6110404580c70c0a19cc2e588cb032a) (q (ReplayFast.packedGroup 6 0x5cc0e5837701920ee42ff403b806a00f40584011806a02c401e80a900221cfc01a80b10062000c05280bb041a0014750802b04220ddc0729633028600840b940358062000c05480e7014a00bc2d780bb0ac62fdc48b894b11de08341c4812d0e4631bc29b876b002213a439c8786805f000c082803501760294054820d01ce00bc05883890062158c15185af0e46245c047894b00221dac22787391fe500be01a80a90006029400e8031017608342b19513000a4c9448b894b020a0e241ac804f015a00bc0084035800e00d426e81790122199c01d813d0ac60ba439181090eda03144a489432a26022c025820300561be40ad878d078a0e6201dc03509ba0e240484035821a000eaa480030176001420d80970f1600c4b0b94230162206c03d4003810e000c0268dc5006a585ca11857b0ffe0c2401d407b840a01ea01dc81f0126021404881090e7e157c03f86670e361c1201ac3090279000e2bc8089000603ac18480cd027a157c7a540039d16021c40f8003083615ec6698091178a1e2c1028181096e3312001c00308360c2404240039d16021c0018bbd007600d4a6b84e90182508a01acc7f0e821d6401a8667010e207c483894b0ed21c6c65a403b8006021c7458bbd0b56060498e84e9286e240c4ab813f06ba307c2bf8cb5029e00ec0838c9707720c2a001c0870f1615fc745881f2a921ae402b83090006240c45289570132047c98e813d0a0e03d408340039d160424043878b0cce1d6440f94d709d24c7408f81b908021d0400183550a1e04f2043d549031d01fe275855f11e2240ca84896d088611c4266407b830212da038d49f006501ae199855101ed013e39f855f2c5101063a083830cce02da017c573268900b61358029811200a49048030805300242198021221200bc014807b01a100a6010802f00820024884850d086604cc03d836d220e46d419891e700aa4e6a010c16d08c6058c2bc8071051a03f4010821701460cca010c0710af205b400e802d08c60084253828d01fa031407f80b3002a300c0b4857d02c6002c03f93cf0052013c04e810f2a9d013e3f78263038100a62be857901ba03f42b9855b01460484b0f808703ee0d5c1808739020a027458d8100804301c42bc816902ae15f42b98163003a00b40b68463009e0054010828d005212b4062857901fe15f406e80fd0e2215cc0058095010e070c163810f021a0274066807d00d50086010803101fa482433283472551008610b8021077a09b42c2407180e2015a014c0d30e6100862c8959f0a06187c6f3401f8866004c014849f093a118c21f826b003e032c41a81150431007e2bc80a7018a011c014843f0926127c163845d003e03fc08283cf08c60082053c00701da029c22e8152805300740628493093a15e42318057261609ac01481130305045615881c48227045407e40cb8ea2022400e80c502261274249845d291600c47c481830196238408ac0ff0b660402089cfbb04c24cfa088c26505020e72087c3ed185d034e24b87db0fae034a066c0cd0391035606680d4804f0334013409d819a027206fc0cd01bd043606681a4820b03340ac4103819a06ea080c0cd036d03fe06681a281fb03340cf40f3819a0eba076c0cd028d03ae066810481cf03347d340e5819a121a06ec0cd03190366066815e81af033409d40bf819a04e205dc0cd026d02c60668bc2815b033464140a9819a336a052c0cd19ad025e0668cd080f303340794049819a0392022c0cd014900460668ccc800b033466e400182ca058423680cd00220f740f581f3008a04cc0eb80e7011205947348647004e52dc0e38731000a533c05486fd00024dcc1ad9604802303340158165011200440ae80790c8e009c0248329038e1cc400294cf024e4dcc14e8291026101e6044801d00aa571c166401f81620364a4f80eb003d01dea01807280530af41f6807700aa005c1ca8029026a015a014c0cd07da02cc061807700aa062c1ca8005002e1f143e887db07e20ee41b4835b00f20ebc02b8105007e08ec0968029015a0334096805501120ddc04b81992a9204947d3866502f6069caf48cd6815b015c16c8095024207341164095a25a098c0884079a59e4e0408a815d0226091203bc3ed07e20af402a805700ca0e54967816101d204640b281350aaa151c236407386ca006a035c5af011d01960668105075e1c8c0c8812d007f033401f8bc3060a040a01fc309060e0422018c0cd006100be0768008804301ac01f8064801300248fb826321fd0026135810d08c6004c00491090042127406690e7092601dc3ac80fd005d00860668021221206840398077828a117c753917f001501ce3ac802f00a3117ca4f806f00861204241843f0016017ca34807905ee0dec2704021a212117c010800b01c6016c22f86cf0eb20224398894100ee00be056819e8043442406b8101012a01cc0d784b1057631cc0874009821a09ac0048021019a02ec05f848f005e439c0c681a300a206cc0968366817f117ca4f80568177124c0048021a206098c9004009a2120224338802128ba4434317845f08e20ad48808651041219a4466892b08f6211c00489108043442422f800701fe008480382492001008600380ff023a117c06e805b00420d9c1a7810f01760154a5b402188e244240448021021e0ce425480bf2362) (ReplayFast.packedGroup 5 0x43db400d80024cfa004c2d300ad001e81b800180260024003800d0002098413182c2801b09841318009000e06c2004c00704d600240068007001e011c00f801d00ae53840398265071a086ca7d8194801f003400b800d0136003c00e800908261054044800707be0bd40634009801a005c004801d018a03a40324009801a002400b800f801a026c00d4009801a0164010801d00ae022416494030502002400794fa8043003404d8021000e007402a81d500c9008600680070022053401040178c8e005a010c06307290036003800d0026008400082e5069208b2010c01d001a004c00d802b022e4b3c202401b800e02bc172401780aa5432006c0e9001a001c237400d801a005c617400d800e006c004800d06ca50b200dc01d001200341b2807307be1cda009c00704d500361308007049603840914009800e09840c44007800e00240148002800f002c003816101120024006805b0356572400e82cd00ae098c13f82d3002602840e98e528027022403b4007800e0034205801c8013098c0058cf7003a015c12f801b0059001e003821b004e008c219823100162bbc009800902c20e3420a8237279e017c30c80ed296e0fb401d40098866004c01080090712037402880e2800f015c005800d0112010c01184330026117ca4f800700de0b2414082d505a609fc0c5801503960014016816702c206ac08d81d304c6394a003c00701da5524b0b80248047010c0448433001a008c005805b013e004c0178003059a0ed2017c02108be0224577802f015603ba017c007059a00ba006c00b04be00b403781610042007402a805704c60034367801b019a03ac39f8003003a00cc062969b021a00fc03e8561214a139495f401b82c20e3405c94e100364f3c0b78e528077040c1b94039a9c2015a01ac0790092011431680d8806712742324029870a00a2017d49f01d900460b28592800b0e14001c05500060434075803b027a00142d685af011600f40844005800a00cc09f86b9027a158c003817d030a199c415802f0072245c489891911de252c46a8903127e01040d6811f002215fc02580350125012e46a86b90ae63a9c98e844309d2130425e81e3019e19c4b4688bf119e24cc02583ff0d1a1cec39e860a809719c434c8f1d0c6e14ca008c057000a04f400381790cce021401a80930ae63a9c98e8443001a13a428380112a36535c06a810b011500d61c483d2806704f42b1802f00e200d401984430126515c042808d0b42077a01dc309000900d62278070802303ec0844005800602a407380a5017600bc01880350162004401d80050b5a00ac10880610ae60514034807500de))) (q (ReplayFast.packedGroup 3 0x5c2000c01f0002117c0ca400780060fb402a8731082a104c19e80c70552394c00986db006200d481680f100da0202002c07300150006006803100024d2c02e8e530552395472c80f90492005c247800f000d000e02a8005067a00b400a803d2c2e000c004857301d6003406f830501ae014c05f40098056084419e801901f601d40aa81cb018a002c00482c8802b0054001833d01d600fc182800d017e59140794015872a050c19e9549043a15e4a0b90e70ff6006c0bf80152a8602f200ac2bd07ee12740d4801508dd006eaa4833d0035008608880568003000405a401b8c56015a00bc0010cd5004e00083c6801f) (q (ReplayFast.packedGroup 2 0x840e7400580060e3400580010022534a000c001000a00dc00140058002000c002954f0002000c0878174800b0004001954f000600041ef821b2c6601aa000c0030072000405c94c1000a0c4a000c00307da0154398841300720cf414b838d000e030c059818b000200240b6806700620c240cd40098196) (ReplayFast.packedGroup 1 0x3a0014000800300165094041400180020584002c00500020044001821b0d8e4d4c0bb814101b6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36919 : (runProg 6 (evenMask 217) (s36919,get4 s36919 0) p36919).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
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
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3926 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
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
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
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
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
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
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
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
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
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
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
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
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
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
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6169 := (m.poolC false [17, 18] [30] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6221 := (m.poolC false [17, 51] [30] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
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
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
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
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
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
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h20 h24 h26 h76 h82 h88 h90 h100 h102 h104 h106 h116
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u84 := (R u20 Z970 20)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36919 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3251 127),Z6973,(R u1 Z3 1)⟩,⟨(R u79 Z757 79),Z4298,(R Z7664 u116 116),(R u79 Z757 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5325,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2514 49),(R Z6184 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3467,Z7132,(R u1 Z213 1)⟩,⟨Z1052,Z4542,(R Z7766 u116 116),Z1052⟩,⟨(R u102 Z1900 102),(R Z5601 u106 106),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2738 113),Z6436,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z401 u104 104),Z3730,(R Z7229 u82 82),(R Z401 u104 104)⟩,⟨(R u24 Z1197 24),Z4760,(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨(R Z2130 u106 106),Z5834,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2946 113),Z6611,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z622 15),Z3980,Z7357,(R u15 Z622 15)⟩,⟨Z1401,Z4894,Z1401,Z1401⟩,⟨Z2300,Z6024,Z2300,Z2300⟩,⟨Z3120,(R Z6751 u82 82),Z3120,Z3120⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u63 Z3267 63),(R Z7037 u82 82),(R u65 Z29 65)⟩,⟨(R u79 Z793 79),Z4348,(R Z7690 u104 104),(R u79 Z793 79)⟩,⟨Z1659,(R Z5366 u106 106),Z1659,Z1659⟩,⟨(R u113 Z2535 113),(R Z6210 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3595,Z7162,(R Z270 u38 38)⟩,⟨Z1081,Z4640,(R Z7815 u116 116),Z1081⟩,⟨(R u102 Z1970 102),Z5683,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u102 Z2787 102),Z6488,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u65 Z450 65),Z3765,(R (R Z7245 u82 82) u116 116),(R u65 Z450 65)⟩,⟨(R Z1283 u90 90),Z4796,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2148,Z5853,Z2148,Z2148⟩,⟨(R u26 Z2980 26),(R Z6652 u104 104),(R u26 Z2980 26),(R u26 Z2980 26)⟩⟩,⟨⟨Z689,(R Z4024 u106 106),(R Z7437 u104 104),Z689⟩,⟨Z1471,Z5082,Z1471,Z1471⟩,⟨Z2349,Z6072,Z2349,Z2349⟩,⟨(R u127 Z3165 127),Z6778,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u127 Z3300 127),Z7058,(R u65 Z63 65)⟩,⟨(R Z964 u84 84),(R Z4444 u106 106),(R Z7717 u104 104),(R Z964 u84 84)⟩,⟨(R u102 (R u100 Z1751 100) 102),(R Z5401 u106 106),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u49 Z2551 49),(R Z6230 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u102 Z291 102),Z3644,(R (R Z7181 u82 82) u104 104),(R u102 Z291 102)⟩,⟨Z1112,Z4676,Z7845,Z1112⟩,⟨Z2002,(R Z5734 u106 106),Z2002,Z2002⟩,⟨(R u127 Z2837 127),Z6540,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z3830,(R (R Z7273 u82 82) u104 104),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u26 Z1301 26),Z4835,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2209,Z5883,Z2209,Z2209⟩,⟨(R u63 Z3025 63),Z6687,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z711,Z4138,Z7583,Z711⟩,⟨(R u26 Z1505 26),Z5144,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨Z2384,Z6108,Z2384,Z2384⟩,⟨Z3208,(R Z6875 u116 116),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3375,Z7108,(R u65 Z127 65)⟩,⟨(R u24 (R u20 Z982 20) 24),Z4490,Z7743,(R u24 (R u20 Z982 20) 24)⟩,⟨(R u100 Z1853 100),(R Z5436 u106 106),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u113 Z2636 113),(R Z6284 u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3692,(R Z7198 u82 82),(R u79 Z343 79)⟩,⟨(R Z1180 u88 88),Z4712,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z5818 u106 106),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u24 Z2878 24),(R Z6576 u104 104),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u76 Z605 76),Z3879,(R (R Z7291 u82 82) u116 116),(R u76 Z605 76)⟩,⟨Z1364,Z4877,Z1364,Z1364⟩,⟨Z2248,Z5991,Z2248,Z2248⟩,⟨Z3087,Z6716,Z3087,Z3087⟩⟩,⟨⟨(R u15 Z734 15),Z4184,Z7634,(R u15 Z734 15)⟩,⟨Z1529,Z5179,Z1529,Z1529⟩,⟨Z2465,Z6156,Z2465,Z2465⟩,⟨Z3225,(R Z6911 u82 82),Z3225,Z3225⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u127 Z3255 127),Z6981,(R u1 Z8 1)⟩,⟨(R u15 Z762 15),Z4306,(R Z7671 u104 104),(R u15 Z762 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5345 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2520 49),(R Z6191 u82 82),(R u49 Z2520 49),(R u49 Z2520 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3553,Z7139,(R u65 Z227 65)⟩,⟨Z1063,Z4552,Z7782,Z1063⟩,⟨Z1911,(R Z5634 u106 106),Z1911,Z1911⟩,⟨Z2750,Z6443,Z2750,Z2750⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z3739,(R Z7233 u82 82),(R (R Z405 u88 88) u104 104)⟩,⟨(R u24 (R u20 Z1201 20) 24),Z4765,(R u24 (R u20 Z1201 20) 24),(R u24 (R u20 Z1201 20) 24)⟩,⟨Z2135,(R Z5839 u106 106),Z2135,Z2135⟩,⟨(R u113 Z2955 113),(R Z6619 u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z646 79),Z3992,(R Z7374 u116 116),(R u79 Z646 79)⟩,⟨(R u26 (R u20 Z1409 20) 26),Z4898,(R u26 (R u20 Z1409 20) 26),(R u26 (R u20 Z1409 20) 26)⟩,⟨Z2316,(R Z6035 u82 82),Z2316,Z2316⟩,⟨Z3124,(R (R Z6757 u82 82) u104 104),Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u63 Z3271 63),(R Z7042 u82 82),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4360,(R Z7694 u116 116),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5371,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2539 113),(R Z6215 u82 82),(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨Z275,Z3615,(R Z7167 u116 116),Z275⟩,⟨Z1085,(R Z4650 u106 106),(R Z7825 u104 104),Z1085⟩,⟨(R (R u102 Z1974 102) u104 104),(R Z5692 u106 106),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u102 Z2793 102),Z6503,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u26 Z465 26),Z3774,(R Z7251 u82 82),(R u26 Z465 26)⟩,⟨(R u26 Z1289 26),Z4801,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2152,Z5857,Z2152,Z2152⟩,⟨Z2992,(R Z6663 u116 116),Z2992,Z2992⟩⟩,⟨⟨Z693,Z4032,Z7481,Z693⟩,⟨Z1481,Z5086,Z1481,Z1481⟩,⟨Z2355,Z6083,Z2355,Z2355⟩,⟨Z3182,(R Z6826 u116 116),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3319,Z7067,(R u65 Z70 65)⟩,⟨Z969,Z4458,Z7722,Z969⟩,⟨(R Z1787 u36 36),Z5405,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2593 u82 82) u116 116),Z6244,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩⟩,⟨⟨Z300,Z3651,(R (R Z7185 u82 82) u116 116),Z300⟩,⟨(R (R Z1125 u82 82) u88 88),Z4684,Z7851,(R (R Z1125 u82 82) u88 88)⟩,⟨Z2019,Z5738,Z2019,Z2019⟩,⟨(R u127 Z2847 127),Z6551,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z551 79),Z3859,(R (R Z7277 u82 82) u104 104),(R u79 Z551 79)⟩,⟨(R u26 Z1305 26),Z4843,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2214,(R Z5943 u116 116),Z2214,Z2214⟩,⟨(R u127 Z3050 127),Z6695,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z716,Z4146,Z7587,Z716⟩,⟨Z1509,(R Z5165 u106 106),Z1509,Z1509⟩,⟨(R u102 Z2394 102),Z6127,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3212,(R Z6884 u82 82),Z3212,Z3212⟩⟩⟩,⟨⟨⟨Z141,Z3412,Z7114,Z141⟩,⟨(R u20 Z986 20),Z4500,(R (R Z7751 u104 104) u116 116),(R u20 Z986 20)⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),Z5456,(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨(R Z2668 u36 36),(R Z6340 u116 116),(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨Z353,Z3699,(R Z7215 u82 82),Z353⟩,⟨(R u24 Z1185 24),Z4720,(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2083,(R Z5822 u106 106),Z2083,Z2083⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),Z6587,(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u76 Z609 76),Z3883,Z7320,(R u76 Z609 76)⟩,⟨Z1376,Z4881,Z1376,Z1376⟩,⟨(R (R Z2266 u12 12) u36 36),Z5999,(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨Z3093,Z6729,Z3093,Z3093⟩⟩,⟨⟨(R u79 Z743 79),Z4256,Z7639,(R u79 Z743 79)⟩,⟨Z1536,Z5187,Z1536,Z1536⟩,⟨Z2472,Z6163,Z2472,Z2472⟩,⟨Z3229,(R Z6915 u82 82),Z3229,Z3229⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z3259 127),Z7027,(R u65 Z20 65)⟩,⟨(R u79 (R u76 Z785 76) 79),Z4318,(R Z7675 u116 116),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1629,Z5351,Z1629,Z1629⟩,⟨(R u113 Z2527 113),(R Z6196 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3572,(R Z7152 u104 104),(R u65 Z238 65)⟩,⟨Z1072,Z4626,Z7793,Z1072⟩,⟨(R u102 Z1956 102),Z5639,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2768,Z6456,Z2768,Z2768⟩⟩,⟨⟨(R u1 Z426 1),Z3756,(R Z7237 u82 82),(R u1 Z426 1)⟩,⟨(R u26 Z1238 26),Z4786,(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨Z2140,(R Z5844 u106 106),Z2140,Z2140⟩,⟨Z2965,Z6627,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z657 79),Z4004,(R Z7389 u116 116),(R u79 Z657 79)⟩,⟨(R u76 Z1430 76),Z4902,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2326,Z6056,Z2326,Z2326⟩,⟨(R u63 Z3140 63),(R Z6762 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u127 Z3292 127),(R (R Z7046 u82 82) u104 104),(R u1 Z39 1)⟩,⟨(R u26 (R u20 Z875 20) 26),Z4368,Z7704,(R u26 (R u20 Z875 20) 26)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5392,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2543 49),(R Z6220 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u102 Z282 102),Z3620,Z7172,(R u102 Z282 102)⟩,⟨(R u24 Z1089 24),(R Z4658 u106 106),(R Z7832 u104 104),(R u24 Z1089 24)⟩,⟨Z1978,Z5705,Z1978,Z1978⟩,⟨(R u102 Z2798 102),Z6516,(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u76 Z486 76),Z3799,(R Z7255 u82 82),(R u76 Z486 76)⟩,⟨(R u26 Z1293 26),Z4807,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2156,Z5863,Z2156,Z2156⟩,⟨(R (R Z3014 u90 90) u106 106),Z6671,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨Z697,Z4040,Z7569,Z697⟩,⟨Z1495,Z5100,Z1495,Z1495⟩,⟨Z2364,(R Z6092 u116 116),Z2364,Z2364⟩,⟨Z3196,(R Z6836 u116 116),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3324,Z7096,(R u1 Z92 1)⟩,⟨(R u20 Z974 20),Z4466,(R Z7727 u116 116),(R u20 Z974 20)⟩,⟨(R u100 Z1797 100),Z5410,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u49 Z2597 49),Z6260,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u15 Z318 15),Z3666,(R Z7190 u82 82),(R u15 Z318 15)⟩,⟨(R u24 Z1130 24),Z4694,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R Z2027 u104 104),Z5744,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2855,(R Z6559 u116 116),Z2855,Z2855⟩⟩,⟨⟨(R u76 Z593 76),Z3864,(R Z7282 u82 82),(R u76 Z593 76)⟩,⟨(R u26 Z1309 26),(R Z4852 u106 106),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2236,Z5960,Z2236,Z2236⟩,⟨(R u127 Z3061 127),(R Z6703 u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z720,(R Z4164 u106 106),(R (R Z7615 u104 104) u116 116),Z720⟩,⟨(R u26 Z1513 26),Z5169,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6136,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3216,(R Z6902 u82 82),Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3451,(R Z7121 u104 104),(R u76 Z178 76)⟩,⟨(R u20 Z990 20),Z4510,(R Z7756 u116 116),(R u20 Z990 20)⟩,⟨Z1871,Z5484,Z1871,Z1871⟩,⟨(R u49 Z2706 49),Z6407,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u24 Z369 24),Z3716,(R (R Z7220 u82 82) u104 104),(R u24 Z369 24)⟩,⟨(R u24 (R u20 Z1189 20) 24),Z4724,(R u24 (R u20 Z1189 20) 24),(R u24 (R u20 Z1189 20) 24)⟩,⟨Z2096,Z5826,Z2096,Z2096⟩,⟨Z2912,Z6595,Z2912,Z2912⟩⟩,⟨⟨(R u76 Z613 76),Z3902,Z7332,(R u76 Z613 76)⟩,⟨Z1390,(R Z4885 u106 106),Z1390,Z1390⟩,⟨(R u100 Z2276 100),Z6011,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3097,Z6735,Z3097,Z3097⟩⟩,⟨⟨(R u79 Z747 79),Z4270,Z7646,(R u79 Z747 79)⟩,⟨Z1546,Z5191,Z1546,Z1546⟩,⟨Z2478,(R Z6169 u82 82),Z2478,Z2478⟩,⟨(R u63 Z3237 63),(R Z6929 u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 Z3263 127),Z7033,(R u65 Z24 65)⟩,⟨(R u79 (R u76 Z789 76) 79),Z4328,(R Z7682 u116 116),(R u79 (R u76 Z789 76) 79)⟩,⟨(R Z1654 u88 88),Z5360,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2531 113),(R Z6203 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨Z249,Z3579,(R Z7157 u104 104),Z249⟩,⟨(R u24 Z1077 24),Z4634,Z7804,(R u24 Z1077 24)⟩,⟨(R u102 Z1960 102),(R Z5656 u106 106),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R Z2778 u38 38),Z6472,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u65 Z441 65),Z3761,(R (R Z7241 u82 82) u104 104),(R u65 Z441 65)⟩,⟨Z1274,(R Z4792 u106 106),Z1274,Z1274⟩,⟨Z2144,(R Z5848 u106 106),Z2144,Z2144⟩,⟨Z2971,(R Z6640 u104 104),Z2971,Z2971⟩⟩,⟨⟨Z669,Z4008,(R Z7395 u116 116),Z669⟩,⟨Z1452,Z5076,Z1452,Z1452⟩,⟨Z2344,Z6064,Z2344,Z2344⟩,⟨(R u127 Z3154 127),Z6774,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u127 Z3296 127),(R (R Z7050 u82 82) u116 116),(R u1 Z43 1)⟩,⟨(R u20 Z926 20),Z4428,(R Z7713 u104 104),(R u20 Z926 20)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5397 u106 106),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2547 49),(R (R Z6224 u82 82) u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨Z287,Z3637,(R Z7177 u82 82),Z287⟩,⟨Z1093,(R Z4668 u106 106),Z7839,Z1093⟩,⟨Z1984,Z5728,Z1984,Z1984⟩,⟨(R u63 Z2814 63),Z6532,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z529 15),Z3816,(R Z7264 u82 82),(R u15 Z529 15)⟩,⟨(R u26 Z1297 26),Z4812,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2189,Z5867,Z2189,Z2189⟩,⟨Z3018,(R Z6679 u116 116),Z3018,Z3018⟩⟩,⟨⟨Z705,Z4048,(R Z7575 u116 116),Z705⟩,⟨Z1500,Z5135,Z1500,Z1500⟩,⟨(R u102 Z2376 102),(R Z6102 u82 82),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3200,Z6847,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3352,(R Z7104 u116 116),(R u65 Z116 65)⟩,⟨(R u20 Z978 20),Z4482,Z7732,(R u20 Z978 20)⟩,⟨Z1808,Z5414,Z1808,Z1808⟩,⟨(R u113 Z2632 113),Z6276,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3686,(R Z7194 u82 82),(R u79 Z334 79)⟩,⟨Z1174,Z4704,Z1174,Z1174⟩,⟨Z2039,Z5749,Z2039,Z2039⟩,⟨Z2871,Z6567,Z2871,Z2871⟩⟩,⟨⟨(R u76 Z601 76),Z3874,(R Z7286 u82 82),(R u76 Z601 76)⟩,⟨Z1341,Z4856,Z1341,Z1341⟩,⟨Z2241,Z5968,Z2241,Z2241⟩,⟨Z3071,Z6711,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z726 15),Z4172,Z7629,(R u15 Z726 15)⟩,⟨(R u26 Z1518 26),(R Z5175 u106 106),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6148,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3221,(R Z6907 u82 82),Z3221,Z3221⟩⟩⟩,⟨⟨⟨Z194,Z3458,Z7127,Z194⟩,⟨Z1032,(R Z4528 u106 106),Z7762,Z1032⟩,⟨(R Z1893 u38 38),Z5503,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2727 113),Z6420,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z375,Z3725,(R Z7225 u82 82),Z375⟩,⟨(R u24 (R u20 Z1193 20) 24),Z4732,(R u24 (R u20 Z1193 20) 24),(R u24 (R u20 Z1193 20) 24)⟩,⟨Z2121,Z5830,Z2121,Z2121⟩,⟨(R u49 Z2930 49),Z6600,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u76 Z617 76),Z3951,Z7349,(R u76 Z617 76)⟩,⟨(R u26 Z1395 26),Z4889,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u100 (R u76 Z2286 76) 100),(R Z6018 u116 116),(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,⟨Z3110,(R Z6745 u116 116),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z751 79),(R Z4288 u106 106),Z7651,(R u79 Z751 79)⟩,⟨(R Z1551 u90 90),(R Z5320 u106 106),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨Z2503,(R Z6174 u82 82),Z2503,Z2503⟩,⟨(R u63 Z3247 63),Z6941,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3252 127),(R Z6975 u104 104),(R u1 Z4 1)⟩,⟨Z758,Z4300,Z7666,Z758⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5326,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2515 49),(R Z6186 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3517,Z7133,(R u65 Z221 65)⟩,⟨Z1053,Z4544,(R Z7767 u116 116),Z1053⟩,⟨(R u102 Z1901 102),Z5605,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2739 113),(R Z6438 u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3733,(R Z7230 u82 82),(R (R Z402 u88 88) u104 104)⟩,⟨(R u24 Z1198 24),(R Z4761 u106 106),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R Z2131 u106 106),Z5835,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2947 113),Z6612,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z630 15),Z3986,(R Z7359 u116 116),(R u15 Z630 15)⟩,⟨(R u20 Z1403 20),Z4895,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2301,Z6027,Z2301,Z2301⟩,⟨(R Z3121 u116 116),(R Z6752 u82 82),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u63 Z3268 63),(R Z7038 u82 82),(R u65 Z30 65)⟩,⟨(R u79 Z794 79),Z4352,Z7691,(R u79 Z794 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5368,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2536 113),(R Z6211 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R Z271 u38 38),Z3596,Z7163,(R Z271 u38 38)⟩,⟨Z1082,Z4644,(R Z7822 u104 104),Z1082⟩,⟨(R (R u102 Z1971 102) u104 104),(R Z5688 u106 106),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u102 Z2789 102),Z6492,(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R u65 Z452 65),Z3767,(R Z7246 u82 82),(R u65 Z452 65)⟩,⟨(R Z1285 u90 90),Z4797,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2149,Z5854,Z2149,Z2149⟩,⟨(R u26 Z2981 26),Z6655,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨Z690,Z4026,Z7440,Z690⟩,⟨Z1478,Z5083,Z1478,Z1478⟩,⟨Z2351,(R Z6076 u104 104),Z2351,Z2351⟩,⟨(R u127 Z3166 127),Z6792,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3316,Z7062,(R u65 Z65 65)⟩,⟨(R Z965 u84 84),Z4448,Z7718,(R Z965 u84 84)⟩,⟨Z1765,(R Z5402 u106 106),Z1765,Z1765⟩,⟨(R u113 Z2572 113),(R Z6231 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R u102 Z292 102),Z3645,(R Z7182 u82 82),(R u102 Z292 102)⟩,⟨Z1122,Z4678,(R Z7846 u116 116),Z1122⟩,⟨Z2003,(R Z5735 u106 106),Z2003,Z2003⟩,⟨(R u127 Z2840 127),(R Z6544 u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z3847,(R (R Z7274 u82 82) u104 104),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u26 Z1302 26),Z4836,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2210,Z5911,Z2210,Z2210⟩,⟨(R u63 Z3037 63),Z6688,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z713,Z4140,Z7584,Z713⟩,⟨(R u26 Z1506 26),Z5145,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u102 Z2388 102),Z6112,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3209,(R Z6878 u116 116),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3378,(R Z7111 u104 104),(R u65 Z128 65)⟩,⟨(R u24 (R u20 Z983 20) 24),Z4492,Z7744,(R u24 (R u20 Z983 20) 24)⟩,⟨(R u100 Z1859 100),Z5440,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u20 Z2654 20),Z6290,(R u20 Z2654 20),(R u20 Z2654 20)⟩⟩,⟨⟨(R u79 Z344 79),Z3694,(R (R Z7199 u82 82) u116 116),(R u79 Z344 79)⟩,⟨Z1181,Z4714,Z1181,Z1181⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z5819 u106 106),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z2880,Z6580,Z2880,Z2880⟩⟩,⟨⟨(R u76 Z606 76),Z3880,(R Z7292 u82 82),(R u76 Z606 76)⟩,⟨Z1366,Z4878,Z1366,Z1366⟩,⟨Z2254,Z5992,Z2254,Z2254⟩,⟨Z3088,Z6718,Z3088,Z3088⟩⟩,⟨⟨(R u15 Z738 15),Z4186,Z7635,(R u15 Z738 15)⟩,⟨Z1530,Z5180,Z1530,Z1530⟩,⟨Z2468,(R Z6158 u116 116),Z2468,Z2468⟩,⟨Z3226,(R Z6912 u82 82),Z3226,Z3226⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u127 Z3256 127),(R Z6985 u104 104),(R u1 Z12 1)⟩,⟨(R u15 Z766 15),Z4308,(R Z7672 u104 104),(R u15 Z766 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5348,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2524 49),(R Z6192 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3563,Z7144,(R u65 Z232 65)⟩,⟨Z1069,(R Z4621 u106 106),Z7783,Z1069⟩,⟨Z1917,(R Z5635 u106 106),Z1917,Z1917⟩,⟨Z2753,Z6444,Z2753,Z2753⟩⟩,⟨⟨Z406,Z3741,(R Z7234 u82 82),Z406⟩,⟨(R u24 Z1202 24),Z4766,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2137,(R Z5840 u106 106),Z2137,Z2137⟩,⟨(R u113 Z2956 113),(R Z6620 u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z647 79),Z3998,(R (R Z7380 u104 104) u116 116),(R u79 Z647 79)⟩,⟨(R u20 Z1412 20),Z4899,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2317,(R Z6036 u82 82),Z2317,Z2317⟩,⟨(R u63 Z3127 63),(R Z6759 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u63 Z3272 63),(R Z7043 u82 82),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4362,Z7696,(R u113 (R u65 Z853 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5372,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2540 113),(R Z6216 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨Z276,Z3616,Z7169,Z276⟩,⟨Z1086,(R Z4652 u106 106),(R Z7826 u104 104),Z1086⟩,⟨(R u102 Z1975 102),Z5693,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2794,Z6504,Z2794,Z2794⟩⟩,⟨⟨(R u26 Z476 26),Z3793,(R Z7252 u82 82),(R u26 Z476 26)⟩,⟨(R u26 Z1290 26),Z4802,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2153,Z5858,Z2153,Z2153⟩,⟨Z3002,(R Z6664 u116 116),Z3002,Z3002⟩⟩,⟨⟨Z694,Z4034,Z7485,Z694⟩,⟨Z1482,Z5087,Z1482,Z1482⟩,⟨Z2358,Z6084,Z2358,Z2358⟩,⟨Z3186,Z6828,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3320,Z7080,(R Z87 u82 82)⟩,⟨(R u24 (R u20 Z971 20) 24),Z4460,Z7723,(R u24 (R u20 Z971 20) 24)⟩,⟨(R Z1788 u36 36),Z5406,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2594,Z6246,Z2594,Z2594⟩⟩,⟨⟨(R u15 Z308 15),Z3661,(R Z7186 u82 82),(R u15 Z308 15)⟩,⟨(R Z1127 u82 82),Z4688,(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨Z2022,Z5739,Z2022,Z2022⟩,⟨(R u127 Z2849 127),Z6552,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z555 79),Z3860,(R Z7278 u82 82),(R u79 Z555 79)⟩,⟨(R u26 Z1306 26),Z4846,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2217,Z5955,Z2217,Z2217⟩,⟨(R u127 Z3051 127),Z6696,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z717,Z4148,Z7601,Z717⟩,⟨Z1510,Z5166,Z1510,Z1510⟩,⟨(R Z2397 u106 106),Z6128,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3213,Z6899,Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3415,(R Z7115 u116 116),(R (R Z163 u12 12) u36 36)⟩,⟨(R u24 (R u20 Z987 20) 24),Z4502,(R Z7753 u104 104),(R u24 (R u20 Z987 20) 24)⟩,⟨(R (R u100 Z1868 100) u116 116),(R Z5457 u106 106),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨Z2700,Z6348,Z2700,Z2700⟩⟩,⟨⟨Z360,Z3701,(R Z7216 u82 82),Z360⟩,⟨(R u24 Z1186 24),Z4721,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2084,Z5823,Z2084,Z2084⟩,⟨(R (R Z2909 u88 88) u104 104),Z6588,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u76 Z610 76),Z3884,Z7321,(R u76 Z610 76)⟩,⟨Z1382,Z4882,Z1382,Z1382⟩,⟨(R (R Z2267 u12 12) u36 36),Z6000,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨Z3094,Z6730,Z3094,Z3094⟩⟩,⟨⟨(R u79 Z744 79),Z4262,(R Z7640 u116 116),(R u79 Z744 79)⟩,⟨Z1540,Z5188,Z1540,Z1540⟩,⟨Z2475,Z6164,Z2475,Z2475⟩,⟨(R u63 Z3232 63),(R Z6916 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z3260 127),(R Z7028 u116 116),(R u65 Z21 65)⟩,⟨(R u79 Z786 79),Z4320,Z7677,(R u79 Z786 79)⟩,⟨Z1644,Z5352,Z1644,Z1644⟩,⟨(R u113 Z2528 113),(R Z6199 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3574,(R Z7154 u104 104),(R u65 Z239 65)⟩,⟨Z1074,Z4628,(R Z7794 u116 116),Z1074⟩,⟨(R u102 Z1957 102),Z5643,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z2774 u38 38),Z6460,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u65 Z434 65),Z3758,(R Z7238 u82 82),(R u65 Z434 65)⟩,⟨(R u26 Z1239 26),Z4787,(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨Z2141,(R Z5845 u106 106),Z2141,Z2141⟩,⟨Z2966,Z6628,Z2966,Z2966⟩⟩,⟨⟨(R u79 Z658 79),Z4005,Z7391,(R u79 Z658 79)⟩,⟨(R u76 Z1439 76),Z4903,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2327,Z6059,Z2327,Z2327⟩,⟨(R u127 Z3151 127),(R Z6763 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u127 Z3293 127),(R Z7047 u82 82),(R u1 Z40 1)⟩,⟨Z917,Z4422,(R Z7709 u116 116),Z917⟩,⟨Z1712,Z5393,Z1712,Z1712⟩,⟨(R u49 Z2544 49),(R (R Z6221 u82 82) u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u102 Z283 102),Z3632,(R Z7173 u82 82),(R u102 Z283 102)⟩,⟨(R u24 Z1090 24),(R Z4660 u106 106),Z7833,(R u24 Z1090 24)⟩,⟨Z1980,Z5706,Z1980,Z1980⟩,⟨(R u102 Z2799 102),(R Z6524 u116 116),(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u76 Z496 76),Z3810,(R Z7256 u82 82),(R u76 Z496 76)⟩,⟨(R u26 Z1294 26),Z4809,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2157,Z5864,Z2157,Z2157⟩,⟨(R (R Z3015 u90 90) u106 106),Z6672,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨Z702,Z4042,(R Z7571 u104 104),Z702⟩,⟨Z1496,Z5101,Z1496,Z1496⟩,⟨Z2367,Z6095,Z2367,Z2367⟩,⟨Z3197,Z6837,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3325,Z7098,(R u1 Z102 1)⟩,⟨(R u24 (R u20 Z975 20) 24),Z4468,Z7729,(R u24 (R u20 Z975 20) 24)⟩,⟨(R u100 Z1798 100),Z5411,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u49 Z2598 49),(R Z6268 u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3670,(R Z7191 u82 82),(R u15 Z320 15)⟩,⟨Z1167,Z4696,Z1167,Z1167⟩,⟨(R Z2028 u104 104),Z5745,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2859,(R Z6560 u116 116),Z2859,Z2859⟩⟩,⟨⟨(R u76 Z594 76),Z3866,(R Z7283 u82 82),(R u76 Z594 76)⟩,⟨(R u26 Z1310 26),Z4853,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2237,(R Z5962 u82 82),Z2237,Z2237⟩,⟨(R u127 Z3062 127),(R Z6704 u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z721,Z4166,(R Z7617 u104 104),Z721⟩,⟨Z1515,(R Z5172 u106 106),Z1515,Z1515⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6139,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3218,(R Z6904 u82 82),Z3218,Z3218⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3452,Z7123,(R u100 Z180 100)⟩,⟨Z1023,Z4512,Z7758,Z1023⟩,⟨Z1886,(R Z5489 u106 106),Z1886,Z1886⟩,⟨(R u49 Z2707 49),Z6408,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z371,Z3718,(R Z7222 u82 82),Z371⟩,⟨(R u24 Z1190 24),Z4726,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2104,Z5827,Z2104,Z2104⟩,⟨(R u49 Z2920 49),Z6596,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u76 Z614 76),Z3915,(R Z7340 u116 116),(R u76 Z614 76)⟩,⟨Z1392,(R Z4886 u106 106),Z1392,Z1392⟩,⟨(R u100 (R u76 Z2277 76) 100),Z6012,(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,⟨Z3101,Z6736,Z3101,Z3101⟩⟩,⟨⟨(R u79 Z748 79),Z4272,Z7647,(R u79 Z748 79)⟩,⟨(R Z1547 u90 90),Z5314,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2479,(R Z6170 u82 82),Z2479,Z2479⟩,⟨(R u63 Z3238 63),Z6930,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3264,(R Z7034 u116 116),(R u65 Z25 65)⟩,⟨(R u79 (R u76 Z790 76) 79),Z4340,Z7684,(R u79 (R u76 Z790 76) 79)⟩,⟨Z1655,Z5361,Z1655,Z1655⟩,⟨(R u113 Z2532 113),(R Z6204 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨Z258,Z3589,Z7158,Z258⟩,⟨(R u24 Z1078 24),Z4636,Z7807,(R u24 Z1078 24)⟩,⟨(R u102 Z1967 102),Z5660,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R Z2779 u38 38),Z6476,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u65 Z446 65),Z3762,(R Z7242 u82 82),(R u65 Z446 65)⟩,⟨Z1277,Z4793,Z1277,Z1277⟩,⟨Z2145,(R Z5849 u106 106),Z2145,Z2145⟩,⟨Z2977,(R (R Z6643 u104 104) u116 116),Z2977,Z2977⟩⟩,⟨⟨Z671,Z4018,(R Z7396 u116 116),Z671⟩,⟨Z1468,Z5077,Z1468,Z1468⟩,⟨Z2345,Z6067,Z2345,Z2345⟩,⟨(R u127 Z3162 127),Z6775,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u127 Z3297 127),(R Z7051 u82 82),(R u1 Z44 1)⟩,⟨Z960,Z4438,(R Z7714 u104 104),Z960⟩,⟨(R Z1736 u36 36),(R Z5398 u106 106),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2548 49),(R Z6226 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u102 Z288 102),Z3639,(R Z7178 u82 82),(R u102 Z288 102)⟩,⟨Z1095,(R Z4670 u106 106),(R Z7841 u116 116),Z1095⟩,⟨Z1989,Z5729,Z1989,Z1989⟩,⟨(R u63 Z2815 63),Z6535,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z530 15),Z3817,(R (R Z7269 u82 82) u116 116),(R u15 Z530 15)⟩,⟨(R u26 Z1298 26),Z4827,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2191,Z5869,Z2191,Z2191⟩,⟨(R u63 Z3019 63),(R Z6680 u116 116),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z707,Z4126,Z7576,Z707⟩,⟨(R u26 Z1501 26),Z5137,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨Z2377,(R Z6103 u82 82),Z2377,Z2377⟩,⟨Z3201,(R (R Z6866 u104 104) u116 116),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3353,Z7105,(R u65 Z117 65)⟩,⟨(R u20 Z979 20),Z4484,Z7736,(R u20 Z979 20)⟩,⟨Z1817,Z5415,Z1817,Z1817⟩,⟨(R u113 Z2633 113),Z6280,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3689,(R (R Z7195 u82 82) u104 104),(R u79 Z335 79)⟩,⟨(R Z1176 u88 88),Z4706,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2040,Z5750,Z2040,Z2040⟩,⟨(R u24 Z2872 24),Z6568,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u76 Z602 76),Z3875,(R (R Z7287 u82 82) u116 116),(R u76 Z602 76)⟩,⟨Z1343,Z4857,Z1343,Z1343⟩,⟨Z2242,Z5980,Z2242,Z2242⟩,⟨Z3079,Z6712,Z3079,Z3079⟩⟩,⟨⟨(R u15 Z727 15),Z4176,(R Z7630 u116 116),(R u15 Z727 15)⟩,⟨(R u26 Z1519 26),(R Z5176 u106 106),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6151,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3222,(R Z6908 u82 82),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3460,Z7128,(R u1 Z200 1)⟩,⟨Z1046,Z4532,(R Z7763 u116 116),Z1046⟩,⟨(R Z1894 u38 38),Z5506,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2731 113),(R Z6424 u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z380,Z3726,(R Z7226 u82 82),Z380⟩,⟨(R u24 (R u20 Z1194 20) 24),Z4752,(R u24 (R u20 Z1194 20) 24),(R u24 (R u20 Z1194 20) 24)⟩,⟨Z2122,Z5831,Z2122,Z2122⟩,⟨(R u49 Z2932 49),(R Z6604 u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z618,Z3955,(R Z7350 u116 116),Z618⟩,⟨(R u26 (R u20 Z1396 20) 26),Z4890,(R u26 (R u20 Z1396 20) 26),(R u26 (R u20 Z1396 20) 26)⟩,⟨(R u76 Z2287 76),(R Z6019 u116 116),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3113,Z6747,Z3113,Z3113⟩⟩,⟨⟨(R u79 Z753 79),Z4292,(R Z7657 u116 116),(R u79 Z753 79)⟩,⟨(R Z1552 u90 90),Z5321,(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R Z2504 u104 104),(R Z6175 u82 82),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3248 127),Z6944,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u127 Z3253 127),Z6977,(R u1 Z6 1)⟩,⟨(R u15 Z760 15),Z4302,(R Z7669 u104 104),(R u15 Z760 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5340,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2517 49),(R Z6188 u82 82),(R u49 Z2517 49),(R u49 Z2517 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3524,(R Z7134 u116 116),(R u65 Z225 65)⟩,⟨Z1057,Z4548,Z7768,Z1057⟩,⟨(R u102 Z1905 102),Z5630,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2744 113),(R Z6439 u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3735,(R (R Z7231 u82 82) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u24 (R u20 Z1199 20) 24),Z4763,(R u24 (R u20 Z1199 20) 24),(R u24 (R u20 Z1199 20) 24)⟩,⟨(R Z2133 u106 106),Z5836,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2952 113),Z6615,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z634 15),Z3988,Z7361,(R u15 Z634 15)⟩,⟨(R u26 (R u20 Z1405 20) 26),Z4896,(R u26 (R u20 Z1405 20) 26),(R u26 (R u20 Z1405 20) 26)⟩,⟨Z2302,Z6028,Z2302,Z2302⟩,⟨(R Z3122 u116 116),(R Z6753 u82 82),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u63 Z3269 63),(R Z7040 u82 82),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4356,Z7692,(R u49 (R u1 Z827 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5369,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2537 113),(R Z6212 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R Z272 u38 38),Z3613,(R Z7164 u116 116),(R Z272 u38 38)⟩,⟨Z1083,Z4646,(R Z7823 u104 104),Z1083⟩,⟨(R (R u102 Z1972 102) u104 104),(R Z5689 u106 106),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨Z2790,Z6496,Z2790,Z2790⟩⟩,⟨⟨Z455,Z3769,(R Z7247 u82 82),Z455⟩,⟨(R Z1286 u90 90),Z4798,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2150,Z5855,Z2150,Z2150⟩,⟨(R u26 Z2984 26),Z6656,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨Z691,Z4028,(R Z7441 u116 116),Z691⟩,⟨Z1479,Z5084,Z1479,Z1479⟩,⟨Z2352,Z6079,Z2352,Z2352⟩,⟨Z3175,(R Z6815 u116 116),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3317,Z7063,(R u65 Z66 65)⟩,⟨(R Z966 u84 84),Z4452,Z7719,(R Z966 u84 84)⟩,⟨Z1782,Z5403,Z1782,Z1782⟩,⟨(R u113 Z2573 113),(R Z6232 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u102 Z293 102),Z3647,(R Z7183 u82 82),(R u102 Z293 102)⟩,⟨(R (R Z1123 u82 82) u88 88),Z4680,(R Z7847 u116 116),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2015,(R Z5736 u106 106),Z2015,Z2015⟩,⟨(R u127 Z2841 127),Z6547,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z3854,(R (R (R Z7275 u82 82) u104 104) u116 116),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u26 Z1303 26),Z4838,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2211,Z5922,Z2211,Z2211⟩,⟨(R u127 Z3045 127),(R Z6691 u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z714,Z4142,(R Z7585 u116 116),Z714⟩,⟨(R u26 Z1507 26),Z5146,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u102 Z2389 102),Z6120,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3210,(R Z6881 u116 116),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3380,Z7112,(R u65 Z129 65)⟩,⟨(R u20 Z984 20),Z4494,Z7747,(R u20 Z984 20)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),(R Z5447 u106 106),(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩,⟨(R u20 Z2656 20),Z6292,(R u20 Z2656 20),(R u20 Z2656 20)⟩⟩,⟨⟨(R u79 Z346 79),Z3696,(R Z7200 u82 82),(R u79 Z346 79)⟩,⟨(R u24 (R u20 Z1183 20) 24),Z4716,(R u24 (R u20 Z1183 20) 24),(R u24 (R u20 Z1183 20) 24)⟩,⟨(R Z2055 u36 36),(R Z5820 u106 106),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R (R Z2906 u104 104) u116 116),Z6583,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u76 Z607 76),Z3881,Z7296,(R u76 Z607 76)⟩,⟨Z1369,Z4879,Z1369,Z1369⟩,⟨(R Z2263 u36 36),Z5995,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨Z3091,Z6720,Z3091,Z3091⟩⟩,⟨⟨(R u15 Z741 15),Z4188,(R Z7636 u104 104),(R u15 Z741 15)⟩,⟨Z1534,Z5183,Z1534,Z1534⟩,⟨Z2469,(R Z6159 u116 116),Z2469,Z2469⟩,⟨Z3227,(R Z6913 u82 82),Z3227,Z3227⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 Z3257 127),(R Z6989 u116 116),(R u1 Z18 1)⟩,⟨(R u15 Z767 15),Z4310,Z7673,(R u15 Z767 15)⟩,⟨Z1606,Z5349,Z1606,Z1606⟩,⟨(R u113 Z2525 113),(R Z6194 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3564,Z7146,(R u65 Z233 65)⟩,⟨Z1070,(R Z4622 u106 106),Z7786,Z1070⟩,⟨Z1923,(R Z5637 u106 106),Z1923,Z1923⟩,⟨Z2764,Z6448,Z2764,Z2764⟩⟩,⟨⟨(R u1 Z414 1),Z3745,(R (R Z7235 u82 82) u116 116),(R u1 Z414 1)⟩,⟨Z1235,Z4767,Z1235,Z1235⟩,⟨Z2138,(R Z5842 u106 106),Z2138,Z2138⟩,⟨(R u113 Z2958 113),Z6623,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z648 79),Z4000,(R Z7385 u116 116),(R u79 Z648 79)⟩,⟨(R u76 Z1426 76),Z4900,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2318,Z6040,Z2318,Z2318⟩,⟨(R u63 Z3128 63),(R Z6760 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u63 Z3274 63),(R Z7044 u82 82),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4364,(R Z7702 u116 116),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5390 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2541,(R Z6218 u82 82),Z2541,Z2541⟩⟩,⟨⟨(R u102 Z277 102),Z3618,(R Z7170 u116 116),(R u102 Z277 102)⟩,⟨(R u24 Z1087 24),(R Z4654 u106 106),(R Z7829 u104 104),(R u24 Z1087 24)⟩,⟨(R (R u102 Z1976 102) u104 104),Z5694,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u102 Z2795 102),(R Z6508 u104 104),(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R u26 Z478 26),Z3794,(R Z7253 u82 82),(R u26 Z478 26)⟩,⟨(R u26 Z1291 26),Z4805,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2154,Z5859,Z2154,Z2154⟩,⟨(R Z3012 u106 106),Z6667,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z695,Z4036,Z7488,Z695⟩,⟨Z1491,Z5091,Z1491,Z1491⟩,⟨Z2360,Z6087,Z2360,Z2360⟩,⟨Z3194,(R Z6832 u104 104),Z3194,Z3194⟩⟩⟩,⟨⟨⟨Z88,Z3322,Z7081,Z88⟩,⟨(R u20 Z972 20),Z4462,(R Z7724 u116 116),(R u20 Z972 20)⟩,⟨(R Z1789 u36 36),Z5408,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2595 49),Z6248,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3663,(R Z7187 u82 82),(R u15 Z309 15)⟩,⟨(R (R Z1128 u82 82) u88 88),Z4690,(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨(R Z2024 u104 104),Z5740,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2850 127),Z6555,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z556 79),Z3861,(R Z7279 u82 82),(R u79 Z556 79)⟩,⟨(R u26 Z1307 26),Z4847,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2229,Z5956,Z2229,Z2229⟩,⟨(R u127 Z3056 127),Z6699,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z718,Z4160,Z7604,Z718⟩,⟨(R u26 Z1511 26),Z5167,(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨Z2401,Z6131,Z2401,Z2401⟩,⟨Z3214,Z6900,Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3417,Z7117,(R u100 Z174 100)⟩,⟨(R u24 (R u20 Z988 20) 24),Z4504,Z7754,(R u24 (R u20 Z988 20) 24)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),Z5461,(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,⟨(R u49 Z2701 49),Z6404,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u24 Z365 24),Z3703,(R Z7218 u82 82),(R u24 Z365 24)⟩,⟨(R u24 (R u20 Z1187 20) 24),Z4722,(R u24 (R u20 Z1187 20) 24),(R u24 (R u20 Z1187 20) 24)⟩,⟨Z2089,Z5824,Z2089,Z2089⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),(R Z6591 u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u76 Z611 76),Z3885,(R Z7329 u116 116),(R u76 Z611 76)⟩,⟨Z1388,(R Z4883 u106 106),Z1388,Z1388⟩,⟨(R u100 Z2273 100),(R Z6004 u104 104),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3095,(R Z6731 u82 82),Z3095,Z3095⟩⟩,⟨⟨(R u79 Z745 79),Z4264,Z7641,(R u79 Z745 79)⟩,⟨Z1541,Z5189,Z1541,Z1541⟩,⟨Z2476,Z6167,Z2476,Z2476⟩,⟨(R u63 Z3233 63),Z6917,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 Z3261 127),Z7030,(R u65 Z22 65)⟩,⟨(R u79 Z787 79),Z4322,Z7678,(R u79 Z787 79)⟩,⟨Z1645,(R Z5356 u106 106),Z1645,Z1645⟩,⟨(R u113 Z2529 113),(R Z6200 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨Z244,Z3575,(R (R Z7155 u104 104) u116 116),Z244⟩,⟨Z1075,Z4630,(R Z7802 u104 104),Z1075⟩,⟨(R u102 Z1958 102),Z5650,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R Z2776 u38 38),Z6464,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u65 Z437 65),Z3759,(R Z7239 u82 82),(R u65 Z437 65)⟩,⟨Z1261,Z4788,Z1261,Z1261⟩,⟨Z2142,(R Z5846 u106 106),Z2142,Z2142⟩,⟨Z2968,(R Z6632 u104 104),Z2968,Z2968⟩⟩,⟨⟨(R u79 Z659 79),Z4006,(R Z7392 u116 116),(R u79 Z659 79)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5073,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2342,Z6060,Z2342,Z2342⟩,⟨(R u127 Z3152 127),Z6767,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u127 Z3294 127),(R Z7048 u82 82),(R u1 Z41 1)⟩,⟨(R u20 Z922 20),Z4424,Z7710,(R u20 Z922 20)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5394,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u49 Z2545 49),(R (R Z6222 u82 82) u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨Z284,Z3633,(R Z7175 u82 82),Z284⟩,⟨(R u24 Z1091 24),(R Z4662 u106 106),Z7836,(R u24 Z1091 24)⟩,⟨Z1981,(R Z5725 u106 106),Z1981,Z1981⟩,⟨Z2801,Z6527,Z2801,Z2801⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z3811,(R (R Z7258 u82 82) u104 104),(R (R Z510 u90 90) u106 106)⟩,⟨(R u26 Z1295 26),Z4810,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2158,Z5865,Z2158,Z2158⟩,⟨(R (R Z3016 u90 90) u106 106),Z6675,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨Z703,Z4044,Z7572,Z703⟩,⟨Z1497,Z5127,Z1497,Z1497⟩,⟨(R Z2369 u38 38),Z6099,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3198,Z6838,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3327,(R Z7100 u104 104),(R u1 Z104 1)⟩,⟨(R u24 (R u20 Z976 20) 24),Z4470,(R Z7730 u116 116),(R u24 (R u20 Z976 20) 24)⟩,⟨(R u100 Z1799 100),Z5412,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2608 49),Z6272,(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3680,(R Z7192 u82 82),(R u79 Z328 79)⟩,⟨Z1168,Z4698,Z1168,Z1168⟩,⟨Z2029,Z5746,Z2029,Z2029⟩,⟨Z2860,Z6563,Z2860,Z2860⟩⟩,⟨⟨(R u76 Z599 76),Z3868,(R (R Z7284 u82 82) u116 116),(R u76 Z599 76)⟩,⟨(R u26 Z1311 26),Z4854,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2238,(R Z5964 u82 82),Z2238,Z2238⟩,⟨(R u127 Z3063 127),(R Z6707 u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z722,Z4168,Z7626,Z722⟩,⟨Z1516,(R Z5173 u106 106),Z1516,Z1516⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6140,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3219,(R Z6905 u82 82),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z3454,Z7124,(R u100 (R u76 Z182 76) 100)⟩,⟨Z1025,Z4524,Z7759,Z1025⟩,⟨Z1891,(R Z5491 u106 106),Z1891,Z1891⟩,⟨(R u49 Z2717 49),Z6412,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u24 Z372 24),Z3719,(R Z7223 u82 82),(R u24 Z372 24)⟩,⟨(R u24 Z1191 24),Z4728,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2107,Z5828,Z2107,Z2107⟩,⟨(R u49 Z2921 49),Z6597,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u76 Z615 76),Z3926,Z7342,(R u76 Z615 76)⟩,⟨Z1393,(R Z4887 u106 106),Z1393,Z1393⟩,⟨(R u76 Z2278 76),Z6015,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3107,Z6738,Z3107,Z3107⟩⟩,⟨⟨(R u79 Z749 79),Z4282,Z7648,(R u79 Z749 79)⟩,⟨(R Z1548 u90 90),Z5315,(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R Z2501 u104 104),(R Z6171 u82 82),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u63 Z3239 63),Z6934,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u63 Z3265 63),(R Z7035 u116 116),(R u65 Z27 65)⟩,⟨(R u79 (R u76 Z791 76) 79),(R Z4342 u106 106),(R Z7685 u116 116),(R u79 (R u76 Z791 76) 79)⟩,⟨(R Z1656 u88 88),Z5362,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2533 113),(R (R Z6207 u82 82) u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨Z261,Z3591,Z7159,Z261⟩,⟨(R u24 Z1079 24),Z4637,Z7811,(R u24 Z1079 24)⟩,⟨(R u102 Z1968 102),Z5661,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2781,Z6480,Z2781,Z2781⟩⟩,⟨⟨(R u65 Z447 65),Z3763,(R Z7243 u82 82),(R u65 Z447 65)⟩,⟨Z1280,Z4794,Z1280,Z1280⟩,⟨Z2146,(R Z5850 u106 106),Z2146,Z2146⟩,⟨(R u26 Z2978 26),(R (R Z6644 u104 104) u116 116),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨Z676,Z4020,Z7397,Z676⟩,⟨Z1469,Z5080,Z1469,Z1469⟩,⟨Z2347,Z6068,Z2347,Z2347⟩,⟨(R u127 Z3163 127),(R Z6776 u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u127 Z3298 127),(R Z7052 u82 82),(R u1 Z45 1)⟩,⟨Z961,Z4440,(R (R Z7715 u104 104) u116 116),Z961⟩,⟨(R Z1737 u38 38),(R Z5399 u106 106),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2549 49),(R Z6227 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u102 Z289 102),Z3641,(R Z7179 u82 82),(R u102 Z289 102)⟩,⟨Z1110,(R Z4672 u106 106),Z7842,Z1110⟩,⟨Z1998,Z5730,Z1998,Z1998⟩,⟨(R u63 Z2826 63),Z6536,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z531 15),Z3823,(R Z7271 u82 82),(R u15 Z531 15)⟩,⟨(R u26 Z1299 26),(R Z4831 u106 106),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2203,Z5870,Z2203,Z2203⟩,⟨(R u63 Z3023 63),Z6683,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z708,Z4128,Z7577,Z708⟩,⟨Z1503,Z5140,Z1503,Z1503⟩,⟨(R u102 Z2382 102),(R Z6104 u82 82),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3202,(R Z6867 u104 104),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3359,Z7106,(R u65 Z118 65)⟩,⟨(R u20 Z980 20),(R Z4486 u106 106),Z7737,(R u20 Z980 20)⟩,⟨(R u100 Z1846 100),Z5416,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u113 Z2634 113),(R Z6282 u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3690,(R Z7196 u82 82),(R u79 Z340 79)⟩,⟨(R Z1177 u88 88),Z4708,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2050,Z5751,Z2050,Z2050⟩,⟨(R u24 Z2874 24),Z6571,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R u76 Z603 76),Z3876,(R Z7289 u82 82),(R u76 Z603 76)⟩,⟨Z1362,Z4858,Z1362,Z1362⟩,⟨Z2243,Z5987,Z2243,Z2243⟩,⟨Z3085,Z6713,Z3085,Z3085⟩⟩,⟨⟨(R u15 Z730 15),Z4178,(R Z7631 u116 116),(R u15 Z730 15)⟩,⟨Z1520,(R Z5177 u106 106),Z1520,Z1520⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6152,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3223,(R Z6909 u82 82),Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3463,(R Z7130 u104 104),(R u1 Z201 1)⟩,⟨Z1048,Z4536,Z7764,Z1048⟩,⟨(R Z1896 u38 38),Z5507,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2732 113),Z6428,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z390,Z3727,(R Z7227 u82 82),Z390⟩,⟨(R u24 (R u20 Z1195 20) 24),Z4753,(R u24 (R u20 Z1195 20) 24),(R u24 (R u20 Z1195 20) 24)⟩,⟨Z2125,Z5832,Z2125,Z2125⟩,⟨(R u113 Z2940 113),Z6607,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z619 15),Z3958,Z7352,(R u15 Z619 15)⟩,⟨(R u26 Z1398 26),Z4891,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u100 (R u76 Z2288 76) 100),(R Z6020 u116 116),(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,⟨(R Z3118 u116 116),(R Z6748 u82 82),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u79 Z754 79),Z4294,Z7659,(R u79 Z754 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5323,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2505 u104 104),(R Z6176 u82 82),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u127 Z3249 127),Z6945,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u127 Z3254 127),(R Z6979 u116 116),(R u1 Z7 1)⟩,⟨(R u15 Z761 15),Z4304,(R (R Z7670 u104 104) u116 116),(R u15 Z761 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5341,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2518 49),(R Z6190 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3525,Z7136,(R u65 Z226 65)⟩,⟨Z1058,Z4550,(R Z7781 u104 104),Z1058⟩,⟨(R u102 Z1906 102),(R Z5633 u106 106),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2745 113),(R Z6440 u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3737,(R Z7232 u82 82),(R (R Z404 u88 88) u104 104)⟩,⟨(R u24 (R u20 Z1200 20) 24),Z4764,(R u24 (R u20 Z1200 20) 24),(R u24 (R u20 Z1200 20) 24)⟩,⟨(R Z2134 u106 106),(R Z5838 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2953 113),Z6616,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z645 79),Z3990,(R Z7367 u116 116),(R u79 Z645 79)⟩,⟨(R u26 Z1407 26),Z4897,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2312,(R Z6034 u82 82),Z2312,Z2312⟩,⟨(R Z3123 u116 116),(R Z6754 u82 82),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u63 Z3270 63),(R Z7041 u82 82),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4358,Z7693,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5370,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2538 113),(R Z6214 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R Z273 u38 38),Z3614,Z7166,(R Z273 u38 38)⟩,⟨Z1084,Z4648,(R (R Z7824 u104 104) u116 116),Z1084⟩,⟨(R (R u102 Z1973 102) u104 104),(R Z5690 u106 106),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u102 Z2791 102),Z6500,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨Z459,Z3773,(R (R Z7250 u82 82) u104 104),Z459⟩,⟨Z1287,Z4800,Z1287,Z1287⟩,⟨Z2151,Z5856,Z2151,Z2151⟩,⟨Z2986,Z6660,Z2986,Z2986⟩⟩,⟨⟨Z692,Z4030,Z7475,Z692⟩,⟨Z1480,Z5085,Z1480,Z1480⟩,⟨Z2354,Z6080,Z2354,Z2354⟩,⟨Z3177,Z6817,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3318,(R Z7065 u116 116),(R u65 Z68 65)⟩,⟨(R Z967 u84 84),Z4456,(R Z7720 u116 116),(R Z967 u84 84)⟩,⟨(R Z1786 u36 36),Z5404,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2575 113),Z6242,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨Z294,Z3649,(R Z7184 u82 82),Z294⟩,⟨(R (R Z1124 u82 82) u88 88),Z4682,(R Z7850 u116 116),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2016,(R Z5737 u106 106),Z2016,Z2016⟩,⟨(R u127 Z2846 127),Z6548,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z550 79),Z3858,(R (R Z7276 u82 82) u104 104),(R u79 Z550 79)⟩,⟨(R u26 Z1304 26),(R Z4842 u106 106),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2212,(R Z5942 u116 116),Z2212,Z2212⟩,⟨(R u127 Z3049 127),(R Z6692 u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z715,Z4144,Z7586,Z715⟩,⟨Z1508,Z5147,Z1508,Z1508⟩,⟨Z2390,Z6124,Z2390,Z2390⟩,⟨Z3211,(R Z6882 u116 116),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3395,Z7113,(R u65 Z130 65)⟩,⟨(R u20 Z985 20),Z4496,(R Z7748 u104 104),(R u20 Z985 20)⟩,⟨(R (R u100 Z1866 100) u104 104),Z5451,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u20 Z2665 20),Z6320,(R u20 Z2665 20),(R u20 Z2665 20)⟩⟩,⟨⟨Z349,Z3697,(R Z7201 u82 82),Z349⟩,⟨(R u24 Z1184 24),Z4718,(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨(R (R Z2056 u36 36) u38 38),(R Z5821 u106 106),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R (R Z2907 u88 88) u116 116),Z6584,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R u76 Z608 76),Z3882,(R Z7304 u116 116),(R u76 Z608 76)⟩,⟨Z1375,Z4880,Z1375,Z1375⟩,⟨(R (R Z2264 u12 12) u36 36),Z5996,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨Z3092,Z6726,Z3092,Z3092⟩⟩,⟨⟨(R u79 Z742 79),Z4254,Z7637,(R u79 Z742 79)⟩,⟨Z1535,Z5186,Z1535,Z1535⟩,⟨Z2471,(R Z6160 u116 116),Z2471,Z2471⟩,⟨Z3228,(R (R Z6914 u82 82) u116 116),Z3228,Z3228⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z3258 127),Z7026,(R u65 Z19 65)⟩,⟨(R u15 Z768 15),Z4312,Z7674,(R u15 Z768 15)⟩,⟨(R u24 Z1617 24),Z5350,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2526 113),(R Z6195 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3566,Z7151,(R u65 Z237 65)⟩,⟨Z1071,(R Z4624 u106 106),Z7790,Z1071⟩,⟨(R u102 Z1955 102),Z5638,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2766,Z6452,Z2766,Z2766⟩⟩,⟨⟨(R u1 Z415 1),Z3746,(R Z7236 u82 82),(R u1 Z415 1)⟩,⟨(R u26 Z1236 26),Z4784,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2139,(R Z5843 u106 106),Z2139,Z2139⟩,⟨Z2961,Z6624,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z656 79),Z4002,Z7387,(R u79 Z656 79)⟩,⟨Z1427,Z4901,Z1427,Z1427⟩,⟨Z2319,Z6052,Z2319,Z2319⟩,⟨(R u63 Z3136 63),(R (R Z6761 u82 82) u116 116),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u127 Z3291 127),(R Z7045 u82 82),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4366,Z7703,(R u113 (R u65 Z857 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5391,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2542 49),(R Z6219 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨Z281,Z3619,(R Z7171 u116 116),Z281⟩,⟨(R u24 Z1088 24),(R Z4656 u106 106),(R (R Z7831 u104 104) u116 116),(R u24 Z1088 24)⟩,⟨Z1977,Z5698,Z1977,Z1977⟩,⟨(R u102 Z2796 102),Z6512,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R Z481 u12 12),Z3795,(R (R Z7254 u82 82) u116 116),(R Z481 u12 12)⟩,⟨(R u26 Z1292 26),(R Z4806 u106 106),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2155,Z5860,Z2155,Z2155⟩,⟨(R Z3013 u90 90),Z6668,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z696,Z4038,Z7567,Z696⟩,⟨Z1494,Z5099,Z1494,Z1494⟩,⟨Z2361,(R Z6091 u116 116),Z2361,Z2361⟩,⟨Z3195,Z6835,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3323,Z7095,(R u1 Z91 1)⟩,⟨(R u20 Z973 20),Z4464,Z7726,(R u20 Z973 20)⟩,⟨(R u100 Z1796 100),Z5409,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u49 Z2596 49),Z6256,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u15 Z315 15),Z3665,(R Z7189 u82 82),(R u15 Z315 15)⟩,⟨Z1129,Z4692,Z1129,Z1129⟩,⟨(R Z2025 u104 104),Z5743,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2852 127),Z6556,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z557 79),Z3863,(R (R Z7280 u82 82) u116 116),(R u79 Z557 79)⟩,⟨(R u26 Z1308 26),Z4851,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2230,Z5959,Z2230,Z2230⟩,⟨(R u127 Z3057 127),Z6700,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z719,(R Z4162 u106 106),Z7608,Z719⟩,⟨(R u26 Z1512 26),Z5168,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6132,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3215,(R Z6901 u82 82),Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z3420,Z7118,(R u100 (R u76 Z176 76) 100)⟩,⟨(R u24 (R u20 Z989 20) 24),Z4508,Z7755,(R u24 (R u20 Z989 20) 24)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),Z5463,(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,⟨(R u49 Z2705 49),Z6406,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨Z366,Z3710,(R Z7219 u82 82),Z366⟩,⟨(R u24 (R u20 Z1188 20) 24),Z4723,(R u24 (R u20 Z1188 20) 24),(R u24 (R u20 Z1188 20) 24)⟩,⟨Z2095,Z5825,Z2095,Z2095⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),(R Z6592 u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u76 Z612 76),Z3886,Z7331,(R u76 Z612 76)⟩,⟨Z1389,(R Z4884 u106 106),Z1389,Z1389⟩,⟨(R u76 Z2275 76),Z6008,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3096,Z6732,Z3096,Z3096⟩⟩,⟨⟨(R u79 Z746 79),Z4266,Z7642,(R u79 Z746 79)⟩,⟨Z1542,Z5190,Z1542,Z1542⟩,⟨Z2477,Z6168,Z2477,Z2477⟩,⟨(R u63 Z3235 63),Z6921,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u127 Z3262 127),(R Z7031 u116 116),(R u65 Z23 65)⟩,⟨(R u79 Z788 79),Z4326,(R Z7679 u116 116),(R u79 Z788 79)⟩,⟨(R Z1653 u88 88),Z5359,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2530 113),(R Z6202 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨Z247,Z3578,(R Z7156 u104 104),Z247⟩,⟨Z1076,Z4632,Z7803,Z1076⟩,⟨(R u102 Z1959 102),Z5655,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R Z2777 u38 38),(R Z6468 u104 104),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u65 Z440 65),Z3760,(R Z7240 u82 82),(R u65 Z440 65)⟩,⟨Z1273,Z4791,Z1273,Z1273⟩,⟨Z2143,(R Z5847 u106 106),Z2143,Z2143⟩,⟨(R u26 Z2969 26),(R Z6636 u104 104),(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨(R u79 Z660 79),Z4007,Z7394,(R u79 Z660 79)⟩,⟨Z1447,Z5075,Z1447,Z1447⟩,⟨Z2343,Z6063,Z2343,Z2343⟩,⟨(R u127 Z3153 127),Z6768,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u127 Z3295 127),(R Z7049 u82 82),(R u1 Z42 1)⟩,⟨(R u20 Z925 20),Z4426,Z7711,(R u20 Z925 20)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5395,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u49 Z2546 49),(R (R Z6223 u82 82) u116 116),(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u102 Z286 102),Z3635,(R Z7176 u82 82),(R u102 Z286 102)⟩,⟨(R u24 Z1092 24),(R Z4664 u106 106),(R Z7837 u116 116),(R u24 Z1092 24)⟩,⟨Z1983,Z5727,Z1983,Z1983⟩,⟨Z2806,Z6528,Z2806,Z2806⟩⟩,⟨⟨Z512,Z3813,(R (R Z7262 u82 82) u116 116),Z512⟩,⟨(R u26 Z1296 26),Z4811,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2159,Z5866,Z2159,Z2159⟩,⟨(R (R Z3017 u90 90) u106 106),Z6676,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨Z704,Z4046,Z7573,Z704⟩,⟨Z1499,(R Z5131 u106 106),Z1499,Z1499⟩,⟨(R Z2370 u38 38),Z6100,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3199,Z6842,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3351,Z7102,(R u65 Z115 65)⟩,⟨(R u24 (R u20 Z977 20) 24),Z4472,(R Z7731 u116 116),(R u24 (R u20 Z977 20) 24)⟩,⟨(R u100 Z1800 100),Z5413,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u49 Z2610 49),Z6275,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3684,(R Z7193 u82 82),(R u79 Z331 79)⟩,⟨Z1171,Z4700,Z1171,Z1171⟩,⟨Z2038,Z5747,Z2038,Z2038⟩,⟨(R u24 Z2866 24),Z6564,(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R u76 Z600 76),Z3873,(R Z7285 u82 82),(R u76 Z600 76)⟩,⟨(R u26 Z1314 26),Z4855,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2240,Z5966,Z2240,Z2240⟩,⟨Z3068,(R Z6708 u116 116),Z3068,Z3068⟩⟩,⟨⟨Z723,Z4170,(R Z7627 u116 116),Z723⟩,⟨(R u26 Z1517 26),(R Z5174 u106 106),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6144 u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3220,(R Z6906 u82 82),Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z3456,(R Z7125 u116 116),(R u100 (R u76 Z185 76) 100)⟩,⟨Z1031,(R Z4526 u106 106),(R Z7760 u116 116),Z1031⟩,⟨(R Z1892 u38 38),Z5499,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2719 49),Z6416,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u24 Z373 24),Z3722,(R (R Z7224 u82 82) u116 116),(R u24 Z373 24)⟩,⟨(R u24 Z1192 24),Z4730,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2108,Z5829,Z2108,Z2108⟩,⟨(R u49 Z2927 49),Z6599,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u76 Z616 76),(R Z3946 u106 106),(R Z7346 u104 104),(R u76 Z616 76)⟩,⟨Z1394,(R Z4888 u106 106),Z1394,Z1394⟩,⟨(R u100 Z2285 100),Z6016,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3109,Z6742,Z3109,Z3109⟩⟩,⟨⟨(R u79 Z750 79),(R Z4286 u106 106),(R Z7649 u116 116),(R u79 Z750 79)⟩,⟨(R Z1549 u90 90),Z5316,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R Z2502 u104 104),(R Z6172 u82 82),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u63 Z3242 63),(R Z6939 u104 104),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u63 Z3266 63),Z7036,(R u65 Z28 65)⟩,⟨(R u79 Z792 79),(R Z4344 u106 106),(R Z7686 u116 116),(R u79 Z792 79)⟩,⟨(R Z1657 u88 88),Z5365,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2534 113),(R (R Z6208 u82 82) u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3593,(R Z7160 u116 116),(R Z269 u38 38)⟩,⟨(R u24 Z1080 24),Z4638,Z7814,(R u24 Z1080 24)⟩,⟨(R u102 Z1969 102),Z5662,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u102 Z2782 102),(R Z6484 u116 116),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u65 Z449 65),Z3764,(R Z7244 u82 82),(R u65 Z449 65)⟩,⟨(R Z1282 u90 90),Z4795,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2147,(R Z5851 u106 106),Z2147,Z2147⟩,⟨Z2979,(R Z6648 u104 104),Z2979,Z2979⟩⟩,⟨⟨Z688,(R Z4022 u106 106),Z7411,Z688⟩,⟨Z1470,(R Z5081 u106 106),Z1470,Z1470⟩,⟨Z2348,Z6071,Z2348,Z2348⟩,⟨(R u127 Z3164 127),Z6777,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u127 Z3299 127),Z7057,(R u65 Z62 65)⟩,⟨Z962,(R Z4442 u106 106),(R Z7716 u104 104),Z962⟩,⟨(R u102 (R u100 Z1750 100) 102),(R Z5400 u106 106),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u49 Z2550 49),(R Z6228 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨Z290,Z3642,(R Z7180 u82 82),Z290⟩,⟨Z1111,Z4674,(R Z7843 u116 116),Z1111⟩,⟨Z2001,(R Z5733 u106 106),Z2001,Z2001⟩,⟨(R u127 Z2834 127),Z6539,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z3829,(R (R Z7272 u82 82) u104 104),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u26 Z1300 26),Z4832,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2204,Z5872,Z2204,Z2204⟩,⟨(R u63 Z3024 63),Z6684,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z710,Z4130,(R Z7581 u104 104),Z710⟩,⟨Z1504,(R Z5141 u106 106),Z1504,Z1504⟩,⟨(R u102 Z2383 102),Z6106,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3203,Z6873,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3372,Z7107,(R u65 Z126 65)⟩,⟨(R u24 (R u20 Z981 20) 24),(R Z4488 u106 106),Z7740,(R u24 (R u20 Z981 20) 24)⟩,⟨(R u100 Z1848 100),Z5417,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2635 113),(R Z6283 u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3691,(R Z7197 u82 82),(R u79 Z341 79)⟩,⟨(R Z1179 u88 88),Z4710,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z5817 u106 106),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u24 Z2875 24),Z6572,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u76 Z604 76),Z3878,(R (R Z7290 u82 82) u116 116),(R u76 Z604 76)⟩,⟨Z1363,(R Z4876 u106 106),Z1363,Z1363⟩,⟨Z2245,Z5988,Z2245,Z2245⟩,⟨Z3086,(R Z6714 u82 82),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z731 15),Z4180,Z7632,(R u15 Z731 15)⟩,⟨Z1528,Z5178,Z1528,Z1528⟩,⟨Z2454,Z6155,Z2454,Z2454⟩,⟨Z3224,(R (R Z6910 u82 82) u104 104),Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3465,Z7131,(R u1 Z212 1)⟩,⟨Z1051,Z4540,Z7765,Z1051⟩,⟨(R u102 Z1899 102),Z5600,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2733 113),Z6432,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R Z400 u88 88),Z3729,(R Z7228 u82 82),(R Z400 u88 88)⟩,⟨(R u24 Z1196 24),Z4757,(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2128,Z5833,Z2128,Z2128⟩,⟨(R u113 Z2943 113),Z6608,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z621 15),Z3978,Z7356,(R u15 Z621 15)⟩,⟨(R u20 Z1399 20),Z4892,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2295,Z6023,Z2295,Z2295⟩,⟨(R Z3119 u116 116),(R Z6749 u82 82),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u79 Z755 79),Z4296,Z7662,(R u79 Z755 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5324,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2510 49),(R Z6182 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3250 127),Z6971,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36919 ok36919)
