import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1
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
private def s37417 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162407) (lf 1044912086612508684) (lf 90117)) (node (lf 88859811120682653817520134) (lf 8264898028930557345808) (lf 7305793462074738245692) (lf 88859811120682653817520134)) (node (lf 1035945575395639430) (lf 9298276005921082507318) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136905372803301) (lf 1099000917779185732) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10403029131) (lf 3359063) (lf 111056043720724) (lf 10403029131)) (node (lf 11611234445) (lf 7084306414808068325404) (lf 9002956972751445442630) (lf 11611234445)) (node (lf 62128917192783) (lf 860280996443275272) (lf 62128917192783) (lf 62128917192783)) (node (lf 111830139851395719213236274) (lf 1044956072647655516) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 14161207443) (lf 3506559) (lf 801734197529428010) (lf 14161207443)) (node (lf 134153036562610) (lf 8264916056523206393896) (lf 134153036562610) (lf 134153036562610)) (node (lf 1843417) (lf 107764957872148) (lf 1843417) (lf 1843417)) (node (lf 136905775456441) (lf 801715507710803976) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 846764701413228684) (lf 1135001672419213347) (lf 8560172053591711318066) (lf 846764701413228684)) (node (lf 35738221912093) (lf 8855274919476792344620) (lf 35738221912093) (lf 35738221912093)) (node (lf 1153045214564941984) (lf 97863783407666) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2105535) (lf 7305658327697637818380) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1597587) (lf 3359031) (lf 93463857414164) (lf 1597587)) (node (lf 7046766631) (lf 6862972500923845558288) (lf 909830486070214716) (lf 7046766631)) (node (lf 5973254153) (lf 8265105220901695832128) (lf 5973254153) (lf 5973254153)) (node (lf 16040943819) (lf 108864469827654) (lf 16040943819) (lf 16040943819))) (node (node (lf 95117487743115) (lf 3473761) (lf 1098997064119549972) (lf 95117487743115)) (node (lf 1071961176664227982) (lf 8855211860285916020764) (lf 9002956974950468698186) (lf 1071961176664227982)) (node (lf 16309248211) (lf 972882532000006152) (lf 16309248211) (lf 16309248211)) (node (lf 1675405039932162148) (lf 6272523563778688778248) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 1499287) (lf 1008913528579162128) (lf 7453331375972059414570) (lf 1499287)) (node (lf 9076653868811560468630) (lf 8855256902879259574312) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029675210) (lf 860285396503117862) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8389615707) (lf 7748479262460251439112) (lf 8389615707) (lf 8389615707))) (node (node (lf 1564833) (lf 1008913531129298998) (lf 945853785531105330) (lf 1564833)) (node (lf 106115557073053) (lf 8855401020266358947884) (lf 106115557073053) (lf 106115557073053)) (node (lf 1925351) (lf 990893079467360312) (lf 1925351) (lf 1925351)) (node (lf 8658067521) (lf 7231952416195958210572) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 2617319431) (lf 3547567) (lf 882806686598234132) (lf 2617319431)) (node (lf 15637749897) (lf 9297996761853464100880) (lf 9003002003250161090620) (lf 15637749897)) (node (lf 15772278987) (lf 9150593980134220103758) (lf 15772278987) (lf 15772278987)) (node (lf 7584211047) (lf 122609640030288) (lf 7584211047) (lf 7584211047))) (node (node (lf 3154255887) (lf 3260781) (lf 828753596270444582) (lf 3154255887)) (node (lf 7583834157) (lf 9150422815860589019164) (lf 120953527566416) (lf 7583834157)) (node (lf 16443449541) (lf 860280996711710732) (lf 16443449541) (lf 16443449541)) (node (lf 2072821) (lf 846751500763037704) (lf 2072821) (lf 2072821))) (node (node (lf 118759605141654) (lf 783718697226534947) (lf 891806191956049962) (lf 118759605141654)) (node (lf 12953526441) (lf 8043744278822639026216) (lf 12953526441) (lf 12953526441)) (node (lf 1810651) (lf 1044957720237375526) (lf 1810651) (lf 1810651)) (node (lf 68727732019293) (lf 8117459179931387346952) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 4362346513) (lf 1117005970372755534) (lf 8560136028093227171896) (lf 4362346513)) (node (lf 1581121) (lf 9297996778346138517550) (lf 1581121) (lf 1581121)) (node (lf 1908965) (lf 990896933999181884) (lf 1908965) (lf 1908965)) (node (lf 17248821441) (lf 7305793435686459179020) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 9740061023700435124228) (lf 3260747) (lf 1044938474622779412) (lf 9740061023700435124228)) (node (lf 837765199746654346) (lf 8855401004873196158992) (lf 1098986069003206724) (lf 837765199746654346)) (node (lf 1695823) (lf 9298167939321234718810) (lf 1695823) (lf 1695823)) (node (lf 7584211053) (lf 990907373118521426) (lf 7584211053) (lf 7584211053))) (node (node (lf 44531361882121) (lf 3408249) (lf 882796793678037030) (lf 44531361882121)) (node (lf 16308986035) (lf 8265123215508996046876) (lf 16308986035) (lf 16308986035)) (node (lf 8191327264458147414166) (lf 1044940126306500620) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577781975) (lf 9002758780282980319240) (lf 16577781975) (lf 16577781975))) (node (node (lf 14698373275) (lf 1116985074618228776) (lf 9003056036550084984874) (lf 14698373275)) (node (lf 94905178124557991190806554) (lf 7084333445201925619756) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 778319) (lf 1044957720505810986) (lf 778319) (lf 778319)) (node (lf 9445872513900345000124) (lf 9002983960264349253640) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1417385) (lf 6346382602065745772560) (lf 972878680488017976) (lf 1417385)) (node (lf 1663171) (lf 9150666020136072118318) (lf 1663171) (lf 1663171)) (node (lf 16577781927) (lf 122608700489796) (lf 16577781927) (lf 16577781927)) (node (lf 3260685) (lf 9002920912068589207564) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 90119) (lf 3195179) (lf 828753594659684372) (lf 90119)) (node (lf 127005875314855) (lf 6420241635954756255760) (lf 882808888305942588) (lf 127005875314855)) (node (lf 7047012421) (lf 9298023806540972556346) (lf 7047012421) (lf 7047012421)) (node (lf 1117024664621465828) (lf 108864469598278) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 13624270987) (lf 3359067) (lf 1098989367538040852) (lf 13624270987)) (node (lf 1433647) (lf 8264898035527627112476) (lf 990900776921169990) (lf 1433647)) (node (lf 6510223377) (lf 846751500964691976) (lf 6510223377) (lf 6510223377)) (node (lf 16443662515) (lf 1098999263142862940) (lf 16443662515) (lf 16443662515))) (node (node (lf 945853788618670227) (lf 878294295977984016) (lf 9002812842170206535722) (lf 945853788618670227)) (node (lf 65424767508531) (lf 6715398561528040243240) (lf 65424767508531) (lf 65424767508531)) (node (lf 51133398278219) (lf 6375997460) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905641238745) (lf 7305739390291907379208) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 990895282651873420) (lf 878304193596047406) (lf 891810590002561074) (lf 990895282651873420)) (node (lf 11658900736126696652828) (lf 7896071249239915102252) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 942181) (lf 860290895269298232) (lf 942181) (lf 942181)) (node (lf 2056383) (lf 6936741460621285212172) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1409359877) (lf 3359035) (lf 1098971775351734292) (lf 1409359877)) (node (lf 3825541129) (lf 8043564121643404345360) (lf 1044938474622943292) (lf 3825541129)) (node (lf 7047094281) (lf 9298140903429819285568) (lf 7047094281) (lf 7047094281)) (node (lf 15772246187) (lf 1099000917913403462) (lf 15772246187) (lf 15772246187))) (node (node (lf 11610988683) (lf 3162467) (lf 1099005860212703252) (lf 11610988683)) (node (lf 3154485265) (lf 7084333436405832597532) (lf 1044946171472969802) (lf 3154485265)) (node (lf 120410953375891) (lf 1004423672310235144) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712114419) (lf 7305541231908302716936) (lf 16712114419) (lf 16712114419))) (node (node (lf 12282159239) (lf 878294296783290396) (lf 8117414162626811232298) (lf 12282159239)) (node (lf 66524279136297) (lf 8855274917277769089064) (lf 66524279136297) (lf 66524279136297)) (node (lf 9224371956382669815962) (lf 860290894061338662) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599019) (lf 846751503984590856) (lf 16980599019) (lf 16980599019))) (node (node (lf 1564827) (lf 878307492936286266) (lf 8560280139982768406578) (lf 1564827)) (node (lf 16980091037) (lf 9298140892434703007788) (lf 16980091037) (lf 16980091037)) (node (lf 1925315) (lf 122607895412792) (lf 1925315) (lf 1925315)) (node (lf 8657969249) (lf 8117396131735627300876) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 10134560903) (lf 3260741) (lf 945857082320945172) (lf 10134560903)) (node (lf 32438747504683) (lf 8265006115321614434320) (lf 7453376426261984362564) (lf 32438747504683)) (node (lf 129207314800843) (lf 9298276019115222040654) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449731119) (lf 120952655151184) (lf 7449731119) (lf 7449731119))) (node (node (lf 9731956871) (lf 3457393) (lf 828753598149492774) (lf 9731956871)) (node (lf 7583637521) (lf 8043645193033766928412) (lf 134148204101712) (lf 7583637521)) (node (lf 134154915823812) (lf 882810539720867852) (lf 134154915823812) (lf 134154915823812)) (node (lf 8121147495) (lf 945830694041583624) (lf 8121147495) (lf 8121147495))) (node (node (lf 1269787) (lf 878304193193394216) (lf 972870983906623530) (lf 1269787)) (node (lf 16711622825) (lf 9298122875837170237480) (lf 16711622825) (lf 16711622825)) (node (lf 14832853149) (lf 1099000915765919782) (lf 14832853149) (lf 14832853149)) (node (lf 68727329366077) (lf 909801898767892488) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10805813393) (lf 1117010368419266646) (lf 882806687403638840) (lf 10805813393)) (node (lf 869299194305118368) (lf 8265006131814288850990) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1892455) (lf 122608163848252) (lf 1892455) (lf 1892455)) (node (lf 3195139) (lf 882782500026875916) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9731907717) (lf 3440975) (lf 909834881834975252) (lf 9731907717)) (node (lf 1053944579064422538) (lf 8855419019271705673744) (lf 1044942872938086468) (lf 1053944579064422538)) (node (lf 100949364644900102929465358) (lf 9298240000213807661152) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584161873) (lf 115455969452114) (lf 7584161873) (lf 7584161873))) (node (node (lf 79724190736521) (lf 3506553) (lf 945847186716491814) (lf 79724190736521)) (node (lf 133602945163411) (lf 8855446047466539712540) (lf 133602945163411) (lf 133602945163411)) (node (lf 1777753) (lf 1098983321835044876) (lf 1777753) (lf 1777753)) (node (lf 2039929) (lf 7305676339897124077576) (lf 2039929) (lf 2039929))) (node (node (lf 51131384569883) (lf 878301994438541356) (lf 8560118010396182773810) (lf 51131384569883)) (node (lf 7010609527555859234970) (lf 8264925065921484406828) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1827023) (lf 1099000916034355242) (lf 1827023) (lf 1827023)) (node (lf 1056879) (lf 9003056017858387312648) (lf 1056879) (lf 1056879))) (node (node (lf 1876141) (lf 8043483056850111528976) (lf 1098979471933440056) (lf 1876141)) (node (lf 1876165) (lf 9297996782744185028662) (lf 1876165) (lf 1876165)) (node (lf 66528037642343) (lf 972885278027612228) (lf 66528037642343) (lf 66528037642343)) (node (lf 3178773) (lf 1044912086343876620) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1138821) (lf 3326251) (lf 1044926379994693652) (lf 1138821)) (node (lf 819750800968704134) (lf 7600833256674315042832) (lf 7969885255928744820796) (lf 819750800968704134)) (node (lf 5436399625) (lf 9298167921729048674362) (lf 5436399625) (lf 5436399625)) (node (lf 1117024664621465768) (lf 1004418178912763974) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 7453250302387237781643) (lf 3195229) (lf 127550328799252) (lf 7453250302387237781643)) (node (lf 7449468967) (lf 6420241642551826022428) (lf 1098987168515063878) (lf 7449468967)) (node (lf 1728595) (lf 882780300131205128) (lf 1728595) (lf 1728595)) (node (lf 16309182643) (lf 127550597431391) (lf 16309182643) (lf 16309182643))) (node (node (lf 151734014066692) (lf 878297594512916496) (lf 828755795293700138) (lf 151734014066692)) (node (lf 93696104730989123407855638) (lf 8264925063722461151272) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608357357961242) (lf 127550328922132) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 136904835801273) (lf 8117396129536604045320) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 778273) (lf 927848737299611694) (lf 9002920932959310135346) (lf 778273)) (node (lf 139101174472891) (lf 9150449846254446313516) (lf 139101174472891) (lf 139101174472891)) (node (lf 843843) (lf 1004411580903374904) (lf 843843) (lf 843843)) (node (lf 1958111) (lf 9002776796880513089548) (lf 1958111) (lf 1958111)))) (node (node (node (lf 4630683653) (lf 3309885) (lf 909824986230177812) (lf 4630683653)) (node (lf 12416524455) (lf 9297942718657935556624) (lf 8117513251714218213436) (lf 12416524455)) (node (lf 12101532535098593296392) (lf 9150666030031676768320) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 68727060930605) (lf 972888576562495562) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10537279629) (lf 3309923) (lf 6789203551122010554406) (lf 10537279629)) (node (lf 7583686697) (lf 7084369465202851627036) (lf 1044950569250865232) (lf 7583686697)) (node (lf 14832836819) (lf 74774039224328) (lf 14832836819) (lf 14832836819)) (node (lf 2007283) (lf 8117197971152999383048) (lf 2007283) (lf 2007283))) (node (node (lf 14563860617) (lf 878307490923020316) (lf 7305793452179133595690) (lf 14563860617)) (node (lf 1515703) (lf 7896071247040891846696) (lf 1515703) (lf 1515703)) (node (lf 68725718605853) (lf 1004411579695415334) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846315707) (lf 882780299124572168) (lf 16846315707) (lf 16846315707))) (node (node (lf 1826967) (lf 963877535526600768) (lf 9003056040948131495986) (lf 1826967)) (node (lf 532543) (lf 9150666019036560490540) (lf 532543) (lf 532543)) (node (lf 7315726437) (lf 1004410481660166204) (lf 7315726437) (lf 7315726437)) (node (lf 17249050865) (lf 7231970430594467725324) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 13355835527) (lf 3211591) (lf 101162317971476) (lf 13355835527)) (node (lf 102816082665643) (lf 7896134284241535614992) (lf 891820485607211076) (lf 102816082665643)) (node (lf 13624713357) (lf 9298140915524447191126) (lf 13624713357) (lf 13624713357)) (node (lf 16175194287) (lf 127558314950736) (lf 16175194287) (lf 16175194287))) (node (node (lf 13892706443) (lf 3178869) (lf 846767994779959334) (lf 13892706443)) (node (lf 1466419) (lf 9298023790048298139676) (lf 1044953868054364248) (lf 1466419)) (node (lf 48934106587207) (lf 1004411577950584844) (lf 48934106587207) (lf 48934106587207)) (node (lf 7986798647) (lf 1098953083653881864) (lf 7986798647) (lf 7986798647))) (node (node (lf 10537361555) (lf 927848736896958504) (lf 1098971775352045610) (lf 10537361555)) (node (lf 16711688377) (lf 8855446054063609479208) (lf 16711688377) (lf 16711688377)) (node (lf 15101304989) (lf 891817740988891178) (lf 15101304989) (lf 15101304989)) (node (lf 114852675792889672658419772) (lf 990866690986868744) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1581217) (lf 1117012567442522202) (lf 7969885253729721565240) (lf 1581217)) (node (lf 1153027620231119008) (lf 8265069182209072152622) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 6912794663) (lf 891820484734795844) (lf 6912794663) (lf 6912794663)) (node (lf 3318163) (lf 7748524300655548481548) (lf 3318163) (lf 3318163)))) (node (node (node (lf 756683911430455428) (lf 3260753) (lf 107759387836436) (lf 756683911430455428)) (node (lf 7315234859) (lf 9298167898639304491024) (lf 909835983628353606) (lf 7315234859)) (node (lf 1071978770998051014) (lf 107764958093380) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16175186152) (lf 990910671653404760) (lf 16175186152) (lf 16175186152))) (node (node (lf 87970662170764) (lf 3375485) (lf 91266713518118) (lf 87970662170764)) (node (lf 1515699) (lf 9298239962830412316700) (lf 1515699) (lf 1515699)) (node (lf 8120967257) (lf 122606686879764) (lf 8120967257) (lf 8120967257)) (node (lf 66528305946681) (lf 765686710691774472) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 51131384569877) (lf 927848737165393964) (lf 7305757427780161077298) (lf 51131384569877)) (node (lf 9224227823600260169882) (lf 7084369473998944649260) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 106389051217826615441096736) (lf 1004411580500721714) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 1007711) (lf 846753699786293260) (lf 1007711) (lf 1007711))) (node (node (lf 30239724216359) (lf 9297861653864642740240) (lf 972878681830260792) (lf 30239724216359)) (node (lf 56630687948871) (lf 8265069186607118663734) (lf 56630687948871) (lf 56630687948871)) (node (lf 8121098345) (lf 1044942878508122180) (lf 8121098345) (lf 8121098345)) (node (lf 3293461) (lf 945832894810177548) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1204359) (lf 3227955) (lf 828755793682972692) (lf 1204359)) (node (lf 1035927981531652230) (lf 8855211853688846254096) (lf 9002902924058358759484) (lf 1035927981531652230)) (node (lf 5973352517) (lf 8265069192104676802624) (lf 5973352517) (lf 5973352517)) (node (lf 8255283307) (lf 1004423676470984774) (lf 8255283307) (lf 8255283307))) (node (node (lf 9887652990688889487364) (lf 3318163) (lf 1098993765584617492) (lf 9887652990688889487364)) (node (lf 131403384938639) (lf 7600833263271384809500) (lf 1044946171204337738) (lf 131403384938639)) (node (lf 12470512453668770955282) (lf 909832137216704520) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 68727597867109) (lf 134153237332076) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 5838659603) (lf 878307490117713936) (lf 828755797172748330) (lf 5838659603)) (node (lf 7010591510958326464662) (lf 6863008542915004121128) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510733373595) (lf 134153237331988) (lf 121510733373595) (lf 121510733373595)) (node (lf 9187586568371679461560) (lf 7231970428395444469768) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 86441664369572614215221262) (lf 1080971124630487086) (lf 1044932977064804402) (lf 86441664369572614215221262)) (node (lf 103916399599773) (lf 8855364991469339918380) (lf 103916399599773) (lf 103916399599773)) (node (lf 1892581) (lf 945860937456959544) (lf 1892581) (lf 1892581)) (node (lf 2105473) (lf 7748434228663000907788) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1155205) (lf 3408193) (lf 990889780730806292) (lf 1155205)) (node (lf 128105521160359) (lf 8855256889685120040976) (lf 972880880853516348) (lf 128105521160359)) (node (lf 12175256455500754599946) (lf 8855401038958056620110) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13429788193594314407980) (lf 122609103372362) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 11610988677) (lf 3309929) (lf 9002812839971183280166) (lf 11610988677)) (node (lf 4362444841) (lf 9297978754052024352796) (lf 1044953867785797712) (lf 4362444841)) (node (lf 16443482323) (lf 105012755857420) (lf 16443482323) (lf 16443482323)) (node (lf 16712114405) (lf 747672307484491784) (lf 16712114405) (lf 16712114405))) (node (node (lf 14564139169) (lf 1080971123422527516) (lf 9002893906963499352106) (lf 14564139169)) (node (lf 136902151184567) (lf 9298023796645367906344) (lf 136902151184567) (lf 136902151184567)) (node (lf 1567320846287716380) (lf 972868785353195558) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 9298289549712696230074) (lf 882780301003620360) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1318945) (lf 1116999922857476160) (lf 7453331383668640809016) (lf 1318945)) (node (lf 1581247) (lf 7084369475098456277038) (lf 1581247) (lf 1581247)) (node (lf 7315693637) (lf 103360469008444) (lf 7315693637) (lf 7315693637)) (node (lf 17249018081) (lf 7969840193544191967244) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 7305658333200028598407) (lf 3490121) (lf 909830483788398612) (lf 7305658333200028598407)) (node (lf 129205167038635) (lf 9150512881256066826256) (lf 972885277557784644) (lf 129205167038635)) (node (lf 13557596300) (lf 9150666042126304673878) (lf 13557596300) (lf 13557596300)) (node (lf 16040911023) (lf 134148203995216) (lf 16040911023) (lf 16040911023))) (node (node (lf 7600842263877932630150) (lf 3309941) (lf 9002857875967457067046) (lf 7600842263877932630150)) (node (lf 12550856883) (lf 8043744272225569259548) (lf 9003056064037875679324) (lf 12550856883)) (node (lf 119311441748167) (lf 945860934504169484) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712130775) (lf 7231871349203642138632) (lf 16712130775) (lf 16712130775))) (node (node (lf 12550627475) (lf 1080956277062172707) (lf 9002983978956046925866) (lf 12550627475)) (node (lf 67623924949035) (lf 9298239969427482083368) (lf 67623924949035) (lf 67623924949035)) (node (lf 1826911) (lf 945860936517435434) (lf 1826911) (lf 1826911)) (node (lf 139105067049149) (lf 7969939270536971042824) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 15101075617) (lf 1117024662070427760) (lf 9002902921859335503928) (lf 15101075617)) (node (lf 614467) (lf 9150548926545760272430) (lf 614467) (lf 614467)) (node (lf 15638257831) (lf 1004413780731969604) (lf 15638257831) (lf 15638257831)) (node (lf 3227913) (lf 891789699281633292) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2885787659) (lf 3227987) (lf 990900775847247892) (lf 2885787659)) (node (lf 7315365933) (lf 6346436651858344083484) (lf 1044943972181082182) (lf 7315365933)) (node (lf 8781650092016033906830) (lf 122604673466376) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1990771) (lf 118760074477656) (lf 1990771) (lf 1990771))) (node (node (lf 3422724115) (lf 3359103) (lf 8560280133385698639910) (lf 3422724115)) (node (lf 2007219) (lf 6862963506918730334248) (lf 2007219) (lf 2007219)) (node (lf 136904298930391) (lf 105015708942356) (lf 136904298930391) (lf 136904298930391)) (node (lf 113643749955258445950812216) (lf 7748434226463977652232) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 85837127663781805736280076) (lf 1080958476085461027) (lf 7969840214434912895026) (lf 85837127663781805736280076)) (node (lf 68723839311931) (lf 8855256905078282829868) (lf 68723839311931) (lf 68723839311931)) (node (lf 141302345474265) (lf 1004418177570586674) (lf 141302345474265) (lf 141302345474265)) (node (lf 2105595) (lf 972854491231715340) (lf 2105595) (lf 2105595))) (node (node (lf 56628003266567) (lf 6862945479326081286160) (lf 9003002001051137835064) (lf 56628003266567)) (node (lf 127007486173319) (lf 8265123229802647207990) (lf 127007486173319) (lf 127007486173319)) (node (lf 108807751488355205487820840) (lf 107759388057668) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3522845) (lf 9002983962463372509196) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 155653) (lf 3211559) (lf 9003056020057410568204) (lf 155653)) (node (lf 100617059377319) (lf 8855193839290336739344) (lf 882808886426894396) (lf 100617059377319)) (node (lf 8486466157489704943750) (lf 8265006138411358617658) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132506789388457) (lf 909835989198389318) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 11476770955) (lf 3424599) (lf 945866977925742612) (lf 11476770955)) (node (lf 103915460059277) (lf 7600815248872875294748) (lf 8560262136579375169606) (lf 103915460059277)) (node (lf 53331750412305) (lf 860285394489851912) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577896691) (lf 1044957723861254236) (lf 16577896691) (lf 16577896691))) (node (node (lf 12013756563) (lf 3539327) (lf 7748434245155675324458) (lf 12013756563)) (node (lf 1499191) (lf 8855211866882985787432) (lf 1499191) (lf 1499191)) (node (lf 2040025) (lf 122608700391444) (lf 2040025) (lf 2040025)) (node (lf 141303956283625) (lf 9002812823478508863496) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 990879889489084556) (lf 1135001672419401772) (lf 9002893911361545863218) (lf 990879889489084556)) (node (lf 68723839311917) (lf 9150422824656682041388) (lf 68723839311917) (lf 68723839311917)) (node (lf 1153045214564909216) (lf 122607492759602) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 2056439) (lf 747674509326467084) (lf 2056439) (lf 2056439)))) (node (node (node (lf 873778601320824964) (lf 3424567) (lf 945849385739436052) (lf 873778601320824964)) (node (lf 31338833174537) (lf 7084333429808762830864) (lf 945859281344397372) (lf 31338833174537)) (node (lf 7046995977) (lf 8855401031261475225664) (lf 7046995977) (lf 7046995977)) (node (lf 16040943787) (lf 108858899685446) (lf 16040943787) (lf 16040943787))) (node (node (lf 9731940491) (lf 3490145) (lf 1044956066809085972) (lf 9731940491)) (node (lf 8781505959233624260750) (lf 9150359765465805717532) (lf 972888577434910794) (lf 8781505959233624260750)) (node (lf 14698569875) (lf 972852292678778888) (lf 14698569875) (lf 14698569875)) (node (lf 1675407238955417700) (lf 6789032397843495747592) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 1761431) (lf 1080971122617221136) (lf 846770193803214890) (lf 1761431)) (node (lf 1515577) (lf 9297978760649094119464) (lf 1515577) (lf 1515577)) (node (lf 8191345281055680184474) (lf 1004400584578973734) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8389615675) (lf 7969840191345168711688) (lf 8389615675) (lf 8389615675))) (node (node (lf 1826977) (lf 1080971125167358006) (lf 8560262125584258891826) (lf 1826977)) (node (lf 139101174472877) (lf 9150548925446248644652) (lf 139101174472877) (lf 139101174472877)) (node (lf 1990887) (lf 1044936275599810616) (lf 1990887) (lf 1990887)) (node (lf 8658034801) (lf 7305739392490930634764) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 4764803079) (lf 3178821) (lf 891813885987192852) (lf 4764803079)) (node (lf 128105521160329) (lf 7600923328666862616592) (lf 1044938474891575356) (lf 128105521160329)) (node (lf 13893197963) (lf 9298167932724164952142) (lf 13893197963) (lf 13893197963)) (node (lf 7584211023) (lf 118753631862864) (lf 7584211023) (lf 7584211023))) (node (node (lf 5301739535) (lf 3309933) (lf 7969822193439333613606) (lf 5301739535)) (node (lf 7583670289) (lf 9297996768450533867548) (lf 1098999263142838352) (lf 7583670289)) (node (lf 16443482309) (lf 1004400582834143244) (lf 16443482309) (lf 16443482309)) (node (lf 2007269) (lf 882780298318872584) (lf 2007269) (lf 2007269))) (node (node (lf 118759605059720) (lf 783718698635870248) (lf 9002902914162754109482) (lf 118759605059720)) (node (lf 1581241) (lf 8265105207707556298792) (lf 1581241) (lf 1581241)) (node (lf 16980353243) (lf 105014501408806) (lf 16980353243) (lf 16980353243)) (node (lf 70926889558125) (lf 8560181037701221892104) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 6509830161) (lf 1135020368882270286) (lf 846777892263657528) (lf 6509830161)) (node (lf 4362575929) (lf 7600923345159537033262) (lf 4362575929) (lf 4362575929)) (node (lf 16443547845) (lf 1044940129527726140) (lf 16443547845) (lf 16443547845)) (node (lf 9482761497348356702400) (lf 882782498147827724) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 9731907719) (lf 3293515) (lf 103361341259796) (lf 9731907719)) (node (lf 1053944579064430763) (lf 9150548910053085855760) (lf 8560262135479863541828) (lf 1053944579064430763)) (node (lf 44535523139655) (lf 9298239996915272777818) (lf 44535523139655) (lf 44535523139655)) (node (lf 62129722695761) (lf 1004423677276291154) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5435957261) (lf 3424633) (lf 9002893904764476096550) (lf 5435957261)) (node (lf 16308920467) (lf 8855419025868775440412) (lf 16308920467) (lf 16308920467)) (node (lf 9076798002144061571222) (lf 1044957718492545036) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577781943) (lf 6789167505832317108232) (lf 16577781943) (lf 16577781943))) (node (node (lf 8043618171440365453450) (lf 1116999921246863400) (lf 1098971775352274986) (lf 8043618171440365453450)) (node (lf 103916399648939) (lf 7600842279266732589100) (lf 103916399648939) (lf 103916399648939)) (node (lf 1843423) (lf 105014769844266) (lf 1843423) (lf 1843423)) (node (lf 1153060609606779068) (lf 990866692060708872) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1384581) (lf 6420169578360718196752) (lf 990893079265935416) (lf 1384581)) (node (lf 1728707) (lf 9298239972726016966702) (lf 1728707) (lf 1728707)) (node (lf 15503777959) (lf 945863686705791044) (lf 15503777959) (lf 15503777959)) (node (lf 3293453) (lf 945832893065330700) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 155659) (lf 3244331) (lf 846767993437601812) (lf 155659)) (node (lf 100617059360903) (lf 6715389541134645952528) (lf 9002893916859104002108) (lf 100617059360903)) (node (lf 4765294601) (lf 8043744288718243676218) (lf 4765294601) (lf 4765294601)) (node (lf 9150666052579048063144) (lf 108858027147334) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 11476885643) (lf 3391835) (lf 115454224498708) (lf 11476885643)) (node (lf 3154468903) (lf 8855193845887406506012) (lf 9003002008747719229510) (lf 3154468903)) (node (lf 7583965201) (lf 860290892048072712) (lf 7583965201) (lf 7583965201)) (node (lf 16577880275) (lf 1099000919389798492) (lf 16577880275) (lf 16577880275))) (node (node (lf 1243008891726479364) (lf 774698305241579536) (lf 6936804527508742930474) (lf 1243008891726479364)) (node (lf 65424767508519) (lf 6862972514117985091624) (lf 65424767508519) (lf 65424767508519)) (node (lf 67626206978123) (lf 14965932052) (lf 67626206978123) (lf 67626206978123)) (node (lf 136905641238713) (lf 7453313342881852227592) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 990895282853224588) (lf 864786790262095907) (lf 9002902918560800620594) (lf 990895282853224588)) (node (lf 12953559227) (lf 8043645201829859950636) (lf 12953559227) (lf 12953559227)) (node (lf 827459) (lf 882810542673657912) (lf 827459) (lf 827459)) (node (lf 2023663) (lf 7305676342096147333132) (lf 2023663) (lf 2023663)))) (node (node (node (lf 4630585349) (lf 3391803) (lf 846774590507466772) (lf 4630585349)) (node (lf 7046897705) (lf 8264925050528321617936) (lf 103361341423676) (lf 7046897705)) (node (lf 7047159817) (lf 8855446067257749012544) (lf 7047159817) (lf 7047159817)) (node (lf 1126030764498567338) (lf 111063492853834) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 95117487743109) (lf 3195235) (lf 134148204101652) (lf 95117487743109)) (node (lf 7583686701) (lf 8264925057125391384604) (lf 1098989367538319434) (lf 7583686701)) (node (lf 133605092909203) (lf 1044940126038065160) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712114419) (lf 630578719991365640) (lf 16712114419) (lf 16712114419))) (node (node (lf 14429642887) (lf 878296495806578716) (lf 8560136020396645777450) (lf 14429642887)) (node (lf 66524816023593) (lf 9150422822457658785832) (lf 66524816023593) (lf 66524816023593)) (node (lf 1810525) (lf 882810541465698342) (lf 1810525) (lf 1810525)) (node (lf 16980599003) (lf 9002857859474782650376) (lf 16980599003) (lf 16980599003))) (node (node (lf 1826971) (lf 1080971125435793466) (lf 990889781804892210) (lf 1826971)) (node (lf 139100905906333) (lf 8855446056262632734764) (lf 139100905906333) (lf 139100905906333)) (node (lf 1990851) (lf 1098983324787834936) (lf 1990851) (lf 1990851)) (node (lf 8657969217) (lf 8560117989505461846028) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 11208302727) (lf 3293509) (lf 972878680487821332) (lf 11208302727)) (node (lf 90068884532267570048622626) (lf 8855301925681393827856) (lf 891820483728162884) (lf 90068884532267570048622626)) (node (lf 129206509461643) (lf 8265123247394833252438) (lf 129206509461643) (lf 129206509461643)) (node (lf 16175194347) (lf 122610311200848) (lf 16175194347) (lf 16175194347))) (node (node (lf 11745239183) (lf 3482023) (lf 9002839861568947552294) (lf 11745239183)) (node (lf 7583834129) (lf 8265006121918684200988) (lf 8560280160873489334360) (lf 7583834129)) (node (lf 134155184259268) (lf 882782499154460684) (lf 134155184259268) (lf 134155184259268)) (node (lf 8121147479) (lf 990866690986377224) (lf 8121147479) (lf 8121147479))) (node (node (lf 3959660571) (lf 864783491727163427) (lf 990885382684540970) (lf 3959660571)) (node (lf 2039993) (lf 8265123222106065813544) (lf 2039993) (lf 2039993)) (node (lf 1843421) (lf 860290894329774122) (lf 1843421) (lf 1843421)) (node (lf 68727329235005) (lf 9002920909869565952008) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12953329821) (lf 1135024766928781398) (lf 7969876246530466807864) (lf 12953329821)) (node (lf 1153027620231151800) (lf 8855301942174068244526) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7449944167) (lf 1098983325056270396) (lf 7449944167) (lf 7449944167)) (node (lf 3219847) (lf 9002893890470824935436) (lf 3219847) (lf 3219847)))) (node (node (node (lf 92918464454789) (lf 3457359) (lf 107757508788244) (lf 92918464454789)) (node (lf 1417261) (lf 9298140877041540218896) (lf 9003056050843736145988) (lf 1417261)) (node (lf 100949364644900102929432590) (lf 9298276029010826690656) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 111225898279995991999184976) (lf 122609640243282) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 88520417976457) (lf 3539321) (lf 972868784883367974) (lf 88520417976457)) (node (lf 133603213598867) (lf 9150593952646429409308) (lf 133603213598867) (lf 133603213598867)) (node (lf 6510288983) (lf 1098955282677751820) (lf 6510288983) (lf 6510288983)) (node (lf 66528440393785) (lf 765686708812726280) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 18143888187405) (lf 878304193461829676) (lf 828760195219259442) (lf 18143888187405)) (node (lf 9224227824150620029098) (lf 8855220876281263800364) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1843297) (lf 1004406082942500914) (lf 1843297) (lf 1843297)) (node (lf 1056863) (lf 1098953083654602760) (lf 1056863) (lf 1056863))) (node (node (lf 1876101) (lf 8264843985735028801552) (lf 8560235107285029503032) (lf 1876101)) (node (lf 1613957) (lf 8265006136212335362102) (lf 1613957) (lf 1613957)) (node (lf 62129454243881) (lf 1004421477313478724) (lf 62129454243881) (lf 62129454243881)) (node (lf 3195157) (lf 76973062357004) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1204357) (lf 3211569) (lf 91266713174036) (lf 1204357)) (node (lf 1035927981531660455) (lf 7895981161854204739600) (lf 8117459208518689669180) (lf 1035927981531660455)) (node (lf 7047159879) (lf 9150666026733141884986) (lf 7047159879) (lf 7047159879)) (node (lf 1117024664621449384) (lf 972886377539240006) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 1155085) (lf 3244381) (lf 7248412692) (lf 1155085)) (node (lf 96218744414351) (lf 6715389547731715719196) (lf 945866977925791818) (lf 96218744414351)) (node (lf 12470512453668972421186) (lf 1004410478170505224) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 9224480056519836713138) (lf 127558314983528) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1243008891726479364) (lf 878301992559493136) (lf 7969822195638356869162) (lf 1243008891726479364)) (node (lf 93696104730989123407757334) (lf 8855220874082240544808) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104576584825608357357895706) (lf 127558314950676) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445854497302812360920) (lf 8560117987306438590472) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 221199) (lf 963877534318641198) (lf 945853783786258482) (lf 221199)) (node (lf 12685107373) (lf 9298023798844391161900) (lf 12685107373) (lf 12685107373)) (node (lf 942187) (lf 909828286174543928) (lf 942187) (lf 942187)) (node (lf 1958079) (lf 7305712370893166362636) (lf 1958079) (lf 1958079)))) (node (node (node (lf 9463472261) (lf 3326269) (lf 97861903990804) (lf 9463472261)) (node (lf 11342766217) (lf 7084369458605781860368) (lf 945859283089244220) (lf 11342766217)) (node (lf 12101532535098593280008) (lf 9298239982621621616704) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 13429788193594314408036) (lf 1044946177043005514) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 11611021453) (lf 3342691) (lf 6936777503711955402790) (lf 11611021453)) (node (lf 4362461201) (lf 7600878299267658596380) (lf 115455969345616) (lf 4362461201)) (node (lf 14564352197) (lf 1098983321566609416) (lf 14564352197) (lf 14564352197)) (node (lf 139104933028069) (lf 8559919828922833928200) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14564139159) (lf 927848736091652124) (lf 882798990822244394) (lf 14564139159)) (node (lf 16711622839) (lf 8265006128515753967656) (lf 16711622839) (lf 16711622839)) (node (lf 68725987057693) (lf 91265841102886) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846250203) (lf 7969876220142187741192) (lf 16846250203) (lf 16846250203))) (node (node (lf 1564815) (lf 981891934036115520) (lf 1098976173398786098) (lf 1564815)) (node (lf 516155) (lf 9298239971626505338924) (lf 516155) (lf 516155)) (node (lf 7852597349) (lf 1004411581171810364) (lf 7852597349) (lf 7852597349)) (node (lf 17249050849) (lf 7305757406889440149516) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 11208417415) (lf 3375433) (lf 1098979471933243412) (lf 11208417415)) (node (lf 96218878664843) (lf 8043708236831480463376) (lf 9002902928456405270596) (lf 96218878664843)) (node (lf 14832722061) (lf 8855446079352376918102) (lf 14832722061) (lf 14832722061)) (node (lf 16040943823) (lf 12818677840) (lf 16040943823) (lf 16040943823))) (node (node (lf 11745222791) (lf 3195253) (lf 8117414160427787976742) (lf 11745222791)) (node (lf 11289668611578869858322) (lf 8265069172313467502620) (lf 9003056061838852423768) (lf 11289668611578869858322)) (node (lf 65426781003799) (lf 909832137485139980) (lf 65426781003799) (lf 65426781003799)) (node (lf 7986667575) (lf 6567788562548890320904) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537361547) (lf 963877533915988008) (lf 945849387484594218) (lf 10537361547)) (node (lf 16711622825) (lf 9150593959243499175976) (lf 16711622825) (lf 16711622825)) (node (lf 2072797) (lf 1004411579963850794) (lf 2072797) (lf 2072797)) (node (lf 114852675792889672658288700) (lf 1044909887320621064) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1843361) (lf 1080987068958376032) (lf 8117459206319666413624) (lf 1843361)) (node (lf 1597507) (lf 8855364992568851546158) (lf 1597507) (lf 1597507)) (node (lf 16040927463) (lf 1004411581708681284) (lf 16040927463) (lf 16040927463)) (node (lf 3326211) (lf 7969885229540465754124) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1138699) (lf 3293521) (lf 1098986069003108372) (lf 1138699)) (node (lf 59927477723179) (lf 9150666003643397701648) (lf 9002920943954426413126) (lf 59927477723179)) (node (lf 999912930287337614) (lf 14966161471) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 17181843694) (lf 1004423677678944344) (lf 17181843694) (lf 17181843694))) (node (node (lf 87970662170760) (lf 3391869) (lf 1098969576328790054) (lf 87970662170760)) (node (lf 16443187379) (lf 9298275991627431346204) (lf 16443187379) (lf 16443187379)) (node (lf 15101272279) (lf 105014769303572) (lf 15101272279) (lf 15101272279)) (node (lf 66527500640313) (lf 6936777487219280986120) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 51131384569869) (lf 963877534184423468) (lf 7453331380370105925682) (lf 51131384569869)) (node (lf 1548349) (lf 7600878308063751618604) (lf 1548349) (lf 1548349)) (node (lf 106390194929471084095537184) (lf 909824987639660594) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 974959) (lf 891789696731086860) (lf 974959) (lf 974959))) (node (node (lf 30239321546759) (lf 6346436645261274316816) (lf 9002983986652628320312) (lf 30239321546759)) (node (lf 98531217821735768159698950) (lf 8043744286519220420662) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66528037642281) (lf 1044942872669577284) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326229) (lf 9002956940865608237068) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1597575) (lf 3277107) (lf 846770192460890132) (lf 1597575)) (node (lf 1384489) (lf 9150359758868735950864) (lf 909830484191166524) (lf 1384489)) (node (lf 7047094341) (lf 8855365002464456196160) (lf 7047094341) (lf 7047094341)) (node (lf 7315742795) (lf 1044943978019749958) (lf 7315742795) (lf 7315742795))) (node (node (lf 9887652997286160605194) (lf 3375457) (lf 990910671452045332) (lf 9887652997286160605194)) (node (lf 855780147877691534) (lf 7895981168451274506268) (lf 111057922818122) (lf 855780147877691534)) (node (lf 14698602707) (lf 105012487913480) (lf 14698602707) (lf 14698602707)) (node (lf 13724936103172250681444) (lf 134148204101727) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 5838921751) (lf 927848735286345744) (lf 9002839863767970807850) (lf 5838921751)) (node (lf 9076653869361651925158) (lf 7084369471799921393704) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138003542139035) (lf 134148203995156) (lf 138003542139035) (lf 138003542139035)) (node (lf 9445854497302006923448) (lf 7305757404690416893960) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1319067) (lf 1116999921649516590) (lf 97863783284786) (lf 1319067)) (node (lf 12953559213) (lf 9150512896649229615148) (lf 12953559213) (lf 12953559213)) (node (lf 1925349) (lf 972882535221231672) (lf 1925349) (lf 1925349)) (node (lf 8658067577) (lf 7969795157547918180364) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 13221601413) (lf 3440961) (lf 1044932977064558612) (lf 13221601413)) (node (lf 128104447402121) (lf 9150404794865009737744) (lf 9002983988851651575868) (lf 128104447402121)) (node (lf 12175328513094792527882) (lf 9150548944137946316878) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13429788191944845590572) (lf 1098989367538212938) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 11611119757) (lf 3178861) (lf 6936804525309719674918) (lf 11611119757)) (node (lf 3020234769) (lf 7084387479601361141788) (lf 118754504278096) (lf 3020234769)) (node (lf 16443400389) (lf 122604941901836) (lf 16443400389) (lf 16443400389)) (node (lf 2040053) (lf 765686706262409224) (lf 2040053) (lf 2040053))) (node (node (lf 14564139145) (lf 1116999920441557020) (lf 891806190077001770) (lf 14564139145)) (node (lf 12416639145) (lf 8265069178910537269288) (lf 12416639145) (lf 12416639145)) (node (lf 1567320846489067548) (lf 1004421475300212774) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 2072701) (lf 9002893888271801679880) (lf 2072701) (lf 2072701))) (node (node (lf 2214830097) (lf 1135014321366990912) (lf 846777890384609336) (lf 2214830097)) (node (lf 1564859) (lf 8855256906177794457646) (lf 1564859) (lf 1564859)) (node (lf 7852564549) (lf 122608163618876) (lf 7852564549) (lf 7852564549)) (node (lf 17249018049) (lf 8560136003903971360780) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1122313) (lf 3162443) (lf 103359462211604) (lf 1122313)) (node (lf 102816082649227) (lf 9298086833846011674640) (lf 990899676335702084) (lf 102816082649227)) (node (lf 14765605004) (lf 9298276023513268551766) (lf 14765605004) (lf 14765605004)) (node (lf 16040714415) (lf 134155384815696) (lf 16040714415) (lf 16040714415))) (node (node (lf 1187857) (lf 3342709) (lf 7453367402570055188518) (lf 1187857)) (node (lf 12282388627) (lf 8265105201110486532124) (lf 1098999263142969436) (lf 12282388627)) (node (lf 135804250415303) (lf 972882532268441612) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712130743) (lf 747672310303211528) (lf 16712130743) (lf 16712130743))) (node (node (lf 14698111123) (lf 1080956277062393896) (lf 8560280135584721895466) (lf 14698111123)) (node (lf 94905178124558541550665770) (lf 9298275998224501112872) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 794719) (lf 972882534281707562) (lf 794719) (lf 794719)) (node (lf 141304224719037) (lf 945830695786921992) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 319523) (lf 1135039060579942512) (lf 909828285167910968) (lf 319523)) (node (lf 680003) (lf 8265123225404600696878) (lf 680003) (lf 680003)) (node (lf 16040911047) (lf 107757508788287) (lf 16040911047) (lf 16040911047)) (node (lf 3178765) (lf 9002902897670079692812) (lf 3178765) (lf 3178765)))) (node (node (node (lf 5033271307) (lf 3277139) (lf 1044943972181000212) (lf 5033271307)) (node (lf 7315234829) (lf 6420223628153316507676) (lf 108858899562566) (lf 7315234829)) (node (lf 6510223439) (lf 860278797419986952) (lf 6510223439) (lf 6510223439)) (node (lf 7852679251) (lf 118754504335448) (lf 7852679251) (lf 7852679251))) (node (node (lf 5570207763) (lf 3383707) (lf 1044926380263669798) (lf 5570207763)) (node (lf 1548473) (lf 7084324435803647606824) (lf 1548473) (lf 1548473)) (node (lf 15101272279) (lf 122607894986772) (lf 15101272279) (lf 15101272279)) (node (lf 113643749955258445145505848) (lf 7969795155348894924808) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 103914386186381) (lf 1080958476085649452) (lf 8560136024794692288562) (lf 103914386186381)) (node (lf 33539064438813) (lf 9150404810258172526636) (lf 33539064438813) (lf 33539064438813)) (node (lf 1153045214564942040) (lf 972882534818578482) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 2105591) (lf 1098955282677137420) (lf 2105591) (lf 2105591))) (node (node (lf 56628540137479) (lf 7084306408210998558736) (lf 1044936275868319800) (lf 56628540137479)) (node (lf 1035945575865442498) (lf 8855446061760190873654) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 136905372803303) (lf 122608700719172) (lf 136905372803303) (lf 136905372803303)) (node (lf 3359007) (lf 8560280119092047478796) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 286725) (lf 3424553) (lf 1098955282677858316) (lf 286725)) (node (lf 96218610196615) (lf 9150341744470226436112) (lf 7969876248729490063420) (lf 96218610196615)) (node (lf 5436399685) (lf 8855301948771138011194) (lf 5436399685) (lf 5436399685)) (node (lf 136904835899561) (lf 909835982755938374) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 13624254603) (lf 3473751) (lf 972888576092618772) (lf 13624254603)) (node (lf 12684992653) (lf 7895963154052764991516) (lf 9002983994349209714758) (lf 12684992653)) (node (lf 62127843434513) (lf 1004400582565707784) (lf 62127843434513) (lf 62127843434513)) (node (lf 16846332147) (lf 120953527591004) (lf 16846332147) (lf 16846332147))) (node (node (lf 14161240211) (lf 107213658325027) (lf 7969795174040592597034) (lf 14161240211)) (node (lf 31339772796967) (lf 9150359772062875484200) (lf 31339772796967) (lf 31339772796967)) (node (lf 16711950553) (lf 122608834625556) (lf 16711950553) (lf 16711950553)) (node (lf 141303956283609) (lf 6936804508817045258248) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 990895282853224602) (lf 1135014320024813612) (lf 891810588123512882) (lf 990895282853224602)) (node (lf 68723839311901) (lf 9297996777246626889772) (lf 68723839311901) (lf 68723839311901)) (node (lf 843877) (lf 1098983324385181746) (lf 843877) (lf 843877)) (node (lf 2056431) (lf 8560036924712169029644) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1089541) (lf 3506487) (lf 1044928579017981972) (lf 1089541)) (node (lf 57728185999399) (lf 7600842263873569800208) (lf 972880879511273532) (lf 57728185999399)) (node (lf 7047159889) (lf 9150548936441364922432) (lf 7047159889) (lf 7047159889)) (node (lf 16846250187) (lf 122608834936902) (lf 16846250187) (lf 16846250187))) (node (node (lf 95118293049483) (lf 3514795) (lf 1098999263142838292) (lf 95118293049483)) (node (lf 3154485289) (lf 9297933718055750565916) (lf 9002983996548232970314) (lf 3154485289)) (node (lf 16309182611) (lf 1004421473286946824) (lf 16309182611) (lf 16309182611)) (node (lf 1675407239156768868) (lf 6936606350433440595976) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 12282159251) (lf 1116999919636250640) (lf 7748479281151949111338) (lf 12282159251)) (node (lf 35737953558569) (lf 7084387486198430908456) (lf 35737953558569) (lf 35737953558569)) (node (lf 9224371956933029675162) (lf 860288695038050342) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8255135803) (lf 8117414143935113560072) (lf 8255135803) (lf 8255135803))) (node (node (lf 1269911) (lf 1116999922186387510) (lf 972875383295377458) (lf 1269911)) (node (lf 12684992669) (lf 8265123224305089069100) (lf 12684992669) (lf 12684992669)) (node (lf 1892547) (lf 105015709368376) (lf 1892547) (lf 1892547)) (node (lf 8658034785) (lf 828739302619283468) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 4765048839) (lf 3195205) (lf 909828284765110292) (lf 4765048839)) (node (lf 1044936279962468488) (lf 7896071233846752313360) (lf 9003056046445689634876) (lf 1044936279962468488)) (node (lf 15772377291) (lf 9150666037728258162766) (lf 15772377291) (lf 15772377291)) (node (lf 7584210991) (lf 122610042732624) (lf 7584210991) (lf 7584210991))) (node (node (lf 5301985295) (lf 3342701) (lf 8117396146029278461990) (lf 5301985295)) (node (lf 4362412049) (lf 7600923335263932383260) (lf 127550597431376) (lf 4362412049)) (node (lf 120960776290500) (lf 860290892316508172) (lf 120960776290500) (lf 120960776290500)) (node (lf 2023543) (lf 891787497707831304) (lf 2023543) (lf 2023543))) (node (node (lf 972878685320429704) (lf 878297596123529256) (lf 7748542331546732412970) (lf 972878685320429704)) (node (lf 16711688377) (lf 8855401018067335692328) (lf 16711688377) (lf 16711688377)) (node (lf 14832853149) (lf 122606687453222) (lf 14832853149) (lf 14832853149)) (node (lf 70926889558077) (lf 891787500258377736) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 6510092321) (lf 981902379597906006) (lf 9002857885863061717048) (lf 6510092321)) (node (lf 96718788228421268288241696) (lf 7896071250339426730030) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 2007269) (lf 105015977803836) (lf 2007269) (lf 2007269)) (node (lf 3162371) (lf 7969876222341210996748) (lf 3162371) (lf 3162371)))) (node (node (node (lf 92918464454791) (lf 3342667) (lf 1098981670956531732) (lf 92918464454791)) (node (lf 1053937981860438154) (lf 9298122862643030704144) (lf 8560280149878373056580) (lf 1053937981860438154)) (node (lf 43435743043599) (lf 9298276025712291807322) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584194665) (lf 1044950569250971730) (lf 7584194665) (lf 7584194665))) (node (node (lf 5435957257) (lf 3449251) (lf 7969885243834116915238) (lf 5435957257)) (node (lf 102816619585683) (lf 9150566931048665137180) (lf 102816619585683) (lf 102816619585683)) (node (lf 9076798002144061472918) (lf 105012756578316) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577650871) (lf 6936741458422261956616) (lf 16577650871) (lf 16577650871))) (node (node (lf 1286173) (lf 1135014319756378152) (lf 828760193340211250) (lf 1286173)) (node (lf 103916399583387) (lf 7895990184446622285868) (lf 103916399583387) (lf 103916399583387)) (node (lf 1827035) (lf 122606955888682) (lf 1827035) (lf 1827035)) (node (lf 1139548161054572732) (lf 9003001974662858768392) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1876137) (lf 6862891436130552741904) (lf 1044936275599687736) (lf 1876137)) (node (lf 1613893) (lf 9298276001523035996206) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266164902) (lf 945863680263340100) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326221) (lf 972854491232206860) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260715) (lf 91264834125844) (lf 77978150488493595035746308)) (node (lf 127005875364007) (lf 6862963493724590800912) (lf 7453376421863937851452) (lf 127005875364007)) (node (lf 5973352519) (lf 8265123232001670463546) (lf 5973352519) (lf 5973352519)) (node (lf 1080992019110461608) (lf 122608834707526) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 13624369291) (lf 3539291) (lf 118753162035220) (lf 13624369291)) (node (lf 3154468879) (lf 9150341751067296202780) (lf 1044943972449714246) (lf 3154468879)) (node (lf 62128917192721) (lf 1004406080123928584) (lf 62128917192721) (lf 62128917192721)) (node (lf 16846315731) (lf 127550597431359) (lf 16846315731) (lf 16846315731))) (node (node (lf 1243008891726479364) (lf 878296495001272336) (lf 7231952432688632627242) (lf 1243008891726479364)) (node (lf 30239992635415) (lf 7084333443002902364200) (lf 30239992635415) (lf 30239992635415)) (node (lf 51133398212635) (lf 118760074313748) (lf 51133398212635) (lf 51133398212635)) (node (lf 141303956185305) (lf 828737103596027912) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 270359) (lf 864786790463569966) (lf 7748542335944778924082) (lf 270359)) (node (lf 106115557187757) (lf 8265006130714777223212) (lf 106115557187757) (lf 106115557187757)) (node (lf 876647) (lf 882806688410271800) (lf 876647) (lf 876647)) (node (lf 2023647) (lf 8560054939110678544396) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1409392645) (lf 3506491) (lf 882803388063301652) (lf 1409392645)) (node (lf 7046766601) (lf 8855220860888101011472) (lf 1098981670956695612) (lf 7046766601)) (node (lf 12101532535098593296452) (lf 9150593972437638709312) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 68726792478765) (lf 111057050402890) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 9731940485) (lf 3228003) (lf 6789167522324991524902) (lf 9731940485)) (node (lf 4362461225) (lf 8855220867485170778140) (lf 972892974139195472) (lf 4362461225)) (node (lf 133605361344659) (lf 1044909887320743944) (lf 133605361344659) (lf 133605361344659)) (node (lf 16980549875) (lf 7748263089678137262088) (lf 16980549875) (lf 16980549875))) (node (node (lf 14429905047) (lf 878297595318222876) (lf 846770195682263082) (lf 14429905047)) (node (lf 12953526455) (lf 9297996775047603634216) (lf 12953526455) (lf 12953526455)) (node (lf 68725987057755) (lf 882796792805621798) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980598971) (lf 7305793433487435923464) (lf 16980598971) (lf 16980598971))) (node (node (lf 1237135) (lf 1116999922454822970) (lf 9003001997752602951730) (lf 1237135)) (node (lf 9298023808194401632412) (lf 9150593961442522431532) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1089999768121016514) (lf 882810542942093372) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 8657838145) (lf 828739304498331660) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 13355786375) (lf 3342661) (lf 990893079265738772) (lf 13355786375)) (node (lf 90068884478223274941366282) (lf 9150449830861283524624) (lf 7969885260326791331908) (lf 90068884478223274941366282)) (node (lf 8634058124478159274122) (lf 8855419057754612645974) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194343) (lf 127556167467088) (lf 16175194343) (lf 16175194343))) (node (node (lf 13892722831) (lf 3506545) (lf 7231970444888118886438) (lf 13892722831)) (node (lf 11216124835161132335144) (lf 8855301932278463594524) (lf 990910672525819992) (lf 11216124835161132335144)) (node (lf 134155184308420) (lf 1004410478438940684) (lf 134155184308420) (lf 134155184308420)) (node (lf 8121147447) (lf 1044909887320129544) (lf 8121147447) (lf 8121147447))) (node (node (lf 6107144219) (lf 864783491928686632) (lf 1044928579018293290) (lf 6107144219)) (node (lf 12953526441) (lf 9150566937645734903848) (lf 12953526441) (lf 12953526441)) (node (lf 15101304989) (lf 882810541734133802) (lf 15101304989) (lf 15101304989)) (node (lf 68726792364093) (lf 945830694042075144) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 15100813469) (lf 1008926176385433690) (lf 8560172056890246201400) (lf 15100813469)) (node (lf 9445602264933595545760) (lf 9150449847353957941294) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7047274567) (lf 1099000917242314812) (lf 7047274567) (lf 7047274567)) (node (lf 3285391) (lf 7453376395475658784780) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11342520453) (lf 3490127) (lf 972885277557686292) (lf 11342520453)) (node (lf 4094009387) (lf 8855446040869469945872) (lf 1098986069003436100) (lf 4094009387)) (node (lf 131405532717255) (lf 9298276037806919712880) (lf 131405532717255) (lf 131405532717255)) (node (lf 140753663541480) (lf 1098993765584724050) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 720655664502898824) (lf 3187075) (lf 990883183661285414) (lf 720655664502898824)) (node (lf 1089973376620322962) (lf 9298167905236374257692) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 66526963769431) (lf 105014500835348) (lf 66526963769431) (lf 66526963769431)) (node (lf 66528306077785) (lf 7969759126551875895304) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 33537050976269) (lf 864785690951942188) (lf 9002839868166017318962) (lf 33537050976269)) (node (lf 9224227824150620029082) (lf 9150368781461153497132) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332555800657) (lf 882810542271004722) (lf 53332555800657) (lf 53332555800657)) (node (lf 1007735) (lf 801717702841499660) (lf 1007735) (lf 1007735))) (node (node (lf 125355869667460) (lf 8855139796094808195088) (lf 8117540271112959230008) (lf 125355869667460)) (node (lf 1630279) (lf 8855301946572114755638) (lf 1630279) (lf 1630279)) (node (lf 8121032807) (lf 990899676537126980) (lf 8121032807) (lf 8121032807)) (node (lf 3227925) (lf 1098955282677628940) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1597573) (lf 3162419) (lf 1098969576328445972) (lf 1597573)) (node (lf 1035923583082487942) (lf 8043555114444149587984) (lf 8560181066288524214332) (lf 1035923583082487942)) (node (lf 5973270537) (lf 9298239979323086733370) (lf 5973270537) (lf 5973270537)) (node (lf 1925227) (lf 1004421477447696454) (lf 1925227) (lf 1925227))) (node (node (lf 24740957921293) (lf 3277149) (lf 134148203872276) (lf 24740957921293)) (node (lf 131403384971431) (lf 6862963500321660567580) (lf 972888576092667978) (lf 131403384971431)) (node (lf 12470404365078690807826) (lf 891817738707189768) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 2007157) (lf 1099005860212703327) (lf 2007157) (lf 2007157))) (node (node (lf 151734483853316) (lf 878304191582781456) (lf 8117396148228301717546) (lf 151734483853316)) (node (lf 101717107957927) (lf 9150368779262130241576) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733439179) (lf 7248535572) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445854497302812360888) (lf 828737105475076104) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 188431) (lf 981891932828155950) (lf 972875381953134642) (lf 188431)) (node (lf 12685107357) (lf 7896134299634698403884) (lf 12685107357) (lf 12685107357)) (node (lf 876611) (lf 101161445752888) (lf 876611) (lf 876611)) (node (lf 1827007) (lf 7453286323483111211020) (lf 1827007) (lf 1827007)))) (node (node (node (lf 1122437) (lf 3350935) (lf 945853783786012692) (lf 1122437)) (node (lf 15637749927) (lf 7896026197850478526480) (lf 8117540273311982485564) (lf 15637749927)) (node (lf 1663051) (lf 9298276011418640646208) (lf 1663051) (lf 1663051)) (node (lf 110016824881924623630630956) (lf 1044957722653294666) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 95118293049477) (lf 3211625) (lf 8560090982201348735014) (lf 95118293049477)) (node (lf 7583834159) (lf 8264961085922410414108) (lf 1098993765584617552) (lf 7583834159)) (node (lf 16443449555) (lf 1098953083654496264) (lf 16443449555) (lf 16443449555)) (node (lf 16980582645) (lf 630578721870413832) (lf 16980582645) (lf 16980582645))) (node (node (lf 12416458889) (lf 963877533110681628) (lf 8560172049193664806954) (lf 12416458889)) (node (lf 106115288719529) (lf 8855301938875533361192) (lf 106115288719529) (lf 106115288719529)) (node (lf 1567320846489067610) (lf 122606687223846) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 16846250171) (lf 8117450172732132589576) (lf 16846250171) (lf 16846250171))) (node (node (lf 1826959) (lf 1008913531800387648) (lf 7231970454783723536440) (lf 1826959)) (node (lf 516151) (lf 9298276000423524368428) (lf 516151) (lf 516151)) (node (lf 7047258181) (lf 909830485197799484) (lf 7047258181) (lf 7047258181)) (node (lf 17249050817) (lf 846753701128798220) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 13355901063) (lf 3424585) (lf 882808885621522452) (lf 13355901063)) (node (lf 129204361732267) (lf 8265069165716397735952) (lf 909834882237677636) (lf 129204361732267)) (node (lf 14832672909) (lf 9150593984532266614870) (lf 14832672909) (lf 14832672909)) (node (lf 16040943791) (lf 7248535632) (lf 16040943791) (lf 16040943791))) (node (node (lf 13892706439) (lf 3228021) (lf 8560136018197622521894) (lf 13892706439)) (node (lf 11289920813158002606098) (lf 8855364982673246896156) (lf 1098997064119713880) (lf 11289920813158002606098)) (node (lf 103367511432038939215151126) (lf 76972189941772) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130803) (lf 6789149491433807593480) (lf 16712130803) (lf 16712130803))) (node (node (lf 12550643867) (lf 981891932425502760) (lf 9002956957358282653738) (lf 12550643867)) (node (lf 1531963) (lf 9298167911833444024360) (lf 1531963) (lf 1531963)) (node (lf 1810589) (lf 105014769614890) (lf 1810589) (lf 1810589)) (node (lf 114852675792889672121417788) (lf 74774039101448) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12953329809) (lf 1117015865977405536) (lf 8560181064089500958776) (lf 12953329809)) (node (lf 565315) (lf 8265105211006091182126) (lf 565315) (lf 565315)) (node (lf 16577798375) (lf 909834889686761540) (lf 16577798375) (lf 16577798375)) (node (lf 3178761) (lf 8117459182130410602508) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1006739467) (lf 3162451) (lf 108857020432404) (lf 1006739467)) (node (lf 59926403964941) (lf 9298239956233342550032) (lf 972886377069412422) (lf 59926403964941)) (node (lf 1071978770998050958) (lf 860264503768612872) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 140753663541480) (lf 1044953867785855064) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 87970662154376) (lf 3416479) (lf 8560235097389424853030) (lf 87970662154376)) (node (lf 1548467) (lf 6420241649148895789096) (lf 1548467) (lf 1548467)) (node (lf 16711885015) (lf 122606955347988) (lf 16711885015) (lf 16711885015)) (node (lf 113643749955258445950943320) (lf 7231925392399170682888) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 85837127537679366701088780) (lf 981891932693938220) (lf 846774591849726002) (lf 85837127537679366701088780)) (node (lf 35738222026797) (lf 7896026213243641315372) (lf 35738222026797) (lf 35738222026797)) (node (lf 106390194929471084095471648) (lf 105015306485810) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 974943) (lf 909804095509004300) (lf 974943) (lf 974943))) (node (node (lf 56628540153895) (lf 6420223621556246741008) (lf 8560280143281303289912) (lf 56628540153895)) (node (lf 127008023109831) (lf 8265105215404137693238) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584161833) (lf 1044957722250641476) (lf 7584161833) (lf 7584161833)) (node (lf 3391773) (lf 8117540246923703418892) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1204363) (lf 3309875) (lf 882798990016725012) (lf 1204363)) (node (lf 3825541159) (lf 9297933711458680799248) (lf 7969903270327254335548) (lf 3825541159)) (node (lf 5436383241) (lf 9298086860234290741312) (lf 5436383241) (lf 5436383241)) (node (lf 7315742763) (lf 1044943972181205062) (lf 7315742763) (lf 7315742763))) (node (node (lf 9887652997285959254020) (lf 3408225) (lf 1044953867785797652) (lf 9887652997285959254020)) (node (lf 1071961176664260774) (lf 8043555121041219354652) (lf 1098989367538090058) (lf 1071961176664260774)) (node (lf 16309215443) (lf 74773166686216) (lf 16309215443) (lf 16309215443)) (node (lf 13724936103172250681444) (lf 134155384815724) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1237139) (lf 963877532305375248) (lf 7231970447087142141994) (lf 1237139)) (node (lf 9076653869361651925142) (lf 7896026211044618059816) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138003407855819) (lf 134155384815636) (lf 138003407855819) (lf 138003407855819)) (node (lf 9445854496202495295672) (lf 7453331357280361742344) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1319063) (lf 1135014320159031342) (lf 1098976173398556722) (lf 1319063)) (node (lf 12953559197) (lf 8043744281021662281772) (lf 12953559197) (lf 12953559197)) (node (lf 1990885) (lf 972878680957845560) (lf 1990885) (lf 1990885)) (node (lf 8658067569) (lf 9002812825677532119052) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1613957) (lf 3506497) (lf 1098976173398310932) (lf 1613957)) (node (lf 12416524425) (lf 7084387473004291375120) (lf 8560280145480326545468) (lf 12416524425)) (node (lf 12175328519691862294538) (lf 8265123242996786741326) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 13429788193594314358828) (lf 1099000918181838922) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 6346382602072256233604) (lf 3195245) (lf 7231952430489609371686) (lf 6346382602072256233604)) (node (lf 7583670313) (lf 8264979100320919928860) (lf 1098997064119550032) (lf 7583670313)) (node (lf 14832836805) (lf 860278797688422412) (lf 14832836805) (lf 14832836805)) (node (lf 16980549861) (lf 801715503818244104) (lf 16980549861) (lf 16980549861))) (node (node (lf 101165808402568) (lf 1135014318951071772) (lf 7748524317148222898218) (lf 101165808402568)) (node (lf 136901614297257) (lf 8855364989270316662824) (lf 136901614297257) (lf 136901614297257)) (node (lf 15101305051) (lf 1004423674323501094) (lf 15101305051) (lf 15101305051)) (node (lf 68727732084845) (lf 891787498379329544) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 4362346525) (lf 1008919579315667022) (lf 7969840217733447778360) (lf 4362346525)) (node (lf 1564855) (lf 7084387489496965791790) (lf 1564855) (lf 1564855)) (node (lf 16443580645) (lf 945860937725395004) (lf 16443580645) (lf 16443580645)) (node (lf 17248952545) (lf 846753703007846412) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1140924421) (lf 3195211) (lf 972880879511109652) (lf 1140924421)) (node (lf 129205167055019) (lf 8043744265628499492880) (lf 1044942872669454404) (lf 129205167055019)) (node (lf 120959836651660) (lf 8855446081551400173658) (lf 120959836651660) (lf 120959836651660)) (node (lf 8855513644349823500462) (lf 972892981051457618) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1140973581) (lf 3252619) (lf 882796791798988838) (lf 1140973581)) (node (lf 16308953267) (lf 9150548916650155622428) (lf 1099005860212736104) (lf 16308953267)) (node (lf 135804116164807) (lf 972854491702034444) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577880279) (lf 8560036922513145774088) (lf 16577880279) (lf 16577880279))) (node (node (lf 12550627467) (lf 1080971124227833896) (lf 990885383758381098) (lf 12550627467)) (node (lf 94905178124558541550665754) (lf 6715398563727063498796) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778331) (lf 1004423674591936554) (lf 778331) (lf 778331)) (node (lf 1153060609606975708) (lf 9002956938666584981512) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 352291) (lf 1135043458626453624) (lf 9002920936257845018680) (lf 352291)) (node (lf 1614019) (lf 8855446057362144362542) (lf 1614019) (lf 1614019)) (node (lf 16040911015) (lf 107764957970500) (lf 16040911015) (lf 16040911015)) (node (lf 3195149) (lf 909804095912099852) (lf 3195149) (lf 3195149)))) (node (node (node (lf 5033517067) (lf 3293523) (lf 108858899480596) (lf 5033517067)) (node (lf 59927477723149) (lf 6715371533333206204444) (lf 1098987168514834502) (lf 59927477723149)) (node (lf 7583965263) (lf 747672311309844488) (lf 7583965263) (lf 7583965263)) (node (lf 7852679219) (lf 1098997069152944216) (lf 7852679219) (lf 7852679219))) (node (node (lf 5570453523) (lf 3408255) (lf 9003056034351061729318) (lf 5570453523)) (node (lf 2007225) (lf 7600833269868454576168) (lf 2007225) (lf 2007225)) (node (lf 16711885015) (lf 105015977410580) (lf 16711885015) (lf 16711885015)) (node (lf 136905775554793) (lf 8117369107938839773192) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 103914654638221) (lf 1080971124496269356) (lf 9002857882564526833714) (lf 103914654638221)) (node (lf 68723570860077) (lf 7084387488397454164012) (lf 68723570860077) (lf 68723570860077)) (node (lf 1013431976714764448) (lf 1004423675128807474) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 2105583) (lf 6789149493632830849036) (lf 2105583) (lf 2105583))) (node (node (lf 88859811120685952419553314) (lf 7600815242275805528080) (lf 9003056044246666379320) (lf 88859811120685952419553314)) (node (lf 963883583311200390) (lf 9150593966940080570422) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 132506789404841) (lf 1098986074036666436) (lf 132506789404841) (lf 132506789404841)) (node (lf 3490079) (lf 990868891083964428) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 548869) (lf 3162411) (lf 801731996492808212) (lf 548869)) (node (lf 127005338443943) (lf 9297915697060171284496) (lf 8560172059089269456956) (lf 127005338443943)) (node (lf 5973270597) (lf 9150449853951027707962) (lf 5973270597) (lf 5973270597)) (node (lf 136905372803241) (lf 1004413780866187334) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 11476787339) (lf 3490135) (lf 1044946171204288532) (lf 11476787339)) (node (lf 103365704237196) (lf 8043537106642709839900) (lf 8560280150977884684358) (lf 103365704237196)) (node (lf 7584096337) (lf 860288693024784392) (lf 7584096337) (lf 7584096337)) (node (lf 16443662547) (lf 122610311331932) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161436819) (lf 878287698908119056) (lf 801734199408476202) (lf 14161436819)) (node (lf 31339772796951) (lf 9297933724652820332584) (lf 31339772796951) (lf 31339772796951)) (node (lf 1794139) (lf 122609103093780) (lf 1794139) (lf 1794139)) (node (lf 141303956283577) (lf 7231952413996934955016) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 8117414157133615939724) (lf 878301994572759086) (lf 7748524321546269409330) (lf 8117414157133615939724)) (node (lf 68723570745373) (lf 7600923344060025405484) (lf 68723570745373) (lf 68723570745373)) (node (lf 876645) (lf 1099000916571226162) (lf 876645) (lf 876645)) (node (lf 2056415) (lf 6789167508031340363788) (lf 2056415) (lf 2056415)))) (node (node (node (lf 872488965) (lf 3522871) (lf 93465736462356) (lf 872488965)) (node (lf 57727112241161) (lf 7895990169053459496976) (lf 990895278289190972) (lf 57727112241161)) (node (lf 5973352457) (lf 8265123235300205346880) (lf 5973352457) (lf 5973352457)) (node (lf 16846250155) (lf 1098987168514957382) (lf 16846250155) (lf 16846250155))) (node (node (lf 10537246859) (lf 3539297) (lf 127550597431316) (lf 10537246859)) (node (lf 4362461229) (lf 6862972507520915324956) (lf 8560280153176907939914) (lf 4362461229)) (node (lf 133605361377491) (lf 990866691188293640) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104933028083) (lf 7231754255613330292744) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14429642899) (lf 1135014318145765392) (lf 7969840210036866383914) (lf 14429642899)) (node (lf 66524816023607) (lf 8043618178033072422952) (lf 66524816023607) (lf 66524816023607)) (node (lf 9224371956933029609626) (lf 1004403883113906214) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980599027) (lf 8560136001704948105224) (lf 16980599027) (lf 16980599027))) (node (node (lf 1269903) (lf 1135014320695902262) (lf 9002983983354093436978) (lf 1269903)) (node (lf 16980091053) (lf 8855419034664868462636) (lf 16980091053) (lf 16980091053)) (node (lf 1990891) (lf 101162318291000) (lf 1990891) (lf 1990891)) (node (lf 8658034753) (lf 7969822179145682452492) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 9597689991) (lf 3227973) (lf 101160438923284) (lf 9597689991)) (node (lf 1400875) (lf 8043645186436697161744) (lf 1098981670956924988) (lf 1400875)) (node (lf 14698504331) (lf 9298239990318203011150) (lf 14698504331) (lf 14698504331)) (node (lf 7449927727) (lf 120959097602128) (lf 7449927727) (lf 7449927727))) (node (node (lf 9731956875) (lf 3285391) (lf 8560118003799113007142) (lf 9731956875)) (node (lf 7583834153) (lf 7896071240443822080028) (lf 1099005860212703312) (lf 7583834153)) (node (lf 134155184308434) (lf 1004406080392364044) (lf 134155184308434) (lf 134155184308434)) (node (lf 8121147507) (lf 74772159561736) (lf 8121147507) (lf 8121147507))) (node (node (lf 118759605141640) (lf 878301994170105896) (lf 9002920928561263624234) (lf 118759605141640)) (node (lf 1515689) (lf 9150548923247225389096) (lf 1515689) (lf 1515689)) (node (lf 16980353243) (lf 1098983323579875366) (lf 16980353243) (lf 16980353243)) (node (lf 68727329366109) (lf 9002902895471056437256) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1319069) (lf 1008923977362178134) (lf 7305793459875714990136) (lf 1319069)) (node (lf 141300197728441) (lf 8043645202929371578414) (lf 141300197728441) (lf 141300197728441)) (node (lf 1876165) (lf 103361341546556) (lf 1876165) (lf 1876165)) (node (lf 3187075) (lf 8560172032700990390284) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11342520455) (lf 3359055) (lf 891820483057057812) (lf 11342520455)) (node (lf 1053944578930204810) (lf 8265123208911926280208) (lf 990899677409542212) (lf 1053944578930204810)) (node (lf 100948774286038799349235726) (lf 9150666047623862812768) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7584194641) (lf 1044957723190165586) (lf 7584194641) (lf 7584194641))) (node (node (lf 82209907356971112272592904) (lf 3473785) (lf 8560181054193896308774) (lf 82209907356971112272592904)) (node (lf 133603213631667) (lf 9298140883638609985564) (lf 133603213631667) (lf 133603213631667)) (node (lf 9076798001593970114710) (lf 76973062479884) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9150697582724241866934) (lf 7231889363602151653384) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 15944730714125) (lf 878297596391964716) (lf 8117396152626348228658) (lf 15944730714125)) (node (lf 138001394393259) (lf 8043564137036567134252) (lf 138001394393259) (lf 138001394393259)) (node (lf 1827031) (lf 1098983323848310826) (lf 1827031) (lf 1827031)) (node (lf 1153060609204125884) (lf 1044909887589253128) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1417349) (lf 7084252365015470014480) (lf 101162318168120) (lf 1417349)) (node (lf 1459221259480481796) (lf 7084387493895012302902) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1908841) (lf 1004418178778546244) (lf 1908841) (lf 1908841)) (node (lf 3457297) (lf 990868890010124300) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1106053) (lf 3309867) (lf 972868784883023892) (lf 1106053)) (node (lf 127005875298439) (lf 7084324422609508073488) (lf 891816085681651772) (lf 127005875298439)) (node (lf 7047094343) (lf 9298140900131284402234) (lf 7047094343) (lf 7047094343)) (node (lf 1117020816129425576) (lf 945864779774967878) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 13624500363) (lf 3178845) (lf 120952453726228) (lf 13624500363)) (node (lf 7449468971) (lf 9297915703657241051164) (lf 9003056051943247773766) (lf 7449468971)) (node (lf 12396716473473078771728) (lf 882810539452432392) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16846315699) (lf 127556167499880) (lf 16846315699) (lf 16846315699))) (node (node (lf 151734483853330) (lf 783705504496336912) (lf 7305739408983605051434) (lf 151734483853330)) (node (lf 93696104730989123407855654) (lf 7600842277067709333544) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 104575551798932480008470554) (lf 122610311200788) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 141303956185273) (lf 7969822176946659196936) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 270351) (lf 878307492130979886) (lf 8117477217419641045042) (lf 270351)) (node (lf 106115557187741) (lf 8855301941074556616748) (lf 106115557187741) (lf 106115557187741)) (node (lf 942183) (lf 1004410481391730744) (lf 942183) (lf 942183)) (node (lf 2023615) (lf 765688909715030028) (lf 2023615) (lf 2023615)))) (node (node (node (lf 4630618117) (lf 3522875) (lf 891810587452260372) (lf 4630618117)) (node (lf 10920940896786378440712) (lf 9150368766067990708240) (lf 7969939299124273365052) (lf 10920940896786378440712)) (node (lf 12101532535097922191368) (lf 9298167925027583557696) (lf 12101532535097922191368) (lf 12101532535097922191368)) (node (lf 68727060930661) (lf 972888583004946506) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 95118293082253) (lf 3260771) (lf 6936741474914936373286) (lf 95118293082253)) (node (lf 3154452497) (lf 9297942725255005323292) (lf 990907372917112912) (lf 3154452497)) (node (lf 8929206034056095482002) (lf 105012488142856) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980549875) (lf 7969624018563054534664) (lf 16980549875) (lf 16980549875))) (node (node (lf 12416376969) (lf 878301993364799516) (lf 9002857878166480322602) (lf 12416376969)) (node (lf 12416639145) (lf 7600923341861002149928) (lf 12416639145) (lf 12416639145)) (node (lf 53332555816989) (lf 1004410480183771174) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846315739) (lf 7453367386077380771848) (lf 16846315739) (lf 16846315739))) (node (node (lf 1564823) (lf 927848738507571264) (lf 1044932977333436466) (lf 1564823)) (node (lf 1564735) (lf 9298167914032467279916) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 882808887433527356) (lf 1876069) (lf 1876069)) (node (lf 17249050873) (lf 9002839847275296391180) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 11208351879) (lf 3162439) (lf 1044936275599491092) (lf 11208351879)) (node (lf 90068884532266470469812234) (lf 9298023783451228373008) (lf 8560181070686570725444) (lf 90068884532266470469812234)) (node (lf 14832722117) (lf 9150566962934502342742) (lf 14832722117) (lf 14832722117)) (node (lf 16175194319) (lf 127550328922192) (lf 16175194319) (lf 16175194319))) (node (node (lf 11745222795) (lf 3539315) (lf 7453331373773036159014) (lf 11745222795)) (node (lf 11216124825265393434640) (lf 9150449837458353291292) (lf 9003002018643323879512) (lf 11216124825265393434640)) (node (lf 1761367) (lf 891817738975625228) (lf 1761367) (lf 1761367)) (node (lf 7986896951) (lf 74774038609928) (lf 7986896951) (lf 7986896951))) (node (node (lf 6107389979) (lf 878307491728326696) (lf 93465736773674) (lf 6107389979)) (node (lf 136902151184553) (lf 9298140890235679752232) (lf 136902151184553) (lf 136902151184553)) (node (lf 16980386013) (lf 1004410480452206634) (lf 16980386013) (lf 16980386013)) (node (lf 114852675792889672658419804) (lf 972852292208951304) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1319057) (lf 1080983770423492698) (lf 891813886658396216) (lf 1319057)) (node (lf 1153027620231151776) (lf 9298023799943902789678) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7047274535) (lf 891820491177246788) (lf 7047274535) (lf 7047274535)) (node (lf 3293443) (lf 891789697402585100) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11342585993) (lf 3211601) (lf 1044942872669356052) (lf 11342585993)) (node (lf 3020251149) (lf 9150593946049359642640) (lf 7748542346939895201862) (lf 3020251149)) (node (lf 113813078204559) (lf 105014501302310) (lf 113813078204559) (lf 113813078204559)) (node (lf 140753663541480) (lf 990910678095855704) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 79724123619464) (lf 3219847) (lf 1044926379995037734) (lf 79724123619464)) (node (lf 12685090995) (lf 9150666010240467468316) (lf 12685090995) (lf 12685090995)) (node (lf 8120901719) (lf 91265840758804) (lf 8120901719) (lf 8120901719)) (node (lf 66528306077753) (lf 8560054936911655288840) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 51129237020685) (lf 878307491996762156) (lf 7231970451485188653106) (lf 51129237020685)) (node (lf 9224227824150619963546) (lf 9297942734051098345516) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 106390194929471084095537232) (lf 1004410480989077554) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 1007727) (lf 828739301008375820) (lf 1007727) (lf 1007727))) (node (node (lf 1368103) (lf 9150287701274697891856) (lf 8560262128882793775160) (lf 1368103)) (node (lf 5839118407) (lf 9298023804341949300790) (lf 5839118407) (lf 5839118407)) (node (lf 66527500754985) (lf 1004423676336767044) (lf 66527500754985) (lf 66527500754985)) (node (lf 3277077) (lf 8560235083095773691916) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1138823) (lf 3195187) (lf 801734195516096532) (lf 1138823)) (node (lf 1035927981128999046) (lf 8264916043329066860560) (lf 891816087560699964) (lf 1035927981128999046)) (node (lf 7047012361) (lf 9298276008120105762874) (lf 7047012361) (lf 7047012361)) (node (lf 7449976939) (lf 990900776048754758) (lf 7449976939) (lf 7449976939))) (node (node (lf 9887580933094851559428) (lf 3293533) (lf 972892974139195412) (lf 9887580933094851559428)) (node (lf 131403384971407) (lf 7084324429206577840156) (lf 990902974870585418) (lf 131403384971407)) (node (lf 12470512451469747699730) (lf 1004411577682149384) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 68727597867123) (lf 1099005867393450088) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1237015) (lf 864770297789153296) (lf 8560118005998136262698) (lf 1237015)) (node (lf 101717107859607) (lf 9297942731852075089960) (lf 101717107859607) (lf 101717107859607)) (node (lf 138003542139083) (lf 14966161428) (lf 138003542139083) (lf 138003542139083)) (node (lf 9445854497302812229816) (lf 9002839845076273135624) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 778263) (lf 1008913530592428078) (lf 990889780731052082) (lf 778263)) (node (lf 16980091067) (lf 8265069181109560524844) (lf 16980091067) (lf 16980091067)) (node (lf 106994141370981130044981282) (lf 122607895183416) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445859000902036996286) (lf 801717704855011340) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 13221568645) (lf 3375425) (lf 972875381952888852) (lf 13221568645)) (node (lf 101716168335497) (lf 8264961079325340647440) (lf 8560262131081817030716) (lf 101716168335497)) (node (lf 12175328519692063694914) (lf 8265105228598277226574) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13429734148749317144620) (lf 111057922941002) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 10537246853) (lf 3260777) (lf 801732000385220646) (lf 10537246853)) (node (lf 7583686673) (lf 9150404801462079504412) (lf 990910671452045392) (lf 7583686673)) (node (lf 14832787653) (lf 1099000913752653832) (lf 14832787653) (lf 14832787653)) (node (lf 16980582645) (lf 9002641686692668473352) (lf 16980582645) (lf 16980582645))) (node (node (lf 14563942537) (lf 1008913529384468508) (lf 882798992701292586) (lf 14563942537)) (node (lf 12953526455) (lf 9150449844055423057960) (lf 12953526455) (lf 12953526455)) (node (lf 1567305453124927516) (lf 1004418176765280294) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 16846119099) (lf 8560172030501967134728) (lf 16846119099) (lf 16846119099))) (node (node (lf 8191210140627507527822) (lf 1080971125838446656) (lf 7305757431078695960632) (lf 8191210140627507527822)) (node (lf 516143) (lf 6863008546213539004462) (lf 516143) (lf 516143)) (node (lf 7852630117) (lf 105015977574460) (lf 7852630117) (lf 7852630117)) (node (lf 17249018097) (lf 7748479264659274694668) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 13356032135) (lf 3457353) (lf 891816085010481172) (lf 13356032135)) (node (lf 102815948431499) (lf 8855364976076177129488) (lf 8560199085085080240196) (lf 102815948431499)) (node (lf 14765605060) (lf 9298167937122211463254) (lf 14765605060) (lf 14765605060)) (node (lf 16040911055) (lf 14966161488) (lf 16040911055) (lf 16040911055))) (node (node (lf 13892968591) (lf 3277173) (lf 846767996659007526) (lf 13892968591)) (node (lf 11289920815357025861650) (lf 9298086840443081441308) (lf 1044956067077619804) (lf 11289920815357025861650)) (node (lf 103367511432038939215052822) (lf 122604942393356) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712130791) (lf 6936723444023752441864) (lf 16712130791) (lf 16712130791))) (node (node (lf 14698127515) (lf 1008913530189774888) (lf 972870985248866346) (lf 14698127515)) (node (lf 33539064487979) (lf 9150666016837537234984) (lf 33539064487979) (lf 33539064487979)) (node (lf 16980353181) (lf 93464864358442) (lf 16980353181) (lf 16980353181)) (node (lf 139105067245757) (lf 1098953083654373384) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 15100813457) (lf 1135030264486920288) (lf 891813888537444408) (lf 15100813457)) (node (lf 581699) (lf 8855401021365870575662) (lf 581699) (lf 581699)) (node (lf 15638257863) (lf 909834883244310596) (lf 15638257863) (lf 15638257863)) (node (lf 3211529) (lf 8560181039900245147660) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1812045835) (lf 3195219) (lf 972886377069330452) (lf 1812045835)) (node (lf 4094009357) (lf 9298275985030361579536) (lf 990900775847329862) (lf 4094009357)) (node (lf 1071978770998018190) (lf 74773166194696) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 17181843688) (lf 1044957723592818776) (lf 17181843688) (lf 17181843688))) (node (node (lf 1204243) (lf 3539325) (lf 8560262118987189125158) (lf 1204243)) (node (lf 16443220147) (lf 6715389554328785485864) (lf 16443220147) (lf 16443220147)) (node (lf 1777879) (lf 122607492284436) (lf 1777879) (lf 1777879)) (node (lf 113643749955258445950943288) (lf 801715505831755784) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 85837127663781805736280084) (lf 1008913530458210348) (lf 7748479285549995622450) (lf 85837127663781805736280084)) (node (lf 35738222026781) (lf 8264961094718503436332) (lf 35738222026781) (lf 35738222026781)) (node (lf 106390194929471083827036192) (lf 97862910869554) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 115457138689183988937637950) (lf 76971182817292) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 30239724199943) (lf 6715371526736136437776) (lf 990893080339775544) (lf 30239724199943)) (node (lf 118211393151111) (lf 9150548930943806783542) (lf 118211393151111) (lf 118211393151111)) (node (lf 8121032745) (lf 107764958199876) (lf 8121032745) (lf 8121032745)) (node (lf 3490077) (lf 972854492574449676) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1597579) (lf 3326259) (lf 909820588183601172) (lf 1597579)) (node (lf 2751782921) (lf 6715398548333900709904) (lf 8560199080687033729084) (lf 2751782921)) (node (lf 7047159877) (lf 8043744292016778559552) (lf 7047159877) (lf 7047159877)) (node (lf 7181262891) (lf 1044957722384859206) (lf 7181262891) (lf 7181262891))) (node (node (lf 9887652997286160605188) (lf 3440993) (lf 118754504278036) (lf 9887652997286160605188)) (node (lf 1071961176664260750) (lf 8264916049926136627228) (lf 945866979670638666) (lf 1071961176664260750)) (node (lf 14430134419) (lf 122604673957896) (lf 14430134419) (lf 14430134419)) (node (lf 1675407239156768882) (lf 630578715964833800) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 1237127) (lf 981891930814890000) (lf 7305757423382114566186) (lf 1237127)) (node (lf 9076653869361651826838) (lf 8264961092519480180776) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 120410684874907) (lf 860280998456541222) (lf 120410684874907) (lf 120410684874907)) (node (lf 2056315) (lf 846751502105542664) (lf 2056315) (lf 2056315))) (node (node (lf 1319055) (lf 878307492667850806) (lf 8560235103986494619698) (lf 1319055)) (node (lf 16980123837) (lf 8265105209906579554348) (lf 16980123837) (lf 16980123837)) (node (lf 1876163) (lf 1004421476508172344) (lf 1876163) (lf 1876163)) (node (lf 8658067553) (lf 6936804511016068513804) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1105927) (lf 3522881) (lf 846777889042399252) (lf 1105927)) (node (lf 15637881001) (lf 8855274904083629555728) (lf 990895279363031100) (lf 15637881001)) (node (lf 14698537163) (lf 8855446074954330406990) (lf 14698537163) (lf 14698537163)) (node (lf 1957999) (lf 115455096930384) (lf 1957999) (lf 1957999))) (node (node (lf 1171471) (lf 3244397) (lf 7305739406784581795878) (lf 1171471)) (node (lf 4362444817) (lf 8855274910680699322396) (lf 1044956066809086032) (lf 4362444817)) (node (lf 16443482329) (lf 1004393985764278284) (lf 16443482329) (lf 16443482329)) (node (lf 16980549861) (lf 828737101985120264) (lf 16980549861) (lf 16980549861))) (node (node (lf 118757994446984) (lf 878296496611885096) (lf 8560181056392919564330) (lf 118757994446984)) (node (lf 16711622839) (lf 9150512894450206359592) (lf 16711622839) (lf 16711622839)) (node (lf 15101305051) (lf 1044940128051331110) (lf 15101305051) (lf 15101305051)) (node (lf 68727732084797) (lf 7969885227341442498568) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 6509830173) (lf 1080977173353726030) (lf 8117414170323392626744) (lf 6509830173)) (node (lf 1564847) (lf 8855274920576303972398) (lf 1564847) (lf 1564847)) (node (lf 15638241477) (lf 972882535489667132) (lf 15638241477) (lf 15638241477)) (node (lf 17248952513) (lf 9002857861673805905932) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 2751602697) (lf 3244363) (lf 990895278289027092) (lf 2751602697)) (node (lf 129204361715851) (lf 8265105194513416765456) (lf 107759387934788) (lf 129204361715851)) (node (lf 14765555852) (lf 9150593986731289870426) (lf 14765555852) (lf 14765555852)) (node (lf 1974385) (lf 972892974609006674) (lf 1974385) (lf 1974385))) (node (node (lf 1140957193) (lf 3375481) (lf 8560172046994641551398) (lf 1140957193)) (node (lf 12550824083) (lf 9298122869240100470812) (lf 12550824083) (lf 12550824083)) (node (lf 9076798002144061571270) (lf 1004423672578670604) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577880247) (lf 747672312182259720) (lf 16577880247) (lf 16577880247))) (node (node (lf 14698111115) (lf 1116985074618007587) (lf 1044928579286925354) (lf 14698111115)) (node (lf 94905178124558541550600218) (lf 6862972516317008347180) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778327) (lf 1044940128319766570) (lf 778327) (lf 778327)) (node (lf 1153060609606975676) (lf 972852293551194120) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 417827) (lf 6198808649475800924176) (lf 945857082321141816) (lf 417827)) (node (lf 1630403) (lf 9150593962542034059310) (lf 1630403) (lf 1630403)) (node (lf 16577781959) (lf 107758515519556) (lf 16577781959) (lf 16577781959)) (node (lf 3244301) (lf 7969903243938975268876) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9597722763) (lf 3342675) (lf 1098987168514752532) (lf 9597722763)) (node (lf 12684992683) (lf 6862945485923151052828) (lf 945864780647383110) (lf 12684992683)) (node (lf 5436465169) (lf 1004393985495842824) (lf 5436465169) (lf 5436465169)) (node (lf 7718199347) (lf 1098997064119607384) (lf 7718199347) (lf 7718199347))) (node (node (lf 12013723795) (lf 3473791) (lf 1098969576329019430) (lf 12013723795)) (node (lf 2007229) (lf 7895981175048344272936) (lf 2007229) (lf 2007229)) (node (lf 16711950553) (lf 122608163454996) (lf 16711950553) (lf 16711950553)) (node (lf 136905775456473) (lf 8560090965708674318344) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 121508719730829) (lf 1116999921515298860) (lf 882803388868755506) (lf 121508719730829)) (node (lf 68723570860061) (lf 8264979109117012951084) (lf 68723570860061) (lf 68723570860061)) (node (lf 9445746397716005191840) (lf 1044957721042681906) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 2105567) (lf 6936723446222775697420) (lf 2105567) (lf 2105567))) (node (node (lf 88859811084653856798556166) (lf 7895963147455695224848) (lf 1098979471933669432) (lf 88859811084653856798556166)) (node (lf 1035941177349128326) (lf 9150666024534118629430) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136904835915945) (lf 1098986069003329604) (lf 136904835915945) (lf 136904835915945)) (node (lf 3522847) (lf 9003001976861882023948) (lf 3522847) (lf 3522847)))))))
set_option maxRecDepth 524288 in
private def p37417 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x159c2714319877a0c6218ec3bd06394bc61dd92f088070f7c20143ff87be0ffa1fdc3df07f50ff61ef83fc89bf159c26f44e18ace13821e5c3b907950f361dc83cc87930ee41e4457f8ac615fa979c64f25e514a62b285288a4b159429245238aca148a293c5650a4d15f62b1857c8af7158c2bd45818ac61602a0cc3df2831504619f9410a6730ef499c542b81e650a602782148feb156c2b9889d11ea1fd41d9814b265e05e405f809301d90a7e10882170bba0a7a3f8c8990fe20442402c8e5100920964128887914a221a411c8e51045509e328866ea84b073c079542390962362a10c1cb079d507e0e883cea83b4e8c46c541b8bc2176438a541980ae178c201541781a6033c0115415802a167c0f654138b4a006c10a5411877a1b6c090831ca81f156c3d68572a81b0aec15e8a4aa8170efc0659322a81300d49ec94078b3207b2a02c5d92706003c10b540382be031c0db5401837e229c0bb87f990821fe29ffd3ff13e60b0450153ff857e0b2c58153fd839e04f22bbc55b0aed4fee2ec860ea7f3193432585aca7ef0ef40908318a7eb1bd49f9c89f11c7239447140af815e06229f7cf271d6605b47664e9fa7de4fcc0b881731d3d4fce765816d1d614fc62ec860aa7df3b04752816f1e494e7e2e3939e97072e0c5678ac106ea2a8a9f6c153014a06029f5c7b10ebd4fa63d8936127ae16b29e7c3e10c5216b25c1d3cf17220ddc5c153e78b4a006c10b436d87760db29f2c19b034a04f29f1c61d00f2165c12688b3102320d440853e1834606c409e53dfa7a64f760e381a503094f6e9eb93d98096085a9ebc5e10bba1e5a9eac25106d50b560ef82d4a7a7071c09e53d1856e2f329e7c37b0702301a9e6c61d03ba09cc9a753618f624d829e5c7b507994f260e78144a78f048418f53c587be175c1ff53c38bb2084a9e0c3b903a20e7c1e6436f87760dba9dfc3bb0e5a0dba9dec629011e099a150c3bf05413e3e1dc81cb07913e267c78f8904e23ef27c7c27904da3e3a976c27725d94eee4fa89fb056a280a9dcc29d276f196432a85ac87a31f041e853b584ea01e498353b3a61e1f6a9d8c0e301ca3a8a9d7c79d0ea54eb609184e2a60f0f6430f9307274d4eae01793a4a753066c0d2813ea74f077403e824ea74b16e41f3484b9132212a9d1c8990fe14e8642687f3906a1fca9cfc03d03d94e762d085a30e714bd62f192f4a7371f040ec83cea7331ed41e747a18f420f129cbc55b0f5212342ba539583aa0f3a9c9c07926a54c362db930ca72319f407c811105aa4e3e07a87e8a71b4dc43d78796a7170f7c2b4856708051c3e0eb936e8b071f042c147018e021c3c3cb481580fa093207ac8ed102903be07a819f01dd4e2615882c71445160e2b181d90b05051e0a3925f0b764b220a3c5b70b7249820a1c143033a051a9c3c107095d0c461da8310a70b00ac0138fc2a70717040f6538183ba077c880537f80464be4174831ca6fb17049bdc28126f300e40f641758ab615d40ba9377913a4dd647a87f4a6e7048c0a253718e521c9c2d6536f819603ca9b6c3b90f760ce41e8536b87720f429b4c14d0a2511d62b480d708e94d9e39784a10a494d9641e88a3914a228a9b1c3bb0e6a4d8632587968a9b158c2a6857e8317032c0ea80ec831306240cd818aa69f165c9a7863aa6bf03e4089535d811616942d0826926b7056401147d791de1f5a38ec6510ce51c6638e877b0e314d663d8875ca6af18cc2c986a2a6ab1d1c31d5353804e038404c53518b2e4d3e45d88ed11514d363a386a2a697198c9a4c61b0c6d4d1e30e82750c6d4d163a48586a68707440a05341838e050299fc847117f237445f533d82fa03ac05e51138516444a99dc7490d451f363e688d70d454ce6372812d06394cde20d91eea66b199431b53338b7600c41f3533181f6044a997c1bf033215cc3fd88fb11354cb61ed867b01f612623f7c8c70fdd216e42d88ed0fb54cae37e87030f2d4ca60b7809ea64f193c3395325833e0674150878b063d4c8e32882a08e571cac29246ff810602f233bc5630b0518f637f870d0f2d0c5e2ec8239062e18e602982168b0f18f42c386388ce319c43be8676a643186c31d531fa63e419417e903ea63f0bfc17d9052a63b0bfc17a903ca6371cd41b55319902a23b446844758cb611d298bc3bf053d1d9e2b4865b08f11d963b287790ecd4c26003800126114c560909313866204f2988c56908e94c0e97b81b6900f4c0c403484f91da216a3e3c7c7109d4c2e002800326154c3e4768806a61b1d2431d48b5824606da43dc7cd10f51f2e3e588b4a6170d5c33e82d690371f3440d48518f962142984c61b0875205e42f88dd10f1200e40188ef102d4c1e21d87d18fa2203a982c85b260723b445d530191de200a431c5c10b8e49a214dc3bf05351f463e88862a5ff200c4778808900323b440052fd9032202e46e880a8fcf228446587e6a5f7049c0958022a5f304a40928022a5ef047c08e8022879f0ee41e752f580ae085a979c565087e11d2978c38f03960f3a977c82911f623c2035c06500d6008a976c27b04de44b2975c6690cce47ea0c3c19f034e061a974c7810ef205541b652e5a5ca26dc48c82b7131d4b9697289990566248a973c6670cd2490a972c2b505962442971c04f00a606da970c2b5059628ba96fc1c50789) (ReplayFast.packedGroup 6 0x541e3698310aa0b126c29184e3088e4beaa81c44702be149aa80c14300da4bdc0a054ff887e53eaa50d4a110d153f60ad81b6a9f71de43be94f98a4e53de0d39310a9eb0cd49b594f38ef61df4a7547f98ff205e247bc14b0e4623dc0bc54f184a64c5aa77c3b310521f4c1ae811705a20c72a76c1a70a4d22ae3e588aaa9d3080c14e829b0f1653a2a75c203054253a60d6831ea967178c02b8400871b0e34a59543f81ae50faa73c09929cb1f9442647cf8f9e203aa71c73504b20dbaa70d40d0ae5537e0d380f2a9bb031c07854db9106227aa5bc7b10e3952cea5b8251079e066c0cf94b2a9b31e14a3f54d7833e0f3aa6ac04b004552b60a594aca9a705440a98022a9a305640db54ad86fe52b29ccc1d52731533e31d94cd8fca2312a65c6dd0f2d53263248468a98f1efc1e754c58efa0a82a61c83d114615daa5ac1552969530624d85250f06138aa5fc855086152f60dd94bb0c8f0dfc32354bb8a6652e63cf8574a96f09443bc877d06de069ca3f54b584a252cea3f94b18f0a0dbaa57c14b295b1c8c1af48b58ace22d2a55c7bd280552a63df8674a94f235c41c54a590ae2282a51c4a30045528644184d6a6e713ec9b954638f8252320c9c0bf0326518aa4fc7790efa149c29293bd0946505c98b549d816e060aa4dc29b05421954133549980de073ca429497835a04f2a4ac2550c55524e97c831ea9230314235548f8e6e14a2a46c1d1069a4daa055c0ab0142008aa45c4eb29130fbca43c6d30236135a323c72302960ecc299879f037e156c44d889d10524dd446b835f06ba05dc0bc87550ea64d5403c861d0cfa03e431b88bb261e03d4454824d05aa1b4432388aea90b01bca41c1cf01d95206090831ca8ab190ca2a42eb8e6205641758370a8ff094498b48f78eaa1fe63fc88f6a8fb053c289547b833e51e60d6813ea8ef012c10a542fa85e15d2a3ac5d90429153e2a78580a8070734a0154738bae11c2a38c64308d14e5e0df9396a8df071c0c1546d887e11d2a35c1610e6e149aa34c78b09c9519e0669465816603c2a31c35f048e4c5aa30c0cd01e1517e0659316a8bb1af43ae5397a72e516e9bb8178a8b3032ca205457a6ca15d2a2ac0c308d1514e2de860ea8a3052c0bc544f8166117aa26c7f702f1512e32183ef08d551260eb8580a88f0fbc2185445a78e01c2a21c0cb04a251063289316a87f196c98b543d82221fcc3ff543b819601c2a1cc5bf0bae183aa1bc5c127f550d643d8848a8671c842885431835a0512a17c755281b235c44e43d187720f42a01c5510b014f8e40887fea7ab072c9b553c7808e01240db47fd8f9e1ff29dcc1d126d54e960cc88b0a727193c23b5391814e008a9c4c72111954dfe3cf85330ae54da637f80bd019e0a6a9b0c65105394d7e41788a6a6ab1d4c2db87548feb06fc3fa534d83ba4f8a99ec3bd26fd4cbe2ad932ea6530ef49e35325877e4ee2983c1df272105d60df8174a5bf00a40884903805a4ca2480c5b7269923fe2db935491fb0ae4a0648fb8aca500a47cc72926c123d603e930691e70efc9ea48ef85924e223d0c3b10f4123b61ea93a4902b187c40a48e584ea4e4a46ec7bf0ce5232e2ae9368914b0684992489980664cf2436c03126bd0b4e0ef82d284970774125424f83ba093a126c1dd049915d62ad857486270ed4189420183b608020fec1db03f907fe0ed81fe88770f6421d430f876a0c3a1adc3b306b50b5e0ef82d690830ec496f43c587620f121f3c3d507cd125e1ed849687e70f5c1f9449387b6124a24ac3db0929143e2ae850e8a27157428944698ac211a23fdc8410ff520fe420883e905f210441748279082209a0ccc8a503311fde45287f690b322944364835914a2162006c835001920ce41a88328fcb20d43f2481f906a207a3e7c8990f9d225e44c889690e7226443947e391321f8a43ec89910f9232646588c890d7232c43548579196215a441c8e511052156472885491af23d4479488b91ea222a415c8f5105522be47d88ae8fa723ec3e9488991f62222440c8fb1101219e47d8866905323ec414482191f62082463c8c711ad2256463889491272374449485f91ba217a3efc8dd0fbd21be477886e902723bc40948a991da22a23e2c8ed0f8921d647688748eef23fc3bb48cf92061dda459c8fd0eed22c64808776915f23e43bb4681919e1a022cbc8af0b2d22b64568596915722ac2cb48a99152165a3ffc8b30b2d1ff6458859683331ff40cc47fb8ffe06623e9c7fb033100363e9800c8f9f1f3c00647c98f9200323e2c7c500190d861d9836086bb0ecc1ae435f87660d7a288c55d0a2113562af84d489af157c26b44678ac2119a235c56108d510e61ec8438887b0f6421e443787b210da24cc3db093115ce2ad85728adf156c2b745718ab615c2a07c1c5281d50261199408a80b08d4a02472b8aca1caa9e5c3b927950f460ec83d0a75b159c9d6542d86864f029cbc1c3272d4e9e30f93a6a70f1a449c3533387aa4cca2a6c1cd0a994d9e2b29366a6470efc991531b87764c6a14ec3bf05390a8e1df82a288f315a423c45218aca1482226c3e1089911ce2b4847288e315a423844778ad211da18dc3bd06350c7e1de831e86430ef4190437187760dc21b5c3bb06d50da61dd8368895f0f8c257440187be1002273c56709cd13962b384e489c7)) (q (ReplayFast.packedGroup 6 0x862690c04d0801347e03e861f087933b63328b34976b1bb435043af87760ef41acc1070d220bb20b3c359075e00e40b39383048256321accced06b23494ac78bb505fe0f0c6944bb5ab1e34fc1ac8d25035e1e040d0878f1a8e1c542d986ef176a04f40b383bf1a3e0a9c15f806f145d347e5b6806f0566286a5dacd4702ce0ebc63d8d1f06b234943c48781273e34ac6a180310612348417a8d290ebe09cc3a48bb4ab1f0ebc01c835902ce5634ac781ed0b8a5642ac7c1670f261e041df83b900de563c5b08a0f056e19bc5c7558f9a7e059c1d78c7b1a3e0d6469287810f1e0efc1dc826d1a520bfc6a387150dde29341548bccab1b0d6465ec1af034204f263dc3bb077e56321d7ccbd075e09ec6a143af997a0ebc676802d05fe351c17a8d2106b23494ac98c7b2b1e34fc2d98308ab1f0ebcac98c7b197a33b401682ff1a8e0bd469083591a4a563c1844c7b85fe351c1ac8d2502ce06bc0d083bd07722e445b886ef065234fc63d8afaab2732f41d78ced005a0bd469080f905fe351c33e83590f021e3c37487152b2e563e17f8d4706b2059c0d781a10b7634ac9cf8c7b848204f21d7c167197a34a41d783591a4a06840d483b919da06040b683c3152d0ebe13e8d4286b3059c0d981a103520bec1788d291a4233b41ac8cbd030205b41d78d2b273e08f463d8c6f81da09dc06f89e0875f05b41ea886d0fde21249d58d4286b30d1c01c82fd1a8e0bec69481670f121e4c3c093831a7e19bc6a1875f0cca1d2413c8bb282cf1e241dd8781077e0ee40f081e902ce4dec1428d1f1a8634a41ac8d2505fa0bc46a3875f1a421d241ab8b2d17820ab4604435982ce0a1469481e903c24dec68f83bb0f261e041df83b907860d6417c8d2106ae2ef459282b10ce630121accd290786350c3c487930f020efc1dc8d470ebe1d245e78b39056219cc619416783c209ac65e8ced005a564c69295951a520e9c17a82ff04fe34846a38d431a3e16dc0b383098cfa03e43f88307864e565a0b3c5b701f232f40168c6f07760ebc1de83bf0772563c0b3816b2b322c9458d8b0d16720d641838309051e0a343a193a4ab3319f407c95990fe30b543f8881cab330ca4acbc111283a1a82ac7c02d2b1e042e3f087ef021556566928ced197a06cc0d081a9077e0ee41b9816d078606045408aa9055e03c44f3559399da32f40f08789034206a41df83b905f60bf469481811a8e05b4aca8a8115520ac456693eb2b26350aacac1e11a8e34a43c48781077e350c3af8749155e0ab454755938e922b42ac8cd251a8e1e043c783b91a7e1c5411586ef166d4cd62d89334ab1f01e404e558d81060982ac5c67f01fa125aac4c67d0d41209641284d6ab0f0d2c0a05585877a0efcac1c04b042156061d98723115d544e0cf81a72a2555fe3df948caafb1edc303866eaaf71c8c3aa54f18046505ca785579a62e0a8412a82070b5955de36584ef0de955d60eb95738f7a19daa64c0c5299155c6091813eaadf1dec3c5866e910b022403f845888d3070c06184690aed21ae0618885110221ac44d846b0ed2556aab6c1d1079155ae0b087370a49233e3cf88ceaad31ee438b5567818e0324011556582a60544ab1c06900c6008aab0c1d30f66153a1aec14b0e460d72aafc7b90ced55761d083ceaab7070c2448576aaa71b4c08d8312869f0d3caa955598542526c3be92f0a95f0e1c12494aeaaaf0e1c1bf8b8083170754065818b262e1df4a9b554b8a6605e20c5c3430316020caa581d507920e6c1c582670b364deaaaac3452aa71eec9b548f786fe23daaa8d2f900460b6c18e554f85be0db2aa6c4b509cd552e0ea83410792062c041839b0716099c03785a9015a4bdca984c45890e311256ac48708f62b52aa2c48718c554d60df814d0a5e516ea2d85728317032ca42818aa8fb51f48fd86f125b951f637686f323fd2ea60a5837f0e4651f20c5c18b2a72032c3be82a103aa54d45d4954506860f22aa4c17102e63de2aa3d211240a102491b5545877207543bf810107c6012c3bc877b073a0e2c1cd83c72a8a01a401185412a055516080804b2a8e06dc0918121095e168c9ec4ba9831654e4065877d0542012c3bf87790ef60754a9a83b9068601a41e4839d07160e6caa2804b2a8e06dc0909408953b2a745d4852f15492a7629685331539551e045826702c616840819481042d55169de85290116056c13385a90045550e2f88b5aaa8313c42758c4f0a5a316aa9fc12d09cd54f636586f8aa7705440c04101820a04040db553983aa54de1a1936aaa6b4c5c14d877d0cb24dac1a0832d27b14e661cf9398aa670e741a18f8eaa630d0c09e552f8472183aa96c155072a0602a95c3bb02aa06daa94c15506dd549e3bc8672aa4b1ea431887210a5a1d52620c47d1881311623d8c44aa47196c06b8476aa0f046ca83547d90520d7a52cc72528f9184e3098a6f08fe3102309c48908f62962308c6110b32184aa90c87b0931547e01980bcaa3b126c271551b80820802a84c65b2a1154663138266aa2f1c843aa446988d2545643588a0aa2702ec0c05511825a1392a87c12309c9503616482c31609233e2b9940d0ea5209e41388cea85f1e7ca17550da82e0a82a82d50509361e0c292550b87c60f84291550981ae0a82a4ec15503094e462aa81a5023e0474a37949d2721) (q (ReplayFast.packedGroup 6 0x1dfc728866d2b6a56daadec47b1ca14e869d0810cab771e443bf866eab731f7c3ec55b78ac6159c2b48c3708fa314aadac4870ace15a423d8c38916f231c45b4cd187c64e1a65fccd1283232faad7c04d07f9569e39b816106dd568e30d8cd38b72334a1a8c1d106a24daaacfc7b70e3554fe19d831ea71f03e433e8111271e0b5a5dac5b31769501e1aa8266a7c701140ff53bb8e22183a99dc7ef0fc14b7e43a87e89d33199c2c34e8f88c610ea729c87d103939361b182669c8f05b49984e3380f60262715c139026606da710c1570a5110ee03d861b0875382664c816d11b24e8c9984e03862a085a3e4d3010f913316662887e9b971e0c3bd86bf8d7e1d7a6e2c08d011e0dba6dec6e52a7d36de12b815d06d133f61e28d630df107d667e8d4c83e7076c0f981f50ff91f4e3e988369b5703f433f84989b4b0a2c40a4d9998f635326c4c28b154d359e00582d684970a2c1254d63907e23aa607cc0f182214bc5614d2b918e23023ffc2d7103e1ffa67ec28b02cd2e161c28b8499f316ec0188cf3109a0f9a679c0f9198933a628484988fe303e401887f099cb163c16a4cd9909a33163f9811099730a2c1264c8b9982230c31d430799ca34ac1d782f505e233a41838d8b19f236646b18d88860f33a417a8ce505f234ac1d78307199236b46ee8c8b1a990c1e1838cb919fa37746458cf2860f1e043c4875f19b20c1c6b18cc4860f059c1dc8ddd060e352c3a4821d078609e45c981e116710c1e07d867b0062059c1df83b9043a09c41458d67060e36dc5b04d67877a0efc58481e116b9358e64c8d599982236266cccd91b7a37746458d5899d30bc417a82f919d2372c6d58ddd1916359a672cce505e2369417a8dc51bba322c6b14ddd850231ea645c3c302ce08741df83b90516322c6dbc1e11619355601880fb1aa304443f788492665322e0b383bf0772322a695cd2b0b7616dc6fb4d2b9a5616e417c8e98991709b46454d2b85f237f2670c61d0c6d334e1f3933f0c6d333e1bf8be69983212c9994cab8082018264cc67b2675322e14583c316c10b3614582cc990f1bbc3504c838c3a23fa640c01d05d931d607c8110917b037c04c4167ab5e059c64088bd18ea3384acf8027195531d60b3959f190222f40b38d2b18ea009c6674c75917a31d464c95af0f2606cc3c081a101da19bc3328e47191522f664095af02ce34ac66088bd0056568a45eccc1193222f40d981a101e6321a45eccc1193256bc0b38d2b0f2606cc3c081a119a632543368c8301e622f2669ccc119a522f645e8db699a7105c2078c9a990706cc0d08ddd0b8e03cc45e8c8326f63552660d59f02cd32be657802b004e3322657cc8f005e31d264cd5af02ce34ac7298e8f081e3882640cc811932059cacf95af0f2606cc3c081a10cda394c0798e8f195e19a40728d509933330464095b502ce06cc0d0959f01e622f63c987812b5e19bc0b3959f190e199445e8d510c3a186c9f184511c56039464c4c87ab5e37c466984511c6522f60b382312b3e1e4c3c095af0cde086c69585b10cca35447018637117a1f2cad38c871c12039464a4e03877e0ee46bac2a9057e2f2a6a8c3bf0772292c51682a71c05334e3c981671a5606cc21a84790f0256bc3378e1b19563934333846301ca295a660cc812b6a56bc0b3879303661e040d0959f01da19bc6608cab1d1e338406f827b1c06199c7264cc18f261e04ad781670cde06cc0d0959f01da35d46a8861d0c3633043328e4699833304aca8cd29c8f059cacf827b1c06037c0718c9a9c07078450c4d7582ce34ac7108417195d35466a885b102ce567c6958ccf0cca09ec31b4c878b62173464386650bf135460b382312b3e086c69588c3117a1f8c3e595a7199e35d42d8866504f635442e68c870bf135460b38d2b192a354406f9595013201ec7014c87882e104c64384c1194135d646187e311764c3c03c8275049a02641dc8665056607845c74d5f9abe230a667cc75082e333a6afc7e32b353206ada83bb077e059c1de82130b42084400b82692b0a56bc3c98781280e35d46af8c81191602cc3378d551b6f03949dd4d7582ce5614ad78d2b1aea386c65584111c9935d66418c8b82ce501c1df83bd0776084c2d08211002e09a4ac281a1035e0a1c17d813c9907059ca03826b25be5614ad78d2b0f261e0405982850cde35d464a8c8f1906322c22883571936326447ac46311e935d66db93bb01ca35d26dbc3bb1b6e37dc6d6822d0cca0d5c5944db78f120eec3c084550ec64eec0728e531b6e391c33283570e9a30529ddc3bf077208b49dd55b582ce567c0b395af1a5656d4ad1d5a3195556d6ad781671a56108c2058e1aab673974ad8c0fb022156be1de8167077e08d49e155ad8816107470455ab8e121822ad4c07900f64f8e6a695951ba9187e30f93e3274d569e6958dcf2b3e105c6475407877a0efc108800f280d56961ab8b7ca80f0ef41df94070425568e2048423192956861dd83bd077e34961318d2504c1567e119958499672bd41598afa990f32cc3778c86a5bf0eec1de83bf0422084c00c92deab3b020c134559b80f20262acac3bb077e564e314808f04d1564630e88a8ab1f187c21d558d910e135a96fc5a305d9351e07c8d3f1a87507496f4d3f8b6619f45da4d2b877a0efc694c5e300ae0862692c5a1002e) (ReplayFast.packedGroup 6 0x7643e0857ea743020c13353878efa1e143ae5309839e23ecab1856529f90d463dd83509d27075c0784e3586da069418c4e07819a0754a324d798d761c626b4c14d1aa505de0df81769aa706fc0bc4d4985820b2c50b4d378f4a54f269ace3d1ca235a2698c67d05a9163e11b84130b1e4c2411b4ce981f633a2412c4d12b151fbe07d80f91af1025e0b780968b1f13043f784b518fe08dc6f3858f1049349e119807098ff08dc2078d3495b714c456d4825882e324a3f7c409046d163e2e284910f2206c40d5878d006a012c11982fd05f207b418e810927ce53c41084237846e16cc6a485b51c0e143211bcd531d2634ec25987ef07ba38d46a48d370bce4e2c698823718fe00a408887e9274603d443a88d9092e1a843778d2705e2163c16a811b10493a4e11b842b18fd38d66a98e07846e06c40d184c1027d354e11b8c7f084614362b385690a19209633f82d5092e554c36988249a6303ec07c8d530fde1a442c74ced8bce19ba11bcd611a62012c11b81b10efe068c3c6823305fa0be417f8d27079a0c746d982110efe179c11583c31c4a509c6764d538ace159407b80fb095e1fba11bcd61046d34de2b385650cf619f43f793870b1d08de698804b1a9208dc2cc8233006a07b47038d270bce4e2c11b85991a6208cc178858f01f219f401a81ed2bb604ec69d8d3f11a2235407a88bf05ae34dc1ab8d529c0f34c46a485b306461bbc71a83012b8a1fbc1ed867b0d42234446a88bf1c0d38d63ca81b503621e3417a827f063a0a7a703c5851b6634dc6a995911c4934de1358e511c0e389430d930c846f179c71a8d31009634dc2c795c5046e1fbc693938b046600d49ec947705120be46a486ef0cf60b6c16e8e930b661a846e988d107ba171c9cf930f004616b4135807304a618541268d529d2719ec07d85b50062565a69bce351a62012c0d8878d05a234dc18e8233042d39de07a81df11520b5c30a9406997f2d4423d8b3c8b1f159c2b48cbe8b0b17342e785e70b1e4e8469d813b18fe4e2c01485cd0b9e4e8469d95dd1d2612cc2c287ee9a47006419882168b0b173c2e6858f2bba3a4c2e493a11a765764aed8d231a921614af084bd1ced57860b8874b1be957762e685cf274234ec2c78423027631faaedc2fb1b654e862e685cf09d2163c2e481b1034604fc69bc347066235849ec8d30846f358469882370096380a691c2fd0b1d32fe6b894191a45163e0d881a30b1e05023f7c5670ad234dca0c8e108b1f4f84aed95c50b9a358470893a1197e03ec2e78d270b0a04443f793a3109223642c78d49098257722c7c5850b1e321a65fc0250b9e17346b08d310096179c9c58233005a00c465f8e93273e577e0598070abbb0f9c74955db83621e3418e85cd0b9e17249f08d611a6208cc9ec4c7f8ace15a464b941918fd57662b3856907f5349e2b385691b2250646934cbf8ace15a465f55d7846e4f626d2c1dd04da3692aeac08304c922de35088b70bf1574e20984091bd5574630d88a8ab2307742d89590ab9f3a74745874d1b99318e6318af0915722ac2fc55cd81fa19fc3ff55c38a5e27b2adec173013956d61ab8c0eaa8b0d5c3a58c0e98c7318c2978c68aa431b3445753a58846102420d8e0d1ac2327a9c5d38b02194e862b385690b9e173467894191a094e2e685840f1a0a35842148c78a613103c7224e978022099a749c5670ad2173c2e6850d9a5e50646e9450b8a1a142c9d24d3b8ace15a469d94191c2935262b385691a9250647144e839952358470c4e778ace15a42e785cd1a7a506470c4e678a1236aa6fac67b2b7e4cc2689d54518c10fc69f986fa821b344c0868df507e2399c749803101f6336447643f187e2344a6bfc59b04cd0fc60868df500620fc442687f30ace15941f1938718ea35fa71ac04d27150fc6749810d1bea23b40188d12821b570c74b83f11cce19ec0868e351cee12f49848e831a26218428480fb2a414c261f88e672b863a5c0868e351d261e1c3bf85630aca12f4741875d0a121d1c70f95bd18c139de1f88e672b6a06c40d193a11ced387e30d8509086d0fc674995c31d2e16dc1ee810d1c6a186c1ec95b50362159c0d18565270e35fc68981df0cfa03e425b84b31d0604fc4808d6111a2236470f884f11524e8c1f893090221570eae184bb1ccd570eae184c11ced570eada81b1034613a49d0c4d11c3e04fc6b0c5670ad256ba671c7cd109104360868d12990709d4641410d9d264e84671802d1ca2358403c85670aca0f840868e67270e35fc07c82752b8637d42278e8302de572e085809cab870f549d08ce3005a159c2b283e1021a399c9c38d7f01f233649d553a18ace15941f0810d1cce4e1c6bf80f91d2611446fa85b9274104360868ce31d2611446fa85b91a2603ec9d0c03119b20f9a086c10d1a2539462b285691aa3023c314844c821b3a4c01680fb1aa2570c9d08df5098204343f68893089e3a5c04987910efe068c0d585691d06060c3a3853b1ca219b456a53a1805a03ec1ed93a12755570eae195b49aa356d40b78e831aa23a5c25f95c29aa305bc741802d01f63542ae1d5c31ced35462278d511be957260188d50ab8f005c05e469b918e1a6aae1c4d12b8557162b3856519a1570e70f85670aca15a41fd83fd0b42005c22655c1822256fea0e86a2ab6f08242d655b58f22)))) (q (q (ReplayFast.packedGroup 6 0x33cc57c962d1b8b2c1c6798af9033605541e7962099e70de41bf8afb284229e214cc1e5053118b602683fe85330a6480986690f0a1df42e385c50ebe18b413c8b032aae2ecc11096130e92106c871462d8f0a1df42e2875f0b8e166c679827b04e2371431682211efe0bc4859462d84e209ec2e3866912b625645ac862d219a106c7d850cd8b8a171c2cd85af05e242cc2e7841b2416447482a916f274219f407c83550ffd42ce80590cd21b242bc85990b7a6664e8433e80f910860d5407a82d69b8b171cad2841b223933ce2e285c70cd2166c5818221045a33cc80590cd21b200c499995a3108e433c45f82f1266a371430e93bd215d33ce3c2877d0b8a1d7c5d9879119e658540778ea501c62862679c5c50b8e1e143c8877d2c2a3b0478c8cf30062114cb1250138cd2166c3c2877d0b8e17143af963b202609b417890b722c64e849de8458a2c71e143be836d033605541e79107057230cc1c38acca20f2d641c18b34a16f409c8b19137220e4ccc33e80f91086213407a87f305ae0dec43650138f0a1df42e2875f0b8e2c0caab822106aa584c87f90e120264ccc1788843216e03d4b1ec67d01f20b5ab09c59b2c2558ee2e3841b241158e632d95eaab4b166c2cc95a4ac6f0b041619635079e0754503838713bd58d659c8387150158ce2f88b04ac632a84b17c1552c5b0bc41b6562b88463f22b14c11300160272b13c1c901d95896ad18f1cac4703e46985621960e29e41c28afaac270bc4b0955cd858a2e3a679cf2b0e8e3c9235fccf310990a6614c86bf2c4209e4ae656218d7e0c54ae6866517661d242e385c5047a587e93084231ead555e5d98b812aae0de4a108b8eab9b171c11e925f08463d5235fc5c7047a480c2118f1e85330a6435f8e0304f209dc7f54e039f6a09ec91546bf8d7e1e143be95cd044243c486886650b8a1d7c70155cd8b361e143be85c70b8a11643af95cd05e237163c28dc506d60db413281610cb657ba35fc59b0b321afcb0895a5852a085400b82648d7f166c3c2877d05e2584c35f95a4ac271e141b5836d052a022c13255a58b361df4b0d95cd2c265864ad2829504c558661e794212aae0b240ea961793c228341bf8a1cab4b56943328bb317020de45c755a5a336453c1ab95a51701584e11685991e3e51dc14a9618ab9b2c0c5838af92b9a1994a10922b06f22bea14cc77d062a0a64b0983552c2e5844b10827921a20884b0f5621810616bc87885cf0b8e171492f92c905e20f54849919b01f24ccc33e8e771085587e2d790d12456076c2e785c50cca48b4178895b16b2416c8ba862d01f219f43ff56178efa0c54b0996170f0a1df49ff8b03160e29e4332922b070a2bec17883cf2c3b066c1b656138b364e84b0896132c2f088487890d10cca1714701cbb30e9243ca18ac7850efa1afa14cc5e70b36166414c82150cba51dc027805708e61144af042998b321e143c8877d052a0a64b0b836b06de54a418a8e03033602049ed800f01e602f2b0bc0392c361df414a96112c2608b43c287912c2e5864aab8665229e3d54ad2832d27b5555e55095571765569633282c72b4a466ab0cc22d2c221e143c8877d24563c7c33293db066617dc5d85617ac360a54b0882990b3e029cb0c9616ac3716742cc83151c0600641765619ac365864775561b8f261e440258023026a04740808151021158667aa8ef70cca0d5c5c056178f0a1e443be8f1f2c2b0cc49ed5613a7fe5732b08d61104f209b48a75611a45609c489155cd94f22c0c5838af90cca0dfc91553ff81624ffca108b3513f60b0c57d43db87b65732aafc4ff2abd187e1ec861eaaf34edcabc55278f0a549a9a6c27526994cf62d5933c990f16cc6434cab844632aa704c5b71c1121ae23f886a88d3120c234554b837e552a9c8c19d27214f6eac293da9ad314bc6b44e47805a391ab07c02f07cd4c862dc9320a69716c49a5560d8a06561aa98c1d12a6152d61cc94b4a8bb154ca2e544b88fa512ab01c2752c0557f611d95fcac171efc9b555dd806a5772a9fc1212a7d0d761bf835ca97706fca5d537383a64dca9d5c3d5275520560ee881490831eb442055f7806a57da9c9c0cd272550b63da942c9a8331fc6a0560986820eb2b03c19b034e03c2b02c6651605580e03c861d04995806a4d8260abff110c0688472aa231b94a8855fd8b7a1c249fd55fb8ba617543cb555d83965572188c6cd062157e6041807f262d57de1209382abeb055c2924a5394a6122423f8c3c94a7299c23d8a52abe71e2c3c2869327f13cfe2d2859f0c113cce799841d08224932799cf3f080a3ccaaf8c1a5033a060aaf6d5ed2be211fc2458c3eabe357b452a847d14d957be310844cabdb1224243847b14ad57ae2ed83feabcb01440db55e388fe30625f8c47f17e1119e061848308cd5786af595e12bca105caf155e1abd65784798840f1e6d57aeaf695e52bd6578aaf6d5e11e5957aeaf284292495578eaf1925cabcb1074af255e9abd2102420292c6abd34a3c20d927cabcf173c0ff55e58846102c93c55e38852104492755e1abc23d4c2048f3cabc3106c2028f4285df0bbc0c255dd84820e949c152e3a7ae4b8c10b55db8ad203340db4d3789da34daaecc89310f1564632985acab1714fc21f94ff0b02066c0cf85270f0a4c42a7ec0c3090a53c6321846aa80f) (ReplayFast.packedGroup 6 0x11ec615566f868e1842b1ac0cf2c6959b615f8c1b090630aa6b1c3c51ac61beaa2ec1a728ba0a6ab35cf471ed2102479d5669acd2280c1528a2cacd30aa415d8b129aeb35d452582a71459599e15c82a517954e569ca88fd1405598e332925eacc3598cb305665a572199495d56638cd2199c8535661a126199484856378efa58dab2fc317036d571e00795c6acbb14ac3ae565b90b223a2b2cc17b01795946b2882b105922822b2bd33f11d9595697f81feaca70a2c9a6565193e60adc57a54c3838a530ab27c4fb2a1d52fea5f8868ac9b0334a12564b87de511c26b88819102214ab23d64717215926037873eac8f0ad45b6564586120b1c5c383ef17110c261848afca94b52942bb563783ae19dab12c8df11d6208441f8313031a0f12a90c6fb10ae239aa2ec3650116526aa01c36504cd0c261f78afe853307ac14c877d05f64ee214cd63705320c240f58b8f0b8217142e383730efa1e2c0f282fb05ea2c0c38a8bb10f4e58948fe8da3239a413c8b4945d078a21040de8bab28062a82a2ec03101f219f43d383b10b5e1e143be863f106e0f9ca2e8843176603d439e952105a958de46496370efa4ee2b1bc8c906120a640f585c10b8a1e2c3be871503ca0bd4b0a9637290259041949643864e2beab1bc66723c94b8e3c987850f221df409e93e525c658dab20cb71058e2bdab1fc1c52aad58ee0df9556ac6f06b497b963581060a6ab19c19f02fa1bfc14d563187de135aa06d40d143558beb1782b5058e2bd2b17cafb05622d826e2c1c509e2530a184c5c10b8a07ac3be878b05320bec38a91fb06122ec46e2962586564ee45c743098b820bec2e292dd10c616bc0f291fb0efa5894b0d82f5214e46bc018959906122beab12c77d2772404a14cc299119207943be85c10b8a1e2c38a8bb12c4317dc581465d8cba58760d680ecac33105c2119250a6cb503c9b28840a9871eb4a618840853317042e2877d0f16232438a82992c360794b0c561b83aa4daab0cc5f12c2b2e441638b04853317042e281e50531584e37792d4ab4b2e44871c2cb14350a663c5877d0e2a0a62746c2b716d938d600e80bc91930bec0f5473f8e7e0adc15a8a0e8e7f2d841658a08853358cc16485f3143507ae0f5829911921cfc138827904f61df41e5859b0f0a1e2c2e285c10e2a47047dd912b2742020c132829521aa087474695a503ca438c1938b2105b238d2ad2c1e516693a3613c8e8c8e7f07ac14c88c90e7d555e27883f187e215da3bbc2032a7d1cfe3be83cb0f0a1e2c2e285c10ebe1c5439f8b8f17662ec43bb83c30e9247f23bbc5c123820cac6e2473f8efa1ddc3be85c50b82555c1e5874923fa0f0c2e2873e8eef07943bb55578b823a32464c5c51191535616489e08cbb166c2cc8793219a03b4aed80cb0cb9027e36686fa8137027c000809aa83f01349e25395857e0aec59a4777960e1ddc163939517254ffe2418b98a7e7073c0785013a026283c16389f2a0270b241658afa91931e143be875f03ca2322679d3f30aed33060e480b101d923262e085c70b36232413d827904e23eec922920720c244ac9d082f106aa45ec33e80f9198123262e085c70b361e143be88c90e7e404c67982c71766555c1c29630a2df05541b65013a48a481c83080311d1a2ecc58195a30e8e0b14156921f247a2dac32d84531f764eac42685410fca113403980989d1b199c91448c98efa507a3bbcb070592287239fc5c1171e2e4c33392290e924b1a14cc1eb0532171480985c103ca47ec1e1877d07961e143af873f04ee09b4800915f2b4a43ec10e93ff2c691cfe8fd83c30f161df438a92dd1d1a3a4431f8b8f17262e4457d87450e7e51f437582b125a21ddc5b088c90a02196c3358b8d09022e1a809c3472025433e065829aa167075437f50138f0a1df43af81eb0532404c13682770b361704859900122be0af486793a0a02707ac8098298a16f2284464866aa0271e143be875f0b824b748098bb32aae0bc41b6819b02aa0f3c5508385171d404e2e090a719e6218c2cd87850efa0b1c15882c920260bc48d790b7079e5874b0c50b797262d84507874b01964b5c14d90b7200205b42aa8a9699830b5c660881ca02733cc2e0877d2b4a584c8af961b2c322df41ab91ae8533170492141eb8b8a07ac14c90130b8e07942f3878b0efa1c5413882790cca0f2c8b7822b166a2d5c19386ef164244bc09095a5063d45be13c91b5083646ea809c5c52025458e50c910785662daa809c6650efa179c3c58715176219942fb8dc583ca2c0a0f5c5c51b8a0a640f2916304da1e143be875f079607ac883822b22de569488c41eb8efa1e143af83cb0b3e1e4c3c882c105860aac15e90132c6e27ec58681552a520724065825b036e07ac97b51638bce1e2c3be87150796491c8e186ef04560794871cb5705822cda6e2c29903ca179c3c5877d0b8a1c543c2875f0796438c8b18dc522de482eb198b02a2df088411590c89b8b17142f3878b0efa1c5487187850ebe167cad2836f02ba05646e2822b045a3c5401a94d4a2c7555c8b185f3058e2e428b1cafb160e0de457c50e3a48e470c377822b1609436654882b5152d43360cd81a701d942ce3be90b3219a433e1789162a19b1e143be962f2c6d42ce8098b5906fa2ca2809c2c12c6e508459c837d164933ce3c2877d160e)) (q (ReplayFast.packedGroup 6 0x196430696fd0efa1e2cb6f82c702a62e441a5974c82a7196cb7e96df058e2e1c5c685f505125b5c32881eb0cb218340a983fb1712591418982291e8600d40f6552b85ba0c72189c6cb09e21ea4aab86fb031e23a442c944a82a75bf4b6f82c7171a13c43d485f505125b5cb9c86512026073c06587930f22048c45a97552c820ca4366809f2aae237c0c681bf10422a5c189952b02a607bca4d575582461944b7e90130f160b9e1738dbd0d225d4e1989480adbf5bf414496d72e7219440f586590c1a196c3be878b15f62c0457e81c52dbe5d1457f84eb2da2227c441948b2c825d4619f94110d121c52ba2c77d0f16048c27e87130d0e138ab6fcb012dfa2bec0e287ab0cb62bf414496d72e7219440f590130c7e5854b1084f12da2227c44d888311c6219cba7964102420b9cba283092dbe2bfaba7c327013d5ce6b7e86550cb207acb9c85ad058e25baba6c6ab0e290b9e32a86590cb61e2c98183ff219e0c8400b82e704cd1356369811b0f0a1e2c441882309a95d2e16e9480ae935d1c5d684eb17455d1e27884ef173d5d166de83e3093a4edaba1c47f2e83030ca5056218be25882b9fd2fb09c9135626a950709220b44349573d893a4eb2b9dc90d0b595ce649f93b6a81b50345d85715ae2a2c02b9bca1b05662db2b84d709142d5cd6b8582a91791567e28283532b3d5cce27794a0ae630fb41f78b89024613f4272572f88f62f0a0f5d72903d55cb6194809e96c715ac5b1847b055a2e1ab95c1bf13cd563647483ef02365632b94c5c10ce15c9e09184f72a392dce23d8b72ae4b1b343d2963aae4711ec54c4d5388f628422b8cd530ae15c860438264ae3f4ae492c840924e95c7629481a509cd2d8e5b1847b16d15c6e06294a1823652821adc72306b55c662aa845ea9c35384abd54a187de1b4ca505717960a2e441568b6cae2b2da41568b8cae2747948e7840923915c461c28a9eabd357a4935840f24a55c3e23d8afcae1b17dc219542ba8ee50aab85ca49054e28aab84cb8d05662da2b83c6cd2b015c163d28576996732ccb82970705720a945115707941e0ab45045705996627cc4fa82a713f532ce65982bb058a0abc5b04cb399660afc1548b0cae070b6499c5701a29a108c89956ff89621172b7ec77d27730d0c9dc56fb82361352b7cd63529355bde3be878b068a1c52a00d4010ae95bce24696f2adeb4ffc50c56f389022842b3ed40d057a59f2b78d3770ae5354e9bb8d52addf2d5c15d8a72addb3fa43778fecadd70e2c5c056e99d563fa42118fc2adcf013423956e585560b0c51756e1adc20b0cb71c2b716d15b8651582ab142d209e1da86d3104e554a29fc53f0af55286a50846aadbf11ac36581952c615b76207924c906b14cc1c293648cd711f43d185f109de19ac41a9446adb7152c2bd56d99aea1cfab6bc48716d2196c23e8b96adab57a49305451837e0deca2856d394720afc5f654578f5a515c42056d18f5215da85bc5f1216d5b3e0ca846aad1b35d439f8a19220f441c5c7562fad1a599cb178b8f055a2daab66c4f108f6530a85bc4f1216d5b2e20e9208ad93105c8a056c788fa306285bc7a9216e15dab62c103036d5b0e23e8487172d5b063a6874923f15afe214912aad7b2e3415a8b68a5ff0a2c9f192ff10290fce2e883f2ad770a2c40a56b9a78a00fc03056b790024f8ab5ac341171d5ace14590f09f1704b418f4ea19d423e2c20b8f8cad63121c50b48cd88163f6241ac83511995abe8af913708124502b41d0012d063f22b56c54b0b015aae5c382cb14215a8e1658b872d462e22b54d0011d6a105c7ec56a78efa5232b52c4890f4a039ab51c3ef29f95a867b3926908164a323f3d5ed0fce3d52b4fd5ed2d3b3d54962841724f51f9e92f840b24f5039e0e184f10aee1f9c07353e38ba24f8ab4dc48b08fa2842b4cd1c91e1a102c8e7513ba26644ec2058eeaad2f2dc41658a0aad2b20841895693837a0e143d05691911620e2b47c55528dd5a36b33962f16055a2e7948417242d5a263be95388ff305343fc9516ad0f0d4455156858e221842b41c4091fb15a061ce9420aca314042c154d5aca20af4a6a565193be0b0c53c55cda72a59445818a19055e2daa809c8fd20262c0cae68a18ac730ffc069829aa60759cc02b963883d707940f548c985820b0c526429982b201aa0f5c8c905321df40f593b911fa599c06593f2a5d70ca45f652e3966a0c9c590465d811e11320f5c1eb0532232432e85990efa1e2c97588fd01d603a4b3380330b3e1e4c3c892e3219e51740419302a5c723f43c5877d0066167c3c2879127b6012c05195508cbb232414c92e30cb959fe5f082a914e519763be93b90cb959f650282c316ad19760f2865cac673ebc13d91fe8cbb23f40e7865ca5c7232414c81eb25c60794b19567ba3ce09c48885679860a19f43f856338f1616643be92eba6d6586c0e59395033a00e405e963305ea005c18e8216a5c707949714d759aea0b0416182ab14453c4e97591e70cca479276ad6791e26088476a5679845a087c86352e3853223240f5966711fa167c3c5803905ea073ca4092e2acd32f8c1548a74acb30204b2c5395acd20b0c15582bd13e923f69ca88fd05820b0c4fd56778276160ab3ac49f0045599eb3382c105560af45865667acce2cd41538b12ace7015c10a56719836) (q (ReplayFast.packedGroup 6 0x5d345cf4169839e5c3c3c5864b0c9a5d1c327863f0ab61e945c383b1038a2dd43658b892aae1bec5b988e911d6046c05888a3033220fcb91940f02d221025c4c32302792dd60e287a5172a2dd423d86cd064e555a5c3cb8708f65c6a26ad75b0c9a193c0f5970f0f16192cba396fd02a65c245b2974509a9284ea8a949089ab054c509864f0c7e1354b9e4b658912354a26ad6bd09aa5bd2509cb8914260acc5b24b63aeb61934327864b2dfa054c0f5878b2e2a5d1c5b1975d2e764c4ca3b975f86624ca2baec1eb2e1f1e2ca6884f72c2a4fe25b1cb632e1d5cee0a9975d0c9a193c32581eb0c7e5c6cb9c84d52e754c4e09081532dfa32cc0e79312aebb2e2457f82ad16c95d6eb7e87a102a62dac5d5962f220e28640e7806f2eae2de4bad8ba109ee5d42badc4f10c7e5d64b26d64d17315d66062847b29415d5e0909755867604f2ba8c34702855d1e278974729a20652ba6c7a70d9a5634ba7574583d61e2cb9896bd12de4fe2b9ecb87141e11fcb8dcb61170e2e24b8d8b70adab19340f5860f0ce157a6af496d4ae772d741568af6ae7316b44b382ad127d5cc6198974aadeb2d74b6fc2b314155b6e0e184830aed5b661ce939aacbb0e5cb2e56bd8c9a192c0a981eb2e764fe4b53c2b312cd5976325878505c25972b44d37903da00d40774129863a0c6c09482148feb05541ca87f4acbb1fd41b5815d04c959260d680f2ac8f25a49fc55f581621554b038182ab2306b40785569ae6e2e429e0c2b31521436624e84e29983066c1e747f58c961e141b6836f05c2099400f93f88fa714140a147a18efa1f4c9e081532d12197cb17877d0f161fd41a985030f411fd60a996890cbe58bcb2487d30fea0d1c9e981ad198142de10c82448feb5a240a996472d7a1ea43e981cf0cbe58bcb2487850efa436485b96d9068e1b0409e964f022e0dcc1cb95692cba1fd285bc1532d125af40df87a90ab61f4c0e7865f2c5e592431f95910a660d1c0a1813d09d213dc0908573090e57d4b53889f113617c485b86cb076a238c457873d2aed5b660a9968909e25af2395c1a50e555a26b4487d287b7077c1ed56ab816203c2b53cb5d056a2dc2b4dc155072a0b641b656978aaa0622b27c7850efa154c3b056458be21beab1bc2f50ebd57d65b282b5171156962e9860aab232e4c15a8b6eaad32df415a8b5eaa7b174c30447d382a61df432f95cd291a5b623d0c6bb0e2d153e32b95908a9b0adc5af4313856e28320a9c1532dae0c4a26ac1c509a90c4e32d865106262e642b081eb12fa4edc0a9877d0f162864061948d0eee2e3c5bc83b1038253445d0811b2a7a2ec419395691756074c280857f0a9e153429e8bb315422e9c1c287a1029a1f4aab4ca1903825bd426a553d8efa1e2c35483530a061c5a26ac7ad064e13b42bb84d5113d534627b973c94230b841b647abac2a16b2189ca110f561df4a6881d7062553460a987ab1422534432a865903d61e2cb1b850506921aacab454d183b20d3aa24c4a12be94f062a594489423054c3d58a1100de1c3a508c7ab0efa284427496da94231eac0a986510cb2196c0f5863f0f165a6c3048a112d5656942f887772d2e0d1c6a483fb2782283c509832707de47529e0c2cb018652845c44d49ac9e18b49b94a118f56518c0a94977865e591226ac8e309aa1a54a9e47ab82a607ac9e08a1112ee2e346a487ab0196073ca42806f06a6028c0568b7fa5ee04f23d5c6590caa06543c58bad0f5613a4b9e97468f57194432c8609175a032c3d589770f261e443c581cf290a1ddc03796a716ee33040f782052d461b341938a9f014602b4b12837725ee008ca688b7e942328440a996d780de032ca12564584065912b51c5f12e9d53f61f183df12e636f44b44a11a782054c32a865903d61df43c59637142213a427895a506a61aa438b4a1183d6196432a93c12c6e196c14496d702a61df43c594fd05960714b68889f11065a8cb6f8a1106a613f49d686870e2d5b7e101833d2c895a8e14493c12dae53f40e296d1113e238c3d481530f1656942f8974f0eee5a5aa7ed3c10cb65aac3d4878b141e556c44d886729fa5cc49e0865b141e1ea4aad889b10ce5a8c0f586590ca20a24b6b86092b4a17c427b92b8ad4f0d1c122562d85f658b2401c80305ad4f26091806f06a613f49e4564585ba0c6ab20c77d0f160d24ba65637ae760b2cb18c96f0b5904ae27184df02560ffab0ac3e307be137aa7ac3e30d2216b29e0d6a702a528465088a0b2916284a19ac33529ea080c4524f4386824f0233bc97f0b590b9e4b885ac832b25dc2d641538ca207ac3be96fd2026073c0a98b8f032a2eac1738bb10627141433b42e78cb619440a98b992dfa404c0f58b8f032a2eac1898ba107de19641fd8b030c1a5884277832b2506475409d870e832b19444be93b70cb62e6432c860d0efa18fc3c5847b0f5a07141738ba109d60fbc2bb889f1136220c433948b08d62de40ca96310d965d445d842e7838a1eb432d8651173211ec4be93b716061964306878b02465d145d896210656555c36682e716f1054e32896fd202607ac32c860d0cb6054c18983fb1e86591416385f5170e11f493c4f438cb2196c32896fd2026054c18983fb03d618347a185052c6d3d0e1848afd08fa5854b1092788627073c3be84fb0ced054eb9c865103d6) (ReplayFast.packedGroup 6 0x2aae5558acaab3f16fca9e55918bb60feaa6fc19d2c3952be6198acd06fe3012614cad10a5e30a2a50c3a727d71abc9f5544dac2a5cfa9f4c19d2c9143962e790e4a7934f249f489d4a79313c49e45449816603ba9f4c4eb13914f2627789c6a70f0a1c1b6826895572ba415a8aaa9a931b345fa46bd8d7a4e1a3fac7930f0a1e443be87f488d7020403f81b6829f11ac0a781530efa352432893b911f94d9e01d80bc93fb280423d89fca20f01441ff4d49829e11ac3be93b919652e2636583ef2d9e135a5bdc5f71669295e311826488d7053c0f5846b147301a40f6446b83d6053c235877d039e4de4a9c8a1f81da032cb17446b829e5b52173cb5309d62d1a124c08b036d053e0a7815308d60b0412482bf14e61e2c3be948d1aea1ddc51c83270cb6295c1738659068e352453083fb09de0fbc28091d088d709243be948d02a611ac464878b029e35d4161865b14860d1c173865903d654f46a4847d0be2287a235c34705ce1e2c0a781530efa52341248d750eee30c4b698a4b1aea196c60d80c30cb218fc3c58d4908fe5ccc61142e783d6054c0a7877d291a09246ba82e7276e1e2c3bb865b0f0a11ac15f82c114e628e452b8b89064e5b341c0837513da284c51f446b8efa5234124815308d60b0c524814f1aea196c5218481119207ac32c953d09e217c495c84f7143f29141fd83ef24f111ae3be948d0492053c52581531aea196c60d80c32cda30c43c587772da630ac0f5863f09e25284235482b8a025d423fad3d704310926b6b82488fa713c42758c58849301bc0e79757029e01bc0f5953d068e0924122821901925092235c78b136e308ca6893b686bf0bd41b842498ba61774122414f829e074c3be96ac829f19443be948d02a607ac3c987850f221e2c0a79367220e0924a9f833b08d620ac1af446b8f161e4c3c2879105520a9c48c835fae964fa2124c64b0c9a1944327877d291a054c0f587f50fa620ac12482bf06be28942d6965d14420dd4b66424982a61df4a4686510fea20ac325864d03d616b4b2e8bbd0ca22ee436683b50fa6288c3278bc30906030c3d2855b0c7e1e2c278955b0492226c0918867115e11ac39283ed178e129c27347f58ca21df4a46815303d60aa4153970b1466193c521863f09e25d64b878a448493288c5e18bb928925cbc5e4414f8c961934328877d291a054c0f5878b068e4d9c883814f10560924ba585ac8493054c3be948d0ca24d9c88382490ca2054c3be948d068e053c3e981eb0ca21fd40a9877d291a20ac325864d0c9e1e2c9e4835f0b5a53445bd8a1ea79307ac32887f502a61df4a46882b0c961934327878b0b5a53445bd8a1f057e28c44f18a2709da20d250fc7a514462f0c5dc8aa9178a2f1c06183b5279109260a9877d291a19449b39107068e053c3e98a1f04915126ba08bc4943f071c0a9877d291a194441587a50ab60d1c327863f0aaa2e541b98a1f06be288c5e18bcf17722ef49c886cd2b02050444d84e92db5287e0a9865110561e942ad864b0c9a193c0f587850c7e512415f81c5078a28c450f8a212e0e20daa24ca2317862f3c24185ad23c651242968bc6972b071c1a393df030a01b45c3c06729a520ae4c782bf122109260a986510efa523412491068fa728ac15f973484931df4a4683ad0ca22e54327815304920d7c5118bc3090658421afc2bf064e287a124c34716e6054a0a7c64b0c9a19440a981eb0f160aa415389192e6a293c2d6974b1466053ca2689e6829f1b343d2855b0c9a192c48c85ad076e19443c2863f170e1fd451e82490e4622cc415835f029e1f4c523544d82a60aa4153864f148603143d2864d03d6192c48c85ad149e0edc3c59119289a28f2a3cc5e70ce151363d294d116f6291452393c989da046c7c4536780de073c1a39313a92e5092977c19b29bd442e0d2831c905b52bc0a5910b105a09eca2652ed8a8214828b7c19d2b21446629994af221620b413d87f728a1442e1c394af25de55ea883d107145e0afc5e6510785520a9c5264f8d86820f2a5bdc16116f53e26297814d265d2e8e2a0956a973f14ccb78954a973709c47c64b958c46098a5c4cc2b057e29b25c3c37d142628f25bdc54126cd2dd601c86fe96e72dcc13c826d22312dce885827123852d8e9768f8894270e54170916e8fa71514a2447a1864e268a173c2e7136e0afc49142e785820b0c48c4169acfa5bba0a9c1eb0f1605a43d0864b0c9a1f4c303959f16ea05a43d087d30c0e59040b487a10fa6181c3c5877d06a61c6c27e84e906a21934327864b02a607ac31f82e714262dcc5b19759039e01bcbab964696eb59040ca4b738f42193432581eb2d7a58c23e9c7a10c9a192c0b4815303d61df43c583510fa6140c3548b6d86961c5a5b1c97327f1284e4b393f88fa75ce4b1847a182d21e840a98b6b06a258bc8838353143201bc50987d31755284e9e48ba100de0d445c7863f038a13ac3d6964d12ff11ec1f78a130aed21062e9860c82d31e840a981eb0c7e1e2c0b48b6d176225fc32793f9173653445d196fd2ad25c5c4208b7b16c655d45d684eb2eb12d8e27485012eb22eb2420c06f039e5d5a0b4c77d02d213560e996ac833351e4a12416983d65d6cb87878b0c961934ba38b630c9e5bf40a984d5039e01bc33885e701de509405f81ad2eaa05a45bb8b8d172e))))) (q (q (q (ReplayFast.packedGroup 6 0x1ea40e1848d0aed5f5e2c394cd013552ae36c84e4a5cb0e54a944e93afaa2c4c50182b316692e1ea55855125ca5f340c4839d2fae3a4cbec92e5039a15440c194ab2f9a0624af8839d2fae3a4c9e98b8700da404a5c3d7cb170e404abeec5df0f2d5f6eafd8608afb30d1c80957d7839a154497281a703055f56bea82cb056a27d2beacb0d056e27eabe9d4b30542196cac857d18046505c02582a0af9f2cdc50282cb16ad5f361d28188af970f841ee845caf93048409e5075a0ea4242b6cc3e107ba115a972c50125c9501e53982bf17614b96b6c855129560734a0392e50afd2e465c888c918614b963be80b1014e02dc1a38143028206b497b823305424b92be3c5a3220d5f160388047009a11dab6cd4ab017602c4b6c9012ae87190cba157c38802014498857c18662084abdfc04d00e15ef61a283caaf771e143bc866eaf731b04bdbc5530ec90eae1d585572f6b02ec0c457b3874e1d92bd8c34b2651557e2fe860326e1163e2c7810c822b074caaf410f822a000c08757af8bae1832bd6ca7b15160ad45404a7f86f229fabd5c39b273541d6835840920e95e861ef97a0af53023cac9954f00455e9e5408b3906fe2c92601c37915e12af655e8c02aeb73174634853115d158debb6975aaa575e9c3c2952b074e073c14396370c465ea286ac21d04564352bd4c0f12c0e032c0639386af4f02cca955713ae26471c8e6840523a95e4610e822b21dd5cc658a82b5166d32ae0148caa993316dc64c4e09805a382212bc2572f2130be3d28c2ea1b31b7486c565d8f4659727a1c7b51e8525de36f8976a9231924a4856738dbe5cc2509c73114253e2e3728f8aac9f178cb39549faa16527a285c55d0a151ffe0ef87feaa0b542ca82552baa5657dcb2757a58062568a981c5dd26055e8e8b78140af43176c2d6579f8f4a15cabcec21d045643dabcdc25102c55e662e985bf0c1949e693c924b0826497293cc41f080e49e29c7c357271d5e5e02695eaaf2b101c20f841924f15e4e5858a7b06ee2c32bc8c15d2e7d2c9e0a6814b164d2fae5f5978f864a0cac5fe4c2d984213bc616578da3de0884861576daeda0ab41638bdcaeb75d6c599578b863e0bb2bc4c5d32f0f17043065785a9be4ff2ad2c5c12b4958de3c2877d05f258da9d9c8e52766580abc1c1cf2f03537c09f4beb985a0ca45f5577f96662c7c1938b52aefb07140df8a809d533aa42048eb2aef7108c205928eab1f01f4ac7577998222e3a9e5c1d5073e4f2abbbc0450ff9025e03c8096aeeb4bdc9fe577392c6251c193894e9df319ec33e8ef8aee3231cbb7c67b0d4554ae0a7834b2a5515c60df8570aedb30ac1588bc8aeb72d4415a8b108d5f1abcbad89b70562263abadc2c7055a2662357c95d128a0ad44a743158f0a1df43af83150d5e4fe2b80d2e316ad0b9e17384ef09e22d0a775d7011dce3bbc20d8eeaae035c04214975aaed75dac7938f1908363c7abb5d76b0852108c901576ba40e107491447f1860a1fc2b27d64f2ed34fa49fe42f385e61d7aa67c61d04ea01e4a678098aecf490c2119208addf06fcb7754c9aa2a5322bb2c1bd2e455d8e0f18022a38f5c4c20d840f238d30466088aa106ea2afabb0c78b0bb604acac856c7829a14bc0bb5671ace2121cb63564f85f60bf4b274d498d963522187c6cd061d5d762058fd6aeb7107489a55b7a23a3b9420e9122aa571df43c586b70e2930461c08377170104b6197812d1f1654acadb4abd98220de41c28abc982330441bb8aecae3b02cc22c54d181663a4a9afc3a70f0a1df43af971d0d5e4eda620d4bb26be52b260bcc451882319a560cc1706f20e145604c1795e60ddc60b47aba9a213dc3d5574b93ca293ab0ec7930f22188c134961d010e06dab92d74b05965c92babcfa501be3c32100c045040127964f289e706fe28f2baac921132e0acc4da4c2f8f4e30ba5efcbdf14dd27961bc838513c95d36334866725b95d2eb9282b317c55d1e8f286ed23d15d168f09741a57a1bbc95c573f87260dba564c52d15915cf60e285769847308c527573b8f0a1df4142875ea9431e14a50971d27f10fc63d286cb09da0fc2b9cc2b513c55cd61cd8f8cae671154960473d915e1cf437a572f856e2aa2885c2d922160db2b92cc33056e2f3ab91c6cd064e358ab8ec3a706290fce02283f2ae17070cb85563f8f4e58fab85c7a50912555ab1dc7a508f658eab83c47b2e49308e51882b514e929866118a61144d4f469e8970698475c2c15b82b318454f469e882cb2e395c2e5e282cb17ad5c1eb858a6c94c3291415a8a6097bf2f7c1598c2ca7a330ac1598bdca5c35c1c9708c3105662f82970d2e127a15c1eb838a72ae3b0adc5e44a358d9628d2b8dc47b14b55c5e30d934eae2b150425784c8ae1f578c524570b94560ad45245707a5c22932b7ec2dd0d255bc63c2878b2e395bbe0a58570985f1e6c61756db87c20f7422c56d5880a4742a70c53329c15b4e1c982d91b6d0a660ae8298ad9f075ca30561d81165872a52d4a508610f163d383c498072b2c601837f185d5af63608760ad5b176c201567da4561994914566dacda19a43328f54acdb3d4c3338f66accb0334239565d8f4a1e9c6154d638f4e358ab26c0c900b1592624f84e2ac8f5994334866725a158c60f0814eac3b188c1344f339e663d3c92c840b24e9) (ReplayFast.packedGroup 6 0x11240d695190b5936366c68de9080a384a6c6c40d08323742028c0511c2e329e24d8dd680a3375c29b843f1b1a01446f285d71a423872028cdd7087e363429b84371bfe329c73a85d700a136362af855b1b19329e6eb843f1c2e109c65384b719b9329e6eb843f1c2e10dc6ff8e3100a310040288ca69c630f8c32b85d707f24c4465680d1006e528a70bcdd7087e385a70ece1d1bd210746514e1d884e10646484ca7994e4c4270bcdd70a82332a6fcc1a708de14a26ebc5370ac215742af855b1bae37e46258c3d1c3a385c71884e3019a1dec533848b0ce6317270ecdf90a6e375c70e4e318ab637e42ae85371bae157c6258561187a137c1fa89cd1bfe4c4470b84e30dba36ba70bc55d0ab6385a26fc4e109be06b43c584769c3b15742ad855f18961e2c9d64e178abe048c6254e0f83a655ca6ebcdd71bf314dc6f6c54b2ff1379629b84371cea10646f94dd78a6e15842ae855f0ab6312c61e8dd707ee37940cf80d108de37b46fc8459006655c26fcc55b0aba157c62583e32ce937b62ad855d0abe312c1f196750aba156c2af8c4b006e55c26f2c5610aba156c61e8de52622157c6258dd707ea0f8c6ff8441093a16b26f2c55d0ab6157c6258561187a0f8c6ff849d0a9d375e2ad855d0ac230f42af8c4b07c614dc6eb84770f16543a6ebc55b0aba158461e855f189614dc6ff81ad2a3213943c586dd08e236be22085ac9b431edc9934d8d88e259943278a5f0916314a66ec47108e61e14a764ccb8a42148c3c294f699630584a47453789ee157c2ad85010a6e158461b855d189637fc653931108e2033406a8a5f0802122c2eb8c530a8253ec3364ca78abe156c2b08c370aba312c4e387850a9e12849764c71ade211c2397c72f0e6616b245cc64f262114de2b0855f09ee14dc21f855b0a0230da448ce1d080a37ca29bc4f70a6d21ce06684768a6f157c2ae855b0a6d217620e8cac902f175436e85ac8b5f1ec433944379962329c40b85af086e106c4398ccb1c76106c63886630b6615842ac855b10e239b442e884f08521d2443788bb192236bc247934b006605fc06d826b017a04dc098846a90e732c444888170b5e10dc20d86630b6615842ad8429192204ec73f8d8d0dde08ac2fc88b910e66002658cca7097a205a653c817196216bc66e84b31cc219ec713887511a2321c2148da10276329a66ec5af0b6610dc33187470a6a225444b88c111b24d5a658c891102e16bc21b841b0cc616cc6f68d1b0e8e37947368dd7085232c464848919122205c2d784370836103c6e88e171a36383a448c8170836103c25e8dd0902f16bc21b841b112237e440b8cdd1a36109472f4df9884a37a240bc891086e16bc2128e5f089e38c4713881710e133762128e709123109420d8de9112233746fc84551ce137e62d78437083637a433185b30e8e39b42288e30912316bc21b841b1bd2198c2b0855b096e39c429a889110de600221bc437083637e271bc039017934562078dd099cf10a46484cb18aba157c2ad84d92b5e10fc29bc501189510e644a8536886f10942d7855d0ab639ec21b8ce7196210e471b844f1d0a12cc68a8e6902de603c7134cb1884a39ec65885ae886f109473d85af086e32c6430887b1c4e12cc734443788aa3a142288e37084a39ec2d785610aba10dc2c98429196212cc68a8e6919d221d44688c870276369a74ac7b90af53a2643e88d89cff01342e484f7080137fe2e38dfe9cdb186c43893050c65223e438888f0a69383e2598e0e9ccb16343194e3b88a6375a6ffcdff0b5d10e62b0855d0871389e2ae855f0cf6124a6ffc5990b8237fc20e841b083210146568e751c3a348426c8e650abe19ec2ae849310fe1fcc68880312b6137fe2e085991be6103c21484251ba232446f484f71a41346e2ae855f0cf614d4aec84928a6b15742ad853499d715742af867b19d623b229ac7470a6933aea1a8492996b01fc042931090e315842ae861b086d10e603d84388b5f346c4388dff0062107420d8419080a32d474a8e7f1c4e175c69084d91cda602443d884907ce16bc12084fd0c1d21c668d8871196a109c73f855d0ab638ec25984bd1d1233aa438cd1b10e233acc068e7f1c773a6c2b0855d08a212cc71d8e6d0c3610dcc09c817301160364388ceb006e3a6c2b0855d0ab610942068e951c4e199c2288e3b0c3610dc42e886f091e036cc01c2412f7d21c668d980d10e2600a744ce891cda60460b79809301f576429b58039d3615842ad9802b01b15742ad887b112a602473684b71d12602e0b78536b01315742af80fb0929601e21c888f909e223ac02c7bd0af5600e333980181c6123a16ac67f05a95ffe3da83ca887b186c21e57fd89fa52aaa2bc1c528ad349e01a804b1a4d5fee1de86db0f2d5fd602b97f4aff3074c2be51318c0217ec2d64ee7a26244d420b8ee6afef05bc6fa57f58bc60ffaa8cc6e109c90d9e1b39518afe7194499197ebafd60a72bf8c5a10b36183ab2fd65f26455fbe00b80cf042e4c8a346c3ef15ad1a2e346868b0f2d5fb636e87970d1a139abf5c0cf04cd1a169e285d7220e015c99146838d0a1a0c3cb4d9f8f6e1c726cdcd9f1b3606dabf4c6d70daa16b29eac7bb068a4f52bf3c3311f1559be1a5966eafcb06b423b485b9c66216c21d57e38db61ddabf0c7bd0ce95f7e3dd961aafb3)) (q (ReplayFast.packedGroup 6 0x169c64047ab877a0efcb9b83272de91dd63c98781077e0ee4339962e85e70eec17993bd18f61162179cdf71a9a07d413882f305f636b2179c3bf07762d7c1dc8b610f121e041b9837906ae2dbc1798d6c8ee3175c12085c10c1a183c3b5c7b70ce51d4638494528e6f13c43d285f7065207c404f955711be0634b4a46dd836a158c0d185690ea11aa607886a8801b392c3c8877f0ac615a436e810d0d7238642088ca92bee003439b475181e257b239bc45b01661aa633995ec801b1aa46f786dd021a1ae470c8d0f07ae11447288cdf1aba3a1c01680790c3a003236ece4b081e10a4741455983ba01e43e2453f84d657da006c6b91c32171c2ac8e8b097613047318e731a1e14fc0068d3d046a1aec9fd400d89a2076c022800d10fe1b7424b45598d7238642db85590e6e34f42e886f70a7e343a39bc5b7007a171c11a85d927f607b430686e904d6197c3508d2b0c6d1c1699d81108def076cbbb46dd8cfe0be46be46b98ace15a422446a98ad2392c9d28405083a043470c941f195114fe07d80f90a7d156633e867b0a7f35f4ae28e628a7b19ec24c4537acaa093226fc34d2685137629981bf119d129e35c86a90b5906460df945a80a3014428081908893175c1fd405180a2112426197f903210fd60af86dc8323157c2ad8561032230dc1fa84f708910fd62ad81910ac20fd44de855f186e157461e80510982130c24d83eb094e541437081a52a39112e1d094c68893064470e8537283e36321fbc2ff05f20db21fac0510b7a170c2cc8191112218b442e4191832211242a094fe832314f40c843118a0237b20c8c55b0aba112426e819109be14fc4e6855f18960c8c374877d0ef60144091950f275a0fd41fb84bb093e1eac0a081430a6e5fc40cf806d2622112c011419783aa0f220c8c53d089215742ad8559032231843d8866718b906462ac84dd0dee23ac41f88df104214f422487790aba06440cb855b0e0a309c18883c48e0b11242ae855b0f7e3174245863114ce381c5d2455989ba1bdc29e844900a21a543b8855d032e1dac2ad87050ab23172382c7b10f7e31843828c268def014434a87750ed61be421286f68e0b1de446f88e11042235c3a8831186e60e141bc8ae1181a4ba4b4d82d106222fe22acc55d0ab6157c62584dd0dd2014432f848b0be2299c0668e91194e16f4304453d889215742af87bd0f8214f460f8c4d0916297406682c129a22e7229ec4490f7a1374374877b00a214f427985591b1a14dc1fa86088ab313cc25d84c31872138a29ec4fb0a7d137622484dd0e6e14f226ec4490ab213743be80510aba156c4e68c5f0e0a1edc62e853f0916299c0668ca71b5e4c4239bc3230ab21c1e27d81230afb074c0a0453d889215643bd80510a7a13ecbfc84b9275915662ae855f0ab6312c3dc8c4e8a7b11243c0877d0ef201442ae85590ab6317c382932b0e0e368c2128d9c83af152c0eb857c89bb112402886950d12137429e87b90f661f0439b84e909f61dec3ba855d03221dac2af8c51183e313c56c8cfd0abe15745f98c1e8e6f112429e87c10f661ee426e80510d121dec34a87710aba06443b5855f0e6e314460f8c4f2ff214ac56c8a5117e70c8c193948117e52b662ae855f06e60e141bc8ad925d2302a528c753294e0f1239bc4490a7a1ef43dc80510d0e16742d1877d0ef6138c304819d035a15f4988844f0a6d14f626e80510d0e11243bd855d0abe156c62593ad09ba137e2ae855b0abe13dc62544dd80a21a1c224877d0ef210fc2388df92621112602886b100a214f425f853f0e6e137c26e8559089113761f183e107be31c2224c54f14a2374439785ad08924c440d984dd0f2d137e29e873709aa01442ae85590ab6273425c84c3097e137c1fa85370a7e153c2d68ccb0f061e3c36c93272fb5332e27181ad035e4c4431287968a7b014439b8cdd07ea332c26a855b0aba14f435889cd08821b0c2d64cdd80a21ac426a87370a7a15742ad8cdd19962734028854f08ee06b422085ad0dc25534a8c4cdd9a2a0142665c0510d62135429e8cdd0ab615744e6854f1995337602885c308ad332e2ad853d09aa157467393108a7b1cdc028843f199633741f1868707ea136429e94f90e6637a229ec0510ca65e846eb853c9bff10fca7c47378e6e13542ad855f0aba312c028843f199612ec22b473789aa157c2ad855d0a82312a0b0c1610e6e0db2673c0cd14ce122c9938c5c90bb339c42e8df289bb1e0c26e8df89bd3375c22b4de59176338268ac5c31a29339e20d8ce69baf170c2d64d158b7a2242653c65707ea11da448c891083634522bdc687275914fe02885c30a7b16f429bc5371bd210946f945378836106473a40518a6e375c028853f0a6e375c028857b0ef614f4a8e8c39833a15f2528c5a307ea37422bdc53700a2375c2b0855f194e14f42bd857d0f7a075c61c848b14a1329e028958b1bad1b760ad8022886f0d2c0a140519bae14dc6ff85610abe156c0288c37137a10dc2a0849b0dc2129e39784a70b5a111429044378a6e156c2b08051086e157ca878c36894f129c36e44378ab61584028855f186e14dc21b8ca71c261b7636e812a886f375c29b84370dc2175c73a8de5084e32b401b85412a3a0694a824e138ab6158402889bd0abe30dc6eb8dff0e5e16b4653844525d937462a7847108ee) (q (ReplayFast.packedGroup 6 0x2e44a0388c921c5366617d82869b1b4b9cb3e400984e200226c5c2ff0e310026145861d2bce00241264d89a75600bca734d7d84f24d126bdc2790e9219f46b6c6a31a56161a6b3c0e302da026a6aec6d909c534561a18d149a9b038cacd4d3d91de353469e4d5b833e0a826a6c2af055a292a69eca2d058a2f2a68ac39b2ad9343e1ce8f8e9a1b444c8614d01846607b267ed7150999339e059937899bf08848604cdd93f60c9c4fb4cdb85025752127c3571ace093a665d64f25ea50fc99c94189993032c1504caf819a22e2654c1230db213f42714ca1818613aca2595152fb1323e051916e9903070cb824c7b8a025fe2638c3b50d9a22c25bdc5f116f518e6090863898df0744be4481384b21cd41b842cf9012204c1674c618b8a07b2166c2210cca09ec2e785b1060e0a2c40493010f96204c0fe85f9064e0b3262ec6012fd131462d1859d0c11203610182a08ff31b6cbd847c58d9613bcb2242d3869a55b2125c2730c76201c9d3417982960dfc0bc41fb8a621fe20fbc1f7140e0b2c59c41f9a596199496641f7858e0b2452741f183ee07c46bd83af05f2131a0fbc1f11af607dc17a8dbe83ef07e40fa845519b639e40fb8e7d03e235ec1d78e5d1c1234320fbc24b03e307ec6df816703b61e241dd8781034206a41de83bf1a1a03e40f88e6f030a05c43e28d5b2b2637747178e790ec6336c1ec807b04fa1d3401682d315722abc0fb87da8f8b059c1dd83bf101907c60fc81f508aa34340fd8dbf05a207e40fa81b3034206a466d818102da1f1418081f1273e08f46378ca083e307ec0f081f0901b0d5c6c441f19cfa36fc0b387890f020ef41df8e790ebe1d245478ab903e22aba3e2c1a1035e0bf40a042d380f656f20fdc1af03420bec0a041f99cf207e473e81fb04970be46bd41fb83f239f40fd8d5b0496203440d82ff1b7e0d5c0b381af036606840d482fd1a1a366c07c830505a5092e0fd8d5b03f239f412582ff1b7d092e30e816704e60d5c12543078516580a0fdc1fb005e377466d41fb83f636fc1df83bb2b2638bc68680f91bba336c13e807b02da572a0fdc1f905fe39f20fcc5b907aa0eec1df81f91ab6564c7178ddd19b600bc9d5807b108621343f98d0d0c36059c0fd8d7b075e56ca0fdc0f503b619f407c88a90f8a07ec69841f99a1a0c1c9d58c5103f235ea183cd0d07ca0c1c67c8d7a98a303e40188cd883f318742dc83e507aa059c0ed83af060e343472e802f00f24eac07d867b10861f1498788a903f2580a626c1d102764daa61ecfd3080a3f1261cc567299530de1968216984f168c2ce860e983f032c0e496aa981b0e2c7c64ba389362e8a368c7bd0ce51b3e41485330e46052ca56837f2b0255ec9aa954b0d9e1b449a6444b8396112a605c67b01f6565a0adc15b0946148a5fcc3d12c120f3a3a7c6990c5e1d3a5f9c1a506d92fb63dd97bc976f1efc1e54a118e6228425cec39b07912b860ea955495b31efcb0d4a5d865a0f224e6c38b11d70d041e4424984c2021c12442d581fa0b52470d0010dde4012302c5ff0c0a16b2448c5b90b6a16ec96e485d8b42166c305480f8b42166c30447c9aa22593c7c5433d8c0e1edc19e871a8f670ef409296c50f571b6c18e477585b60c62179d3f90cdd07fe3e481fe83ef07dc3e241f582ce0eec1de83bf05e61dd46a681f50f5633241838d6d101e1ecc647821f050a36b41ab8bb716160c1411f8d8a901f1eac1838d6d19921dd40fa8d4d05e637dc1dd87930f020efc6f8866f0cca2efc1ab82851b591ece3d987ab060e35b4664877503ea353417983bb077e0a141208dad06ae2c2a3d9c7ab060e35b4664877503ea35341798df702ce1e241dd8781077e08746c582851b5a0bf41ab8dfd0ebe1d245e047ab8eea0bcc0b38093050e1eac10e82fb1b151eae3ba8d4d1bee07d4b0188092602059c9f18dcf0eea35346fb81f52c064c3c45d82f30c3a09ac3c993351be21dc43ba8d4d1bee07d4b01880f0fc656a404982f304d6323c65788bc8eeb0bcc3ba87ab0f6609fc6d68373077606840d483bf077206040f097928f671eac3ba8cc905e637dc0b387890f0206840d483bf043a362c13f8dad1a02060417e816d1bfa1d7c3a48aae8f57059c3c98781077a0ee43d582ad056207c43398bec8f571dd466495a905e609ac3d582b70566037c647827f1b5a1ecc46187e31a022086016816d01391ece6fb877505e609ac1df83bb2b26375430d827f1b5a06840d483b9266a161c6f8873b04820604bd347ab9bee1dd466482f304fe36b43d987ab1ad91ece1dd83bd06b20be46f18dfd1c1234023d5c7ab05e609fc6d683bf0776564c6ea8df70eea3324ad4861b07b20bcc135816703b606840d483bd077234040c0802d01f205b471987db0fca1f1446281f70c6e0ad455847ab85e609fc6d68775199237dc0d081a9077216dc2d88dfd1be20be46b687ab04820bf468081811b1605b41e18a808f570efc1dd95931baa1dd466495a907b20bcc135816703b6323c65780411c661f6c3e280f91a011dd614082f39bee0bcc13d82711b323322179c77510420bcc6c587b30f56059c0d983bd077e2d741828d6d060e024ca42482185e6362c3d987ab036607d463d94848f571e4c1df83b90e7e1eacabe91628f67059c1dd83bd077e0ee45b08b7103ea0c1413182611ada) (ReplayFast.packedGroup 6 0x139c48e46cf8f5214ac0e58907037e196c48d84810aea228c321856107be0f8c638891507661b3c48683a311621b3436589131b7a24721d1c3e107c61c7c3918725124e247c3da83a3198214a2367cc71122a0ecc3d4852b0396241c0df865b123612042ba889d11ae4dd4451889b0c86158414483d3057a242419a89130d9e1b3449388b10a8e1c9448f4c718f5214ac0e58907037e196c48d84810aea228c3218561071a243473e82bd12120cd463889129cfb0f8c1f08cb1123e1c84a1689269c43066c1e641cb8cb6246c2b0852b07c20f8c1778913076a4f5449287a50d9a072c4918643090239f444d88af0e3e388448f87210aae249a73ec7a509e215ba0e5c1cb0f7e582c9788e7d28410bbe0e582ee9d0b0744b054e7d8b520d041cd93e72fe529761cf97fe830f039c0c38e7c92df13d44b74187986e072c00d85a5030e085c177c39d14b9061e0c381cb003e16a4177936b07921df41c78e8485df061c00f9559034e072c2d49681073a0bbc3be92e91d0b099c14e4c3783960d041d0c39d0791061e0e583a107920d0405d955d0efa072c1d083c9003616940c38c369d071eec1cd97bc986f30dc1504e7f87362eda73ec0e7003e0054be58d15017939e616489389ce7099c98b4d698c8e52ea654cfff01be3d92073c91901ce194473949a9824613824b7c6d92c29253e1ef83e30d9a1b2c4cf8dbd1361039eb6c85550a5639e42cf85a501ce19c46cf81e10c1d0aee1f184f109d626e465489b081cf24c432d89af123239e473d89b50906070c061801f07ba00541ef83e107c625bc05e8095057655f44dc87a501ce15d444e937528a226a465889b31ad209e44668fc88577246415d894e9cf71ef438e4e739ce639ea73cc9b712320b0c4b78e731cf139ee4db82c312de39e60f0894e9ce726dc16489189cdf0dfcabd4e698a9239a232dc65b1cdd39c64d48721196226ca435c3ef291613ac4354e6f87be0f8406b8478922339bc16282ad122139be48482b3128939b632784709cd3055ca854e63923225bc154898e9cc3398448682a71221398615f96a68ecf035c3b34e5f838e061219cc339079539762cc85a30bf60bca725c6db0636506c094415182a2061271dc39b065a2eda718d2f52a1138be27888349c3b2a5c16289e09c0f07443df833726d537e6a1a84989837121c62043c7878e013401a97bf0196306c65fd5092bd60a8260dc3bf009a00d4bdf80cb2fa6073c45a83df2fea4bd4a1f87590662022caa84bcb809a21a25bdd5cd19662b860e88a398f7e54da1e3c04d078e21a601a80708ee32c441598b328eb3177c3728d208e6f52fca4844e3824613dc0a044318d9a1cda1e3c3c7009a10c420081cf019a03c40598599147110c61e38e0715c2593c218877b09c654e46f144e3839e519a218c3c71c0e2b84b278d61009a0f7c0e780cd01e210c40e780cd0772048c078846b00d2008c0808e12886302cc6f143c79c0e138c034877115c2593c026805b07da0f7cad783ff0b32177c1e395670eb22f2c59a8b0d1c3a2cbc23e8b7b292221a442a843109d238625e5c04d1c5e0ffa3acc0691bde38c43ac976d09f638623acc5f70ad613c465f90ef2572087409d91e4878f01341ff85df2bd656bc70384e315c2593c6b0805b07da0f7c1e387591bf238bc65f8e312cba385c27885f7031e10c442988671c762f2ca488c1a9c770ac4a788bc29c6330c41588bcc9c5f16640348dee8eb31d64a688de29bf3166403496371bdf34540f643c7809a0ffc2ef95af2bd6381c2718ae12c9e358402d83ed07be37e427b81cf07724e646f783c7068655b21e3c123078e05023acc3b9039e1f049cd84fb0afe37bc3ac87969bf3378c59a8b0d1c3a2cbc5bd847d292221a442a843109e237e26f7c12300d2073c3cb88b526124e746f7935a89c71dc42718e2f1be25f82717cae10782593c6f184e300d201341ef80b329a25b3cab395af07fe13ec2ef8e19893e4eb2271c3c1039e2b84b27805b07da138c7178de32c6e07143d680b31c62386470e84f10aee529444d85f110ce2c4ca489461167938c6a308cbe9c5f1dc46f886749c3b5cc45ab4e198f5a071416382ad17c2385e27885f72949138e1e08ae12c9e381c6f180b309c5384e27b93ac89c70f047038ae10f86593c3bc877b00d2073c02683df01e2033406395af07fe008c2d084f70782073c07880c722de581c6f184e3020e0e9c9c34e078ce21dc657086111be21dc26fec533037e50ba6fcd4d12c6d37de046844c9bdf22d43cb815d27392b865708def0f6e37c46fb86749bdf0d446f74df78bae13f46904def9bde0334b1781cf28c937be57084fd2b5d2b866fb8ae11bdd37de3db86731be3193cbcb4def839e37bc8b79586997f58dc23d9671090e2f4c1568cbe9bdf02ccb174ded85fe0a1a6f1cde32c5d37a641a89de9ab7356c1e74de3a026053c664416982d250326eec38113e1375e59b8b2b06f22d6a615ca75058a30ca60ac77b26d5300e1628c2a957f52bc6018abf070a3052601c3771805375650c93ff175537464f682b31559373e0cf877d262d36fe6708807102936be2a584c49b5b564c1c997a89b471b64b24471b8f161df438d46b38d4e1acc2d64d9d9b3a19a4b314d9da4ba199c9344d9bac264b425c8d7cf17220b241638a4c972329cc1628c309193)))) (q (q (ReplayFast.packedGroup 6 0x19dc4d689252886266a1e9c1c7123a006c00a83df06460c944d297c900b601c49c989c104560f4a0dcc3c12d020e743df81b887e3167c2d2860f07e20c8c195832901ce0aeca0996810ef61efc99489a30562261a1f8c91d07ba0f7c0ec8919072304ecaf041d987ba0f7cb894021832a0084494893b135e24d40ec85f7038a0cac16383f1127211ec0e5893283b324a407382bb125a07441a182b12c1624e2010c1950f3e26bc48e81bf0a6615cc44f88e300420dcc1c3838501ce0aeca0981d106860f343bd87bf265207644da893e83b3039c0dc81d9132626644c383290f89076648e85f705625cb44d141b993660ac44ec4021832a26bc2d5859f0b5216941c88021139219dc4b181b91382196c4cd82ad136906e648e85330f3e06fc2b9889b10ce227c42a847b07de52444cd80e7106a08ac11483d280430e444d781951362076448e85330f3e06fc2b9889d11ae226c433889f110621540108953127e26d41e088352ee60c8c09081b912124ff402d866b12a211ec5c483d30ede1bbc3a9466b87be196c9c986ae87a711eca2341b9923a20d41918905127e14cc3cf81bf0ae6006c1e9801501b60b2c03889110c8e257409e86511292067ca3f4021923a14cc3cf81bf0ae6227446b9375113622244d781b9004219ac390814d27125b1ca9a951726aa50cc03d802d01f604443f687df117e0264164934880430f8c1f08cb1282a16ac01080e70576504c0e8834307360f34180877b26520bb2335c89f11c624744e289750d9617dc37d832b129e039c4e782b113290e46135941483b32474299879f037e15cc44f88e307c20f8c34a84bf119e1c7c3908521138a27444aa85f72aed06e61958834832b26c46de8937135e271c4eb85ab0b3e16a42d281b9136e06520dcc55f13aa07643cd8bf9123a167c2d289570c1e17dc0dc89d3173e0b24490839100b622c44de847d288e19ac429885711ce1cf21c8c3dd07be57820dcc3dd07be57844ab85f7003600541ef83e1027601c465789bd07de47541958ad9057506566de893713aa24742d5859f0b5216940ca81b9072255fc15d81bd2e46268498a806f1b7d0e464ea8dbd032a0d1c49b801b0b4a274c79f839101ce0aec4cb8bed18de42da5f6c06f17e50e4648e81bd2e46268498a806f17d906e60ca891d0372073c0e8813705765c8c4d083912ea906562f385f113a655fc15d85ab0b3e16a41ee85a507be07840ca82bf124201bcaf049af89ee26ba6dfc921057e07840ca4dbd8aaa5b6260ac20303c25fca0ecc3df07c61b2c36681d893730e54a4e48b187be0f84b32464592ce0edc32288b10d961b34a7e49b1923a24623dcc0bb2f9915fe3dc857e923b0f8c274891d136230542b589b9279133060e3818118e306940a049b989d226e260ac54b1362271c27484ef13722752606c425249d0ae615c82ba97f30ec41db80e7132d2fce15b892097db0b2c4904b9f8c8619144de865b132d28e642c9470937715542a9893c93730f741f186bb099126de1c38385032a26d668a82ba8e5b1cb435bc7af0d6e1d7a4d9c0e705762fb44cd49b189d226be1ef83e31351263e36d831a923f03f41ab82d725fa4e9a48cc91901265b6a48cc91f003624644c79415002a577a4cfd7711181263e1ef83dd187a3f924b7c6e90c1d253e191832b1cfe0aea498c5b50cca36fa48fc3dd123e496448f83dd1232090493183df2db9247e48c824107be247c48c824107ba0f7cb8f492fae3e247e202841b250524761ee84c492330f741ef8f32922b1e7c5cf490d8f760f2a483c95307de2542452c34b0c1d1f0698793a68d9f0b6418d83190f062fca288c7830ef21c5a100c5d104010e46090833b0406229409e433d867653cc38e4335ac6219ca181c40b1f9d0aee15d89bb030f0f741f0818685df1b043b242bb857624c407382ef06065b6a177c2ef2db50c0e05d8e6285df0aec058893085770aec18889b485770c0c17789b90f36253c073898f076e0f841f1855b037e14cc15d85731136228c45895811ce10c0e073898f07be0f8431f864908e226ba177c303022a26d43cf853305de26cc39082bb029a25bc4d881bf0ab6039c4c783b70ae63e2444d811b1112267c28885030db65ec42699413115e0cf432289b68607039c4c783df07c2030406289192cca26ba177c5412a16066c0d2960c83970f7c1f08e6c830f154c22b40e7830e039c065942500de50520c3c0e707ba0f84b8e40e781ce061c1c882ef0606006c2d281cb066a085c991819f14710cd63df8651003e16a41a09735181a0cd4b0541cb839654cc49c8d15058624aa19ac19f1ce50bbe073839105de54cc49742ef81ce0cb419a8391030e072c177892903a2582c73c42ef85de039a1c8c0e71a2a0e42240c1d1066e048460a831c87471e2c14e439182ca007c00a80bd2db507664d08dbd138d072e0e58921072207642a8890683b34e6c0ec839f124d07660b2939b0e760e2c3e081d917f250521c8c1cb2f5624820e5c1cb12461efc38e41cb8396241c0df865b123614ac32187a9090215d444e88a311ae1b3c49287bb0746243448e891507220dccbde439187c60f84658891f2a4a249c1c88bec923b1ea4295837b123a154c493491d8c6255ea1d1c7bb0cb6246c2b083df07c60e3448a83b3074622c4362839b06720f3c489819d0da6) (q (ReplayFast.packedGroup 6 0x534a1996912d252706b2784752fe926fe02685a4859f09bc1679602937b03ec24c49bb8bb2175c02c8022937330745f78ad12e0e30d24dbc7a7119e0c9c3669624936b55ac2298cb093671e2c3be8714936317642de870326561a0c31385ac8bb7176cbee4015802a36b2359c0150d6526be00a8e5c935b0054a8649ab802a4d7a4d3c01518b9181600a8604894f0054253472f802a1cba40bc015102d0bce00a82f287eb00541fa49a5802a5f424d1c01529a5268600a955e933b0054bf4499b802a524a4ccc0152261265e00a9774862b005418a412d802a04b24cac0152ec5264e00a94a08533005414c4991802a2dfa4c4c0151729153e00a854e930f0054af94985802a558a4bfc0152ac925f600a956692eb0054abc4973802a4eda4b8c015272125ae00a950092d300549fc4967802a4c924b2c0152719258e00a937092bb005497c4957802a4bda4aac01525f501ae00a806a8047005401145ad802a16b24a9d6e52cfd254633395a2929f1d1c2c3490392061d1c3f087e5118e2314351859311fd252607c867d0ffd15262a48458921306fc4844915837e24521eec06507b9006e366801a8f8b1e8c3e248ef91de5f521d0c4eb0741251e27a8da2928b1eb4b9e43398f760ce249fc651101924f62dd960e866f0cdc6374775824a1dd215dc083057501460288d08927701446ef493980a2327249bc0511c9d24d60288e4892670144699492d80a235da495c0511b2924a60288d56924f014466a492580a23952491c0511c5924860288e3e923b014472c491b80a2382a48cc0511c85244e00a9416922306fca0049098f3e5382483c7a72d450ae627582b8920b1e7c88c48278abe209a30fc1dd0c3d23ae36f933c919f1e9cba7454988be152422648b18b7218ca416c0cd26211e860288db88edf07544754755833a0f32390c77d29ad1c7e09197fc81930a6c3be819f26d502ae00a81cf0192018cab180ab29b9032600a80ef284a032405546f98f061dec1c58e2106d91bde3d2809e8d5f005403797748cef176411d93d88cd700c42dd95988cb70db41b486272ba919261198d2701664e7a2d2c03700e1167e79985a50b3e10642038f3c8c8b00543988735226116ae77c8f030cfe3d722d4c5a9082a109c93b45a99ea210347a045a58b3e3cb42068f308b3f10542138421249515be7da922702de416a1f8c1bf037a06ec52443e38a661d521f0cd3d1d250f7e1ef8f19082e481a1efc40b08123c9a1eec2052c990f4e3db942687431924bac42bb85060d9a00ac0150a0626c215ad4db291507663db86070e29072e2e880fb0ded06e6211913e832b1b6c18f41878f161dec33940e78f4a15ba010c6cd064e1be200fd52b0ce5006e2fb83292e1500560c383dd07c600542808dae802b065400a834700360084073865b03c206e400f834701ce196c0dc85a9057e0b040e596d7124a246cb6683271226080c9fb82d92fe5072e49189d9137e073c03796cd2f921e8200fc65b068e16ac2cf801f0b52169433b89712d9a0c9c4b4820327ee0b6413394e8837307143cf89af123a0dcc1c2838306f224ac48c897312e225ac0e3847b137215dc25f889f0602220c16c948b12d1039e1a381e101ce06e415382c1133106e64be82b512cd039e0e2879f135e24741f080e712e6259c15c8971195e3982073c3df07060a9c730899b039e01bc9c997c91322261c19396cc8043006c00a8347032a0aec0e883c900420aecabf80e706e60e741c5839b0f3e06e449c8999135625f4299882c83731e7c2ad891d0b56167c2d485a5090e5b4444e88a311ae06e433b896b0e4619120dcc79f0c620aac49689890a6639ba010c2bb2afe039c1a381bf2ada34541ce892b125a0aac49c401b802a0d1c0ca801b038a06fc15d8d0f1279006e00a8347004224f40e3801b07420aea00dc015135e272c1a381950372276c79f81d90036249c15b8ca107a506e6010893d038e27744d789cb0d9606543d28015123a06e40e5963f0aee006c193889f124e269c42a931500b6511c15983d39386196c4ce41cb88f6072c4e141b9804224f400a834707ba0f7c2f381b9238e071c4ee8015068e16a400d8327124e269c0908141097e0acc4dc8c15133906e601083dd07c626ec2654021802a26bc4e589dd068e06541ee83df004206e42f391c68043005400d89270042039c15d899d2afe0adc4ed401b93ba0d1c00d85a5039e01bc98a89a7064e039c15d82192afe3cfc12240af80de4ff2010c927057e07844c24015804227744d789cb0d9606543d28965123a17dc057893d037e06e419580e7057626740e880151162270c15cc64912fd06e636583df07c258ecb8589c32cca249a057c965015e54cc15c40af935e272c36581c7002a05944c283a5137602ba00ac9650bee006c00a892700e25c2c98a8329134d00860ca89af003600543cf8021038e39a40dc895312c6255436587210a5a0fc4038890907a64c5449f894710d625444da865b12210fc648e83df07c20fc444d856f08f659944a843f190ce22c44a8890708f6524460f894487a71e7c2ad891d003600541ef83e100e2242498a955b128e226c1da886b115e254431f82bf08f20aec0d69530837339a44d783f113922744296891d0b56167c2d485a503720aeca07889f10aa0b1c4ec83d326ca0e0c1bc82c5055a) (ReplayFast.packedGroup 6 0x161646987cb11b24e8c46880f504021e3411b877f0e2a4e2c08685850f22158c2b486ef0b66043c0b781710fde19246a0866d044a305c2fc86651cad1fbe100938b021a08dc3c881b503621e3466382f5063a330cb11830518fe5024025823304fe4c5c10847958982050235fc2010d7e00c49c546bf84024e2c08685b507ce21343f983e5046e14ac35f84cb2b8a4f846b08c75081235c235fc201271604342da83e7109a1fcc087817105f231d417f8d6a840308dc0d881a3040204f211cc23b0a064fea100c201046e1e440da877f034657dc12082390c924df405982a326d619cc1f04239848208043ca852b036a068c22d80f10aca15a42d28503002e5fc42264201938e14ac11c84cb0fde2b9c10080312b8a24f46c386bf11da3a7249ec0312b8a159c2b28cf92b9203dc257867916fe360a100c1b1046e1e34ae2831d0cee33ec68e8cf719e216ec1828201127a2b7c65d42018cfa159c2b288431092200407a88c7040234c4350821b01ee1ba461384ae95cf1fbc29582390996271c573840b18f12b9eae28ae701f2102c6424ae7ab92102c65b47ef846e14ac11c84cb2b8a340c7008d6f01f219f43f78111274623644808dfa8fdf340c3f7802d199a2b7eafb87f1850a0c0211cc795046e14ac3c881b5034606ac11c87ef2bfa1fc46c78d031a5e00b466682ff2bee09040c28db105020a840b88d4f043a0a2c53d47f18f2a57f411b852b0f0e1dfc0d181ab006233ec67882ff04824dac0c28cff0d820fdc10e83c32f4d1fbe3f78031005631e23f7cd030052324a11cc7ef1a060bfc6d881710a56068c0d58185138e1b0411c874d1bf51fbe3ca89c7046e1fbc1f388ed0b124f84afe82f91b52345c6c187f11a891fbe17c884d0fe61fbc2028d0a8fdf1e5425a87ef0221271e3ca86b91ba6271c25a8d051c2200c407d8cd90d72341401888ed1c49271e35c8dd30a5638a42658d052b8a33e46b842d5860a0b523cac2370362068c0a0470b816202ecb46468d8d1a32942058dea8d1b10542038c92861b17643064237846e271a11cc5670ad21a3456f423784720c3438582fb046214ac62e83e9273e1ee43ca82370ace15a4a0c81ef0ac62b9c69d8d050ada2bb40b88db295cf103c08685d91149271e11c830d0e160bec118852b18ba4e7c3dc8795046e159c2b494191c8a38346858dbb15ce05c456f47958a5631bcae74239861a07bc3ca87870efe08e2385c2370a56133211cc9c70b1e16f4385952e846f04ec18681ef0472043411b8417061a07bc11b840f193d08e61868c8d0a56159c2b28711047217649fd8c270b7e132c69184ae991b07bc3ca87870efe271c2c782390ea131ce0d181b1027d310eae985670ad237ac6e9842b2b5e324a543c52d150d303e1a18cb2887b10f4005853c95cf158c2b484eb07de310a56bc171021d27a62b385651b06334473547618dda305a389c6a30b264c32186c30d047e08f417e81b50f220a8408695bb0a561e1c0da877f0ac6068c2b480f30eba57b472d8e570e8e199453a834d2e490f3e4f889e90a5a27aa186c2fd05f60f3c18682f10e261e1c0d5836d0efe14ac3b081a3030a4e2c0868503027656ec56b8dbb0852323256bc171157e26e62f885f515191da62da803107cd1c4e18683cf0f0e06ac29584c72b8a0db4266939f0efe1e343898761034606143c881b50ac615a4336876928ca57b23b4c5630ace15947228dbb2a822af2186c34b0619142e15083e0861b0bc43c381ab05f60db429581a3030a317417e85c10bce0f3c19185630aca32bc1f28b950d721844307826b0cbe172418684351ca2142c3b4874719aa303c67f8cf706ae33d23b4c78703560db42b185651b92360caa28d648a171e1c0d5836d0a56158c2b28d871b9a573cada8d34861b14ac0d181ab030a32c41868dcd1d3a573c0b88587021e11963f988c4861b1e340d883210f0e06ac1b685630ace15942b48cd51b9231cc6c18e251a8a38e43a58abd02e226e40e28ab9151e2b5c5738adf15e61e9c366830d0ed211942854cd58b6e1d1c4a788c311824e8c463810f0d4605c433e8d6a9963347467f8cf71a0a345c683874b03be19f41eb85b72e2d32be2e0852b0ace15942b484cb0c225fc43078c270cbe1724257801301ee00749c1844d04d611749be8caf1a3a33fc6818cf719ea345c3a583d50b7619f49e64caf995e57246d88d6f1bf6093c6a74caf9c023a74bd28e3c879f1dfc0d182fb079d3276621847f14e131be3a3874b1b9131763c3877f2d791da627687730ed20fbc23d85f72a4210b2401c01700e11b4e198831e89af1b4ca83875509ae19fc40193e2983f25a43394c1d894e1c5a4bbc20312ee078c0f28775182b25cc4d647558da65bea37cc32d0df2442c18e87790ea9264e3d8899297f355f4303964112d1264e4c9867297e70acc1628b1097db4364ac84b9f850605f437f424f8cfa16dc3a4861d0d46234498780f5049d2e5611f939e971303ec24b4b7f8b761d1c67188ec89ab1ef426a49dd89de358a4edc6d90e2d27660e38c7128dd275e4ab813e93ab0154af249d3839202c42aa89d19346060a4e7c08f0c5209924e5c0d72fa527260e393e50301271e0f793d70bb2163a06ac0d5004527161cb82591b9616b2395c371036e0a4ca1445458a8a055c72f4543893654742a1872a9387))) (q (ReplayFast.packedGroup 6 0x13c456e8c3b188e2f6266ad1e323761d348f34bd197a211fc5154c9d993a1224b8d4ccd843a0b9a5edc50905ce55045ed82af14cd331e3978526933f16dc3a3899f129d330e15782c5178932ee30d83d90b6e19ec9a89348996f4c8c6594cb18b6e1d1c4a78d2b0d4919161dd8645039132be0318b6c83970f5c0e54ca58e8e16dc0b78c9f805a37d2481c5b71205001630d83d90b6e1a8446888d911aa22a43f188bf000a076c9868e331efd22b60ed843c8e0b51ac668443d8b6e186c1ec85090cf622b42cb885f10f610f2223c02d0e0a38ca0e5c67b0b6e01ec016861b039502464be8023095e028c1fa84470121325e1dc87bf0d51324e2238522991f03c4b03810912f932168b380f9209930b6bc78c2c96db169401b81cf190a18445b6960c990b2cec2ec85d30b421694a058c852bee02cc05586732c0e00743bc8c4f85e20bec9c349c3aa8213c42758add18b6313c4e18c24991b0574643c159004532162d280371676174c2d081cf16da050425e84b30ce61de4afb80b30156581c22d801d0a4a11325b6cc8f12ad2cee2df89bd0c1a140c3db8b3b0f161aec5b64b3b937a16fc3b5c76b0c192c7e2df8881006e21ca440c64f108108e62df85e7006e0f9402d8b4309d208e4281860f0c2219342ea813b26522c7c2178873167510be1f79489110210ba63fd519295626f263cc06313f931d6038804708e631ce18889fd93fa11fc2448b3a98df367c9fd48bd804e22f2630cf230816484262ed2792e3d311ea6494ba824b04940844c43833e525a5c4c3bd024206da59ec7a50386017c70b4ae79e5603849164adf839e032c0db4ac58a061aec21b95f70e3121ce43997c495572aac243847d140221cc59d4aab96a2280c23d88731679205e40b944c93d30cc49e946f985b20e2c37c49d5a79e11624e3c25b02ba52c498b49bd8b7e183a4d8d2e306564baa4b2c9130545025e831939f012e470c11e8f29085248aa49ec8d3247209ac5ca91c3012e418a47cc053009e06da267c67b1711025e04b8f29098212cc25e9247246648fc33d88f91f7a05bc26787ed27461f7c46c8c87248648acafb826b01c6026a47cc0971e52130492384b3246619ec25e923f08a248842848ce910f221d442f88d11a3e321c8969243050257da267c02d02de4cc204bc8f90fd21fb43f588750fbe1f5c26084b3097a491c919923f01f619ec4de849719d2141c267922108a248ac7de80e1012e05bc655912d0136435c314808f1aa209aca59952304c923e601484b3022203ec91948d384d6234c92195f71e52109c91548d3884a48aa3f7c03518c11ece36c84fd0e2d1e5e04581b68e571c8c1bf84dc801b00343954795801a27523c8c00d1361176e00685da8c7b003431e478d801a38aa124c00d04911e1e00687b28eff0034bf64701801a5f6a36ec00d2cbd11ae006846a8d1700343454683801a1a0a35fc00d28891ae600697fa8d530034afd4101801a0402346c00d278d167600688f88ad300349eb4567801a4f6a2b2c00d0e01158e006896489a300349954201801a4d8a0e4c00d0f2d06de00681b683570724afa41a3855a0abc522410d933a1c5a079c00d13aa0ffa04bc02901c2025a006c1a3021a003407985692716507c2028d04821b068c018800d01e6159c2b28569080a1064ad78e15040238a49998cf9109a35c43f98cd12b623842006cd0b0356003408684b11c8203ec1008e5b2b92068a086ce450346101c268810d083e068a268c0f30ad2507c70641b5809608eca3a41b1870a515a0d1c7910efe19cc0d5800d034606c422a86dc8363068c2688e45036206d472044d1834606ac25e800c836306c40d18e5b0cf606ac006845519ae03cc6b08e0d09a2342c07d802d0d1a125a0dac1ab096e00320d1c7910efe19cc6f0856901e635846e981a30ac657b449e971d2bed068e35c8de10f2206d43bf8563034615a435443cd8b46167430641b18362068c17e83cd09d2050235cc1ab08a60032346c0fb1989163e2ce860a8b0b19f418296232632321a079c0f327c114361958ac0844f28442d640f3844e08fc11881b50f220a843bf81a30cde0d040f080f32d19089e17e82270a1a31cc17d81ab001a12f4258858f1c01089e2868585021a06ac00687910f0e1dfc2b4845505f60bf46fd8db119261d7c700874908a619b46f08dd90cc62d641138c468a1b16149d2810c844f089c231850c8b0b16143c8877f0ce618422c7cdb11a0633346fd8e091bcd161638883450b0a06ac00684550b8206d40d180ed0f2206d43bf86730c1a0f842ec82a08b0b1ae43468e150b0a043435c8c970842374a2c2c41f18850f360d5800d097e130c6f5423781be2822100c1ab097e00320d5c2370362068c09e8585046e06c40d18795046e1e340d882010b0a163c0f7831f27161afc2958791036a1dfc2b18567034606ac2b48d8f05fe0f340c28db12b760a840b88aab07862ac45638aa907422b122c2c20127161afc08682370a5606c43c685851b1e132c70095c5063a35bc33e8301190e234446c80f52746588c087830502de31fc66682852811161646985851ac21fbc100810d0b661bbc64386a50cf619f43a389e8927b103c08648d3846e35846c88201127a04322c2cd610402043411b88d30b0a364449ec40f1b2d234e6b087ef9c520804086840f1cb5) (q (ReplayFast.packedGroup 6 0x4df414280bb016637bc3f090c123c644448dd8cd507c20a2c0b885af155d1f8601b85bf1506086c0e595f7016637bc22a8c7b08a22cec5b6804711ea507c2accd03101504362df89bd0c1a1edc678810c8397507c59d881d0ab212f422781cb1a0a507c40e8b3b1506086c2ac844f0396152cafb8b6d008e23d401b80e300c634544054559abee156413f96971506086c40f826b16762db402388f5103a507c22d87651aa2564c283956b0966240c8f491e31f4a33540b787e1055e2aba481cd171a0a038c68587e182de026c3f088950a721d1c3a591c2903f130c6974559abee09ac541821b16762db402388f5007e2074a0f8ded050e577417a83a7103e113c63c84b3194a240c8ec8faf223645b41eb802d01c603e42ac49039a0a00b4071890323a6445464283d70ab1240e0b7810b01f2240c8b54ca5a3d243048f18fa523ce44443a3816f05162aba63cc81f089e2a0c10d8b6d00922cecafb828705ea0c641cd8ded103a131c63c91e923c63e948f38ca523bd31e6274941f04362db40248c7f1676011c47a85e700b60f940318311085d207eafb8a8304360a1c1cd941f1676207422d81cb0a962cec5b6804711ea340c40f41cb88b612dc0e58d1c98eb054c15086d12d1931ce27a84e70ef61e0c3c5878f0ce61c02541ca83089e114440e941f2bee09043dc8b6d009231fc63991cf23c634cc7d24c7380c631ca541ca830d2a2cec40e941f006e31e4afb82410f722db402388f51a6231d4059845a9a6343048f1845b26fa0a148888765237633541458171155d31e65418b3b103a507c25b845518f2072e86091db1f4a473c8f381cb23bd31e61208b6d0a9631e2541c24116da2a0c2a58c791a392a0e698941f04822db40248c7f1676011c47a95f7103a16fc2f3803700b60f943dc8a83098212ec17c86bb18f60c64307861105ce174c30f88dd23c202cc2174a83a3b247a48ee91f908c62a0c63a816f01663eba698d41f04822db40248c7f2bee2074228844f0f7234c48ec91f91f5e34ce0b78a8507de2a0a698c44f08a234be1208b3b16da011c47a95f70976187a691c5bf137a18343db8cf10a06043259dc5d904762cea68ec4c323d12076120881c9a2f47cc20691d89a17474c20691ec9a13412c20690429a0f12cc8244d059f4610347d34cff822a57b267dc667129d0436253810c92930c44af6487faa7e1dec36f8cf10b592076a0f85bf0bce016c1f28b6d008e012402588f5129231fc65783112bda21fc274813b15a63134217cd0313fa10bc23d881c885f295452f842f146d31363df8c4c90ff32bc4a483112bda507c5b6804918fe011c02588f50b7e0f9443f8cff19f6340e2448bf32bc533ee2df8cfa99ff57b42f3805b19fe29545158a0114be10bc1568a371c0e5c3a67fd5ed13fa11ec51282ad148633ee1a88cf78f7e33d630785d30ce521fe4a4840d19ea32bc1888949283e2db4023804b11ea16fc01b887f20f215b45f98def2e1d21fe67a8caf06222524a0f8b6d009231fc023804b11ea16fc01b887f20f215b45158def055a5c3a67accaf06222524af6865f283e2db4023804b11ea16fc01b84c3096e11542278cf5081a3dcc0718def101533d683b900f213e421485090971ef217440ed827b19751dae13297f104ca295c2d0876a98ff16fcbfe8c7f0c1e12cc2ea84e699e3192c339494996da018c4a44cd9a1d61ff495e92b723c23f9410e874b02e62a3a4a4cb6d008e012c024941f129127fe4c38672929323d4806891f0cbe4e7c1359093129231fc84689ff208e050410e81d305ce335e3db86bb17a319cc3c5871693ff0bf417d82f1212a416c81985b71af5252626084bd09664254847899f2115247e308835107c123d69919799054121fe50084eb13fd21f633e934e8ab3566c2ac87da8ffb49d491290eb07ae0bfc142827f05ea076c2e892bd1fca423495d9149232a01e401685b70c3a03e433e87fc903f2db4031941f0096011c01b854b089e57b49918ae1101731d4405881d944a0ab4521480b98ea11ecb8782ad17a1187e6f6845b2b2655ac6a840058c3e20744058fdd1fd600147f6481da12642040029094901703ec0b6810a8c3f486c916922b000b19ec002410b805a042c04d43db86aa0dac98d87310b5a17241ed861f253e4acc93f88f522a5187e40e861f232646347cc91871016440a40ed2b525424a047f991551017118c9da461f8b6e19f440583d70c3e420c8a2861d1291187e33e85b70c36187c4a49022901749bc30f913c87b7335c405881d0cfe03f416b80f511a20f6c9398c9924190f6e33f861b07b616dc8a1891f243120768b88f93205e38248c5480b903e202c40e85b70cf6187c882840d220120768d3840d2339202e30d867f01fa0f6c16b85b7103a206443e880b104a4e9c8ac481f99b219fc07e82d7103e21fc41292a51fbe4214704921c99b340c48c88f951c1245ca66bccd919e2335c9514cf199e2466c20691a499e319fc07e82d7103a206443e880b104a4e9c8ab4cd9a4e24a448c49217228219ec48f4cd7a53610349384c5b881a485a569d3290ff21754307447d88fa2b4a16ad2b32592479c878919b05aa03f4729853c989318942264c478ff2183c2ea975e98031d342c3424b8c3a092a5f2cc5b1892300463583a117c930ee87890d10e9a43b256ecc2d09d6) (ReplayFast.packedGroup 6 0x360e6bd82c318660df46024d7b947a0df45274d77857e0aa45de837d179d35c615089ad033e54ea6b7c9952a9e09826b5d12b04e2490a0fdcd051aca0aac0fd8631146135964f68a3f14da29d44828a2c9a0b34146b282a917c60e1c5564d6593da0e1c53a4d6184d6053c150829d010e067c6abc1e31321354e79482711dc9353e88e82712411089e1b78735044d0b0613582c09a8b3ca413d8ea49a4700e49b44ccd9a463ed2541c4590c523332396c3c315060b0c566838706f630cc3968c049a8342bc13890d69a77020c32d82609a6b020405e4d33ac6a547a698c6ff053932961358369058332941608c1086730cb419c8bb727e134be3bc836c936726ccabe4d2381c6037c78f4d1dadda039475986ef1d6d1a9e3d8866f03d6053c4b486a71365342e3d883150cdd271e4e38d0b1329345e3778f9095b32a0c15f82a9179e0e1c5544a8395b22a0a470c27904ee2382469c2f907ee0c746924097a486025c4694d039a0609e413b8fac8da71b4c7dd4d0b82b231fa514d1e723ae104478a41fb85860aac4f18a3103f628a2682c2c30556278c1c38a309a073e7c13d91c299b35a2c92148d391a648e2666c45908be023c9de844d0a2e553c0114ca5994a0aac6664ca5994a2b32666cbbd06f62aa2657c1eb190932961c3837b18664efc6024c9782b206da642c14f2c8225ca63fc25d044f07941134c7980322692639d7f104cd3136023829a97cb5c3c23d8a4296db069c0cf818496771e0c3bc871495bb5fd4af04ad987063772541c9e7070e293a4dac0830c524ef44da844c937b13dca59490384720f1c58f48f5a42a108c78d48ad819603ac9ec89a502b22e22450c4231f61207eaf6881da41e3c7c20592028ffb10a479447058ce25a32369c6ef1f7d0866aea80830b42086413042e5826e04c40db4219804608640ac82e50cb515664d181b68a735ca4b444523808e5b9a28fc5bf0aa61ebc4b1875c8a3b255c9a0442f941e282c1938a1a863f240c4564239800a57da0cac3f50a49043614e968c80935f7c56c8610800b00141918b3b283e16fc2f3803700b60f9411c810d09d212cc1208b6d002e011c02488f518e614740ca8311026e0c7cb05842e821b043428ec06f195d043611c831f2a4e0c4400283231676507c2df85e7006e016c1f2824116da043456980190092174ca8c8c970bf626b428f842e863f0c44af686d3195d0b563978520847300141918b3b103a507c01b824116da00fc00b8019008e012447a8c7f063e207c28e82390a9612f408685d30baa266c16a85fb11ba2614541851f85ce30b427584f103462f6216ac3230c221c5c3dd806307c108e628e8241283e207459d800516da0c7c40f804918fe011c47a8019002e09ac19180370f72116c2638d230b42168c2e985d5089a266c283956b2b260bb414382d5073613a42f3805b07ca0c4428186110cbe19cc219879910ae228411c821d21e643b44cf90e88a3b0904a0f881d167600145b6831f103e012463f804711ea006400b803f064616fc01b84b709661ee422d810d18f610d42d085d5089a266c28f851d0a464e1c1b9839b074e1ff44c2814103421aa41f087b705ce2b7461684f117c9148e22d80170b42113428e850706461ee401f8241283e0bd41d787650d52336429180631bde0f8410e87b705cd148e876853921a10c7e120804918fe005c13583230b7e00dc22a8451017602cc9be8285032a0c7c25d83010e0a0d6218fc241062200dc2df8def009231fc02388f50bce016c1f2831f05f2131c2748503189a18442e485d30cbe19cc219879910ae22842918239043a43cc874899f21e108e627482392efa15da291d2c1252e43b496189bd255d0c7e191830109821aec36081410336148c1b48559063e4adc66690ec863f2af418f954123290c7e0b88abd021e55043f49295255a21d4733419592ba0c7c0c38194989b019c281860e97b700b49d187e32c512d9625e845a832b04840ca487d833e25aa405d2e109de2982369c06f1291072e1cd8196832b065418f85d50c1100160e5824316da018c002461f81f2042a002c1cb05fa00122acd21b244e488c5ed9224800b202c0e5824316ca18442df860f0ba623742ea85c92fe2309c40e8b6d1676011c47a941f009231fc09d80050c3e1144188826b003200dc26384af0a0e51acace86d306b215649c082fb189a48b490d9227245645d43a383d90c3616dc43e4c4d8a72465c8a592c3049e4b0229cc171021e1fb44498539181f1d343a592c896cb0d2c0e5461f826a090c1a5845b002e183cbf886110ba6113433987810d1a147c30f84c6800b072c12183110276202ca0f8b6d009231fc59d804711ea00fc40e85bf006e130c2a984b708aa15042aa844f0696183c30885c90ba6237417d855904d60014541c7fd255a3f9495d8e09257926f60ed8cba800b0b9c4de8005138728ac1568a48800b270c2788004937b0abc1628bc909e22f32405c1cb04862db459d804711ea202c607490396ca11fc5cb48ad9aa6285a405c1cb048632ba3f0c7890a4d072e59d941f0b7e0f94541821b16da011c02488f518fe072c22a84510fc21304259806309d2179c02d831115a6140c48f860f189a172421790c123b6478c8f391e9115a477a3f0c1cb08aa2a0c10d8b3b16da011c47a881d0b7e00dc08685d32bee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9e41358057273e02bc10c937925ea5fd42cd86f9274250fa035c27704f209b41df826b00ae4e7c809806b006a50241e381ed041a18e456f96832d5e166c0f58081115a4e82035c27904d6015c9cf80af04324de403592f52966166c9d083312e050a9e40e82a71e36101478c42a7882210749004151a7f60ccca0240af84f209dc514406b815e35ac0358d4e815f09b413c915f226e01ae20d961080af11e402b826b054e01ac5b189cf04d657dc6a28e0302a21074213827b05822d947dc406b80ae01ac11f8bb704d6181c0a780af054e11e433987b12d2e2b6223cc2a716c6015c11f826b00d608d4afb81e30fce4c8a153c1e300d6015c2fe80af03ca08fc30382a704d6053cafb867302a21ec413884791aa65844adb80e5084e11542289127096644a489084c105aa449489785090e8e29aa23cc26b2bee020c27c86fe854f09ac0f18057046a08fc0358607029e02bc23c8bb72bee549c33987b1054e2b64972808309f3255c9e94479abee4c8c69181ad27a5054613595f7127a3ca4b65922a80d7015c11f81e504d601ac0a88b6309f25a344e7939b1f1a0f24385877d0f76067c30485d708f257b470144f980ae08fc0a88b6300d608d413595f72a121dbc6b085511a8a207c3c5877d0caa0a5c253871709f2380a1eec40b07b913e6af6841109f25f4c1ee481f80ae08d40a881e304d657dc11f8b6305421f9e0cf808713211dbe2e9872d98860a822a8c057047e054468183c3046a368c035826b2bee078c0f28d61039a1cb46b889731426360a0e6c9630d6d0546035826b02a20b4cb46415180d6015c11f823503c6079413596351a461f9c30481cd02a219544b9876f094e0a6c48982e30601054669195092bee0a844d6819f220e054422a8551103d1f9e2e982a1135a067c47a41cd84f209ac69196352a1207343b7829b220e23820e6cd232bee07323b7c65512e6284c13341cdaa120a844d6819f220e054422a85510fcd01ae02b806b04d657dc077406b839a09ac02b95f70ede16842eb8cdb11c201ac4698d5291c309acafb826d04f2450477888d388225842035c06b223d1dbe0f280570c1208fc369c26b1589196e20c8f22815f09ac02b95f727d208fc05741cd80ae08fc11a826b03ca542466490cf01961e2c3be8785029e196432a8973094e1c5c0e693a129090f7690b827b1f650b06904827b1f61073606589c718fe0b840d2869307ba13641fd4065a3763c1420e91b480af073402b80648533273c22c412d959a0dec60240979b0e025c92286f1246d025e37786f32475015e03781cd025a0b0413581cd00ae2d8c09683411f1a0f245db870b048a340c3bd87790f76066c0ce88d312a61b4c13d8097114104b602b80ee81d71e043c9866e80d709c490b405780ae0734032c2d30581015e09681cd04d6015c11980eb01d20194b088d4103b635ac2e7841b084a353c22a8451012e028c138806b1a964484894912702021304892843d225d015e977812d039a09acbb5870f012e015c138824505e234ec6a996bf2c2105560aa9207082648020aac407083e4852096c1cd03ca09ac09682990e1635d46858ad9054e284c0aa82f30cb61de41789529048a020c0338d6e854f35dc6bd82a706ea2882385c34111c10a663b7827904da07341358671194a08f40328b7322be58441e1841b0cd244dc22a870b22ba2b340b8902680cb019404195d504c2189c14c8d6e994b04b413c826d039a09ac12292ef05e234ec778915f08525842541d5bf022504b60e68231025a2384160c6711ae904b6338812c84335a84b0c8f3908123d12096c231032e08cc0e692ef01461c2c096804f284904b60f1826b0432265416082df1949015e11881e51a5252ccbfa805726721b940968653196a0b6c4ca48e1986e3d0c5db8d0483733b9c47081b91dd12386204840b1ddd073633888e1039a09ac0f28c85199254246ca8a83012e09ec4a48fb4950709ac0e68d9503ca321415080d3053a069c0f1950904d62a0a470c67104ee09e40e68da304d6079464282a101a606b40cf81a71992078c4d695091b2a365c6d4823d1a06050456284c111c223226d4c2452d520bc41fe849f0211368e1a08d5a9b2f40047e4841b1fd536560f28c850542067c66481e3135a348c47ac55502a107360e6823311ea35146ca809704f63eec20b842b1f6626f47dc409784d6025a6cac1cd046623d4450cd452ece09ec4508fba91eb073413c827704663ad447a900094533ad4b15900091eb10a47f541cd8ce2081413581e5190a57e44ca823303c6073447a945f287e4c5c05e97f5033e054422a83de91eb08140f2826b190a08cc10381cd0526271c13593bd05264c44bfa870f8e1e3c9c47a8f1e8e1f1c3c90a841124511c3e47a8d94839b08cc1368279039a457ca1f8ef12fea5b220e6c279040a09ac0f28c85040e08cc11881e30526271c9de8d9708aa4c44bfa8a2907861c3c4d180b1030a0734b4f470f8dfe062c38796712d39365e102826b03ca32141498207138e4ef41198adc91eb103c2148f1a87bf0f7c47a92009b2b105c9074d91adda3e9256ed31115b9356e1e483cb033e5312697d38300220bc41a2814f10ba0a846ad8267034e34ba6c7c0cb054207ac4b981ed002200d4a4d90cd14212c4e5948b1315162d444828b589b0f47148e086ed2379) (ReplayFast.packedGroup 6 0x518c1a683b900ae00ccb2c8953029e0e74a8f807f05ca0bfc1358057023e005c019968d071e32d4af6967b103a5d0413886f322991a3e34788690812400c137916090d344e41378fca8d1f3f6c13791428c8b1a3c32284091f4609bc887481f8f6219ba1c7c6ff01060e3c13042ab85ea0dc40ae8159132906e658981b9055618c458b41b980ae0dcc58982ab03711fd605180b100460eb40ac88ac8f771bfc041839504c11abe99c94b2827304e40c1448188864c4200bc671002d06860d081b301d90b0e1618a3f05522efa161c2c305562882199d66905860aac51842c185562c5200bc2c100ae0e741608057073e0b0402b82f50902047c199939505820d0412283d100ae0e2c00b826b1a523494357897f09d2149c13d82711d411abe135811f06664e541608341048a015c1c58d2505fe0f4400b895303f61abc0a184e90a4e09ec6c846af80ae0b0408f939505fe0d041e8838b002e19a46b293b101c634722b3c4e90285149e02b83730a4e35941548bdd17c62ab44848bbe8a4f015c1b982c30556278c5188a21121228aa199c01701dd07ee0fd8b9b200107ee137827b22bd005e02b82c1002e0bd424041b996162c5c53d89091621005e13581b90076015c1999659023e4e5404982c107720e7c1c5839d068238dc22883d1048a005c03f84550fea4c440e8948d116a1e643bc852703f635941548bdd17a62eec4358bd6866706e401d82c104d60d0c0ea939e8373047c199939500ae00e4160826b073a0bec37f82451a5206e20fdc2c3055628ac0fd81bf13c50cce051805700720bec4cb42c1823e35d416094df00ae0bec9fe42c180ae00e408f8d752cce028c17d86ae83ab028c357411f8582075408f8205a6c2516469341d58582047c135820503aa0d440a78d270539081610282c1023e09ac809945f219e1e2c3be8785029e196432a83330acd0756a2f90cf03aa1eec0a7865926da575a160c2c1023e207c9b042c1823e09ac434881f053a0b040a7481f823e50fc102826b2fea207a434c11f040a09ac809945f219e4c0c40fd39f037117760cf931486670ccc2538714809f013c10b42c1aaaa067c14d93170bba195425396f6823f047c13582c106a2053c19b820511ea21a219bc017103d047e1608337058209ac1a8814f040a015c23c838b2a620a8408f82170b32168474b81ec91a7234c75484232eb91e563ca83fc92ff0d146c548f583160b0223cc2fb18850b06338826b040a404c47a80cb040a09aca9582a1058211e4a4142c184d6015c1608205274202b42cd81ec91eb09ac10290130196015c0e782c1075a02c4b13897f1712502413642c1839e032c1df8365058206dc056806929bd238632883bf0f6e26740e448d39f823f1c20b8ea6919b042401148ad85be0dc2450c347188520ae39885ac903f003c63c476f98721b842d642058ce209ac102881f0edd06e60dc82710431207e1198caf05391eeea2f877d2c351dbe102805704d6079464282fb0aa1081602b8205073a081402b826b05ea07940f1818b06820e2c64286ff277a07443b7945d135a04743dd476f840a52343bc877b03a209ac02b838b277a0d040c581e30dfe0bfc0f282f50466081c0a1899104be16b43b78692903b4b2437792c48fcf51f46cd45158a2a3542149cd510a8e117a102c05704d60bd40f281e3190a0bec102839707524ef4149823328ba26b41508cc91a66067c0d687bb821205043b7c4b32dfd0a4e1358057040a0e5c9de83a905f6079464281e3048a0a4c3b786ff02862d9456e476f80ae0bec122829304d6079464281e30ede5212385d6330d1609ec385468b9f4e1bb47d5420580ae0bec13581e5190a078c17a8205046651744d682a1033e06b40a08109096612c4a8484a31aa2115a102c05705f60914102814309ee12f4a5995e0840b015c17d8245040a081c4bb826b03ca32140f182f5077e1eec0a193e50fce20aca3784f70a060eb43e1825b0d1626523f3d5f9173e26423ddc05705f6526402b82fb04d6079464281e30edf57e4357417b86ca05ec1d6468b803a04741b3810903921a2c373470ba8fa47c2347cfa104de4432322d11704de3eaa312c62520de3b34205907a8c4b189421184091d891896761841720cd1546621931687bb1b8c36f85ac85830efc12d836512ae06da13cc3f50a4d02be31281c880d70424489405784d6015c03580af0b8257dc9c1937900222d8c52b826504c2189cbf883bb039b18f42b28142815f19c4035826b00ae5734b338343032d01ae1358057273e0efc03585c12bee4e0c9bc800f16c602bc32881512a124f140e682c107ba35120e6c26b00ae01ac2e09379077e2d8c057865102a24e0c0079509278a57dc9cf827904ee3f244668eb482a317049fd94050bb205443c887b70db61ae40e683010c8a189c397868f0e7102be02b826b00d617049bc8b630c1a17646c788fd1a5e356a035c26b00ae02bc136806b273e22841358057015e09b4a84806b273e4de42cc81eb0542441c1ef40af84d6015c0578479877e00d4693940903da032c106863915be166c0f593170116099c0ac89a4815f01ac1358057273e5daa035c26b00ae01ac057826d806a07b40f589ad05420064a1d40af80d6542413c826b00ae4e7c057821926f216640f59107054101ae338806b04da062c693426d80d6)) (q (ReplayFast.packedGroup 6 0xfec1438005006a007c22c95272c0e023c00a801913091eee3dd82e6934f38cca6693488a7317ec3db89a718390fee338800505ea007c01a853922de513c4a981cf0962323a002c01f000a36841fd49c78f6e1c524d7cacf06522ac24ced1c1045a3c124a9c1cf2f4524264a98908932f42ec11091c091f3337c8f248ad91f222b24bfcb2516320c9c5954953855a0e141bb8bc092130ab45538379155d24160de97231ac61b2c58e48f9af4e0e141bb8b2c915b2a3c53f8a808edf0b7c1b446b385c20daa167c28b059d14e629c84fb0ce2007c33b940b05f602cc0348063003e0a1c2e0834b2fe2183c9ae801f2a4e02ac00e8c4e8ceb0f1c70d459d80de13ea13dc27b2b250aee4b482ba8a7319c412184fba892007e00f853900de5da2075c6070f6203acab789af1366167435941ab8ede072204fc3310421007e00f8ae1069606ac2f38323120a0034198834715ee2c1c57d8b050f361b3433a8b012aea1ef427d84e9264e2bfc04f958d15f919d60e284f1106a5c8c53c8373115906ae1a58905001a0d1c5838b0503561ef433a41ab801a24141a38afb06462c042788835035518e61bf8908835706ac53c42158c72073c47c8adf04291d8e3d88762925f1a1c084486990d22e32092c4b10249241610d85388ceb00340a98674916b0dfc5be415d82ba22d247ec377170923d61a58ac4915b02c4b4b4869ae222eba42ec40f1e8d20ae79192370852489240ecd5f268d1f86212840d242911e63f08479084e104490847e19e3e489420a920e8da748949078407240515a64d186d282cf07bc10981670ad10a9601982a500451ce60d487e08a37168c39c851b004605649ce473982be057439c47f5a2de323a3f3c2d92ea51eee61684f109d62fdc1928c248f0f31743c3892f249a103c9314787af2a1034606477f8efe54642d6476b88324cda385c6e10bc902b609380ac8e030b6c09246fb951a29f41938a808dbb040426446d3991a0eb2318c44d0a32117a315c08d07ea113229fd69d0a7e4a342148f448a7f103c2088f668a4f00a460544799e36103479143fb88f208e21bec4f507f50b0e61e840d08323f02154c2a905862aec1be8ad088f350e458f438784c609842cd801103d90e065918b39064e2d6a1b1c4f72ae10d7e17a82fb06390ccebf7826285870dd41c18ac285530e041c3837b181109ee50893ce803f1ec400f414f868e355a02bc35f0759005e0459402801b053c006801700ae09ac17d85c12bee4e0c621801104f64e5447e835107164fc4a4d427babee0bec65e93830022310c0f58ae119661944a20932306ce18f4a1b414f829e0d4c36941ebabee050a0a7c347002e09acafb814f03d60034135968d28c6005c29f826b001a07acb46834103d60034135968d00ae050c274839d04d60034b46805707160e7c293827b001a0ccc135968d00ae0dcc1ce838b0a4e0b0c3188d6505521bec0a58aac83d7005c29f81ea84bb09741b185ad094a04220c6d64b07de0634a5243718f4a4fd4aad414f829e310c1b2c235054107ae00b81eb046a228499141eb84d6005cafb81eb00ae0bec1b293e52d1d0d961358057002e0bec0a193e50c0e55fc0f5814f0ce6015c13587790f620eb417a8371139e0c5e5b2845883d709ac00b95f703d50aee31585ac83d755fc00b860704d6053ca9386730f620034135805705f600e417a96590f760dc41d681d592e24f4a0bdc08b04cd02b624f84e0801b005c13595f7039e003402b847901d900360bd8343039e05ec135801703aa015c056966703d60efc0a7885d1bc6517c9d085d9062e0aec1b28363001902b60e7817b03aa005c02b826b015a0efc06594590ca21b74041870106ca31ca056c17b069609ac0a785af04d6015c0ea8017015a028c385952700321dac3fa41eb83d61c061df945f057615920bdc01702f60754024417b83aa005c02b826b0e0205ec0e780cb284a00cc30881eb054257e44d285d90f0e4f620bdc1cf01960efca2c940b0ca2176431c81b70b5e05ea0f5c1eb10811daeaea859b0ed51d5e2e093788e1726144be94248e030754b33826b0a711bee5ee8be3122a2ab2347c7a30df519163d2879b18d1139605680a3132d0b062de87570e0107560ea8017047e52620eac05705f600e40ea42bd98c614cc2968ae284e31e2c3be871684031cc439a860483f7175ca8c41b9840220aa0d7c78f035e139208fc4191e19005e02b826b023e005c13881fb006606e465996590772074435f41b984e2005c08f86712cce0b040dc42a592ae325a0dcc26b04e2047c00b86712cce0d440a780db078e015c17d939f2c364f2cb8982f507160e743bd9481054a2aac93c81b8854b0af4152881d06522eea160d67707a107ee138811f04d62dec00b806904e20f1c08f805704d60bec3f7939f03da166c338966706a20e2c9e583d1073a098c0fd868f0c8a207411582c084e319c4138468f8c8a1bbc347438f8a662b22138c017023e09ac138806f06a25a32155c2ab075909c600b811f04d60e3c037968d12a60d34a4694630f6a047c199826b2d1a015c1b9839d07160bfc16182710e161f9c13d86311aca0aa45568bdd09e2122429996ee84e309ac08f968d03a20ee400b84e90262149c124827b04e207ec68b8f86903b319c5778c1318da24145f0438f84d6047c00b806f2d1a) (q (ReplayFast.packedGroup 6 0x10bc27d83c3152e2e4c1bf822716f913ee66680e301ca3a9218ac7b1062a19ca113c22714222752032cc432646050c2748e85000a24ac61e8065038e27a4a9689c907520dcc0068a09141e286c5058a0d143a0edc3d386cd119e26dc39188df052222ba032cc3d028613a4742800500ca0dcc17a93f7001a283c50d89e12eca282a032cc3d000a0034b188a0f13c201941c285af1439039e00a81e1002a3a1427d80e684f72d841938b5c81cf09ec00a8e8502864f9462180b709d200e42fe80050cbe02f437f8085044e258c22b852b0ae657fc0068c75063e0a9c89d8b83078621a40ee80e712da2a5a2b9c0052b8e4f143278d2284f700540f0827a89f702dca93800519ba1ec419a427b802a17f405b8c4300723a1400280bd001a58c463a8d23196a347a00ace8509f609ec6678d3308b2050ca93850d0b824f946218cbd26460054143973f05fe0bd4335897f000a317437d81bb13260e04274952704d6197c22f852b0c1e193435486d10f32323cbbf84890ae62c249c0894d0c8d09ee27d8ccf0a1a09ec62193228a1b0e944e4427b89f6333c0028993028613a46998c3d1d0a179c13d89fb140a345c68189df26e6241213dcc7318f216e4a93826b187a197c609827b04fe324c68e427b98864f941438459002b079c13d808f002a175c4ab805889f7170474280930eae0a1414089931a66549c0a1936109d228fc05284fb0a1a22b437d838112fe052c48a8cf52efd14362868d3b8452087476b4a3fa7ca5cfa27dce85000a13ec456806489f713ec484974b055e28fa699c187265134be1ee9328999f3a140028c43162502de05b93d2937736dc1b481a713751436287850d065226bc6678bee9a53595c2c340a5816a029427c4797810e1e5a692c0131c6902de05b80a712ad22c63a388b099eb1ef467a49a193424d62682d593050d1b5eb6091ff0e9647da36ac6d70da9324e40e8d048cd7324c114821d1d723b4c3358ee09a4738dcae38cb507fd22c645888ec9a3f0c7cb4c4d1d9d46087c7be4d1793f628046f48a069a0b3b8c10f90ac9a0727ec4ef8385140d337e30e8cd29993067c0c143839af60e0c664496d92da2e4c3238b7c99bb00e4b2c8ac500ad332652783751481258e0f2896327d60aea458d33f1161317e2988c5e950f14cc543425784ae0dac16f836f0046069465bc1a700b12c261598327161132be2df93fa994b0964b9f4c9792ae26ea649c21d04523b62630cc612409030658680c12d49323e59b82b31629321632889ac98ff3c3410f90c098f33c5410f90c898e73c1c10f90bc95835f0c224450f9582143a634c5f517611dfe0a98672870f0e2c1c3457b824606ac3bf878b0af65e8236ac7830daa0aea631c19f2861317666e8a04989f5104a3a4c498c8e2b0a3e8c5090fa130f69d8975698730f7418d4c358d4a129a617c5bf061930b609493c2983b17149bc4c13805600c475f46a58c46189c268469f8d4a162434f468b8d163eba533c53114cd30462df97ae980f153c2384bf7915a2afc5fb85f30a1f143c603837f18693036b698c8706d130268c2917f0812466228bc45f08b2145c62445538aa6117a602c6b302c52fde4568abf0be62b025f1d239246e198c9124be18b9e32ea5eec3a72f71143e5608ace85270a4c22c414d829a143a0c0c1a503012f5e5d5847b17312f4e1fa852894270014b17815319911cbe397852481ff03fc509412d982204b4bbc4bc188ae11dc6fb4b9f8c9a1792589ccb7202518865898b9e815f188405742e985d20c825dfc40520f52eee23984712a46067c0d6961c8eff51a43bf4b138bee2c4c6184b9f96262cd25cdd2271fce05b48474b8d9c62548a57fcff502da426a571caff15c60b1cbd64adf84aa2b7a3b3d43f277a1d9a52bc5a10b36295a5c2c6e328ed2dd63a681732fad09ee0f4827f04f52cb61648b2c84db09b4b174b739aa211725b1d08d1fca05b49124aff95fe2b32574c78b0f0a1a4c2a74ad582da2f6a28ac4590a2a117a2c7c5a30b1d11f656a847d15d12cb61638a4895df2cb453c49b993722bbc2fb8a8a967b5e74bc64b2d96022c1c31c8af894eb29d415882c9146129d653a82af17c52c8e5468b5316b631045954b1f8a9e11da58ec97305412c663c187850bc92c4e2fa85f1166d2bfebd682ad15592b8ebd682b115510a7eac2804b2b06032c14f4adf841a16b24cdc3dd13352b761e387868fa320543e88d1e95b300140a994a9196506060ce8180857b15ac15e49b38c0e26ca4bbc32f12ed25460068950926300344984ac989122cf2010c7a700411cfe006873e8e63003499a46b38e621aca562c28116e919163d18644958706fc9bf4abb963e08e20afc15f19252abe1df8ade93d304844f44947890a5152093c127128d07fe0ed81fe87c71e7c1f14aa7806a37ba13bc2771acd09be1378d4c8e9f1e8c3a74153801a054a53fd33f268d29f60e393ed0a39295e2d389d48c6318c422c4a5188b21134497c54108bd200e00888028b3b1a244974215985e1e7c61a401f92ba0c72002c01f016619c42ce800522de29440c38321077a1764b0382148c6b34ac31a4a51800a007c16d80aa947f2ef45e7837f155128a63cd8a50800b16740024a13820606da002c0050166007a27dcf05043e42ea1fdd1b5237610148db400589f619c400f86772816) (ReplayFast.packedGroup 6 0x7b2055c005027201bc0ae80690122073c1f481ed03962f74188916f01e202ac0a0960d0196033425e84b30fea0bd416d82df1a0a056c57196370ade32f4622848713622ada1f5cb4b07010eee8fa904f02de3eaa1d7d5af0c5a1b847094139839e4c4c048c13900d2024403189d2827302440589783012212f48668138842355ac9de82670e661482048c211012212cc09d8133016643341f582f102122df2108c09106860d1c09d8210871f1acc2d64211839e07e6002936f2c5d06660028a1e814705bc29d4091839e06640e7806900de024425b939f05e2028a0afcaaf2c5d05762df8ba4814702cc3fa409180de01a409780a3039e0014263834b06860cc4b3782fb0122126c24f81d712fa26140ae939f0a1a2f746db81f103f22b941c784f1157a370a0aec3af02ba0d62048c06f273e2f7405184c703ae01bc0348063000a057c0f881f915b61ce425084a32b2a02420fcc3bb1b822fdc740415f80de4e7c059826b0b8e028c26381f903ae018c0e7800501b6057c28680f7020208440658adb17a62d8a286c06f273e02cc03481cf12fa26140db808b050d084600284a50202041406580cd0f2a0844286876125964a1c20692be8ec32fdc91a92410ec2489a286c36d10262c620fcc3af03f10e3e57285f7071d05ee037958327b20a7c55785a102f50e3e4b68b4b137107e6668815f839e128c47d89848147130c26082fd014602c44ec40a3800a170c26082fd028601bc5d281d7039e0504090812300d2130c25d86bb05fe255c051815f0d820be43f781cb1b6e0e3c0028ab7175e14343e987bb03f12ade8df8bf723e90e3e6148ae5156e2ebc2868533071e0cac1c04ab782e626e48f747d38fa626c455b92349853048c56d815f12ad2e96bd78aba953b2a745d24bd3997a58da56dcae52a8213bc62b8adb189528d63668a34971706b408480d4969714c42998b4a8a5314a465b8bd28f3f1e7c2bb438f871e30a25b3cb8b05662d9a6b8cfeb212605b49154d6f83be32ea6b3cd67240d35ae91392c32582465c139914a9acf49ac8c0913504e649a26b2c00d2ad120360a9880d2d19358e10195089abf357c50d4d6182a65a341df81c89abf00347468bb0916f008c45b80bc9ab75104027829c9aaf003454882af14f12b1e5678acb09da2b1a5b4cb6f15222d7c31c8b689aa70f541eb92489a8b1e2c98b4ca5855e2f324d1cf5701be3fb24aec77b12b923364d188cc990f26dca204c5f86d236dc6434bef855a28c25f5cd4517dd26de0cf81ad028122de4d1810880130884004438784fe0e1a139c273049d188e2b589b689af1cd465242978c460a5a12ec15904b9046e08d84d682a356840a8473d8f361cf2152c3bb05491d6e2d988b686fb175c1be451b8b42146a160c75b0581265e86a8996975f2facbbf437189e20dc25a6cb4d0a5e2d4a5d2cbaf174a14c454f4aeb980e11cc17180d495cb317c5758af30a5a2b926a7c3cb1b9e0f22242cdd52de6285c2428b969a9b00345b78a1d056e2eca632c1070d22348a0b9cd4b02e605c47b74c5f98be14cc2978c649737003454882b7154115be2b78b9a9a9740fc8df816f1f3d351607280e31d6135060a982a0821b054c0864d33869a5ffa14bc2972e4104a62d186df0251348e4898d1f92e64c5a0d5c77b03553476ba28d1d2e8d163e9f8858f12cd347637886f3258d29060e1972a93cb0cac1948a3286ef5d2c4f28a4106ee27c267accf5105530c69068413243d2ade55b8c309a2f49142148f2a99eb10942138f2695cf2b9c7df4cf3a62211cc32b840098eb1a440838c7499bb0b2cb9745a580961692606d22524521bb4916420f8d66303410785ac98eb03542a793108adf31d42b74c2b83ee30ac5ac415582aa551a667c071003231ac1f04b19963216b25dfc41b177d18ae0d384770c55333606a8476997b121c15e4b63a11a3f945b1810a8903008c06a8480993707d40f8841f080e386a64ad631078d1e56aed879494eb29d458b8b59056e281a51fc1f5147e101420e8c94947f07d4ad68c9a935f26bc51f841b083a3da2611d72518450e8ea1f83a299275f4c06980d707f90bae4b382eb18d50e8e1d197f50b3258e2390c29b0e420a725ddd593177531ce639806a98eb05c40b98f7698e7259c2528c6b92260a6a62fcc5f18d531b60df857698272d6c5a98533151930161d1964e97df3f9c06f8f5097d32fa45f7837715712afe55f88ad03ee0b244f243a3a87e5fd44b397c7053501ae14d81a7035a01aa174c3a305d12e0e489931696fb25f4a4142e992ce0a6c0d682e912252ade1c28c6c947f3cec214926a93ab12242438a0293931554bda49bb86d206944dd49b78c8a1e7c3d48c6c81ab034406a49afac3e4b1a4aec77d0bc90c864ae832092ff05b47fd496daa862d624b1c16d137124ae60284ae83571e0c3c5878f0355241616c87e70f060daa052c0a51391237eb35977b24a6105c9354869802600746bf81ec8df70acc53d4015802a140c0a1466b85662c5a286c50d0df515ce28081428a1b26bc1958325156d0a66527853313cd005600a8670844f1e9467987a50de907566478a0481cf02942864065806200ac7604015802a07840ea801501ce310c99193e51d0a0194b1895270ce61ec414c805680cb179c00a85fd01ce01949f285c11d0a001418a887f001a)))) (q (q (ReplayFast.packedGroup 6 0x10a48ce45db88463c0a2cbc769207916564df8aba813f08f404f458b847a0f1c09d91a72316104c8d88abb080e460a2a9d191139e4422046c08d05c914de30e861b228d143601996591006226435f44e7801a581226fca13196513663da87b12025127e391837f1bf9126e33d867d23410cf63949494854b08fc1524017a742005a187c75d061e1ca43938604802f005c0c1430f96761d720f1c7bf284d073e7808ef30e923c0a0d9c049006a600a000c67b001600046fc83e681d754243424021809227840758a9700420b2c550402183662a8c0108e0f03c506ce02480eb039e00841a986071af103aeb4380eb2ca22a7a075c1b301d5008602489e109d2140454f84890041078e54f849f01d713c4010c04913c2136455080211522126cabf82b3152d008626c8aa100422b8454b4021867a01244f081c301d62a943cf88a7107e227c471882309b22a841e08a93154a01244f081c302a6073c26f8aa3064e00841e2869506e60de41a38301152a0b4416f81e3061e07bc4d644df80920f040e781532af90cf626f8a970092278426c8aa1058a29e419e93c089cb01b448944df89b2381c55040eb89be1364550957f152e251444f88e30f6201244f0815305662a440758aa319da55fc54b87b102a6233c549833b04061ddc49f86df0cde180c3ba85dd00da305226fc04913c229e4162942d152d136626c8a930092278432f84e515361b9426f87771735139626c8a930092278415b8ca115222a646b184df8092535226cc4d9154601244f081c32da2227c471888309be2a6ca4383ed0f8a0c8c1938a970092278415b8ca115222a64ab6838b0ecd137e26c8aa3009227840e196d10246227c471804913c213dc483801b152e137c53c44d986a201244f082cb152d12862d983498cfa03e454140eb869203aa24fc1b3153d126e5488a791aae0ac424f41b38366122424d449f9542126e00289e08807436467940458ba201121dec5b71032206c07a88bf0b2e234431985e90d390e3e1c78a8916aa2d0c24d8b4a871f0e3c299852f1692126c5a7438f950a2a3c24d8a8686331ec4a93875e861300141b9832307862edc4fd4071809201c2152c2350482005214fc557031109b6009801900e108665ae96df16e107fe02380d883f31364385415f82be439494141cf801a073a0fac1a71715073e70e8a788397155c3b241b7836e552457f41b7a0ba3ee40b792348367121c55041ab88aa1d92078c0f122fd06660cc842910b9066694784111ed1065e7ab92c7082e49f20c8c9cb0805062e45a8b9282f705b47e440458516011429b415f8b9a174487b415d87ae0a2c02281fe823b16542c5863a8203186c39840ff823a0502076c319170a5202074c5db0801031e5a68a8c81635e4447c40a187ea4e72048ccc5265901be384861080d3201cb0140638356139a024c06f00c6012403489d280df03bc05880498122073c0638049077a0484235810100c601a403780e900460a9407f80a101da04ec17e86dc81db0c746a280ec81430a044344049818e073c002810100d201bc024861102ba02844ab960c82bb0404afb8049818e02cc063810101d201a403181cf0092020c152895702bd0126024810102ba065c037829f1425057e0bd960082bb0244080806f02762b72080c0c7016604020adc89102b649ac2db926882b716c42d9926c827b4c6c1c741398b6e322a080c0c709ca073c1a3834303f103c60788eff08363bd2078c429083a4602024c0c701660bec0ad815d00de01240488add05f6073c271815b018e0574b0d877d0f320d441e8806f009203a4031805b07720dcc0498091000a13a409882e508d605241c5818b02f60bfc17a9689130a16640808401099611dc29580f1027a305c23e81910bee04e4194800d16ed03c600280db15560034078415b82b6057403794091425057617d84e5018d056e05980c6824b10a479c40c782ba031a076c319063a1784a1540c781da254c0cc80692c0e073c0638b8912fa581c048845f05b60492063d607033204c40378091039e031c1dc815a818f140c27b815f01224fcc0d980c7019a00142a9971d14a21f0c2d085a70dce02ba0afc1b702be0ee40cc806f2c0e02440e7813102b70b94aed80c7039503c6078815a839729442cd8aa682bf057c0dbc0ed12a5057e0cc806f2c0e0014098815e833303b4bc2415d8a02075a0adcaf515fa0c2439b40f181e2482a09ed713027a466492e92c719f2424209ed075181257a42c28cf921b904e68e691fd23d6355482740f1ac4231a2076c0ed025e03c417e806f00d204ec04881cf000a59bc09c81f503e2107c2038674827313240db897d093e1e543c340f181da024409d82fd099204144c2808b00de00141a18331053e366413640ed839e5e0404881cf000a036c2818133068e0bf417d82f12cde056c078826b03ce04f41ef88d302ba03b48668b7d019a04e4084415d9ace057401793ab29ca06620d0c5bb19c5056e09984f7039e056a0ccd59b013605b4812415da2be400485392dd235e00b49c7415b8342056a09ec8d3027a0f7a0add0cd0f2904f64b18624827312c42518b7281e3073c1a38343033102ae3a48218812302ac0588091015603c42aa89d881e3073c04880ab019601a403184bd13a1032e09e8143097a57c2055c13900d201bc05585c70166) (q (ReplayFast.packedGroup 6 0x4264290850914d628543a6828520c907b633885c1215609ec8448039001a021c768865f20e60a942dc934903da4dec45d828520524c3c427840b20ca563c83f8da508c25fd480a427b88a241cc84a8219883a106c7688739215107e601b8070810f021c0fc907f03c20f1a0fcc7392152103c84a40878e7242a404381f909ce42aa0fcc087001a1ce4854823d0466414c80a8049043209ec1e8956d291a1deca9f850d2a1207e42f88d5e8a1b0c7c84a427b801a2324b4685f1171e0976193897716f10866281871883f32de4182931c810f1434abf8067047a414c0028d27202a1ce48548d1903f208644ca825d051640a4045808705ca428437986811ac909768299015001a2d841e19065263a0bd418293f716b90866286823d000a349c80a8775003a414c002800d136609ec145821920520c1413082df002d07e628681e5047a1ce485480051a4e4054110865f02a6003401a8289284e0a8414e89ad2a1242ac4db85b103f24ef4bf990890b424d2431688bb2d6e41fa0fcc2a1035a069c14e82df0602042412e81f919262572286c0051a4e00d41368c850a19139e02484e720260d0c8294759866e01c23a0c04b046601c239cc241212a1654839803503c6101483f4595809209042ca473788524252399c2a50ce11cc65b782b314391ca62b780208e4f3e940b79046863b0624010404f835a0c74027471792aa018a15ec2bd2eb51c2e5d596e3142d1b9e2998a668cdf19bc00a43838706287236bc74d25910cf632a833c841f4c6c10786ce8d5f1edc38b43bf959a33744f343b98dae01241dc86d70d5d0ee61df83b90dcb07841f046e183c25a3236ec04907c11b5e3c987810ce51abe02487890f021e3c1dc8d608d4f1b5c8e291bf0e8e470a104c2091a5d1a86087941d2b111a061a9814304821c6233ac0bb0a9118966499522852f11c414b84728c0b16ec351417b82f641c22fcc61d26a233822edd1e71f4a46ec8f490471c12477a1eecdcb07b904a616e81288b2f2cb4536458ba9b223ca2a9c99d045608a4793450d80922dea1cac67b0d410e1e03e804486bf00346b284f12e110d6e6a0968c861708d418643078bae0b362de95aa844b18449fd801483fb1d6418d41e380925efa0c8c23b02fb012c034c03300e100fe0258070802f01a4781858b22da08a40be819123064e7c135803f002e3e740348f03004e162c180827f2212037cacd95b900c106460c8918b00d2102c781419180d23c0c0be858b0322078c9cf9183002a108c8d885c12f5d078e0348f0302fa07a48ce8429084e46c48d385d70c1e18343db932706f906460be858b032100fe0348f0302fa162c01f41918d5e4bd2020c1e903ce094c4758ade807f00fc0218041231642e497a964f0bc64ce40c8406983c605f400b8f9d2366162c8b6830100d246c4afb85c12f5e012413f839b23160f8488482890b1e580ca0888090cee4c0485c821d27c501a62c5830103c605f48d980171f3a45b42d881fd04fe0e6c884822b0cca012459a934714060acc03441fda366078c0be858b09ce45b20f1c00d000a197c0be91b3002e3e742c5830103c657dc13f9109078e2aec8c185b9268e22ec693930f060e42e20f1c58b0602001401a817d2366005c7ce916d2362078c0f6827f22120b3469390b883c7078c8d991b10b62162c180865f006a05f400b8f9d22da171c0f491830b2e210c422884710021f2c45f9349268e18dc8c891090b1a023c4e7828912ae07f485c94092ade0d7a0fec22503fa590c2fc41e3a36646c42d8858b0602197c0be80171f3a0e6c0f1939f070e460c8848a7f0b2d05f60be800503c2005c7ce858b22da46743378f0301c219c43038235030e00343bf831b0f7e10ba0bec049002e3e740f0817d2bee3c0c06f8027046a42e40a9800d2366162c8b6830b263a32ac3ea87d918864c3c3ef82a1060e38cc2a9430b801a45b48be83c32ada283a0bec0171f3a46cc8d881e10cca00340248a1901c6467200bc0490b161fc42c5850d0bb61814180839d02fa5a3400b823302a657e40a740178a1a176c2c58301073a5a3400b817f82a60a7200bc58b002e176c180817d0c0a020c0a74017a172076c2ed858b060205fc8d6817d073a0ea41ca80392cb20dcc302821b0a1a46cc8b68d852bee1a348d8800d02a65a342d886650b9e5be4b1a8977053a25ec5d98b8f17022de40d688b7048e005c3a0835b06160c9c2488615105e1a0445545db8bb61816286858b22da46cc01c93832362139e11584e68bb7162c18091b30a1a2b1469285db1e0600e405e808523220f6488481dd0b1600340a980212bf25a341c5839f07a235343028667233918160068a1917022eac07294bc8bb7442401c95f7046631ac8d890b9001a19941458b6a8a1b162c1808625158a571c28685db2bee5eec0a986a729520aaa2edc5db08aa549c3bf93590f7e0aaa2edcf0323060a94302450d80724e7c9c191832362176c6c2850c8c4b162c180903d0cbe46cc1ca8625232211449de9183221200c430e800d19a518963128f030cdf57dc33846258b160c0401c8625233a0794053839d22da2fe40c3800d01ca007c2174625886a05fc9cf84568c0b108c8d8427b84f635922f0c5c1047e175c9dd458ba33a17848d8823f0b163c0c20e91830822109c8c591a70e2250e22f0c58b1e06) (ReplayFast.packedGroup 6 0x19f40ef87490b6e186c990934f0bdb230446385ed0d3917be178875f207517a608e82fd010e01f43a4800d0b6e0bc42f481e103d20a0405986710bde1c841279031205a24c41448a748e4340742118c2b154e3aea2f7d03b210e4094125c357049517a608e82fd010e01f43a4800d0b6e0bec17887210c76230446385e9207619f435145e9801a0bf4043807d0e920bc42f4867d0ebd17a62db863b1182231c4c18981269e1a742f785e9160e1ccc5d947218c2a186c30e90872102407c331808319b64e845d98005284e4ba471b417f823a0bf4043807d0e92003417d876502fe0a0423187210c3619c439890808e4305fc231828105f60bf43b2808700fa1d2400682f10e4219f433890330e63199c5d94721801a0bf404385b700fa1d2431ac7210c75118e11f937c82ff0bec17e8765023a021c03e8749001a0bc431a817f0e62161c80b9031206622ec987884f1b4a2054ac790070512118cb27902e8e631d2433e8273049a186c80f417f85fa021c03e8749001a07841a08231172605fc02487308c6b199c81082732065047604282fd010e01f43a4800d0b6e0bc42298451099a18d43af867d04e61a8c46888d5117e161c08e863b0cc61634810908f0ea641aa3afd02d083640ca31ac2fd010e0bc431a903b207240b4819823f26fa04ec80b8ebd0cce187401588b08c6b0bf4043807d0e9200342db867d04e61a8c46888d5117e161c08e863b0b1a18d4851902520de1d4e5bf8281000639da31ac23f26fa199c810424d8b6e18d4351407d8ea60bec03e90590ebe0bf404382f1205619f4228905500ca2dfc3b4407d85f61d4c17e8087001a16dc30d876703c207a4140901b00fa416c333863711764c3c427824d2b1e0a2c231900b180a415a3b3c2fb0ebe3b043a980390ece4e7c9c19055084641823b3c2fb047e4184214905a8ebf08f43a9803905f601c43af804d0ece41523b4c45320bd1d863b490568ea70bec3a9823d006a1d8482a8071009a1d9e3b390568ed3101482d47678276101c82e47618ea61d7e17d859520c208f401a81e320ae103c82d475385f63b043a9905505f61d7620e905a8ea70bf404382fb05e240ac760800d1ee2009c06f85a320b2113c82f87470cfa16dc82d87398cce35b2390c7cd1181168e2db89a70cce416a256c42720b912ae4db82a0842f168cb398216870f012469340138032004c03842e983c222b2035c29d02a602ec14e86552c6a54244b38c6b00d612b4226829b01a612acb5682eb05d20d640d681a70b3a4d84867951f04d60a14b9d872103c20c041a595a5070e2afc830438797ee406c831900b20ae416430e8221070d01ae4b38c6b05c601aa39bc0f90cfa5702379c0fb1a86326236fc049123d00062dd80008d5b16e49a446578dbe5bf2329ca131625178e3de9326813f012c04f415982b21dba286c3d91aa5141e0e280491481046e08d955289cf069c5e04151846a0542082c105125512661958b0888db175c56043f984fa2dd2146c14b0f3a0edc31c932f0cce0a34620437d8de21d4a1a9c50112d50c361a9871885e75eec3d8875d0d5a0bca0ccc4ed1585065e0cc819682e705cc6a58fa902da4132185c54f1059088eb618bd684330ddc2448abc81ff00cc1a3807081a3195c98880d1033e11c41fc85d70bc620b423a822306160864b46830d047a00d44ca8d0f01fe02f418b430d84325a341a082448617195c23885d70ce109ee2aa8b6c8447195c988819f08e2175c416847503c219c42eb822306860f82111c671173a0f8210ccad92b99032e0e380ca810f021c84a42018b820c2a043c087043241ca0f6c0492d1903ae0248a08810f021c39c8ed1212a139c84a80870e723b442df80eb1a320c34829827b03da088c83f85d706fa183424c845108da3dec31e90ab01c208d410090152a12199cac986f289332d9484a827b2112141c80a80870b7e088c83f837d08ea11842eb84552156429425984f50c36426456085091c3e153c329886510c219e4408887b0932002c66d9029001a32e2283c0870b7e088c83f80eb0bae08d43064223810e1ce42088ed083db021c39c8ed10b7e03ac10d822303d909ee84a80870e723b442df80eb04f50c3604387391da216fc075871104f718242eb841120fd07b61869014810f07b40438ed083db1cdc85440eb8ce2197c855800d03da3dec0438ed1004e037c0759073025640a400282a504f627cc13f90650612414c210840b2142178483f427b81d60a942e080871da241cc10f8229202a414c21093fb0e224282095c5b9103903ae0438ed103da3dec06f8027001a42ac28685d7030e03ac852844f096e12f4844885b08c204ac22440eba12a14340438ed103da3dec06f800d2156197c2958b7508b6419413d88e5205209fc9cf89cf046a03aa13dc0871da242ac28681ed1ef6037c32f800d16ea09ec832852b08b642543ed88750a0e1d7c2b690a1096642646d5931c8ebf143484a81ed010e3b448558f7b01be197c0068b7504f61f7443787d7004e123c23096b88a0f42ac32f800d0fca23142c387dd10de021c76881ed1ef6037c283852d091e1184bfa8d51202a1bce16790288a1b021c768907f0822425213dc229263d07b60438ed103da425422a827b0966139e21390a084f7549c9ac90a5010e3b4484a80e504f6422400690ab000a))) (q (ReplayFast.packedGroup 6 0x2b5408588c3180232a20afd0051ed6037c085413d8e92161c09acd2b0d3d04ce17d808b2d2e0bf4bdb854b097a12dcb37834b172a0bf42e082f1130e237400282fb020a11e433987792c5a05fc55e82190a1e13c47a7408b88be04d409983430b8259bc11f82f1020a022c1a58c2712d24fecbf884b1021228fc3c6888514a2548c66681e709bd04d6082859e811708fc17d81350022022c1439382826b069c2e0823f026a169c318888108ed04d622f84590a3206a40d385c1047e2c7c31885172bde16842b2860e820b08f42f081e9154e06dc0af823d026a0d2c024813b0bc207a4198803500b601f417d82fd2f6e2724264854b0a8204149bd97bf100609b416185e9193604f4bcd86be85875fc46138817095d04f6097816d058604f40608a4913f6288c5268431146503060f887710182323a0f8c2af179a2ee400d8bc8835f2f3c59c82af149d04f61c2813d058a19aa09ecbef1a0504be09e812f13c60ab44ef413d95962a044f38acf00362ac2097c2c50df504160db854102be08f409d82fd09920bec2f089c9026a04bc1a5804903d20bc46cc80a9006a01c4bdf826d1a4e31ac082868d0f021e4c0f881af0ce6202a082c163020a546409e43db9f8605b490141b782be04ec17e84cc82bf08f402485e103d2057c9bd89030ce200d43248cce82bf0bec2f0823d006a078c481812f0696012409d826b00fa0bc417e81b702be0f6c91a923b1f7245e491c8747005a16dc39b43db89420f6c37685b3082645c47d9921302de1a821edc7e12451057e693803500e2078c481844f0a9612dc29184e102be0b9c618849b07b6128692284132431126e62d922a87b70f6c3f0922287b70f6c8ba840d22e10f6e2db83db09364d2445d88c110ea231c4128d3f2429126e32f85eb2bda48a21edc1df1b1a32ea0afd21d247645e491c8be302be35bc91741b785fa0bec11e80491a4e09b440180350bc204d44e481e3120604bc1a5813b03d209ac03e82f1036e113c2a584b70a821384250849b03e21afc0b183db04a219c41f0449b8ca605b456a810f118623643f6863b0fbe126c4108bb500f64aa2329c6531fae3f3c7c98fd11f023f647e6866303be2f82329c40d08263fa2250c65302da12847fc4653821e1fa43f6884f0fbe194c9528ff925aa4a1474792bc8ca709ac56382e709420b1404d44a19fb610347f641b785fa0becbdb823d009217844e4803503c6240c1a5813b04d60cc403e82f1036e128431a86530d3a400c2098fda8d3b01f408787ed11261f7c17e82fb2f6e17844e4823d12060d2c135833101361a743a692dd0ce226e234eca8f15e62ae400d853a8ca74a2c20992d88c6b05c40b68ffe894312840b8816d1ff6104c7ea44a1821e1fb49d18893117e236431d84a10e964b5c69f91aa894327c45478af3157217dc00d853b25ad06de0db810f0fda4e8c45f88d90c6a18ec7fb92cd25a24694016874b094118ee3a485b70e2518d696792d525a61d344dc865f0b0d17be07189a688c7118c2c981388bd35efc0aa45e1847a00d4198940900e2011c1a1865287ab3a9c20d8eb282b305644dd417f85d2017c1bb407d82fe01f4767811d214e10a4849417f847a00d40f1811d00fa429c83e813b0826427a08ec07d02fe41f408e909f07aa101c83843d580fa05fc83e811d213e165420a8ece82ff01f408e909f03663b3c2139092823b178409d807d212641f42088ece80fb0bf4043807d0e920f540bf811d08c716dc3519423275505fe0bf811d823a0bf4043800d00fa0f543a485b70e723dda0bfc17f08c6113c1ea811d05fa021c03e8749001a16dc17d86a311b2236c46a87e3106622fc74c8749211e15bc4a7809b05960e22231c4630bd241bc835813b08523b0a2f4c46302763b0c2f09067082241aa231c463047a00d42f4906d03c6419c206906a8bd308f40bf82fd010e01f43a482fb0b8e240c2278765154e01243388c2a88c7118c761807d02fe3b1c0718667089e0fe4765446388c641b4213906a88c705fc08e82fd010e01f43a482fb089e06243b280ef08c615bc06f89f088c7062407089f1084e06da1eac11d05fa021c03e8749001a16dc17885930cfa19ec7b690350c76230c460884b118e1a7c9d586e9205a12cc81b86ed207608fc2ca94391d7a1054817417f823a0bf4043807d0e9200342db82f102fe0f542c9867d0c763db481688c3005e212c47643d5823a05fc17e808700fa1d2400685b70d46236446a884b117e18ec30d8f75275641a20bfc2fd010e01f43a4800d02fe19f41ea861b010e16dc31a43d585fa021c006807d02fe19f43a485b70d46235445f85870cce42020bfc03d023a0bf4043807d0e9200342db82f11eda40c430d807b0c76230c46087e3118e05fc81d83d50cf640d445e8ebd096640dc11e81e3082640ba1eac5b70d4505fe03d85951d7a4d4c819411d82fe115408e82fd010e01f43a4800d05e20f5411f85c108c617a4818902d202e4c8445d930f102a36941449007013e593c75e840b205d17a63a485b703be19f4127901f203a0f6430d9321269e23042e488c712de1a721eac03905fa021c03e800d05f617a40e585ef049e0f54390902487ab0bf4043800d00fa17bc12782fb0bd2072c01c83d5203a1c8614080490dfd0f5617e8087001a01f408e85ef07aa106c84043d587aa) (q (ReplayFast.packedGroup 6 0x164082807d05e2056c999884d0fe621b40af8eff083a46620afc2f100fa056c0789333109a1fcc43681050352057c03e815b2666211c45f8849118e05ea0afc05907ca087a0adc2fd00b20f9408289ae81e3016408282fd02b626bc0af82f105f601f402c815b01e24ccc4248847118e22fc67c917b235e05ee006863a82bf0bf417882fb00fa04140ad80f102be106c78f8f571dee3d543a493330cfa06820afc15b084603c20adc059020a01f417d82fd02b605ec9f7815f089e12dc12681d7245109360b68fef20021bcc80141d780fa0bec178917b1f76487c07c80e1001a111a0bdc05900fa0bec17882fd08a211540bd81b702e249148bd92431b1a093c90f41b7a3524b6495392d702fe0034333867d0c3609320bdd22902e24afa0adc07d05f6056c0bd81b7245635c40b89732836f0164082807d05f60bc417e85b1036e11540eb921b244e45d49168d8d049f186c16141d78b6205c496191970cca075a0dbc45b062e12dc0db816d1fda3aac3798fe2836f488c7da922d181a00b4605417b88a2113c2b7415b85f604140ad8451089e10a474f415b85fa05ec0ad81b72555056e0bd810505f6056c2148f1c82b7198c2d8817b00fa0bc417e817102da093c0eb815b1fc1093e7ca8455231d075e3a4867d0d46234415388d482f70bec082807d05e205ec0db86630c36075c22a842905ae05c43a4824f1df90b5e7928ef305871d1c127c67d001a09320ebc17b036e186c33185b300b2041403e82fb05e2116c18b84b703ae33d2125c1df0cf603ec2d988d111aa03d443a88a9117e588cb1e84970a7a173c2e586330e4a1d0c4134231a2ee3c846a3922e83af05b43a486331182231c64c86a30cfa3e620dbc5b3020a01f417d81b708b60c5c25b823102da3ad47fb81d71fe108c62d98f29247248cc0ebc0290dda302a0dbc2fb020a01f422a81b702e21ff20dbc4291ec505ee03e82fb05fa05ec923817102da4b6c22a900482f70bc417e801700b2041403e82fb0b62198c0ad845b062e12dc0bd816d19e905ee07c8eb71f7e00a47f9867f02221fa43f680f5117e0b5c1bd934882b70bf417d8059020a01f422a84291a2e05c47b240f180b2041417e89af00b2041417880f100fa075c127817100b2077c33e824b0642056c933926902f643842298231138206da0adc1d7049e092c03e817100b204140ad92651f8e437c2298231138257820adc24f0e9201f40ef867d05fa01640ad82c30b1a16441de963d06f617b498642c383ae093c3a4807d02e2077c33e824b06420bec161842907b50b0e03e824f02e20bf402c815b0586114c214925a858701f407c838905860f6428690db046227021c4c61b08524952161c1df05850c8617e805902b6041479a8f311e723cdc7538ed908a6198c3a4823113823cbc796850d0c361734190424b8cfa077c03e817105fa01640ad810504963cd47988f391e6e3a9c22986630e92173c79783d90c360c8645488bb0c65092e02c824b24be10a4934424b80fa05c417e805902b6059417d8749064249947e3845324ae092c89a804915890c863a4867d01f2077c0b885cf08520f6c92d845324aa0f6430d82c38ffe0dec9a742a781ea22fcb1e837b0b0d093e02c821f820a0becbb541d780b2041403e82fb02da5daa0dbc41724a106a62118f0082ff48f496c874925ad057e0af817102de3eea0afc97f247905665ed88c280b308fc2e080590bae2292048c0fb0121022e67380ee80b359bc11f85c100b24de413580a9016602ec9bd8039020a0bec17882fd0cbe022c3888c270c1e4fec4b485c90baa05649b083210da20d0c4ab831902be114422a84b32a4e39b4294812f026605fc0d4921b2702488c9168cbb245506a65298531193905fe6b58f2521a6087c4fe415fa6c202cc05d82a702670ddc456890903e1022e02c8039047e17049bc80a9030e51349bd82f105f6549c1b583150686383c1a5823f0b8201649bc80a926f600e408282fb05e20bf44ab860f275251ec64b81090946167c05980bb08aa022c56d85a8811709ac045817f08f102867918f610e923d7a045cf231df63d847af824f1dd90166045803d0b8208fc08282fb05fa5edc09981a5034e02841a597f1184e4fec4b48059275212f4315845a814306a40d381a5007a170411f8c2f0c221834bc480590aca32340504133811608fc099815f09aa30bcb4286112f12160c2bf81d7033e142a0afc13305f6022c5ca826b020a01f417882fd2cde197c0af81b705863c949098411244d0b0e161816f17b6230c1c4894f1e5248ac20892168713005c573861e85873ee47df8fbd0966267c7db41b789d211e20afd66f0cbe04cc17d808b2d2e0bf4bdb8b9504d6041403e82f105860e241a281b70e9a1d2c00b80f902bd06de21881b7251210547b141b78e9206dc07c801688633ff43a48ffe871305c474f816d082a3f521a2caed09e20d2c57942c3acde001432f813305f6022cb4b82fd2f6e2e5413585c1047e041403e82f1071210c41618219068a33da161cfed05863faa218c2fb05e2549c1b6438982da2b5441883890862126c161874b251210447b1449b82da005c07c810b01c23d943a68f6a886310c436b92c288630b0c3a592c087132a3c4f882c507110b0e3a485b70b0e230c4608ad5118e1a8c64c867d1f3212cc7cd41b78c6a) (ReplayFast.packedGroup 6 0x35e44ab851d0d62130c0a08c1523ea074c0b8812e8163077415390c7043609cc1e391d50ba20f5c11085c7154e4e7c02491fd04fa265c05884bd209e2f748fa97b502e21d2c56882c513e102c659e81dd043609cc1e382a723aa1034058427da18e0a1417a827f1f5609f48b491170b6e19f4b2942a7843608849cf81dd043a4044153828505fe0bd47c290fd04fa42d4161c02d0b6e5662153c1dd043a404410d8273078e439c1108997054e0be426090b521ee12ec26190f521f2209496f8ad6854f265c1e181dd043a4044139821b0442171c553939f21fa0a9c25e8bdd21f25ed40b8874b15a10a9e0ee821d21fa09cc10d82210b8e2a9c02490f70e321bc45c88a4d055e2f3414bc9b7264509f68fd821d21f50886139821b044208741e397128443086c13981dd078e437c873840501610776110822b043609cc1e3800d03ba17d42fb827d052e04ec85d90c9217e102485e84c1027a432a14bc007167909f62098007217d0776110822b043609cc1e3800d05fe001c86590c9217e19940ee90ad04fe4e7c17a90bd201233e485841dd8b9a0f5c17f90cb0b66077417f90cb05ea42c433e85f884ef1d24231427384ee09f476e821d04e509f6115827284ef08a4139c0071da9093e13e930c849b001c180424b98c2092c20a84071e31092e90084211e3508c62d38539184d04761e68b1d07c103c6a9189cf052d01ae11890550092418c006806b20c2165408e8ec1207e08a482d80e501e23dc422a824a81e308c482a806b20c21654760905b01ca418c08e903f0452003402480f1089e092e82f824b098212b2125c0872f6e1d1c50381e1143903c6118905500d641842ca8ec1004e024c82d80e5001a418c82c845b0b46130c043406ba0b6418c33285e7046241542e3803d009219c4126900b0442092c1278aa701e20f840718f7126f601aa127c5e70ce208c482a804920c61094207905d20ae130425e97b7010e417c16984f70e8e324c611424d870e092e2148ec080134c3c4008008846308c4830841b20b508c63ae8ec103661d8210fc01507c1077e11a93f083af5ac450c41cf84a20baa0dbc64f08da39b20d4c25106d2069c2c541a1846a1d5a0bdc0491a79057e033806d0045056e05d9718824b17646164105a29e4a6cb5992c10fa24aca080c247050d03c63388a0280fb13b4bcf405981ca268a003c059020a0bec17e80f102b6001c0808f3b1ed23d5c7958f6b0cc65edc03e8eb708aa19c47b2800d0e9a2bc405d8bb280fb0bf40828f6b05f63cac03e82f1002e03e413e80e30215040603e82f105fa001c00b80f902b603c402c810505f600a409292c724c248b496481130fda22fc0808fed04fa268c085410188a2040494e412580fa00a417882fd000e005c07c815b01e2016417d842924d6491496e81130fda1f7c45f800d2e9a09dc2c390030e9a115496c400781e201f4178815f0b660494003802902f606843a48df5069210ac2149193096646520d0c2fb00fa001c014812502be16cc07882f103421d1c1a4842922e9068617d805902f6001c0af8105085210ac91384bd105505fe0728a1882f7016408282fb2ed601f40038029024a057c2d9815b01e20bc43a4817b069245fa0bdc15f0852001e092815f0b66056c0788059020a01f417d82f102f63c6479887490cc6001c0bf88c30fc6068413b83d4834304140ad815f0b6604940bd82fb1e321d24798866305e201f402c80f1000e05fc45d852b1dea19f40ef809308a60c8479785cf07b257420bfc5870c6609f430d8ea708a63cba003cef50cfa03e43a4845f08ae3cd40428901069209cc46888d5000e3bac45f82811cca39da0bdc125020a0bec0bd817f0e8e1d24792417f824a057c2d9810505f60bc40bf8ef31e3e19f433186a311aa22fc006858682ff05ec17e82fb2f6e04940af80f1020a0bc40d484b302fe1bb434f88d90342225c77b8efd0ada14ea0d4c5b3020a0bc417e85ab0d46235445f81a11dee198c6be41a191aa22fc46880f500b2041403e963d2cda01642c3826b06ea4e7c1a08671186505fe2d9810505e23bec7a7867d0cc61a8c46a88bf1af905ee17e82fb2f6e04940af85b301e20164082807d05e20c8c22a84bd089e12dc2aa854b0b5605ec35188d9068a20ac9d18eaf1c8e3d620bdc749039e028478e8f1f046234fc1ec861b0cc6092a092c15f020a01f417d82f105fa05ec092817f1e023ca43a58f6308aa12f425b8eb501423d6c69f941d1c8d05fe092817b02be0bec17e8429085648ac95d8c0f097a4b02092c15f02b60414092925e82f7057c2d980f100b2041403e82fb05e20bf4bdb817f02f63c047948ef10cfa0d243519319261505fe2d9810500fa0bc4338817b1e023d541a4800d0cd200b45d982811d6905ee2d98029069210a48cd415f82b603c402c810500fa0bec17882fd02be4b1493491af24863d9c43180f900525edc08987e90fda03d43ef963d06aa0d5c8af827701ca4004228845526f60a040db834100921d2c1c1415f80b2041417d82f10b6e057c77f8f531e4e19f43a486a311aa22fc3338d7c82bf01f401485b701e2016417d82f102be48a48cc87490691057e03e80290b6e056c078805905f60bc417e815f06921d1c3a4817f240e115422781d682bf00a42db918122f61d246fa919f0966109c8d1415b81e2))))) (q (q (q (ReplayFast.packedGroup 6 0x105c22d8389088216b43498657068e078417a800d0312008454e817317d610ba20bc44f114222e2134c7bd066907fe22282d4830b07fc17240c184820bfc2de8709098257f425f87510d82061409d8bb70a02175c098813715a65fc417c803500e2011c20b8161264609a401a8071008e0584afb828701264bcc01a8071008e4c8c09d80050266030417889fd058a107c1fd40c1827646ec20f80c109320eaa20bc035000a13043848137068212fc3a885d70c9a105a20fcc5d031a0c941958a3a8183016c060818c882f5fc42734185826e175c32697f10a8a139c0c2441599ba5ce21d5cc8f058a3292127cc2109e230920f7c72723c5072e12783ab039630740f74411a7be4f745b682a68007000c39e4409800656021d4c00329dd0e0e00187fa861f000c459429f800622ba127c3a90aae26220c1c1c7030657c40d382a727c907f63d7830e83af075c244848b175507be1d4829e83970ea40e541918092285a051c5c1044902362db8086810316f41a285ac8007028c0018409098224ea001c19112320f940018081014616f42eb87090c120a943a8405187060342001c00300a100269ef80208007000c2118936800724dc49c8003082224cc025823300d1000e0f784170146171420882ff001a0024041828126f60be41228003011a093c9de89cf0c520584a84844c800700340f780031c46369c6e38d8103fa0f0c20a408d801a1994046424f83de000c7028d93049e35cc0fe8415860a55b45b840099252249400685b5001219946f244099232064620b85670322014420f8936832306cc040c0031235014649d80510822115449a856108a2064449289233026387a001c003081224ec203891880ff01fc04082e48007028c00184b5124110260018191814612ec49040038322246400184c101450fce11a93fa8007000c49d41918006102443b885107e60644204887910be104422a89350ac211444928e1f124506466968411082a104c64881911be51026c0480508007101c00188430f8e21d420583f30812602421840038aba157c21c84950926000c2c483e6886310c420483f3014610ec68895fd19dd10ee2058c76887321dc42883f308160f940518409086210e46568c7d0b7a1c242ec93fb054a182221cc40910ee21441f980a3126657f449b44318822328c69c81911ce910460288927086200bc2ae855b124a10e449a841111d910e605184390972248221cc9270862602443d884927562492218c92712760144051855d0ab6130c25d89353022248220bc2fd01450d260b28ac4849f364c1e18db48147093c05189270692115449d43498146249c127891d124a01449998843109e21c42298922849f24744928935049e24ec29a889510924ccc028424f8146249c49a8925123a11444478922814724744928431126a014420b89230e8e156c05188951182320c494808f0c52225c46c816f005a16dc48083490b2624b447f824f04d639343d04431923a24942188921087212c448c4439887224ec20f89370842101c49c81b3123510e621884b7124110c6218893b0872248c68d844f126910e62b0843b10c221ec7134431805e33aa214c4f713510fce2b0855f07e5105e03d85610aba601c2ae855b30151046424816f08710ffe5f98b33055e2f22046c871260a1ab2044c08901190f7e0e393ed13ad0a9e0368067054d0f6e091934087ab0e9cb398905138a1f9a1e6c5e701610ef601184a903290ee60a993172d1905461038150875b16dcbb743a19a4a571c24083fe8713193c6ff438388de0b92046c3b901190dee1dc879681d30ee40744375877230d21b4c3b90d4902be1dc80ae85830ee416042e587720b92079c3b901e50d5e1dc863c84930ee41244353877211aa1a2c3b90d050d061dc86be867f0ee43544321877213420e4c3b903910636281818d0c22193c01a97c4831b29342f3805b148613a428084f714920bc452287a50d96063217dc2fb0f6e4c9c3388d9f0c0e045419f8341067e19c430087b70ce625a46cf86072a4e0d14586805f06410d1619f81150ce21edc33993270c0e549c1578b330c0e2cbc1a2844916620fbc275850324e90d161dc86010c961edc27e857b0696276a1a0d41f036a1c7c3fc834116360abc5dc434186822f145e4886b17850d061a082af165e21ac599434199862cc219fc0050ce2367c30087b70ce625a408a8a49264e290c51180070d5659cc3d98a3307422912190c34b2ce63c340b38317843a3b6a17dc0050f6e4c9c08a82f085ef27ec23f8b2e85e32f94244970e852b0ee414a879085d700d43ac42a98a6606fca5d937702f109a61dc879704d107664ea8a0109162d420a8d7eb1639003e1a886db2ce61fe4a08833f00920bac17887b71a4e0be4621871503b218049c18969001e0544627418b8552062a178c04905e10bae02482eb05e3404cbf1968c85d70ee40a9941105ee1b6c3f387f9067e1edc4e386012836158c1d689e9070e1fe20c5c02111fa062a055c8df01560f7a107c281050a079c0f4800705b2083a0e6c3b9039906e63c181b885af0b4434a824c854f0ee40e3855884fb074c1a9427385421dd427242218d924d320d8c5330361077601b81e282830ee402481370d7d02c600381dd043609cc11082a701620bfc4cb904f05f24fdc26085c7154e00d4024880304da) (ReplayFast.packedGroup 6 0x7e61109041011a07e404384c10b7e099468485d70d761822132d04b011a088482080571206109c75f41f981c241342848491086a0884820808d0b7e1a5433d84c720a2186c2db874703f20b54132865f00ae18cc30788c10dd21a6a132c60d0c1207f427f8d1283f3023403d8f6f044241042e485d9059a076c80440e18442410403d84551edd023611081f9208101ee110904103f201ec75f82210b2a410203dc07b01c2088482090510cce113c82683f9263e199c070807b04424104227904d07f240fc0068049004e16dc3a394cf203218a4047827f04ca2864a5b8a1c80f7003404982212082411403d88bd0fca2314828845b0cce186c261808d0c6d0886110841d1d7d0c7e02b816885e7175c0e642cd88aa1144826843d208908262cc85a10411088620d8405209e06cc82141f9a09e411c8288425209613042598087209210948258669001a12f44cf904c839b0b3402b8750832708ec0ee4169839a0d44024800d044227cc1798b0103860c7c32f81690f4657340e6815306665f6444d8829068a0cb40fc86f91a1e2c1c57c8aef00420ecc391837f032619840a583a90d8a0a7a1a2c31f00920034110865f02d22bdc366831f0092003411089f305e62c0419997d91136197c0b487a3039a0d0ca16956d1a1e2c1c1c58af915de1984204433385e600341108b01063e197c02484f102d1088618f865f00925734144816905e6073400682c9142e13c42f982c9001a088450583290dee0d0ca1688e91a1e28744518ac300410886006890b0f460cb40fc86f91a1e287450696170042052c561872b0c72245444d86970d32198433384090442310218fc1cd001a0a945708b02854b0734152838b039a003418f939b17560d445d8833316f2006c19ac04914310cce0e686f9054b07341a1800d054a008468781cc863f2b840e642a5839a2b8402481cd06a200340b48b8105e62eac27882a485e759440e642a5839a0744006897b12f22eac152936b09b231245d942a5868607320fcc32d14b9073602482a483730cdc0fc40ad8f6e18042fd81cd1ab606e431380ac859f14042be42a5800e404c6598d9f054a57dc2e0939f04490a96338901284d3121cb6840818dfa02bc040426798f208741148ede849f1ac4361896884874b043a492c284230e9414341c580ae207c35e82f2836f015c338419b833631c20d2c007036a012c020931683170ffc4e18a0082b3003467d414f87260b8412641138c02015c9be86d481e71edc08985c308a225a425d866d08da35742fd80f282270d14343864f2ec102b6199826680ab25a432793c500aa2fb202bc2a5029e044c2fe80571a4208e4033806d1be202b4240414f854a015c08982390486193caff887d08ed02b60568e190c5a1dec99340b7816e13ac278824f14c60acc5ec411380ae5d42079c1a5033a06b445c80f2816f02dc2778bde816f093c52f82b317a9015e02b82a480b302dc065405780ae193c00280590076114465a84b31172069c5c581e1029e38da02cc38900af12f408980570482181c0ac84c10966062c02c8f5083171144303865f001a016484792af25864a5c01480fb0b6e186c31b846502210166002800d04d201620acc24100ae12f422d86030c0e17f411f84b3046a05646a8808f03c208420accbeb0436001432f82cf2afe21fc0f0841e822712f402b800d000a181c13492c100b3078418f40578c0e09a402c8159096606dc089823f007614ac34a89a1048210c411f852b08a2549c29086030bfa001456282bb2afe07849f28a9d00ae1acc0c5893c836f056422881b6829f0bd413d4113862201640a78747000a16dc30181592a4e11442fe865f022618542d386330576230c9d18349021d044e2fe860302b201640a78747000a14ac34a89a1193a044c25984510052197c2d686790b6e1d1c48088d911aa4e8c45f81110c6603ec30d929282b312cc02c852b2a4e1a544d082410c0e08fc134852b03064f94292800d03c22a720a7c4b300b2044c0e2865f001a0394845899f2125016612081c502261304259852b00b2116c2fe860305aa268430383350f7a07840068a9d038e029c0a7405988a20162089c4c10226114425981590a56549c29082410c0e00147ae8f571e960cd428487bd036e294a0acc00d0c0e09040e284c10226114425981590e8e14ac4d0865f133e3d343038005066a1ef464e81b789ee06da0acc52b2a4e14840028ecf1ed63d547a48f5b001a0cd433d85090f7e1ef46748a5310f2118423a885f2b1e2d9c77880bb1589044e0e2824102263ad40718f54822713040e282410cbe0f3c08984b31eba3b24006894f02de0562089c11301c63b1a089c0fb005a05bc08993a311b2105c3a383ac882f038c7ab43cf9d6e0034259899f1d5907fe7ab87471ea90716259852b0482180c30385fd047e08d426089a1038a0784134852b000a108c0c3952703fe1a9c006953f085d07fe01e852b000a0bd434985ad03fe105c002852b079e060c218c0a709f1108e3df8f8d05ea27fa15cc417079d0716002852b098226843038a77046a08fc1208ae1149e1e9c28084f7188629c45329323038a28c415c8a5b036e11441c4441f801a10ba20bc6e714d614bc53843898966090430186070bfa13041c442cfa18a3ea48fb82cf22290e2699387b10f7e178ca938187000a)) (q (ReplayFast.packedGroup 6 0x110421f810729ea334406a8ca684af5edc9158fb5245a16dc0168c0b244612dc63a9227087e2b92111c67b0b9e1d6a0fac413241d030660384730d0e1a240fa406f818201ba10cc5bd00b1082e271974883fb050c66080330a3907de00a97ae83b717040cec5d700b105ce28383f115950106105804082cf069c489859d052d054601a8d0081c7067402491e101c6003418881d681c7054478780350e82059c8f791e10cd20674207817323a2472c0718455050a02ec14091ed237a34341d1807b02e22ab20cec1670ce105ce8f081670ed5038e02491e1129247840b391ef0cd23e9c071800d14320544787831114da05cc23a8a2d1a4e343413f808c82e705447878037088610fc227851d14d2570c8f6416782a23c3c0b385952395059e0a88f0f23c206ccb6a415180b6050a09ec5a10b360162093c1c706c5047609184f72981044e19f8058821f1de42c041058c9e5f1207ac6230aed039601680291d4903862e080e10f6e03943558c1e81cb03843db80070a062f42070c35100921704420800702d21b7c08e81e70eb2310a039cc5d13ca038202cc60f00ae1822022c059063e016402485bf2b3e1844304880f18a20b4c2ec803d008a5a3202cc05903c2184202cc0090b7e015c30794392fe2174c02b8903050e549c003814327ca310c25e84b316ca11dc292865c808b05444d682df049900eea918bba802f48ac3a392268013005c2df8595000e0024022800d0076016407281e100ae01ca072c5bf19ce27f408a86d10c2101662e9815303c202cc4fe81150c1d00ee2df803b110207840a9403b88a200ec238882d2622016406a827b2872078469240458012001c2ca828505ea4e7c02b8045001a01ce2b98222808b00ec00384510b7e0114039805908e101ce13884b315d10166988846d024e0352022c5bf2b3e51cc304401b809257b2004c0070b2a005c00485bf08a2115400d81e1046a015c07282f502a601146288609101e172407a807300b20e7c1cb815103d903d684991e71eaa43c48cd802901e901ce2db8747252e423c8768f51232e0f6430d802903b603e433e943c80b3054c0248c4305423532022c455000e006c072801703fa01240f08153001a17fc2df8115046a114422a803b2cb2331c02c93670dfe2a741d08073252e452c96090ed24ee186c0224059800e165402c40e58036078447a801b00ae08d401d80070b7e567c6288609101e175402481e101ca336c0b98ac481cb093414e968d186e0f2c1e48d251a6a1de40ce836f2f15006e01d80070b2a005c00485bf08a211549cf8ce726fa5ecc05d80a9050a0934072801b0c2250e430797f1176e549c9b085d31336095c36882e906b246ec913852107d604ba00dc24d01ca243400d9789053a0f8200dc6e9049a5ecc135865f0bf61edc67885ad29ea053c08282e91962489a00bc0090b7e115410d8017000e4e7c9be8285049a5ecc00d80e58bb208049fd87b719e2549c6cf85ad05ba059a00dc5bf015202ec072821b120600ec08782670e92044c37486112872183cbf88bb72a4e174c4cd82570da20ddc55e801b17d1044e135813d0226197c0d0ce830c21044e09e874903ed043e69d91ba81cb086c2df8ce6802f086c0728611021e16fc30785d311ba1144a1c801727f602cc05d84552f66240c01d800726fa0a143689527193a095c08986a681cb043c2288007050a0934175850301c9044e10c8d3a821f086c0b440e582261aba00bc88108e1002604381a1005200242288455000e0b8c96d91ff01ca08a400b87eb0fae0184655804321fe4a4411a89c0802f044408780f902e2005c17a924685c7068400482e3064a0a14177432585c60684004824d05d60bbe024817f801a199c0bf42eb8b7e114401d81e1016630443088aeb19fd0b8e00381a10b2a002422a800500ae549c9ac939f050a02ec73f808701ca0b8c8fc86a7238a05c44f842e38452281c68189df248214cc0a18501140106862ca8087001211542df800d1eca3dac0038f170cce068402b952726b24e7c14280bb1cfe3cac3a6817107862b420d0cf171ed63d941008ee1043a06843b28f2b0e9a2d640f08bb28343080414282f5002e0c145bc8c39131e203a004c5951eae001c8f48229010e00a4004828505ea068400b90f301eb03e418280f50fd2044207ac80101ea3394a8d400988aa4b0c00391e90b2a3d5c9648229245a0f0c00481e10eca1d34ab68b388013001c2ca8455245a021c00692c302e20022166c0570ca20baa14bc2e3049902b602b85c1015a4fec14b4265876a0ec41d98be6815b0d2c1e985fb015a1b6c3578375190d02b61e986010bf6015c3288d5b06ea14444708255015a088633b84aa83f3069c664417384f60a82070ca05149a0c9451d408d8b2a5a5c338808d02e603848f391e519aa19941778af081c3165433880e11e26038c0c9c04913d903867d68fab1f3e3ea4332874d15e210943b284c11f4d0236b4b8595001a00dc03d844f097a152c26184b70bb602347d68fab1f3e3ebc345866502790236338802d011a36348e291c3237216dc2f7408d82da008423e852303c201c203dd0470442410403d8f6f011a1144822408d81c2413421a8221208202342df81f92092341c25d904b010e09948288747084e103475f9043032608e402480d12a12182428f83511845) (q (ReplayFast.packedGroup 6 0x4ae0068671001e33e46ce4127a0ea419c207906e823b10546e8411b87221e1a082c39b0415004668a801081fb01e4016812681b74b1c036c665001a003a008c0072bee004402483d1001a003c0eb8665258d006e1c58248802300441c3806d25ba0034024813b01b60f441a88ae10036542468a800f0be203fa06dc06d0ce201b406d80490dca00441c395090a02006e00d92c881b70034338800f2e9a4b22036c59524da06cc9488405259100760ec810513f9004696a801125ba1094964401183661654948840724d9003e0078bab002205a419783d102d20cbc0a98049101a5a3406785dd040601b43ba89a4802305a41a38b79001e2eac0b4815307a22e3c02481d32d1a00441938bb10a0a12ac4db8207077210dc4b5867704be129c1864011801e2eac1e880492d1a036c010800f17560f445c7816902a609f4ab08011003a2ecc5c19693048e096c41b8ba91701036e0c0800f82d2054c007802101b630dc07e8bb102360124b4681df0a0604aa08dc00f004205a461b815301b603f45d886db29d607b207ec00f004205a461b8b8f01fa036c0a981cb064e2de4101827313d1036e0b4832301fa5ad2007c33502a6036c08d968d011a04745d88503001e077c095c2211af10476b468b8f01fa09740b4411b823605a41a6956d291a1ed45d9897b12f23124b7540fd8ad60f0407e811d004214bc2998ba71766072c0468049025607d45d18157025a37145d841cb878207b208ec52b03962ecc2968ba703da15ac0468049023a07d60958ba1192651b48e783ef173104aea36848481fb03f408dc8f509e22ec207ec3c126ca05a41b981f5011a03f45bc86cf040607b207ed365281e227c04680e303ea0d5441188830256012450c82b301fa13dc5d040fdaa0e1d5407e811a83eb0f040968b8103960de45d94181970e2eaa0abc4f503e902562998c49012a05e209fc3230149005e00b922c823b055c08e40b5838e04fc1ef80b5030104d630d81350c6508563a397f684131eb410a4205809203fa0fcc2050fcd00de0498036824300bc090418580220612068c73501a107ae00381ea83bf140c21b41d58b82077a0aec33b041104ae10d82a4824f17440ae412184ea04aa020c007008103b609080ec820319446ad40d79a2a05a2063c2b909160af202ec16900ba2d4cbd58231000a281402e8b531cf60eaa02ec127018e2a3412b8b5b0ad6304c06b8b2b00ba07545ab822302960dfc9cb848d012631041cd810083ab01740638a8d01ae2cac12b8b5b04d625844af865f0f7e07e46b4405d84ae2d6c06b8b2b018e2a341bf8b3700ba08c206bc0d704b208c400281d484b3035c58a8049140a0adc5708b5681af095c5ad838d04a208c406b944084af095c024942d1721095e4c98126840b1b8c1ea41f9800a28142419327167d049e0068b04818f05a40638d150471031e05d844b166e001450281cb0756155402e81f9296a375a02ec0c70782001450283ab001a13545a987ad0cbe1224aad94c3113e226c191885510ce19c42f380ad09ee2d1c6498625167e0fbca23846724f610b402e95a2818f0f040028a05075613545a984e905ce12245a98671030e0b340569727024e0c8c063945681af2b8459b8257151a001450280d7167e11fc0b4873b1cf62d4c0d883231886081412382511645095e0b483a52a2508e60248b9084632d5c59b82cb0447012450241f58db2150a0c2c01d0106259208fd0f1229e5aec94d40a7814e147207fc00d1abd035606a804900ae200c48187b7264e1edc6788d9f0c62061206ac34b0092015c136890301aa06cc17f82310e3e33f206ac04900ae066c13681eb070e14e411894e30ff20bb41808369050d034612c836a819b0c7c0668ea31e2a0a04771831f1e0e16e413580150bb2197c67088c31096034478b933300f503460e6811f01c5033632f80cd1dc609ac783802f19be3c52066c27f1e0a2edc02b8005012630f406689e713be0ab44f18251296e0dda066c27f1e0a05b403d40c18b820cfc3054097874a0932046c34702d100de295816f06390066003956d003208e4338808d0032012426084bd096600dc28095ed012d00de024801904720fa433880c1006e078403885a507c24dec62640c1803208e404680490ce201fca8f827b070e0d6a04bc06b245a3ed42b7922b2446489c3a385b7193d023600c82391af226dc024808d003218b42ef97f503ba5e5c150804d07fa08e41d7956d0e0e0f6cb9384bb096e5edc04b8ae5246a07841af408d803208e4046922903ea4892046c019047219c4188801a8033006404680c1019a0fa401b845108aa153c29184c7094a127406a8cf2819b00642288523006e030403885032c61030600c8037196a1144291882d262201c413d81e126cd023600c8037098212ec2e184510a4603040688d211c261e2c98880ff136d006601b85c7003202340ee88730d62153a046c007006e0064261845b088612ec260819b12ae019c01182f90211006600380cd16ca5a5c0468443087e140425984bd2f6e00dc2ca85c70ce2001c1c3822303ba01c44398019008e0c042a782e102c60b92111c5950436363415e923d2482434c91886ef044503362ca86710622001c2ca80970e32171c01b806b2d2e0c0412b8267089e148c6c68c67091229cc066830b22de100a133c45b098e) (ReplayFast.packedGroup 6 0x171c0038595007a03cc3c18785019a36dc068801f0b5a1794025958304a2317a084c049157d03ce260800703360fdc066c0490d820bfc00c8595014e03340f086bb01e62afc127866c81e7165433887c2819b130c63d40a782a600342e38151273e001c2ca803d0092019c1888109098212f425980a711ba55b41ce942d2772075c17a8021019a1de40f78195153a423c96190ed257e16148cb40a782120124188800d021e075c05380f2821f165433841098b8e0124188815302a2001c2ca8d7909561c140a9800d03a22374ab681052c8e003a079d39f00ce01242e3815302a200342ca803d097a12cc09880cd04620bd40798109135a057cb4685af2f760aaa079c56928ba0714b4640cd80fe547a053d39f000e00f42aa806712e2060c20881c706a6029c17a84b31199032613683411006058a062c13d04c5030e7aa8f1f1eae3b1c7558e091e9902fe064829c810b1b2c1134081810a38da031c4b50982020402b83070e1216f40e6813d18a254f425f85d900c602fca91845f08ae061422680c312ea26d415140c3834e067c0878524817f02fc040805700921b8205fc06328c60202031c7090102015c02480bf00c603fc68a92e0817f073425a808100ae1c242ec84bf0b7a3144260825712ce117c22b82811369018e25a808100ae0c1c02480bf00c610a45304063817e018c3d285e709d201240408057097e1a54abb88e911465a3436087b918462b0c08e40bf80c600340408057009213a434a85e7291a0b4c68a87b506e60e740eb8d4d004213740df876d044d018e031800d0102015c0e68049017e295450b82571a2a4f4205fc063001a07342ec808100ae12fc2de870918a2130405f825712ce30fc5cb845f05960a0c1698c18817f01240408057001a4f4405f8d15001d02fe024808100ae4f4468a96e080c71c240408057060e073402484bf096a13042308457027a117c042844d02ba55ac21a95ed001a176462884e90b7a1a542f380f3024202fc06680630e2e06b405c949b0e1502fe05f80c3018a2c7451540cd8bce1a54024808100ae12fc25a84c108c2115c21a8709060e073409e845f010a05742de84e9001a57b4079812102b604ac06686f511d2221c42c948928e2314a0adcbfb146e2fd43d189472cb655da095c6cd1a9204ac5bb41218f4a04841b8877308d104860068165044e04840df800f02b627b20b2c6cd146a282c095c0b90e2d04863d286f5044e23a40c78a3881e703cc0908a73143628ec3d4815b017227bc38b8c6d056a298a090c12b001e2ffc05c886b0e2e3162079cc6714de2ff45d6974301721c5c62a40cd8102015c38486452cba0b0469940c7ace601ca040c4c1010102ce54082af13cd020603787090b7a0bf411240558242130478680b301de04840b280cd08b63c543338c3d04d63a8c03d8f1102de026c3ee886f0b7a038c2b6840d091e3c2423085d704461c0c74a808100aa57b2059c1211e1a05942de84510982115405d80b301c63c4425d840d1e12175c11182d501e63a5435a80c682433c340908f0682cb05a478a8057001a003c3338f0c8243106420280e305e63c22066c267187a3c3406686671e290336751800d1e2a3c1c0908ee300f609c478b9333109a09dc3f28f05013609fc0b280cd001d09c678384bf0832038a133cf0d1e2a199c0068c3d1d46113c785807b005a269c2db84c31e2d097e02b899302d109760068d6884b707840c04259830e1aba0feccf503f9095e10395088493277c5008533140d08c60c48728809b013407442238b7e0672081c103049907fe0ff8f5084434fec9e187b7025225a435c420b8ce2367c9fd936083fb3c7c914842b105506a60d481e1157d057e09b837b02bd07660e393ed03f9072e12080e0812b06ec5619377012906061888b510396017427882210646082c0e8831116a206045ac81d9158622749ba80491406070c4ad8959012a2ca41c583c88443082c0e8831116a206045ac81d9158622749ba889f11c6208c0e5805d0092280c0e1895b12b202541a18b2909c61be41c58b45164234dc16b950684170c445a881cb00ba13c40ec818116b22cd41888b51039601244ad8959158620d4b80800d02d20f843238b2904070e4c128890483b301245018203001e076415f8b3483b30d0c6878a8a8397072c59a8e8302d1072e024831103b205a40e58203951607d62aa87b883970f040b4826b03022d641888b510092256c4ac81b107c2072c6b48b2883970c8c0b48503039626dca3f41cb8caa09c432c84a683032f740b4415785b60422038c07103c2055ca918671024d055e3388022823b04741df4127823607b2011c12700461e1caf08a5708b20224528412782360124af08127070e0432095c6430f5211a2093c1e100e3578401a80492bc21e1c09b834100e2200c08d80230ce20f84a9183370caa18c208dc11b2e26055c093812b2ad9055e338832300920f440068d1503ad008e011867102ad008e68a802282af008caf0803300920e1c14081e1199d008e0118127824e41d2011d5e100921e1c03f803302d2019c01180f7017a04c41538671001a003c6ce95c92bd20bfc13d4127977e049a095d5e1070e00d4024812b04fe19c40f08d15199d04ae17f95e902560bd4604412d801a003cb468a5d1a1e0e2c1e88d4d00422da4b70849f0625)))) (q (q (ReplayFast.packedGroup 6 0x2cc7aa80a7155101863388027050a002a00bc061002d014e0058670804f0c7c338400b80ae17040058027000e014c00a95270441014e00581df00a6033402240538016001c2e080cd00ae001402582f5011e4e7c0298e7f074e0e94a9381870286088418d84bd096603844c386d1025e07bc039838101be07fa047c057002a08949e187b71c95009e02b81690016170402b8d9f000e4fec10580ad044a09fc052400b80ae00d401395f70b8206cc01a801d00ae116400582f5050e295cac9808f05c225a44398a508017015c0da81872ebe007422c845f2bee00144c980071cfe003406a81b3006a0334126809706e609fc1c98265001604dc1a085190191002e22c843508be14ac0258003005e03340a38057000a383ca87818b125e141c10484c907ce15d4248884d1136229c3f987e51112002c04e809901a22c9c0a6891101ba0e0c5a081190221002e005807902224082068c09d0132053415782c5178d033602b8063000e549c056816905fe0a1c061801d05f211640cd836d2b25030e003803c8097030c02580d08187034c0668233047a030c1f2866f01a6012c7f4806d1fd5034e0f080cd8092012c06183e52dd22f2c038404b800e03c41c3804b1fda03c411a85c11d56034c7f180c302d2102c7e781e72c9e4bd40208c651995012e07880c300c63f9406681eb0bb208d42e089b728ee012c33b821712e60692078cfa50b823e0c0788fed043a043c755824105fe0be45538fb51f2e4fdc1e183051635043e061806308423f92078c0c31f4a3ddc7c196791f2e003417a8fb501e2164c7da80c31fd61d2409c40f181863fac3a48d590c09034e7bb80c30b76149c37481db0605034606183e52dd103362108eaa81873f0c00e80c3000e050a061cfc31eee13047e18fed018612f42598fe71fc619ec07d8111274623644808fea818700a400e8eaa818319049a640af8a660df4561404d8392136c02640838696140c041409f872a3a2429e408b8be217d402e4061981e090a027c5bf07e5010e33281808077354423780f1073200ea00fc00300c20074003801f008608a41158f5280873c3411691e4803f086c003801d015e171c2ec801f00c60be405681d50dfa1aac14a804f1a3d007e10d8009000e007405785d90b8e4e7c144808b05ea09fc665801f04523b1c7aa8eab1eae0b0c77b401fa70201ec78691e7239e44447d2916500520f5c02180f9003d022e126828704aa53d42ed8229018501860018053813e014c10d80070ce20184ab68d3c80c3171c00e808a80a7007410d8007015e027c2e393c3067232bc2e385d90436001c9e181290b5a51d4029801d0f561b6c17c800901de34f403086ae815f31fc1148316814b13040708044813f086c2e38007003a05a4142827f04220bd41cd80ef1a7a19c4a938187024a0c6c04f84bd01c2044c3de812f03de01cc16281f0813f001c041c01d02850186657870d015e2d9200fc0790f9e580a001c0610006007c04195090b8208046cf819c8107000c0308083003e175c342978680df0f1cb27821e80c3018400391c880c3000c00f81b30b820c8c041964f03ed007e338801f24ba36740f08003078e06041168f3080070184041800324ba19c46ce8181045a08ac1e68f31013e4722001c04900c2020c00183e10342007a001c007030e179c92f808300c201246ed91c9014a016c0da8ae12652437406084e900de498412f843310a6215c47381cb043a017403983810dd61264001829116190306030818715c2012492c950f1c1e335c05b40a58b3e170400a808300c2061c09293c32a4e0b744b483570449018600395232496020c0608f31008602947e18f3101be4e148e482290512007c03087d51a2a4c3c06691332c06497a060c083018200d405295230092007c68a81e9019a029c03840cd803e295c13f825304a20a4c9018549115903068e4821d070e4372052d1c90092007c1408039014a0304115925d0b82029a060c1e9014e19c46ce8180814f029c0d3819f0681029e14d8d1f2ce619da052d1c9003e0a1490182811a9e3cc41148c43014a07a4a2093171a3e06043be87850d66367406086b705d1020e0f0801e804f19443ac401f804e007c11a8168807b018c0a1401f82d2007c013c03d24bd007e02b823f0482009c00f925e804f3cc486e815322660a7414580270092024c006800f2d1a0f4452e8d0f2dc23534010956d05520e2c5af4027801a3f0c0248236803f00f41208f31046a020c7e18027003e41aa041c241046a08fc02b80390106029c13081ed1a1e42cc4e640a782a61cb201ed25d0ce201b2013c459139e4ef4047815306e654241508d5101a6058416f8994803f037c006805b004e4374901801f239232ac13f87d902a6310c3ef82a11c66273c92a401fa4060034399823f04fe3674007401d8b2a19c406880a7021e0a1c02485c7003a029c25e810f2f6a006408e8595070e02c400f803d03560332087c11d070e171c06880a7007a01240f082f518e60f8200ec0a7007a1654003801f021e012438c8311023a0e1c058801c823b345405340f385360f82068c0a704fe00642ca86710502007c2e38007007a0124ab683872d2e5edc05880cd85d2073c372401d83c2007468e8b90803f130405382ff019a345400f40cd800e076200fc0a703c2077435882ff05f2) (q (ReplayFast.packedGroup 6 0x13a402d801901fe5b842f881bf294a0fb40934019806a0e1c0248d3108b100460058c3703c20034010957f0092518c0eb82d3001204dc4e6948d0f6a1df43cc834f00ce086c002813109d200d41c380110032006c00e8d3108b9006e006800f0092016c00d80ff2dc217c40df915b21f24a9c97f94a4803300d4004800b00ce518ca4687b503c230dc09b89cd00220034010957f0092075c0078799069e086c002813b09d20e1c02d808101124ef44ca80bf01ee03fcb7085f1037e3fec851915b21f203f4a524011801a1de40248a9d07ea540ca4f827905ca10fc06c400b800a00740054005801204ec01a82410b821654afb801900c6184402c864d09aa0124be28004801300d41c380490012001c0cd89b72ada00440d982410b82311c401834103a60064308813d2646205c0c580b701c601cc2448002803309041c380e08023004400480072ada0e1c024816902a612ac0db968c80230e1c0588009000e55b40cd8035009207840f48a7d179600445ee82e9039e135c50883e10b5a55bc5cf401180320552004c009070e0d2c17f868101c21c62004c007003a26dc1c38049005e002468a827f03c203ca004c009001a0bd417f83870092054c00784ab0e7e03fc1e881d1002217c40829263234633e484e402f8ce2002617f8035009206cc12085c1027a309c401826d102e33f2000c02f00120034000816900ae003a000c02f001200040038f0503c2170401b8047002a029423c80e10445011e0c38c6f024900de0c082011a7500be794802b0ce201b40f08007001219c401740099e3e199c7944001800200ac78f8f290cc616c4035800705f23c1479586ef2ed60024072845508a23c9478e8747026900260008f2905f23cac0038f0500561bbcbb585b100d607f425e84b31e4a3c8407d809f042a142402340019e3e00dc78c804b006e3c64032800900a6114c01b8f1900ca3cac0358f291e3e4ccc0298435109a1f94004852b0b82322475284fb001a199c1378d890136334c772807700ea05ac30a861900d20e0c44688cb00023c84348851529ea01842a785d72fc901a67948f2b00d63c7c01b8f192666211c45f800900ca210c029800d0cce161c3a18cd30c32185c30a8ea509f6362403b843510ea14ac2e08c89022e018479084cf265a134c289888b061d0186348810729ea12c40fd8cfc80a73ca478f8f1912a23c7201bc0091e5201ac78f800d0cce115475280e509f6113c78e89a70b6e130c795400980d6014c78c80371e4203ec004800d00d63a9474f84fb021500de34880531e323ca478f8f2500d6003433380091d4a116c74f818901de13ec01b89ed050e18a44cc82f90089002617c800880a73ca478f8f2500ca23b442388bf02b20be4795404b80c6196a023cf1d08a23a92018c4f31c1d00ae338802a805f154c0c0402b80560064003802f1b1a154c12d402f805600647938049245205fc921402b8056002c00686711b1a0784007402b800e19c46c6800d0aa6096c007402780321c3c22889c0804b07d4013401f956a11ec5594005800a140c12c40058ce20014570800305e227f4309832b04da200c09e941f0cea2f745288c9d006605f41428c85030e4ca41fd8385025d002e1e380708007197c002802704d606dc3388061010a000c00f83e5004a00ac0a3800b00a600cc0f180930b820a0455380072a4e061c053824d036a5d7c054806904da03840238113027a309c58f87990f7a0bb40c5812f2b4e5cfc2268149033605d427480310ae20f9c4218849108e4c3c46388bf023e18ec29b8636802f1764be0400b80560094001801f07ca02140308671004e06dc002800b0b820a0401c80072a4e0c6473f824d002a176401782130252083c15d8453244e005c48481ae805f19446329317170604040d381ad02ad00ae33880c3004e001433881b70006001c03180ad036a264ca93819b07ee061c9948e0f003e0f940308bb700de009407081330da5009601380bb00a5000e00180250ce2002400540258ce206dc4818007012d000e001808500c219c401381b704d6009491592c12126002c1408007005600c40498319229e39fc8f3814725920c241e183e70176114c59c8a8110864a6c3a281bb11ee1f02012c025005719c40038063004e06dc0028061176e02b40cd80cd017601bc14086d32a4e0dbc4c982e8804b000c0308671004e06dc13580050cbe021c04787491a52009401780310056012c2e08281000e3b1c18c8e7f00f6029c1e181ae811f0184338802704d6197c035800b050200c466f9122810f19c4013826b0cbe021c00582810062337c8a840858ce206dc04280031206001c04780978982050a047c053010a000c0048670810b001c04783e500a614ac0308671004e06dc0028bb7010a005c3b28b39140e02e4265937d0b8209341598c65162d02160308027176e023c1f280530a5619c40db9479000a1a5403185bd2a4e60140568763031602ec2838249098a1a1c1c7896906420eac2768084811f014c33881b7000a4df42e08039000e023c04c8229043a025c04e8ec7014e06d204ec061004e09ac32f803119be34a43a691228133009c135865f00f644440188cde812f14ac030802704d6197c8068c3b006234a2047c02700a602ec0db80071cfe00e433885c1000a4df4030922b2126479c1e181710452) (ReplayFast.packedGroup 6 0x940318005006301140514025802e1b7412f8025005a01640028031015a00ec1118478807700b4024824a806300b405a8168804b005c00082ad006205ec012825f00150096018817b004a000415680590062004401d80d509e200c400082ad00b200443cd803b01aa02cc561889b113e238c00b85e7005a00fc071822900e61f2404d86cb2aee027c34a806b014206d4367403f806200041568017005a0164069803f009e029201fc01700b2028a01dc0fb0063005c0168059176e184200bc017005a00c4ab6807e806300b4ab6867102f5005e1e086710db9000602c8001008e00c4016803b000e2edc030832b007e342c00b403f80b20004018802d0076001c0238bb700c20cac12f801780ca1354012805b1c5e019a000c03b15c2001c0028031000202c4025856b058a00ec0168059002a170409e804503e20be461c40018062017c01882c502d200b401d803f278638ec0da80172f7203240008051155204fc78a80550e923c5a028c02d007e06d40008031058a05a402c803b278638ec00b97b9019217641bf8bbd05b208641804017802e00fe338803a806b00d401f404b80620b14016804b273601e401d404b80762b8406a403b81ae1b72018c1691a2a00c45888087091200ec53d80250db900ee025803b161a025c0188b1112862504043805900ba00b412e81b116160c8c24c87e705b21e0c1b680ed27c9012e36e802d062900c6043802d2736014436e402d82d200b4025808707361b740188b1100a31ef405e8002806300b40b4804b07360e9c01d809712862504043807d00d20164018805c809705a41cd806900fa014402582b302d20e9c064407d805a05a41cd83a5010101a60b4839b005a05a41c9806880a300b402582b703020acc02c805d15c225344a5805100620352028c02d00960adc0c08ae10566178c068800280970164016805d06e605a41cd83a507260e9c040807f00d200ec3d3872300fa014402581bd0f4e226c41b88f1015e0f1203ec1690736135436e404b80b20174414809f06ba1b1436682d12ea60212016c169073601640b4817b012e0e941c983a700fa00b416283ab155203245de804b01aa01e62f180831785012e4c6898b006313c404a402d80fa05a41d38393074a05ec1b9805900ce01840328093008e02243d3832b2d2606f4391814b107620f441b8839100a228c3fb882911ae52b41ae804b0062035429994b91586552c0bb83e314524d54376802d276601e407c861d0d2e4c1c0f9822e80970184b49883d114620dc0de8059008e1e9c02586cb081218fc0cc805b2fc2179c4ee407d82d20e9c1c983a500b20ab415780c9016601ac008879b01e6026c365809f113603ec04c80d5016e01f207dc4d502f503ce15682af01e6048c02c8011059e13dc06a87c900e613c407140f382d20e9415680b307260abc03583a701920164008879b02f60cc401b86cd013e226c26a80d509e22b0a04fc723076e20a414f828f2959020653d8a8105660202041c47f000500ee59c8b17056600ea034cb2516160acc034405982d201640418e830db9020e1a58082808700ac04f804319b103860798180810705a4041943f2a1203ec5c68255041a129a041c0e101061c6c07e83c718c65fd415040fd81c21c6c03881b90285020e070808281f7038438c808389fa020c649807081c3016410080e081ef0a6c4b381ad02cd03ce04082cb150101663db80030e3a4c9c079835105f60ab4162805908f6045402d40f380061edc9938115013902f623f871d264e2c3a04fc001045a00aa00dc1c1003501be05e809f18050126024806e818f012406340b3809202ca078c049035103be0248c9c81d3012409640e580925b8206fc0490c250366024817281ab01240c540d380920632068c04905ed033e02481d6819b012417840c9809206ba061c049185502f60248596817301246a64073809201ca05bc049053102b60248d02814f01241bb409f80922cb204ec04913f9026e02481a2813301241f84097809223ba049c0491441023e0248916811301244874087809227d2042c04913ed020602489de80ff01244fd40778092283a03ac049141901ae0248a3c80d301244fc40678092278a032c049146101860248a2280b70124515405980922892029c049149501460248a00809b012451b404b8092289a023c049145d00ee0248a06806f0124519402f8092279a00dc04913d500660248a4880230124526400b8092293a004c049148d001600580190022012437083870016002401784bd000a01c402384fd192a006c00c803500ce00ec00887c3009a00dca848cbf019e145a023c00b001200bc25e800500e20064008804919261b8201dc13b0e0e15e403883fd01d2100428d8050803700dc00c8009005e12f4008838700360124b46810d2a120a4a01bc009009201fc01780350036155405e402f803a117c00e80190012012403f80110016019c09d8035070e00bc00d968d017a054c08682a1192610441b38457077a00ea017c00500e1006e0f0800a8033001433840118016002409b89cd186e0784a46879928c60d3cabf8005027613a41c3804900b6003400781d70042004425e8019277a02fc07f96e10be206fca5283ed023500660048011097a002c61b81e1001a0084abf804928c6075c007948d0efa1e6409b834f000a))) (q (ReplayFast.packedGroup 5 0x1b3419485f30d1d00b60008286802f17dc04580288007000c00b402980060602013c00301e9008e001806e8043000c310401f8006008200ec00300a500560018610800300540f08003050200e4142801f00020164011801d0b8e001c2c780f71a9e030c00083a30a7e009c3a481968047000c1408001287e016400f8039050a07a400380f70b1e353c06180052fea02aa00fc005000602ec01c86bb05f20bf42e28281050a000400f8c730b1e332c021401f8006000417e8d4f01e100560548015050200e40f0800105fa26ac98b819f000a264200ac00301760a0401c8285004a078400081e9000e345412680f70b1e0054b9d865912e6053c16e810925ea4f64021401597064c5c0818c43028226da009c0130006005456682c50325005616482c7005d004e07080038ce22b840038005002a310c0a184e9005a4e7c5ee80130196171c014802309aa179c61381db008a013c5698969000611dc1b9803d003d00560028007004600b400a94370ce100a63388063000e00ea009c031005a00cc0be80130051008e0168058803f006c06680ef01be5c8c0118835003d00fe01680008063001c018403d813a037c19580cc806300b40b480010ca20a042a8402d83c2003a014cc850001008e5f8804c8043016411c400f811a00140a1800f006219c2007c02102d2054c0079317000a2282007c50102d200c401189bd000a13dc0b4803103ca008401193e5040e0034067800f0c4a01c4b30853f2cda130425984bd00da036c01492b10e5e4afc0488d510a124a62010c04707a200340b4957f001e039452e80b9291a1e64024803b09d200140258021005a2b0c299889d26ea273401e953102f2045c01f404b82d230dc023404983a2011e018867103d900ee0028142806305a40068057001e00c41e8956d03a2523452e83510f3200ec023820501ca02e406784f101c630dc4e680e9004200f43308c6d07661c8c395889b0dd60a7a023c03b006207440a98169008e051411d84aa808f05a401d8153035a0a8411d8142807705a401881530076011c05f931704762282023c4e902d200c4a46879914ba07441e8800d00ae003c07280b9186e2734010802d0a662b0c44e9375007a05e401f8117000a54c201fc14b076614cc006828d265e0374075403d801a153403a403b806207440b489cd02d200c41a88153000a08d462182a1018900c601881692bee2282018c16900ae07b40a98364805b06fc0dd819080370264283801b01b100960f08058804700141224017800250fc02c86110746008a000c0070002005c15782b7030219c40168059000a00f40184017805a55b402c8017005a) (q (ReplayFast.packedGroup 4 0x31c9f287010021000e00080050006005e68a802503c20054004800d00560f0c03d8fab02da039c009400383c209fc00140119a4600fa006c017003d002e16282cb0051002602c801f0622009c0118009004e017c00a8ac9091213c41f68c81113e2154b8683e500e100260108015004e003403b80110012001c07380350161002600e83110032121c278800d00ee009c00d802f04d2227c44d889d11c622249ba88d700620ac401b8061040601ac0a5800b074e00cc11386952f66151c295802d001100ce2788269113620a4362876d2ea60b4401c8360801701ac017801d0f52023c00580b7014e010a016d673001a01dc1d381f900d6296421a833d07ba5d7c10681e90b59009e0138b39001a2f7457d4027862200a400f86e9004201fc2458015258a2ccc014801f0dd213c403f82b7161a003457d81c30e76122c013889b0f46198401d8a8100662c9420486cb0d9a2cc458d83a5005a0104bf3403b966600a400f86e909e201fc15b8b0d001a2bec0e1873b0916009c44e88d726ea226c4a6803b164a09441c9802c807714cc317803b183600f415440178dd2005a021c723007605e47378c4126aa00f636486c7269900ee41487a902f21c8c1ae8e6f08120dfc620874f275e19f40604033873200ca01cc247005900ce128802c8063) (ReplayFast.packedGroup 1 0xf000e00140a18001000a000c25e84b3002e078400097cd03d2079c0028025002a09fc1cd8009001a004c00583bb00e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37417 : (runProg 6 (evenMask 217) (s37417,get4 s37417 0) p37417).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3906 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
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
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4195 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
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
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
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
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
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
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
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
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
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
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5946 := (m.poolC false [53] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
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
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6701 := (m.poolC false [51, 53] [30] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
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
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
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
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h76 h82 h88 h90 h100 h102 h104 h106 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u106 (R u90 (R u76 Z501 76) 90) 106)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s37417 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3498,(R Z7034 u118 118),(R u1 Z4 1)⟩,⟨Z941,Z4780,Z7688,Z941⟩,⟨(R Z1815 u100 100),Z5652,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2684,Z6568,Z2684,Z2684⟩⟩,⟨⟨(R u65 Z225 65),Z3716,(R (R Z7145 u74 74) u104 104),(R u65 Z225 65)⟩,⟨(R u82 Z1108 82),Z5062,Z7786,(R u82 Z1108 82)⟩,⟨Z2038,Z5970,Z2038,Z2038⟩,⟨Z2935,Z6690,Z2935,Z2935⟩⟩,⟨⟨(R u65 Z447 65),Z3885,(R Z7416 u104 104),(R u65 Z447 65)⟩,⟨(R u90 (R Z1337 u74 74) 90),Z5204,(R u90 (R Z1337 u74 74) 90),(R u90 (R Z1337 u74 74) 90)⟩,⟨(R u106 (R u76 Z2281 76) 106),(R Z6130 u74 74),(R u106 (R u76 Z2281 76) 106),(R u106 (R u76 Z2281 76) 106)⟩,⟨Z3106,(R Z6816 u118 118),Z3106,Z3106⟩⟩,⟨⟨(R Z718 u74 74),Z4309,Z7594,(R Z718 u74 74)⟩,⟨Z1514,Z5360,Z1514,Z1514⟩,⟨(R Z2504 u104 104),(R Z6443 u118 118),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3252 127),Z6923,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3572,(R (R Z7075 u74 74) u104 104),(R u65 Z32 65)⟩,⟨(R u24 Z977 24),Z4801,(R Z7710 u118 118),(R u24 Z977 24)⟩,⟨(R u36 Z1833 36),Z5739,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u113 Z2738 113),(R Z6594 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z276,Z3761,(R Z7166 u74 74),Z276⟩,⟨(R Z1180 u88 88),Z5085,Z7807,(R Z1180 u88 88)⟩,⟨(R u106 Z2115 106),Z6010,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R (R Z2989 u26 26) u42 42),Z6716,(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4036,Z7436,(R u79 (R u76 Z544 76) 79)⟩,⟨Z1393,Z5244,Z1393,Z1393⟩,⟨Z2342,Z6242,Z2342,Z2342⟩,⟨(R u63 Z3127 63),Z6833,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4456,(R Z7621 u118 118),(R u79 Z745 79)⟩,⟨Z1540,Z5405,Z1540,Z1540⟩,⟨(R u113 Z2530 113),Z6479,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3268 63),Z6972,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3620,(R Z7108 u74 74),(R u1 Z91 1)⟩,⟨(R u82 Z1012 82),Z4848,Z7729,(R u82 Z1012 82)⟩,⟨(R u102 Z1900 102),Z5833,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u63 Z2811 63),(R Z6632 u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u15 Z308 15),Z3814,(R Z7336 u104 104),(R u15 Z308 15)⟩,⟨(R u24 Z1197 24),Z5136,(R (R Z7828 u104 104) u118 118),(R u24 Z1197 24)⟩,⟨(R u106 Z2176 106),Z6042,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u106 (R u90 Z3010 90) 106),(R Z6737 u74 74),(R u106 (R u90 Z3010 90) 106),(R u106 (R u90 Z3010 90) 106)⟩⟩,⟨⟨(R u76 (R Z614 u74 74) 76),Z4193,(R Z7459 u118 118),(R u76 (R Z614 u74 74) 76)⟩,⟨(R u90 Z1431 90),Z5298,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R u106 (R u102 Z2379 102) 106),Z6284,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨Z3185,Z6852,Z3185,Z3185⟩⟩,⟨⟨(R u15 Z766 15),Z4644,Z7640,(R u15 Z766 15)⟩,⟨Z1606,Z5453,Z1606,Z1606⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6518,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨(R u127 Z3300 127),Z6992,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3666,(R Z7125 u74 74),(R Z162 u12 12)⟩,⟨(R Z1070 u81 81),Z4891,(R Z7753 u104 104),(R Z1070 u81 81)⟩,⟨Z1977,Z5865,Z1977,Z1977⟩,⟨(R u24 Z2863 24),Z6659,(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨Z366,Z3859,(R Z7360 u118 118),Z366⟩,⟨(R u90 Z1268 90),Z5183,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2237,Z6090,Z2237,Z2237⟩,⟨(R u127 Z3061 127),Z6778,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4247,Z7487,(R u79 Z660 79)⟩,⟨Z1473,Z5316,Z1473,Z1473⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6340,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3226,Z6877,Z3226,Z3226⟩⟩,⟨⟨(R u90 (R u82 Z901 82) 90),Z4752,(R Z7668 u104 104),(R u90 (R u82 Z901 82) 90)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5506,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2635 113),(R Z6544 u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3376,Z7015,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3519,(R Z7056 u74 74),(R u1 Z8 1)⟩,⟨Z952,Z4784,(R Z7695 u118 118),Z952⟩,⟨(R u36 Z1821 36),Z5662,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R Z2694 u100 100),(R Z6574 u104 104),(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u65 Z233 65),Z3733,(R Z7151 u74 74),(R u65 Z233 65)⟩,⟨Z1129,Z5069,(R Z7792 u118 118),Z1129⟩,⟨(R u36 Z2048 36),Z5985,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u113 Z2947 113),Z6699,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z455 u74 74),Z3984,Z7422,(R Z455 u74 74)⟩,⟨Z1345,Z5209,Z1345,Z1345⟩,⟨Z2300,(R (R Z6143 u74 74) u104 104),Z2300,Z2300⟩,⟨Z3111,Z6820,Z3111,Z3111⟩⟩,⟨⟨(R Z722 u74 74),Z4324,(R Z7603 u118 118),(R Z722 u74 74)⟩,⟨(R Z1526 u26 26),Z5367,(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨(R u49 Z2511 49),Z6450,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3256 127),Z6935,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3589,(R Z7081 u74 74),(R u1 Z37 1)⟩,⟨(R u24 Z987 24),Z4808,(R Z7715 u104 104),(R u24 Z987 24)⟩,⟨(R u36 Z1837 36),Z5746,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u113 Z2745 113),Z6600,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u102 Z283 102),Z3765,(R Z7171 u74 74),(R u102 Z283 102)⟩,⟨(R u24 Z1185 24),Z5091,(R Z7815 u118 118),(R u24 Z1185 24)⟩,⟨Z2122,Z6016,Z2122,Z2122⟩,⟨(R u106 Z2994 106),Z6722,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u79 Z555 79),Z4124,Z7440,(R u79 Z555 79)⟩,⟨Z1403,Z5255,Z1403,Z1403⟩,⟨Z2347,Z6250,Z2347,Z2347⟩,⟨(R u127 Z3152 127),(R Z6837 u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4472,Z7627,(R u79 Z749 79)⟩,⟨(R u90 Z1545 90),Z5411,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2535 113),(R Z6488 u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3272 63),Z6978,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3637,(R Z7112 u74 74),(R u65 Z116 65)⟩,⟨Z1025,Z4855,Z7733,Z1025⟩,⟨Z1911,Z5837,Z1911,Z1911⟩,⟨(R u63 Z2826 63),(R Z6639 u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z331 79),Z3829,(R Z7341 u118 118),(R u79 Z331 79)⟩,⟨(R u24 Z1201 24),Z5143,(R (R Z7832 u104 104) u118 118),(R u24 Z1201 24)⟩,⟨(R u106 (R Z2186 u74 74) 106),Z6062,(R u106 (R Z2186 u74 74) 106),(R u106 (R Z2186 u74 74) 106)⟩,⟨(R u63 Z3023 63),(R Z6742 u74 74),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z618,Z4208,(R Z7469 u104 104),Z618⟩,⟨(R u90 Z1435 90),Z5302,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u102 Z2383 102),Z6292,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3195,(R Z6861 u118 118),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z786 79),Z4688,(R Z7645 u104 104),(R u79 Z786 79)⟩,⟨(R Z1653 u88 88),Z5460,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2594,(R Z6528 u118 118),Z2594,Z2594⟩,⟨Z3319,(R Z6999 u118 118),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3683,(R Z7129 u74 74),(R u76 Z178 76)⟩,⟨(R Z1075 u81 81),Z4895,(R Z7766 u118 118),(R Z1075 u81 81)⟩,⟨Z2001,Z5870,Z2001,Z2001⟩,⟨(R u24 Z2878 24),(R Z6667 u118 118),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨Z380,Z3863,(R Z7377 u104 104),Z380⟩,⟨Z1277,Z5187,Z1277,Z1277⟩,⟨Z2242,Z6098,Z2242,Z2242⟩,⟨Z3071,Z6784,Z3071,Z3071⟩⟩,⟨⟨Z681,Z4264,Z7575,Z681⟩,⟨Z1494,Z5323,Z1494,Z1494⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6348,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3234 63),Z6882,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u90 (R u82 Z908 82) 90),Z4763,(R Z7672 u104 104),(R u90 (R u82 Z908 82) 90)⟩,⟨(R u106 (R u102 Z1755 102) 106),Z5597,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨Z2652,Z6551,Z2652,Z2652⟩,⟨Z3412,(R Z7019 u104 104),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3525,(R Z7065 u74 74),(R u65 Z20 65)⟩,⟨(R Z964 u81 81),Z4791,Z7700,(R Z964 u81 81)⟩,⟨(R u36 Z1825 36),Z5704,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R Z2698 u100 100),Z6580,(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨Z244,Z3743,(R (R Z7155 u74 74) u104 104),Z244⟩,⟨(R u24 Z1136 24),Z5073,(R Z7796 u118 118),(R u24 Z1136 24)⟩,⟨Z2083,Z5991,Z2083,Z2083⟩,⟨(R u113 Z2958 113),(R Z6703 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R (R Z483 u12 12) u26 26) u42 42),Z3992,(R Z7427 u104 104),(R (R (R Z483 u12 12) u26 26) u42 42)⟩,⟨Z1364,Z5218,Z1364,Z1364⟩,⟨Z2318,(R Z6159 u74 74),Z2318,Z2318⟩,⟨Z3117,Z6825,Z3117,Z3117⟩⟩,⟨⟨(R u15 Z730 15),Z4340,Z7611,(R u15 Z730 15)⟩,⟨Z1530,Z5371,Z1530,Z1530⟩,⟨(R u49 Z2516 49),Z6460,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3260 127),Z6945,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3603,(R Z7099 u74 74),(R u1 Z44 1)⟩,⟨(R u82 Z998 82),Z4812,Z7719,(R u82 Z998 82)⟩,⟨(R u36 Z1843 36),Z5750,(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨Z2768,Z6611,Z2768,Z2768⟩⟩,⟨⟨(R u102 Z288 102),Z3773,Z7320,(R u102 Z288 102)⟩,⟨(R u24 Z1189 24),Z5116,(R Z7820 u104 104),(R u24 Z1189 24)⟩,⟨(R u106 Z2163 106),(R Z6023 u118 118),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u106 (R u90 Z3001 90) 106),Z6727,(R u106 (R u90 Z3001 90) 106),(R u106 (R u90 Z3001 90) 106)⟩⟩,⟨⟨(R u76 Z600 76),Z4148,Z7444,(R u76 Z600 76)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5262,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2358,Z6260,Z2358,Z2358⟩,⟨(R u127 Z3163 127),(R Z6841 u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4532,Z7631,(R u79 Z753 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5415,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2542 49),Z6496,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3292 127),Z6982,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3644,(R (R Z7116 u74 74) u118 118),(R u65 Z127 65)⟩,⟨Z1051,Z4877,(R Z7739 u118 118),Z1051⟩,⟨(R u102 Z1957 102),Z5856,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u127 Z2841 127),(R Z6644 u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3842,(R Z7346 u104 104),(R u79 Z341 79)⟩,⟨Z1235,Z5147,(R Z7846 u118 118),Z1235⟩,⟨Z2191,Z6068,Z2191,Z2191⟩,⟨(R u63 Z3036 63),(R Z6747 u74 74),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4224,(R Z7473 u104 104),(R u79 Z645 79)⟩,⟨(R u76 Z1439 76),Z5307,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u102 Z2389 102),Z6314,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3199,(R Z6865 u104 104),Z3199,Z3199⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4704,Z7655,(R u79 (R u76 Z790 76) 79)⟩,⟨(R Z1657 u88 88),Z5484,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2610 49),Z6535,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3326,Z7003,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3692,(R (R Z7135 u74 74) u118 118),(R Z190 u100 100)⟩,⟨(R u24 Z1080 24),Z4900,(R Z7774 u118 118),(R u24 Z1080 24)⟩,⟨(R Z2024 u104 104),Z5915,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u118 118),Z6675,(R (R (R Z2908 u88 88) u104 104) u118 118),(R (R (R Z2908 u88 88) u104 104) u118 118)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3873,(R (R Z7381 u104 104) u118 118),(R (R Z403 u88 88) u104 104)⟩,⟨(R u90 (R u82 Z1316 82) 90),Z5191,(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨(R u36 Z2259 36),(R Z6108 u74 74),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3087,(R Z6791 u118 118),Z3087,Z3087⟩⟩,⟨⟨Z690,Z4284,Z7579,Z690⟩,⟨Z1499,Z5341,Z1499,Z1499⟩,⟨Z2476,Z6416,Z2476,Z2476⟩,⟨(R u63 Z3239 63),(R Z6890 u74 74),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z922,Z4767,(R Z7680 u118 118),Z922⟩,⟨Z1782,Z5628,Z1782,Z1782⟩,⟨(R u36 Z2664 36),Z6558,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3418,(R Z7025 u118 118),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3557,(R Z7070 u74 74),(R u65 Z25 65)⟩,⟨(R Z969 u81 81),Z4796,Z7704,(R Z969 u81 81)⟩,⟨(R u36 Z1829 36),Z5728,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u49 Z2705 49),Z6588,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R Z270 u38 38),Z3756,(R Z7162 u74 74),(R Z270 u38 38)⟩,⟨Z1174,Z5080,(R Z7800 u104 104),Z1174⟩,⟨(R Z2108 u42 42),Z5998,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z2976,(R Z6710 u118 118),Z2976,Z2976⟩⟩,⟨⟨(R u15 Z525 15),Z4008,(R Z7432 u118 118),(R u15 Z525 15)⟩,⟨Z1388,Z5235,Z1388,Z1388⟩,⟨Z2330,(R Z6166 u74 74),Z2330,Z2330⟩,⟨Z3121,Z6829,Z3121,Z3121⟩⟩,⟨⟨(R u15 Z741 15),Z4360,(R Z7615 u104 104),(R u15 Z741 15)⟩,⟨Z1534,Z5394,Z1534,Z1534⟩,⟨(R u113 Z2525 113),Z6470,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3264,Z6965,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3615,(R Z7103 u74 74),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1005,Z4835,(R Z7725 u118 118),Z1005⟩,⟨(R Z1893 u38 38),Z5825,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2777 u38 38),(R Z6624 u118 118),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u102 Z292 102),Z3799,Z7331,(R u102 Z292 102)⟩,⟨(R u24 Z1193 24),Z5126,(R Z7824 u104 104),(R u24 Z1193 24)⟩,⟨(R u106 Z2168 106),(R Z6030 u74 74),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u106 Z3005 106),(R Z6732 u74 74),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u76 Z610 76),Z4180,Z7452,(R u76 Z610 76)⟩,⟨Z1427,Z5267,Z1427,Z1427⟩,⟨(R (R Z2373 u38 38) u42 42),Z6275,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3175,(R Z6846 u118 118),Z3175,Z3175⟩⟩,⟨⟨Z758,Z4548,Z7635,Z758⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5432,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2547 49),(R Z6507 u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3296 127),Z6987,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨Z139,Z3658,(R Z7120 u74 74),Z139⟩,⟨Z1058,Z4881,(R Z7749 u104 104),Z1058⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),Z5860,(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R u127 Z2850 127),(R Z6651 u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z349,Z3848,Z7352,Z349⟩,⟨(R u90 Z1262 90),Z5178,Z7850,(R u90 Z1262 90)⟩,⟨Z2217,Z6078,Z2217,Z2217⟩,⟨(R u127 Z3050 127),Z6769,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4241,Z7482,(R u79 Z656 79)⟩,⟨Z1465,Z5311,Z1465,Z1465⟩,⟨Z2401,Z6326,Z2401,Z2401⟩,⟨Z3213,Z6869,Z3213,Z3213⟩⟩,⟨⟨(R u79 Z794 79),Z4724,Z7659,(R u79 Z794 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5497,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2624 113),Z6540,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3353,(R Z7007 u118 118),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3701,(R Z7141 u74 74),(R u1 Z200 1)⟩,⟨(R u24 Z1091 24),Z5057,(R Z7779 u104 104),(R u24 Z1091 24)⟩,⟨Z2029,(R Z5960 u74 74),Z2029,Z2029⟩,⟨Z2912,(R Z6682 u118 118),Z2912,Z2912⟩⟩,⟨⟨(R u1 Z414 1),Z3880,Z7392,(R u1 Z414 1)⟩,⟨(R u90 (R u82 Z1323 82) 90),Z5196,(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨Z2274,(R Z6122 u74 74),Z2274,Z2274⟩,⟨Z3094,Z6812,Z3094,Z3094⟩⟩,⟨⟨Z695,Z4301,Z7583,Z695⟩,⟨Z1504,Z5349,Z1504,Z1504⟩,⟨Z2492,Z6428,Z2492,Z2492⟩,⟨(R u127 Z3248 127),(R Z6896 u74 74),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z936,Z4772,Z7684,Z936⟩,⟨Z1810,Z5643,Z1810,Z1810⟩,⟨Z2669,(R Z6563 u118 118),Z2669,Z2669⟩,⟨Z3458,Z7030,Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3500,Z7035,(R u1 Z5 1)⟩,⟨Z948,Z4781,(R Z7690 u104 104),Z948⟩,⟨Z1817,Z5659,Z1817,Z1817⟩,⟨Z2686,Z6570,Z2686,Z2686⟩⟩,⟨⟨(R u65 Z226 65),Z3719,(R Z7146 u74 74),(R u65 Z226 65)⟩,⟨Z1110,Z5065,Z7788,Z1110⟩,⟨Z2039,Z5978,Z2039,Z2039⟩,⟨(R u113 Z2940 113),Z6692,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3886,Z7417,(R u65 Z449 65)⟩,⟨Z1341,Z5205,Z1341,Z1341⟩,⟨(R u106 (R u76 Z2284 76) 106),(R Z6132 u74 74),(R u106 (R u76 Z2284 76) 106),(R u106 (R u76 Z2284 76) 106)⟩,⟨Z3108,Z6817,Z3108,Z3108⟩⟩,⟨⟨(R Z719 u74 74),Z4311,Z7596,(R Z719 u74 74)⟩,⟨Z1515,Z5361,Z1515,Z1515⟩,⟨(R Z2505 u104 104),(R Z6444 u118 118),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u127 Z3253 127),(R Z6925 u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3575,(R Z7076 u74 74),(R (R u65 Z34 65) u81 81)⟩,⟨Z978,Z4802,(R Z7712 u104 104),Z978⟩,⟨(R u36 Z1834 36),Z5740,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u113 Z2739 113),(R Z6595 u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u102 Z277 102),Z3762,(R Z7167 u74 74),(R u102 Z277 102)⟩,⟨Z1181,Z5086,(R Z7810 u118 118),Z1181⟩,⟨(R u106 Z2116 106),Z6011,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R (R Z2990 u26 26) u42 42),Z6719,(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4040,(R Z7437 u104 104),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1394,Z5246,Z1394,Z1394⟩,⟨Z2343,Z6244,Z2343,Z2343⟩,⟨(R u63 Z3128 63),Z6834,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4460,Z7624,(R u79 Z746 79)⟩,⟨Z1541,Z5406,Z1541,Z1541⟩,⟨(R u113 Z2531 113),Z6483,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3269 63),Z6973,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3632,(R Z7109 u74 74),(R u1 Z92 1)⟩,⟨Z1016,Z4851,(R Z7730 u118 118),Z1016⟩,⟨(R u102 Z1901 102),Z5834,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u63 Z2814 63),(R Z6635 u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z309 15),Z3816,Z7338,(R u15 Z309 15)⟩,⟨(R u24 Z1198 24),Z5137,(R Z7829 u104 104),(R u24 Z1198 24)⟩,⟨(R u106 Z2179 106),Z6052,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u106 (R u90 Z3011 90) 106),(R Z6738 u74 74),(R u106 (R u90 Z3011 90) 106),(R u106 (R u90 Z3011 90) 106)⟩⟩,⟨⟨(R u76 (R Z615 u74 74) 76),Z4195,Z7460,(R u76 (R Z615 u74 74) 76)⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5299,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R u106 Z2380 106),(R Z6286 u118 118),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3188,Z6853,Z3188,Z3188⟩⟩,⟨⟨(R u15 Z767 15),Z4648,(R Z7641 u118 118),(R u15 Z767 15)⟩,⟨(R u24 Z1617 24),Z5456,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2575 113),Z6522,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3316,(R Z6994 u104 104),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3668,(R (R Z7126 u74 74) u118 118),(R u76 Z172 76)⟩,⟨(R Z1071 u81 81),Z4892,Z7760,(R Z1071 u81 81)⟩,⟨Z1978,Z5867,Z1978,Z1978⟩,⟨Z2871,Z6660,Z2871,Z2871⟩⟩,⟨⟨(R u24 Z369 24),Z3860,Z7361,(R u24 Z369 24)⟩,⟨(R u90 Z1271 90),Z5184,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2238,Z6092,Z2238,Z2238⟩,⟨(R u127 Z3062 127),Z6781,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z669,Z4248,(R Z7488 u118 118),Z669⟩,⟨Z1478,Z5319,Z1478,Z1478⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6342 u118 118),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R Z3227 u118 118),(R Z6879 u118 118),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u90 (R u82 Z904 82) 90),Z4753,(R Z7669 u104 104),(R u90 (R u82 Z904 82) 90)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5507,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2636 113),Z6546,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3378,(R Z7016 u104 104),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3521,(R Z7057 u74 74),(R u1 Z12 1)⟩,⟨Z960,Z4786,Z7696,Z960⟩,⟨(R u36 Z1822 36),Z5693,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2695,(R Z6575 u104 104),Z2695,Z2695⟩⟩,⟨⟨(R u65 Z237 65),Z3735,(R (R Z7152 u74 74) u104 104),(R u65 Z237 65)⟩,⟨(R u24 Z1130 24),Z5070,Z7793,(R u24 Z1130 24)⟩,⟨(R u36 Z2049 36),Z5986,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u113 Z2952 113),Z6700,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z3987,Z7423,(R (R Z480 u12 12) u26 26)⟩,⟨Z1350,Z5210,Z1350,Z1350⟩,⟨Z2303,(R (R Z6144 u74 74) u104 104),Z2303,Z2303⟩,⟨Z3112,Z6821,Z3112,Z3112⟩⟩,⟨⟨(R Z723 u74 74),Z4325,Z7604,(R Z723 u74 74)⟩,⟨(R u90 Z1527 90),Z5368,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u49 Z2512 49),Z6454,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u127 Z3257 127),Z6937,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3591,(R Z7096 u74 74),(R u1 Z39 1)⟩,⟨(R u24 Z988 24),Z4809,(R (R Z7716 u104 104) u118 118),(R u24 Z988 24)⟩,⟨(R u36 Z1838 36),Z5747,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R Z2750 u118 118),(R Z6602 u104 104),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨Z285,Z3767,(R (R Z7172 u74 74) u118 118),Z285⟩,⟨(R u24 Z1186 24),Z5098,(R Z7817 u118 118),(R u24 Z1186 24)⟩,⟨Z2125,Z6018,Z2125,Z2125⟩,⟨(R u90 Z2995 90),(R Z6724 u104 104),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u79 Z556 79),Z4128,Z7441,(R u79 Z556 79)⟩,⟨Z1412,Z5256,Z1412,Z1412⟩,⟨Z2348,Z6254,Z2348,Z2348⟩,⟨(R u127 Z3153 127),Z6838,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4504,(R Z7628 u118 118),(R u79 Z750 79)⟩,⟨Z1546,Z5412,Z1546,Z1546⟩,⟨(R u113 Z2537 113),Z6490,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3273 63),Z6979,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3639,(R Z7113 u74 74),(R u65 Z117 65)⟩,⟨Z1045,Z4856,(R Z7734 u104 104),Z1045⟩,⟨Z1913,Z5853,Z1913,Z1913⟩,⟨(R u127 Z2834 127),(R Z6640 u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z334 79),Z3830,Z7342,(R u79 Z334 79)⟩,⟨(R u24 Z1202 24),Z5144,Z7843,(R u24 Z1202 24)⟩,⟨(R u106 (R Z2187 u74 74) 106),Z6063,(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,⟨(R u63 Z3024 63),(R Z6744 u74 74),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4209,(R Z7470 u104 104),(R u15 Z621 15)⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5303,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u106 (R u102 Z2385 102) 106),Z6306,(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨Z3196,Z6862,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z787 79),Z4692,Z7647,(R u79 Z787 79)⟩,⟨(R Z1654 u88 88),Z5461,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2595 49),Z6530,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3320,Z7000,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z179,Z3684,(R (R Z7130 u74 74) u104 104),Z179⟩,⟨Z1076,Z4897,Z7767,Z1076⟩,⟨Z2002,Z5871,Z2002,Z2002⟩,⟨Z2880,(R Z6668 u118 118),Z2880,Z2880⟩⟩,⟨⟨Z390,Z3864,(R Z7378 u104 104),Z390⟩,⟨Z1280,Z5188,Z1280,Z1280⟩,⟨(R u36 Z2247 36),Z6099,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3075,(R Z6786 u104 104),Z3075,Z3075⟩⟩,⟨⟨Z682,Z4268,(R Z7576 u118 118),Z682⟩,⟨Z1495,Z5324,Z1495,Z1495⟩,⟨Z2454,Z6408,Z2454,Z2454⟩,⟨(R u63 Z3235 63),(R Z6883 u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u90 (R u82 Z910 82) 90),Z4764,Z7675,(R u90 (R u82 Z910 82) 90)⟩,⟨(R u106 (R u102 Z1756 102) 106),Z5604,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨Z2654,Z6552,Z2654,Z2654⟩,⟨Z3413,(R (R Z7020 u104 104) u118 118),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3546,(R (R Z7066 u74 74) u118 118),(R u65 Z21 65)⟩,⟨(R Z965 u81 81),Z4793,Z7701,(R Z965 u81 81)⟩,⟨(R u36 Z1826 36),Z5705,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R Z2699 u100 100),Z6583,(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨Z247,Z3745,(R (R (R Z7156 u74 74) u104 104) u118 118),Z247⟩,⟨Z1167,Z5075,(R Z7797 u104 104),Z1167⟩,⟨(R Z2104 u42 42),Z5992,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z2961,(R Z6704 u118 118),Z2961,Z2961⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z4000,Z7429,(R (R Z484 u26 26) u42 42)⟩,⟨Z1366,Z5219,Z1366,Z1366⟩,⟨Z2319,(R Z6160 u74 74),Z2319,Z2319⟩,⟨Z3118,Z6826,Z3118,Z3118⟩⟩,⟨⟨(R u15 Z732 15),Z4348,(R Z7612 u104 104),(R u15 Z732 15)⟩,⟨(R u90 Z1531 90),Z5372,(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u49 Z2518 49),Z6463,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3261 127),Z6962,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3604,(R (R Z7100 u74 74) u104 104),(R u65 Z62 65)⟩,⟨(R u82 Z999 82),Z4827,(R Z7721 u118 118),(R u82 Z999 82)⟩,⟨(R u36 Z1844 36),Z5751,(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨(R Z2774 u38 38),Z6618,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u102 Z289 102),Z3774,Z7321,(R u102 Z289 102)⟩,⟨(R u24 Z1190 24),Z5119,(R (R Z7821 u104 104) u118 118),(R u24 Z1190 24)⟩,⟨(R u106 Z2164 106),Z6026,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3002,Z6728,Z3002,Z3002⟩⟩,⟨⟨(R u76 Z601 76),Z4160,(R Z7446 u104 104),(R u76 Z601 76)⟩,⟨(R u90 Z1424 90),Z5264,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2364,(R Z6267 u104 104),Z2364,Z2364⟩,⟨(R u127 Z3164 127),Z6843,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4536,(R Z7632 u118 118),(R u79 Z754 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5416,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2543 49),Z6500,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3293 127),Z6983,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3652,(R Z7117 u74 74),(R u65 Z128 65)⟩,⟨Z1052,Z4878,Z7740,Z1052⟩,⟨(R u102 Z1959 102),Z5857,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u127 Z2846 127),(R (R Z6646 u104 104) u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3843,Z7349,(R u79 Z343 79)⟩,⟨(R Z1256 u26 26),Z5168,Z7847,(R Z1256 u26 26)⟩,⟨Z2205,Z6070,Z2205,Z2205⟩,⟨(R u63 Z3037 63),Z6766,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4232,(R Z7477 u118 118),(R u79 Z646 79)⟩,⟨(R u76 Z1440 76),Z5308,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R u106 (R u102 Z2391 102) 106),Z6316,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨Z3200,(R Z6866 u104 104),Z3200,Z3200⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4712,Z7656,(R u79 (R u76 Z791 76) 79)⟩,⟨Z1659,Z5485,Z1659,Z1659⟩,⟨(R u113 Z2621 113),Z6536,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3327,Z7004,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z194,Z3694,(R Z7136 u74 74),Z194⟩,⟨Z1085,Z4901,Z7775,Z1085⟩,⟨(R Z2025 u104 104),(R Z5946 u118 118),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R (R (R Z2909 u88 88) u104 104) u118 118),Z6676,(R (R (R Z2909 u88 88) u104 104) u118 118),(R (R (R Z2909 u88 88) u104 104) u118 118)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3874,(R Z7382 u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u90 Z1318 90),Z5192,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u106 Z2269 106),(R Z6110 u74 74),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3091,Z6807,Z3091,Z3091⟩⟩,⟨⟨Z691,Z4292,Z7580,Z691⟩,⟨Z1500,Z5344,Z1500,Z1500⟩,⟨Z2477,Z6419,Z2477,Z2477⟩,⟨(R u63 Z3241 63),(R Z6892 u74 74),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z925,Z4768,Z7681,Z925⟩,⟨Z1791,Z5638,Z1791,Z1791⟩,⟨Z2665,Z6559,Z2665,Z2665⟩,⟨Z3420,Z7026,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3559,(R Z7071 u74 74),(R u65 Z27 65)⟩,⟨Z970,Z4797,(R Z7705 u104 104),Z970⟩,⟨(R u36 Z1830 36),Z5729,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u49 Z2706 49),Z6590,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R Z271 u38 38),Z3758,(R Z7163 u74 74),(R Z271 u38 38)⟩,⟨(R Z1176 u88 88),Z5082,(R (R Z7801 u104 104) u118 118),(R Z1176 u88 88)⟩,⟨(R u106 Z2110 106),(R Z6002 u104 104),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R Z2986 u42 42),(R Z6711 u118 118),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u15 Z531 15),Z4020,Z7433,(R u15 Z531 15)⟩,⟨Z1389,Z5236,Z1389,Z1389⟩,⟨Z2331,(R Z6167 u74 74),Z2331,Z2331⟩,⟨Z3122,Z6830,Z3122,Z3122⟩⟩,⟨⟨(R u79 Z742 79),Z4364,(R (R Z7616 u104 104) u118 118),(R u79 Z742 79)⟩,⟨(R u90 Z1537 90),Z5395,(R u90 Z1537 90),(R u90 Z1537 90)⟩,⟨(R u113 Z2526 113),Z6474,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3265 63),Z6966,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3616,(R Z7104 u74 74),(R u65 Z68 65)⟩,⟨Z1006,Z4836,Z7726,Z1006⟩,⟨(R Z1894 u38 38),Z5826,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2778 u38 38),Z6627,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u102 Z293 102),Z3810,Z7332,(R u102 Z293 102)⟩,⟨(R u24 Z1194 24),Z5127,(R (R Z7825 u104 104) u118 118),(R u24 Z1194 24)⟩,⟨(R u106 Z2170 106),(R Z6032 u74 74),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u106 (R u90 Z3007 90) 106),(R Z6733 u74 74),(R u106 (R u90 Z3007 90) 106),(R u106 (R u90 Z3007 90) 106)⟩⟩,⟨⟨(R u76 Z611 76),Z4184,(R Z7454 u104 104),(R u76 Z611 76)⟩,⟨(R u76 Z1428 76),Z5288,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R (R Z2374 u38 38) u42 42),Z6276,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨Z3177,Z6847,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z760 15),Z4552,(R Z7636 u104 104),(R u15 Z760 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5440,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2549 49),(R Z6508 u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3297 127),Z6989,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨Z141,Z3661,(R (R Z7121 u74 74) u104 104),Z141⟩,⟨Z1063,Z4882,(R Z7750 u104 104),Z1063⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),Z5862,(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,⟨(R u127 Z2852 127),(R Z6652 u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z353,Z3849,Z7354,Z353⟩,⟨(R u90 Z1264 90),Z5179,(R Z7851 u118 118),(R u90 Z1264 90)⟩,⟨Z2223,Z6082,Z2223,Z2223⟩,⟨(R u127 Z3051 127),(R Z6772 u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4243,Z7483,(R u79 Z657 79)⟩,⟨Z1469,Z5312,Z1469,Z1469⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6330,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3216,(R Z6872 u118 118),Z3216,Z3216⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4728,(R Z7660 u104 104),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5499,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2632 113),(R Z6541 u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3372,Z7008,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3703,(R Z7142 u74 74),(R u1 Z201 1)⟩,⟨(R u24 Z1092 24),Z5058,(R (R Z7780 u104 104) u118 118),(R u24 Z1092 24)⟩,⟨(R u36 Z2035 36),Z5966,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u49 Z2920 49),(R Z6683 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3881,(R Z7395 u118 118),(R u1 Z415 1)⟩,⟨(R u90 (R u82 Z1325 82) 90),Z5197,(R u90 (R u82 Z1325 82) 90),(R u90 (R u82 Z1325 82) 90)⟩,⟨(R u76 Z2275 76),(R Z6124 u74 74),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3096,Z6813,Z3096,Z3096⟩⟩,⟨⟨Z705,Z4303,Z7585,Z705⟩,⟨Z1508,Z5350,Z1508,Z1508⟩,⟨(R Z2501 u104 104),Z6430,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u127 Z3249 127),(R Z6900 u74 74),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z937,Z4773,(R Z7685 u118 118),Z937⟩,⟨(R Z1812 u100 100),Z5647,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2678,(R Z6564 u118 118),Z2678,Z2678⟩,⟨Z3460,Z7031,Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3510,(R Z7036 u118 118),(R u1 Z6 1)⟩,⟨Z949,Z4782,Z7692,Z949⟩,⟨(R u36 Z1819 36),Z5660,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2688,Z6571,Z2688,Z2688⟩⟩,⟨⟨(R u65 Z227 65),Z3721,(R Z7147 u74 74),(R u65 Z227 65)⟩,⟨(R u82 Z1119 82),Z5067,Z7790,(R u82 Z1119 82)⟩,⟨Z2040,Z5980,Z2040,Z2040⟩,⟨(R u113 Z2943 113),(R Z6695 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z450 65),Z3906,Z7418,(R u65 Z450 65)⟩,⟨Z1343,Z5206,Z1343,Z1343⟩,⟨(R u76 Z2287 76),(R Z6136 u74 74),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3109,Z6818,Z3109,Z3109⟩⟩,⟨⟨(R Z720 u74 74),Z4312,(R Z7598 u104 104),(R Z720 u74 74)⟩,⟨Z1516,Z5362,Z1516,Z1516⟩,⟨(R u49 Z2509 49),Z6446,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3254 127),Z6929,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨Z35,Z3578,(R Z7079 u74 74),Z35⟩,⟨Z979,Z4805,(R Z7713 u104 104),Z979⟩,⟨(R u36 Z1835 36),Z5741,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u113 Z2743 113),(R Z6596 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z281,Z3763,(R Z7169 u74 74),Z281⟩,⟨(R u24 Z1183 24),Z5087,Z7811,(R u24 Z1183 24)⟩,⟨(R u106 Z2119 106),Z6012,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R (R Z2991 u26 26) u42 42),Z6720,(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨(R u79 Z550 79),Z4044,Z7438,(R u79 Z550 79)⟩,⟨Z1399,Z5247,Z1399,Z1399⟩,⟨Z2344,Z6246,Z2344,Z2344⟩,⟨(R u63 Z3140 63),Z6835,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4464,(R Z7625 u118 118),(R u79 Z747 79)⟩,⟨(R u90 Z1543 90),Z5408,(R u90 Z1543 90),(R u90 Z1543 90)⟩,⟨(R u113 Z2532 113),(R Z6486 u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3270 63),(R Z6975 u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3633,(R Z7110 u74 74),(R u1 Z104 1)⟩,⟨(R Z1021 u88 88),Z4853,Z7731,(R Z1021 u88 88)⟩,⟨(R u102 Z1905 102),Z5835,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u63 Z2815 63),(R Z6636 u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z320 15),Z3817,Z7339,(R u15 Z320 15)⟩,⟨(R u24 Z1199 24),Z5140,(R (R Z7830 u104 104) u118 118),(R u24 Z1199 24)⟩,⟨(R u106 (R Z2184 u74 74) 106),Z6058,(R u106 (R Z2184 u74 74) 106),(R u106 (R Z2184 u74 74) 106)⟩,⟨Z3018,(R Z6739 u74 74),Z3018,Z3018⟩⟩,⟨⟨(R u76 Z616 76),Z4196,Z7462,(R u76 Z616 76)⟩,⟨(R u90 Z1433 90),Z5300,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u106 Z2381 106),(R Z6288 u118 118),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3190,(R Z6854 u118 118),Z3190,Z3190⟩⟩,⟨⟨(R u15 Z768 15),Z4676,Z7642,(R u15 Z768 15)⟩,⟨Z1629,Z5458,Z1629,Z1629⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z6526 u118 118),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3317,Z6996,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z173,Z3670,(R Z7127 u74 74),Z173⟩,⟨(R Z1072 u81 81),Z4893,Z7763,(R Z1072 u81 81)⟩,⟨Z1990,Z5868,Z1990,Z1990⟩,⟨(R u24 Z2872 24),Z6663,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u24 Z372 24),Z3861,Z7365,(R u24 Z372 24)⟩,⟨Z1273,Z5185,Z1273,Z1273⟩,⟨Z2240,(R Z6094 u118 118),Z2240,Z2240⟩,⟨(R u127 Z3063 127),Z6782,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z671,Z4252,(R Z7571 u104 104),Z671⟩,⟨Z1481,Z5321,Z1481,Z1481⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6344 u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R Z3228 u118 118),Z6880,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u90 (R u82 Z905 82) 90),Z4756,(R Z7670 u104 104),(R u90 (R u82 Z905 82) 90)⟩,⟨Z1712,Z5508,Z1712,Z1712⟩,⟨Z2645,Z6547,Z2645,Z2645⟩,⟨Z3380,(R Z7017 u104 104),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3522,(R (R Z7061 u74 74) u104 104),(R u1 Z18 1)⟩,⟨Z961,Z4787,Z7697,Z961⟩,⟨(R u36 Z1823 36),Z5698,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R Z2696 u100 100),(R Z6576 u104 104),(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u65 Z238 65),Z3741,(R (R Z7153 u74 74) u104 104),(R u65 Z238 65)⟩,⟨(R u24 Z1132 24),Z5071,(R Z7794 u118 118),(R u24 Z1132 24)⟩,⟨Z2050,Z5988,Z2050,Z2050⟩,⟨(R u113 Z2955 113),(R Z6701 u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z3988,Z7424,(R (R Z481 u12 12) u42 42)⟩,⟨Z1355,Z5211,Z1355,Z1355⟩,⟨Z2304,(R Z6150 u74 74),Z2304,Z2304⟩,⟨Z3114,(R Z6822 u104 104),Z3114,Z3114⟩⟩,⟨⟨(R u15 Z727 15),Z4327,Z7606,(R u15 Z727 15)⟩,⟨Z1528,Z5369,Z1528,Z1528⟩,⟨(R u49 Z2514 49),Z6455,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3258 127),Z6943,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3595,(R Z7097 u74 74),(R u1 Z40 1)⟩,⟨(R u24 Z989 24),Z4810,(R Z7717 u104 104),(R u24 Z989 24)⟩,⟨(R u36 Z1839 36),Z5748,(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨Z2762,(R Z6603 u104 104),Z2762,Z2762⟩⟩,⟨⟨(R u102 Z286 102),Z3769,Z7295,(R u102 Z286 102)⟩,⟨(R u24 Z1187 24),Z5099,(R Z7818 u104 104),(R u24 Z1187 24)⟩,⟨Z2128,Z6019,Z2128,Z2128⟩,⟨(R u106 Z2997 106),Z6725,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u79 Z557 79),Z4132,(R Z7442 u118 118),(R u79 Z557 79)⟩,⟨(R u90 Z1421 90),Z5257,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2351,Z6255,Z2351,Z2351⟩,⟨(R u127 Z3154 127),Z6839,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4508,Z7629,(R u79 Z751 79)⟩,⟨Z1550,Z5413,Z1550,Z1550⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6494,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R u63 Z3274 63),(R Z6980 u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3641,(R Z7114 u74 74),(R u65 Z118 65)⟩,⟨Z1046,Z4857,Z7736,Z1046⟩,⟨Z1923,Z5854,Z1923,Z1923⟩,⟨(R u127 Z2837 127),(R Z6642 u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z335 79),Z3831,Z7343,(R u79 Z335 79)⟩,⟨(R u24 Z1204 24),Z5145,(R Z7844 u118 118),(R u24 Z1204 24)⟩,⟨(R u106 (R Z2188 u74 74) 106),Z6064,(R u106 (R Z2188 u74 74) 106),(R u106 (R Z2188 u74 74) 106)⟩,⟨(R u63 Z3025 63),(R Z6745 u74 74),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4211,(R Z7471 u104 104),(R u15 Z622 15)⟩,⟨(R u76 Z1437 76),Z5305,(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R u106 Z2387 106),Z6310,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3197,(R Z6863 u104 104),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z788 79),Z4696,Z7649,(R u79 Z788 79)⟩,⟨Z1655,Z5462,Z1655,Z1655⟩,⟨(R u49 Z2597 49),Z6532,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3324,Z7001,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3686,(R Z7132 u74 74),(R u76 Z181 76)⟩,⟨(R u24 Z1078 24),Z4898,(R Z7768 u118 118),(R u24 Z1078 24)⟩,⟨Z2015,Z5872,Z2015,Z2015⟩,⟨(R (R Z2906 u104 104) u118 118),Z6671,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R Z400 u88 88),Z3866,(R Z7379 u104 104),(R Z400 u88 88)⟩,⟨(R Z1287 u81 81),Z5189,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2248,(R Z6106 u74 74),Z2248,Z2248⟩,⟨Z3085,Z6788,Z3085,Z3085⟩⟩,⟨⟨Z688,Z4271,Z7577,Z688⟩,⟨Z1496,Z5325,Z1496,Z1496⟩,⟨Z2465,Z6410,Z2465,Z2465⟩,⟨(R u63 Z3237 63),(R Z6888 u74 74),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u82 (R Z913 u81 81) 82),Z4765,Z7678,(R u82 (R Z913 u81 81) 82)⟩,⟨Z1765,Z5605,Z1765,Z1765⟩,⟨(R u36 Z2655 36),Z6555,(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3415,(R Z7021 u104 104),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3553,(R Z7067 u74 74),(R u65 Z23 65)⟩,⟨(R Z966 u81 81),Z4794,Z7702,(R Z966 u81 81)⟩,⟨(R u36 Z1827 36),Z5706,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2700,Z6584,Z2700,Z2700⟩⟩,⟨⟨Z261,Z3746,(R (R Z7157 u74 74) u104 104),Z261⟩,⟨Z1168,Z5076,(R Z7798 u104 104),Z1168⟩,⟨(R Z2105 u42 42),Z5994,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z2965,Z6707,Z2965,Z2965⟩⟩,⟨⟨(R (R (R Z485 u12 12) u26 26) u42 42),Z4004,Z7430,(R (R (R Z485 u12 12) u26 26) u42 42)⟩,⟨Z1369,Z5220,Z1369,Z1369⟩,⟨Z2326,(R (R Z6163 u74 74) u118 118),Z2326,Z2326⟩,⟨Z3119,(R Z6827 u118 118),Z3119,Z3119⟩⟩,⟨⟨(R u15 Z735 15),Z4352,(R Z7613 u104 104),(R u15 Z735 15)⟩,⟨(R u90 Z1532 90),Z5391,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2519 49),(R Z6467 u104 104),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R u127 Z3262 127),Z6963,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3613,(R Z7101 u74 74),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u82 Z1000 82),Z4832,Z7723,(R u82 Z1000 82)⟩,⟨Z1871,Z5752,Z1871,Z1871⟩,⟨Z2775,Z6620,Z2775,Z2775⟩⟩,⟨⟨Z290,Z3794,Z7329,Z290⟩,⟨(R u24 Z1191 24),Z5123,(R Z7822 u104 104),(R u24 Z1191 24)⟩,⟨(R u106 Z2165 106),Z6027,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u106 Z3003 106),(R Z6729 u118 118),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u76 Z608 76),Z4168,Z7450,(R u76 Z608 76)⟩,⟨Z1425,Z5265,Z1425,Z1425⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z6268 u104 104),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u127 Z3165 127),Z6844,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4540,Z7633,(R u79 Z755 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5417,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2544 49),Z6503,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3294 127),(R Z6985 u104 104),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3654,(R Z7118 u74 74),(R u65 Z129 65)⟩,⟨Z1053,Z4879,(R Z7741 u104 104),Z1053⟩,⟨(R u102 Z1968 102),Z5858,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u127 Z2847 127),(R (R Z6647 u104 104) u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3845,Z7350,(R u79 Z344 79)⟩,⟨(R Z1259 u26 26),Z5169,(R Z7848 u118 118),(R Z1259 u26 26)⟩,⟨Z2212,(R Z6075 u104 104),Z2212,Z2212⟩,⟨(R u127 Z3045 127),Z6767,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4236,Z7478,(R u79 Z647 79)⟩,⟨Z1447,Z5309,Z1447,Z1447⟩,⟨(R u106 (R u102 Z2392 102) 106),(R Z6322 u104 104),(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨Z3201,(R (R Z6867 u104 104) u118 118),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z792 79),Z4716,Z7657,(R u79 Z792 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5495,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2622 113),Z6538,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3351,Z7005,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3697,(R (R Z7138 u74 74) u104 104),(R u1 Z195 1)⟩,⟨Z1086,Z4902,(R Z7777 u104 104),Z1086⟩,⟨(R Z2027 u104 104),Z5954,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R Z2910 u88 88) u104 104),Z6679,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z3875,Z7385,(R (R Z405 u88 88) u104 104)⟩,⟨(R u90 (R u82 Z1319 82) 90),Z5193,(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨(R u106 Z2271 106),(R Z6112 u74 74),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3092,Z6808,Z3092,Z3092⟩⟩,⟨⟨Z693,Z4296,(R Z7581 u104 104),Z693⟩,⟨Z1502,Z5346,Z1502,Z1502⟩,⟨Z2478,(R Z6422 u104 104),Z2478,Z2478⟩,⟨(R u63 Z3242 63),(R Z6893 u74 74),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z926,Z4769,Z7682,Z926⟩,⟨Z1808,Z5639,Z1808,Z1808⟩,⟨(R u36 Z2666 36),Z6560,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3452,Z7027,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3560,(R Z7072 u74 74),(R u65 Z28 65)⟩,⟨(R u24 Z975 24),Z4798,Z7707,(R u24 Z975 24)⟩,⟨(R u36 Z1831 36),Z5731,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u49 Z2707 49),Z6591,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z272 u38 38),Z3759,(R Z7164 u74 74),(R Z272 u38 38)⟩,⟨(R Z1177 u88 88),Z5083,(R Z7802 u104 104),(R Z1177 u88 88)⟩,⟨(R u106 Z2112 106),(R Z6003 u104 104),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R Z2987 u26 26),(R Z6712 u118 118),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4028,Z7434,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1390,Z5241,Z1390,Z1390⟩,⟨Z2338,(R Z6168 u74 74),Z2338,Z2338⟩,⟨Z3123,Z6831,Z3123,Z3123⟩⟩,⟨⟨(R u79 Z743 79),Z4368,(R Z7617 u104 104),(R u79 Z743 79)⟩,⟨(R u90 Z1538 90),Z5403,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2527 113),Z6475,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3266 63),Z6970,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3618,(R Z7106 u74 74),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u82 Z1010 82),Z4838,Z7727,(R u82 Z1010 82)⟩,⟨(R Z1896 u38 38),Z5828,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2779 u38 38),Z6628,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z294,Z3811,Z7333,Z294⟩,⟨(R u24 Z1195 24),Z5134,(R Z7826 u104 104),(R u24 Z1195 24)⟩,⟨(R u106 Z2173 106),Z6038,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u106 Z3008 106),(R Z6735 u74 74),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u76 (R Z612 u74 74) 76),Z4188,Z7455,(R u76 (R Z612 u74 74) 76)⟩,⟨Z1429,Z5289,Z1429,Z1429⟩,⟨(R u106 Z2375 106),Z6280,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3182,(R Z6849 u104 104),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z761 15),Z4636,Z7638,(R u15 Z761 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5443,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2569 113),Z6510,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3298 127),(R Z6990 u118 118),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3663,(R Z7123 u74 74),(R u36 Z154 36)⟩,⟨Z1064,Z4889,(R Z7751 u104 104),Z1064⟩,⟨(R (R u102 Z1975 102) u118 118),Z5863,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨Z2855,Z6654,Z2855,Z2855⟩⟩,⟨⟨(R u24 Z356 24),Z3854,(R Z7355 u104 104),(R u24 Z356 24)⟩,⟨(R u90 Z1265 90),Z5181,(R Z7852 u118 118),(R u90 Z1265 90)⟩,⟨Z2229,Z6083,Z2229,Z2229⟩,⟨(R u127 Z3056 127),Z6776,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4244,(R Z7484 u118 118),(R u79 Z658 79)⟩,⟨Z1470,Z5314,Z1470,Z1470⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6336,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R Z3224 u118 118),Z6873,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4732,Z7666,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5503,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2633 113),(R Z6542 u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3373,(R Z7009 u104 104),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3704,(R (R Z7143 u74 74) u118 118),(R u1 Z213 1)⟩,⟨Z1096,Z5060,(R Z7781 u104 104),Z1096⟩,⟨(R u36 Z2036 36),Z5967,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u49 Z2921 49),Z6686,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z426 1),Z3882,Z7396,(R u1 Z426 1)⟩,⟨(R u90 (R u82 Z1329 82) 90),Z5200,(R u90 (R u82 Z1329 82) 90),(R u90 (R u82 Z1329 82) 90)⟩,⟨(R u76 Z2278 76),(R Z6126 u74 74),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3099,Z6814,Z3099,Z3099⟩⟩,⟨⟨Z711,Z4304,Z7587,Z711⟩,⟨Z1509,Z5352,Z1509,Z1509⟩,⟨(R Z2502 u104 104),Z6436,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u127 Z3250 127),Z6920,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z939,Z4776,Z7686,Z939⟩,⟨(R Z1813 u100 100),Z5648,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2680,Z6566,Z2680,Z2680⟩,⟨Z3465,(R Z7032 u118 118),Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3517,(R Z7055 u74 74),(R u1 Z7 1)⟩,⟨Z950,Z4783,Z7694,Z950⟩,⟨(R u36 Z1820 36),Z5661,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2691,Z6572,Z2691,Z2691⟩⟩,⟨⟨(R u65 Z232 65),Z3722,(R Z7149 u74 74),(R u65 Z232 65)⟩,⟨(R (R Z1126 u88 88) u118 118),Z5068,Z7791,(R (R Z1126 u88 88) u118 118)⟩,⟨(R u36 Z2047 36),Z5982,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u113 Z2946 113),(R Z6696 u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3980,(R Z7421 u118 118),(R u65 Z452 65)⟩,⟨Z1344,Z5207,Z1344,Z1344⟩,⟨Z2295,(R Z6140 u74 74),Z2295,Z2295⟩,⟨Z3110,Z6819,Z3110,Z3110⟩⟩,⟨⟨Z721,Z4320,Z7599,Z721⟩,⟨Z1520,Z5365,Z1520,Z1520⟩,⟨(R u49 Z2510 49),Z6448,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3255 127),Z6934,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3579,(R (R Z7080 u74 74) u118 118),(R u1 Z36 1)⟩,⟨Z980,Z4807,(R Z7714 u104 104),Z980⟩,⟨(R u36 Z1836 36),Z5743,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u113 Z2744 113),Z6599,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u102 Z282 102),Z3764,(R (R Z7170 u74 74) u118 118),(R u102 Z282 102)⟩,⟨(R u24 Z1184 24),Z5090,Z7812,(R u24 Z1184 24)⟩,⟨Z2121,Z6015,Z2121,Z2121⟩,⟨Z2992,Z6721,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z551 79),Z4048,Z7439,(R u79 Z551 79)⟩,⟨Z1401,Z5253,Z1401,Z1401⟩,⟨Z2345,Z6248,Z2345,Z2345⟩,⟨(R u127 Z3151 127),Z6836,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4468,Z7626,(R u79 Z748 79)⟩,⟨(R u90 Z1544 90),Z5409,(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u113 Z2534 113),(R Z6487 u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3271 63),Z6977,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3635,(R (R Z7111 u74 74) u104 104),(R u65 Z115 65)⟩,⟨Z1023,Z4854,(R Z7732 u118 118),Z1023⟩,⟨(R u102 Z1906 102),Z5836,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u63 Z2824 63),(R Z6638 u104 104),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u79 Z328 79),Z3823,Z7340,(R u79 Z328 79)⟩,⟨(R u24 Z1200 24),Z5142,(R Z7831 u104 104),(R u24 Z1200 24)⟩,⟨(R u106 (R Z2185 u74 74) 106),Z6060,(R u106 (R Z2185 u74 74) 106),(R u106 (R Z2185 u74 74) 106)⟩,⟨(R u63 Z3019 63),(R (R Z6741 u74 74) u104 104),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u76 (R Z617 u74 74) 76),Z4204,Z7467,(R u76 (R Z617 u74 74) 76)⟩,⟨(R u90 (R u76 Z1434 76) 90),Z5301,(R u90 (R u76 Z1434 76) 90),(R u90 (R u76 Z1434 76) 90)⟩,⟨(R u102 Z2382 102),Z6290,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3194,Z6855,Z3194,Z3194⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4680,Z7643,(R u79 (R u76 Z785 76) 79)⟩,⟨Z1645,Z5459,Z1645,Z1645⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z6527 u118 118),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3318,Z6998,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3680,(R Z7128 u74 74),(R u76 Z175 76)⟩,⟨(R Z1074 u81 81),Z4894,(R Z7764 u118 118),(R Z1074 u81 81)⟩,⟨Z1999,Z5869,Z1999,Z1999⟩,⟨(R u24 Z2875 24),Z6664,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨Z375,Z3862,Z7367,Z375⟩,⟨Z1274,Z5186,Z1274,Z1274⟩,⟨Z2241,(R Z6095 u118 118),Z2241,Z2241⟩,⟨Z3068,Z6783,Z3068,Z3068⟩⟩,⟨⟨Z676,Z4256,Z7574,Z676⟩,⟨Z1482,Z5322,Z1482,Z1482⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6346,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R Z3229 u118 118),(R Z6881 u118 118),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u90 (R u82 Z907 82) 90),Z4757,(R (R Z7671 u104 104) u118 118),(R u90 (R u82 Z907 82) 90)⟩,⟨(R (R Z1737 u38 38) u42 42),Z5587,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2647,Z6548,Z2647,Z2647⟩,⟨Z3395,(R Z7018 u104 104),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3524,(R Z7063 u74 74),(R u65 Z19 65)⟩,⟨Z963,Z4788,(R Z7698 u104 104),Z963⟩,⟨(R u36 Z1824 36),Z5701,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R Z2697 u100 100),Z6579,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R u65 Z239 65),Z3742,(R (R Z7154 u74 74) u104 104),(R u65 Z239 65)⟩,⟨(R u24 Z1133 24),Z5072,Z7795,(R u24 Z1133 24)⟩,⟨(R Z2054 u38 38),Z5990,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u113 Z2956 113),(R Z6702 u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R (R Z482 u12 12) u26 26) u42 42),Z3991,Z7425,(R (R (R Z482 u12 12) u26 26) u42 42)⟩,⟨Z1363,Z5214,Z1363,Z1363⟩,⟨Z2317,(R Z6156 u74 74),Z2317,Z2317⟩,⟨Z3115,Z6824,Z3115,Z3115⟩⟩,⟨⟨(R u15 Z728 15),Z4328,Z7608,(R u15 Z728 15)⟩,⟨Z1529,Z5370,Z1529,Z1529⟩,⟨(R u49 Z2515 49),Z6456,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3259 127),(R Z6944 u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3596,(R Z7098 u74 74),(R u1 Z42 1)⟩,⟨(R Z994 u18 18),Z4811,Z7718,(R Z994 u18 18)⟩,⟨(R u36 Z1842 36),Z5749,(R u36 Z1842 36),(R u36 Z1842 36)⟩,⟨Z2764,Z6610,Z2764,Z2764⟩⟩,⟨⟨Z287,Z3771,Z7296,Z287⟩,⟨(R u24 Z1188 24),Z5101,(R Z7819 u104 104),(R u24 Z1188 24)⟩,⟨Z2135,(R Z6022 u118 118),Z2135,Z2135⟩,⟨(R u90 Z2998 90),Z6726,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u76 Z599 76),Z4140,Z7443,(R u76 Z599 76)⟩,⟨(R u90 Z1422 90),Z5260,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2352,Z6256,Z2352,Z2352⟩,⟨(R u127 Z3162 127),Z6840,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4524,(R Z7630 u118 118),(R u79 Z752 79)⟩,⟨Z1553,Z5414,Z1553,Z1553⟩,⟨Z2541,Z6495,Z2541,Z2541⟩,⟨(R u127 Z3291 127),Z6981,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3642,(R Z7115 u74 74),(R u65 Z126 65)⟩,⟨Z1048,Z4858,Z7738,Z1048⟩,⟨(R u102 Z1955 102),Z5855,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u127 Z2840 127),(R Z6643 u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3841,Z7345,(R u79 Z340 79)⟩,⟨(R u24 Z1205 24),Z5146,Z7845,(R u24 Z1205 24)⟩,⟨Z2189,Z6066,Z2189,Z2189⟩,⟨(R u63 Z3031 63),(R (R Z6746 u74 74) u118 118),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4212,(R (R Z7472 u104 104) u118 118),(R u15 Z634 15)⟩,⟨Z1438,Z5306,Z1438,Z1438⟩,⟨(R u102 Z2388 102),Z6312,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3198,(R Z6864 u104 104),Z3198,Z3198⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4700,(R Z7653 u104 104),(R u79 (R u76 Z789 76) 79)⟩,⟨(R Z1656 u88 88),Z5463,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2598 49),Z6534,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3325,(R Z7002 u104 104),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3690,(R Z7134 u74 74),(R u76 Z184 76)⟩,⟨(R u24 Z1079 24),Z4899,Z7770,(R u24 Z1079 24)⟩,⟨Z2016,Z5891,Z2016,Z2016⟩,⟨(R (R Z2907 u88 88) u118 118),Z6674,(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3868,(R Z7380 u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u90 Z1315 90),Z5190,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u36 Z2250 36),(R Z6107 u74 74),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3086,Z6790,Z3086,Z3086⟩⟩,⟨⟨Z689,Z4272,Z7578,Z689⟩,⟨Z1497,Z5326,Z1497,Z1497⟩,⟨Z2475,Z6412,Z2475,Z2475⟩,⟨(R u63 Z3238 63),(R Z6889 u74 74),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z917,Z4766,Z7679,Z917⟩,⟨(R u36 Z1770 36),Z5607,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2656,Z6556,Z2656,Z2656⟩,⟨Z3417,Z7024,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3555,(R Z7069 u74 74),(R u65 Z24 65)⟩,⟨(R Z967 u81 81),Z4795,(R Z7703 u118 118),(R Z967 u81 81)⟩,⟨(R u36 Z1828 36),Z5707,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u49 Z2701 49),Z6587,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R Z269 u38 38),Z3747,(R Z7158 u74 74),(R Z269 u38 38)⟩,⟨Z1171,Z5077,(R Z7799 u104 104),Z1171⟩,⟨(R Z2107 u42 42),Z5996,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2966,Z6708,Z2966,Z2966⟩⟩,⟨⟨Z512,Z4007,Z7431,Z512⟩,⟨Z1375,Z5221,Z1375,Z1375⟩,⟨Z2329,(R (R Z6164 u74 74) u118 118),Z2329,Z2329⟩,⟨Z3120,Z6828,Z3120,Z3120⟩⟩,⟨⟨(R u15 Z737 15),Z4356,(R Z7614 u104 104),(R u15 Z737 15)⟩,⟨(R u90 Z1533 90),Z5393,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2524 49),(R Z6468 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3263 127),(R Z6964 u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3614,(R Z7102 u74 74),(R u65 Z65 65)⟩,⟨Z1004,Z4834,Z7724,Z1004⟩,⟨(R Z1892 u38 38),Z5824,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2776 u38 38),(R Z6623 u118 118),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u102 Z291 102),Z3797,(R Z7330 u118 118),(R u102 Z291 102)⟩,⟨(R u24 Z1192 24),Z5125,(R Z7823 u104 104),(R u24 Z1192 24)⟩,⟨(R u106 Z2167 106),Z6028,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u90 Z3004 90),Z6730,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u76 Z609 76),Z4176,(R Z7451 u118 118),(R u76 Z609 76)⟩,⟨(R u76 Z1426 76),Z5266,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R Z2370 u38 38) u42 42),Z6272,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u127 Z3166 127),Z6845,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4544,Z7634,(R u79 Z757 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5431,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2546 49),(R Z6506 u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3295 127),Z6986,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3656,(R Z7119 u74 74),(R u65 Z130 65)⟩,⟨Z1057,Z4880,Z7745,Z1057⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),Z5859,(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,⟨(R u127 Z2849 127),(R (R Z6648 u104 104) u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z346 79),Z3847,(R Z7351 u118 118),(R u79 Z346 79)⟩,⟨(R Z1260 u26 26),Z5171,(R Z7849 u118 118),(R Z1260 u26 26)⟩,⟨Z2214,(R Z6076 u104 104),Z2214,Z2214⟩,⟨(R u127 Z3049 127),Z6768,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4240,(R Z7481 u118 118),(R u79 Z648 79)⟩,⟨Z1452,Z5310,Z1452,Z1452⟩,⟨(R u102 Z2394 102),(R Z6323 u104 104),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3210,(R Z6868 u104 104),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z793 79),Z4720,(R Z7658 u118 118),(R u79 Z793 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5496,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2623 113),Z6539,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3352,Z7006,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3699,(R Z7140 u74 74),(R u1 Z199 1)⟩,⟨(R u24 Z1090 24),Z4903,(R Z7778 u104 104),(R u24 Z1090 24)⟩,⟨(R Z2028 u104 104),(R Z5959 u74 74),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R (R (R Z2911 u88 88) u104 104) u118 118),Z6680,(R (R (R Z2911 u88 88) u104 104) u118 118),(R (R (R Z2911 u88 88) u104 104) u118 118)⟩⟩,⟨⟨Z406,Z3879,Z7389,Z406⟩,⟨(R u90 Z1321 90),Z5195,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u106 (R u76 Z2272 76) 106),(R Z6120 u74 74),(R u106 (R u76 Z2272 76) 106),(R u106 (R u76 Z2272 76) 106)⟩,⟨Z3093,(R Z6811 u104 104),Z3093,Z3093⟩⟩,⟨⟨Z694,Z4300,Z7582,Z694⟩,⟨Z1503,Z5348,Z1503,Z1503⟩,⟨Z2479,(R Z6423 u104 104),Z2479,Z2479⟩,⟨(R u63 Z3247 63),(R (R Z6894 u74 74) u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z934,Z4771,(R Z7683 u118 118),Z934⟩,⟨Z1809,Z5641,Z1809,Z1809⟩,⟨(R u36 Z2667 36),(R Z6562 u118 118),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3456,(R Z7029 u118 118),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3561,(R Z7074 u74 74),(R u65 Z30 65)⟩,⟨(R u24 Z976 24),Z4800,Z7709,(R u24 Z976 24)⟩,⟨(R u36 Z1832 36),Z5738,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u49 Z2719 49),Z6592,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z273 u38 38),Z3760,(R (R Z7165 u74 74) u118 118),(R Z273 u38 38)⟩,⟨(R Z1179 u88 88),Z5084,(R Z7806 u118 118),(R Z1179 u88 88)⟩,⟨(R u106 Z2113 106),(R Z6004 u104 104),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R (R Z2988 u26 26) u42 42),(R Z6713 u74 74),(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4032,Z7435,(R u79 (R u76 Z543 76) 79)⟩,⟨Z1392,Z5243,Z1392,Z1392⟩,⟨Z2339,Z6234,Z2339,Z2339⟩,⟨Z3124,(R Z6832 u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z744 79),Z4428,Z7620,(R u79 Z744 79)⟩,⟨(R u90 Z1539 90),Z5404,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2528 113),Z6476,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3267 63),Z6971,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨Z88,Z3619,(R Z7107 u74 74),Z88⟩,⟨(R u82 Z1011 82),Z4846,(R Z7728 u118 118),(R u82 Z1011 82)⟩,⟨(R u102 Z1899 102),Z5832,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2806,(R Z6631 u104 104),Z2806,Z2806⟩⟩,⟨⟨Z300,Z3813,Z7334,Z300⟩,⟨(R u24 Z1196 24),Z5135,(R Z7827 u104 104),(R u24 Z1196 24)⟩,⟨(R u106 Z2174 106),Z6040,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u90 Z3009 90),(R Z6736 u74 74),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u76 (R Z613 u74 74) 76),Z4192,Z7458,(R u76 (R Z613 u74 74) 76)⟩,⟨(R u76 Z1430 76),Z5290,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u102 Z2376 102),Z6282,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3184,Z6851,Z3184,Z3184⟩⟩,⟨⟨(R u15 Z762 15),Z4640,Z7639,(R u15 Z762 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5451,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2570 113),Z6514,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3299 127),Z6991,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3665,(R Z7124 u74 74),(R u36 Z160 36)⟩,⟨Z1065,Z4890,(R (R Z7752 u104 104) u118 118),Z1065⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),Z5864,(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,⟨Z2859,Z6655,Z2859,Z2859⟩⟩,⟨⟨(R u24 Z365 24),Z3858,Z7359,(R u24 Z365 24)⟩,⟨(R u90 Z1267 90),Z5182,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2236,Z6088,Z2236,Z2236⟩,⟨(R u127 Z3057 127),(R Z6777 u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4245,(R Z7486 u118 118),(R u79 Z659 79)⟩,⟨Z1471,Z5315,Z1471,Z1471⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6338,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R Z3225 u118 118),(R Z6876 u118 118),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4751,(R Z7667 u104 104),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5504,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2634 113),(R Z6543 u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3375,Z7011,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3706,(R Z7144 u74 74),(R u65 Z221 65)⟩,⟨(R u82 Z1107 82),Z5061,(R Z7785 u118 118),(R u82 Z1107 82)⟩,⟨(R u36 Z2037 36),Z5968,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u49 Z2932 49),Z6687,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3884,(R Z7397 u118 118),(R u65 Z446 65)⟩,⟨(R u90 (R u82 Z1332 82) 90),Z5202,(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,⟨(R u106 Z2280 106),(R Z6128 u74 74),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3105,Z6815,Z3105,Z3105⟩⟩,⟨⟨Z717,Z4308,(R Z7590 u104 104),Z717⟩,⟨Z1510,Z5359,Z1510,Z1510⟩,⟨Z2503,Z6440,Z2503,Z2503⟩,⟨(R u127 Z3251 127),Z6921,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z940,Z4778,(R Z7687 u118 118),Z940⟩,⟨(R Z1814 u100 100),Z5650,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2682,Z6567,Z2682,Z2682⟩,⟨Z3467,Z7033,Z3467,Z3467⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37417 ok37417)
