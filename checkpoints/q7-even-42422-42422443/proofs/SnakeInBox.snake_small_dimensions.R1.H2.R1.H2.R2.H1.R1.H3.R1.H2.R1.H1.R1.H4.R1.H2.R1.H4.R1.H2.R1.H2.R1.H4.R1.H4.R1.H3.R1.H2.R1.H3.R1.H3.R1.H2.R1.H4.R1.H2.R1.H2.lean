import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1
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
private def s32257 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 734172510832263184) (lf 129755928952906) (lf 57349)) (node (lf 10847144907794593103878) (lf 9150368772665060474908) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 121509793849485) (lf 1099000914557960212) (lf 121509793849485) (lf 121509793849485)) (node (lf 9224480056519836713138) (lf 7231925398996240449556) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1155085) (lf 900827139535339566) (lf 1155085) (lf 1155085)) (node (lf 31339638579237) (lf 900815588623450158) (lf 31339638579237) (lf 31339638579237)) (node (lf 12618104419557713788998) (lf 1004413780866187334) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 17248919741) (lf 1098976173398310948) (lf 17248919741) (lf 17248919741))) (node (node (lf 29139004465171) (lf 900825483422752832) (lf 29139004465171) (lf 29139004465171)) (node (lf 7010609527555859234970) (lf 1116992771199762486) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1827031) (lf 1098976173398310920) (lf 1827031) (lf 1827031)) (node (lf 3522833) (lf 1098993765584617510) (lf 3522833) (lf 3522833))) (node (node (lf 86322065875085) (lf 6641530507245635469328) (lf 86322065875085) (lf 86322065875085)) (node (lf 1026930679425286276) (lf 8043744298613848326220) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8255266891) (lf 9002776796880513089548) (lf 8255266891) (lf 8255266891)) (node (lf 3293511) (lf 14093533240) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1335435) (lf 927831143100301328) (lf 9002984000946279481426) (lf 1335435)) (node (lf 4093992973) (lf 8855256896282189807644) (lf 4093992973) (lf 4093992973)) (node (lf 1504262753983447054) (lf 129757338239012) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 16443547829) (lf 8117450179329202356244) (lf 16443547829) (lf 16443547829))) (node (node (lf 112710479093893) (lf 819754099167117364) (lf 112710479093893) (lf 112710479093893)) (node (lf 64325524299813) (lf 7527109350565335220276) (lf 64325524299813) (lf 64325524299813)) (node (lf 48934106603593) (lf 16376127604) (lf 48934106603593) (lf 48934106603593)) (node (lf 974959) (lf 13153894436) (lf 974959) (lf 974959))) (node (node (lf 1237015) (lf 1080971125838446656) (lf 1237015) (lf 1237015)) (node (lf 106115557187765) (lf 1080966172667183162) (lf 106115557187765) (lf 106115557187765)) (node (lf 1876131) (lf 14093533192) (lf 1876131) (lf 1876131)) (node (lf 3227941) (lf 8707709972986590625834) (lf 3227941) (lf 3227941))) (node (node (lf 8117414157133615939732) (lf 6862999522521609830416) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 8486466157489772093634) (lf 122609103093823) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16175177963) (lf 8707709956493916209164) (lf 16175177963) (lf 16175177963)) (node (lf 3359063) (lf 108864268189756) (lf 3359063) (lf 3359063)))) (node (node (node (lf 10000375941) (lf 819744752848519196) (lf 10000375941) (lf 10000375941)) (node (lf 16040452239) (lf 7527172387765978988572) (lf 16040452239) (lf 16040452239)) (node (lf 981902380672499858) (lf 122607492333618) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2039929) (lf 8707836061681529323540) (lf 2039929) (lf 2039929))) (node (node (lf 9731956871) (lf 1116991674574110772) (lf 9731956871) (lf 9731956871)) (node (lf 31339772698647) (lf 8855337974269622157364) (lf 31339772698647) (lf 31339772698647)) (node (lf 51133398212635) (lf 9395339272) (lf 51133398212635) (lf 51133398212635)) (node (lf 9445859000902036996286) (lf 972892974139195428) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 118757994446996) (lf 112161125466188) (lf 118757994446996) (lf 118757994446996)) (node (lf 1564859) (lf 927847081992372288) (lf 1564859) (lf 1564859)) (node (lf 6778560549) (lf 7969660049559096819724) (lf 6778560549) (lf 6778560549)) (node (lf 3195187) (lf 882803388063350834) (lf 3195187) (lf 3195187))) (node (node (lf 1269911) (lf 9150422809263519252496) (lf 1269911) (lf 1269911)) (node (lf 1663051) (lf 1004410478438940684) (lf 1663051) (lf 1663051)) (node (lf 16040943791) (lf 120955675049996) (lf 16040943791) (lf 16040943791)) (node (lf 3162467) (lf 111063828348996) (lf 3162467) (lf 3162467)))) (node (node (node (lf 9740205138888510980100) (lf 963859940924637212) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 63225610018867) (lf 8855401011470265925660) (lf 63225610018867) (lf 63225610018867)) (node (lf 51133264076821) (lf 882810542942093372) (lf 51133264076821) (lf 51133264076821)) (node (lf 2056379) (lf 846770192460890148) (lf 2056379) (lf 2056379))) (node (node (lf 87970662170764) (lf 878307492936286266) (lf 87970662170764) (lf 87970662170764)) (node (lf 1405189058262908980) (lf 9150566944242804670516) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 6241869909) (lf 294920) (lf 6241869909) (lf 6241869909)) (node (lf 3219847) (lf 103358120001574) (lf 3219847) (lf 3219847))) (node (node (lf 14698111115) (lf 119859854393428) (lf 14698111115) (lf 14698111115)) (node (lf 680003) (lf 8855355999663247949896) (lf 680003) (lf 680003)) (node (lf 1974503) (lf 765688905285812236) (lf 1974503) (lf 1974503)) (node (lf 3408193) (lf 8707836078174203740210) (lf 3408193) (lf 3408193))) (node (node (lf 532513) (lf 963849490866536464) (lf 532513) (lf 532513)) (node (lf 51132458688581) (lf 882810540257738772) (lf 51132458688581) (lf 51132458688581)) (node (lf 1974509) (lf 891794094777729044) (lf 1974509) (lf 1974509)) (node (lf 3375481) (lf 8707854102468317904964) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 155659) (lf 810737552788455440) (lf 118761349382226) (lf 155659)) (node (lf 90068884532267569981440010) (lf 7379508363183486566428) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 130305886822541) (lf 122607492284452) (lf 130305886822541) (lf 130305886822541)) (node (lf 13724918087124272316500) (lf 8707664924895688933396) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 42332338626565) (lf 927848737299611694) (lf 42332338626565) (lf 42332338626565)) (node (lf 33538661834773) (lf 963865983540953134) (lf 33538661834773) (lf 33538661834773)) (node (lf 135804250415315) (lf 1004421477447696454) (lf 135804250415315) (lf 135804250415315)) (node (lf 16443482301) (lf 458788) (lf 16443482301) (lf 16443482301))) (node (node (lf 46732801187861) (lf 918839882200670272) (lf 46732801187861) (lf 46732801187861)) (node (lf 9224227823600260169882) (lf 7379562422871689527354) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1585337443753328672) (lf 134148203675656) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 3375389) (lf 97867943788586) (lf 3375389) (lf 3375389))) (node (node (lf 121506572230797) (lf 7379400270195359711248) (lf 121506572230797) (lf 121506572230797)) (node (lf 56630687948871) (lf 981897974504915022) (lf 56630687948871) (lf 56630687948871)) (node (lf 15906726091) (lf 7969795157547918180364) (lf 15906726091) (lf 15906726091)) (node (lf 3195211) (lf 16375513144) (lf 3195211) (lf 3195211)))) (node (node (node (lf 7158066364012550996100) (lf 963859940119330832) (lf 8707854113463434182744) (lf 7158066364012550996100)) (node (lf 7315365925) (lf 7527109337371195686940) (lf 7315365925) (lf 7315365925)) (node (lf 1071978770998051014) (lf 134155384815654) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8121147447) (lf 9002902902068126203924) (lf 8121147447) (lf 8121147447))) (node (node (lf 918820095555379338) (lf 864790095440904244) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 134702859460787) (lf 7379562419573154644020) (lf 134702859460787) (lf 134702859460787)) (node (lf 66526426882121) (lf 1098993770618060882) (lf 66526426882121) (lf 66526426882121)) (node (lf 2105583) (lf 1062957271447273508) (lf 2105583) (lf 2105583))) (node (node (lf 1237139) (lf 918844288233209928) (lf 1237139) (lf 1237139)) (node (lf 12685107381) (lf 7600959383852160712768) (lf 12685107381) (lf 12685107381)) (node (lf 1892515) (lf 16375513096) (lf 1892515) (lf 1892515)) (node (lf 3162407) (lf 108863060230186) (lf 3162407) (lf 3162407))) (node (node (lf 270363) (lf 7600869285471334072336) (lf 270363) (lf 270363)) (node (lf 8486466157489704943750) (lf 1564680) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906676941) (lf 7748515293456293724172) (lf 15906676941) (lf 15906676941)) (node (lf 3359067) (lf 118759872987196) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1105927) (lf 864776894657355804) (lf 1105927) (lf 1105927)) (node (lf 1433745) (lf 7600977378459460927516) (lf 1433745) (lf 1433745)) (node (lf 51133264076883) (lf 12819251250) (lf 51133264076883) (lf 51133264076883)) (node (lf 13872528070710259286072) (lf 93461307244580) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 13892706443) (lf 878307492667850806) (lf 13892706443) (lf 13892706443)) (node (lf 93696104730989123407855638) (lf 7896125296833490157620) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12765696388745191309338) (lf 801722100888010760) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 8658034753) (lf 990910671452045348) (lf 8658034753) (lf 8658034753))) (node (node (lf 14496825492) (lf 1080976073842098252) (lf 14496825492) (lf 14496825492)) (node (lf 11806208975238779568160) (lf 9150512907644345892928) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16443613413) (lf 765688905285795852) (lf 16443613413) (lf 16443613413)) (node (lf 3522871) (lf 103366038880306) (lf 3522871) (lf 3522871))) (node (node (lf 1237135) (lf 864770298930003984) (lf 1237135) (lf 1237135)) (node (lf 99740291233317385788735498) (lf 1004418175020449804) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8855513644349823500462) (lf 8117513225325939146764) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3375473) (lf 115461874925636) (lf 3375473) (lf 3375473)))) (node (node (node (lf 5033271307) (lf 1080953531236483100) (lf 5033271307) (lf 5033271307)) (node (lf 102816619602099) (lf 7379508373079091216430) (lf 102816619602099) (lf 102816619602099)) (node (lf 64327672045637) (lf 1099000917242314812) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846250171) (lf 945849385739436068) (lf 16846250171) (lf 16846250171))) (node (node (lf 5570453523) (lf 927843788759089210) (lf 5570453523) (lf 5570453523)) (node (lf 67624059232299) (lf 7527136373262611120182) (lf 67624059232299) (lf 67624059232299)) (node (lf 51133398294557) (lf 134148203511816) (lf 51133398294557) (lf 51133398294557)) (node (lf 3326211) (lf 12616957990) (lf 3326211) (lf 3326211))) (node (node (lf 51129237069837) (lf 136352529055828) (lf 51129237069837) (lf 51129237069837)) (node (lf 1728707) (lf 981894675970031688) (lf 1728707) (lf 1728707)) (node (lf 16175112393) (lf 9395552268) (lf 16175112393) (lf 16175112393)) (node (lf 3522881) (lf 1098981670956531768) (lf 3522881) (lf 3522881))) (node (node (lf 1319057) (lf 9150548910053085855760) (lf 1319057) (lf 1319057)) (node (lf 51132458688525) (lf 909832138022010900) (lf 51132458688525) (lf 51132458688525)) (node (lf 7852679219) (lf 990873288056274964) (lf 7852679219) (lf 7852679219)) (node (lf 3187075) (lf 115462009143366) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204357) (lf 837759150552727568) (lf 120960775323736) (lf 1204357)) (node (lf 837765199679471754) (lf 8043591149838238384156) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1062962225558880396) (lf 107764957872164) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 13724904574675183108148) (lf 945837291111645204) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1946263557) (lf 963865988708352046) (lf 1946263557) (lf 1946263557)) (node (lf 64324987412501) (lf 9150666020136072118318) (lf 64324987412501) (lf 64324987412501)) (node (lf 135804116066455) (lf 1004421477716131914) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153058959936684220) (lf 134148203675684) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 10537312403) (lf 105558753935395) (lf 10537312403) (lf 10537312403)) (node (lf 35738222026781) (lf 7896071256936496496698) (lf 35738222026781) (lf 35738222026781)) (node (lf 876647) (lf 13153894408) (lf 876647) (lf 876647)) (node (lf 3490077) (lf 882798990016839722) (lf 3490077) (lf 3490077))) (node (node (lf 103914654638221) (lf 9150287701274697891856) (lf 103914654638221) (lf 103914654638221)) (node (lf 98531217821735768159698950) (lf 1080981565829988436) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16846250187) (lf 882782497342423052) (lf 16846250187) (lf 16846250187)) (node (lf 3359055) (lf 1098997064119550008) (lf 3359055) (lf 3359055)))) (node (node (node (lf 2483101701) (lf 1080953530431176720) (lf 2483101701) (lf 2483101701)) (node (lf 1351139265865924644) (lf 7379562406379015110684) (lf 1351139265865924644) (lf 1351139265865924644)) (node (lf 8781650092016033906830) (lf 1004413778987139114) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712130775) (lf 118757188632596) (lf 16712130775) (lf 16712130775))) (node (node (lf 1140973579) (lf 927848737702264884) (lf 1140973579) (lf 1140973579)) (node (lf 134153036538034) (lf 7896071253637961613364) (lf 134153036538034) (lf 134153036538034)) (node (lf 136903762043081) (lf 1062970471157170268) (lf 136903762043081) (lf 136903762043081)) (node (lf 2056431) (lf 1098987168514752548) (lf 2056431) (lf 2056431))) (node (node (lf 12282159251) (lf 109964249694280) (lf 12282159251) (lf 12282159251)) (node (lf 12953559197) (lf 8855337980866691924032) (lf 12953559197) (lf 12953559197)) (node (lf 1990851) (lf 1062970465587003400) (lf 1990851) (lf 1990851)) (node (lf 3162411) (lf 120957688315946) (lf 3162411) (lf 3162411))) (node (node (lf 221199) (lf 9150395787665754980368) (lf 221199) (lf 221199)) (node (lf 48933166964745) (lf 134155384815624) (lf 48933166964745) (lf 48933166964745)) (node (lf 7584211047) (lf 9002893890470824935436) (lf 7584211047) (lf 7584211047)) (node (lf 3318163) (lf 8707809062073997606972) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4764803079) (lf 900809546141335580) (lf 4764803079) (lf 4764803079)) (node (lf 16174669969) (lf 8855355975473992138780) (lf 16174669969) (lf 16174669969)) (node (lf 51132995625029) (lf 1099000916571226162) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712114393) (lf 107756703236132) (lf 16712114393) (lf 16712114393))) (node (node (lf 7600842263877932630150) (lf 100066497560630) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 135252682399922) (lf 927840484922605620) (lf 135252682399922) (lf 135252682399922)) (node (lf 121510733373595) (lf 945837291111350280) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105593) (lf 1098999263142838308) (lf 2105593) (lf 2105593))) (node (node (lf 6107127827) (lf 981897979403911246) (lf 6107127827) (lf 6107127827)) (node (lf 11806492703664705568800) (lf 1116998268757901376) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 6912794663) (lf 882782497342259212) (lf 6912794663) (lf 6912794663)) (node (lf 3309881) (lf 9002893911361545863218) (lf 3309881) (lf 3309881))) (node (node (lf 1826959) (lf 9150449830861283524624) (lf 1826959) (lf 1826959)) (node (lf 129207314784459) (lf 860280997248581652) (lf 129207314784459) (lf 129207314784459)) (node (lf 202317723713644) (lf 9002983962463372509196) (lf 202317723713644) (lf 202317723713644)) (node (lf 3482023) (lf 134153572876356) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11476770955) (lf 878300895061114926) (lf 11476770955) (lf 11476770955)) (node (lf 133603213631667) (lf 819750795330633774) (lf 133603213631667) (lf 133603213631667)) (node (lf 102762089264516544363790356) (lf 945863686705791044) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16846332093) (lf 1098971775351734308) (lf 16846332093) (lf 16846332093))) (node (node (lf 14161191059) (lf 963872585778118714) (lf 14161191059) (lf 14161191059)) (node (lf 94905178124558541550665754) (lf 7527172402059630149686) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6241755165) (lf 882798990016725000) (lf 6241755165) (lf 6241755165)) (node (lf 3178761) (lf 1062957271447273510) (lf 3178761) (lf 3178761))) (node (node (lf 51131384569877) (lf 1117010368419266646) (lf 51131384569877) (lf 51131384569877)) (node (lf 97926090784102505085681668) (lf 9150566955237920948296) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16712081609) (lf 765688906225369100) (lf 16712081609) (lf 16712081609)) (node (lf 3227973) (lf 972885277557686328) (lf 3227973) (lf 3227973))) (node (node (lf 303139) (lf 6715398554930970476572) (lf 303139) (lf 303139)) (node (lf 59928551661581) (lf 945860935041040404) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846332147) (lf 882786895388786708) (lf 16846332147) (lf 16846332147)) (node (lf 3383707) (lf 134153707094086) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204359) (lf 900809545336029200) (lf 134155183489116) (lf 1204359)) (node (lf 8633913991695749628042) (lf 7379517370382741323804) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1695823) (lf 122609640030244) (lf 1695823) (lf 1695823)) (node (lf 16443662517) (lf 9002857866071852417044) (lf 16443662517) (lf 16443662517))) (node (node (lf 112710479093899) (lf 1080959579020197934) (lf 112710479093899) (lf 112710479093899)) (node (lf 31339638464533) (lf 7527091336166825705524) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798002144061472918) (lf 14966997074) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1056891) (lf 990895278289027108) (lf 1056891) (lf 1056891))) (node (node (lf 12147990677) (lf 963877535526600768) (lf 12147990677) (lf 12147990677)) (node (lf 4362575925) (lf 8855337977568157040698) (lf 4362575925) (lf 4362575925)) (node (lf 1892581) (lf 1062957271447273480) (lf 1892581) (lf 1892581)) (node (lf 3490079) (lf 7231970447087142141994) (lf 3490079) (lf 3490079))) (node (node (lf 121508719730837) (lf 783705505637187600) (lf 121508719730837) (lf 121508719730837)) (node (lf 127008023060679) (lf 1117024657037197396) (lf 127008023060679) (lf 127008023060679)) (node (lf 1941613) (lf 7231970430594467725324) (lf 1941613) (lf 1941613)) (node (lf 3490127) (lf 7453367414664683094076) (lf 3490127) (lf 3490127)))) (node (node (node (lf 4630618117) (lf 783715955829489692) (lf 4630618117) (lf 4630618117)) (node (lf 11142328850567594852366) (lf 7896071240443822080028) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 63228026183699) (lf 1062972119015325738) (lf 63228026183699) (lf 63228026183699)) (node (lf 16577781975) (lf 7969939277134040809492) (lf 16577781975) (lf 16577781975))) (node (node (lf 3154239499) (lf 981883685752750132) (lf 3154239499) (lf 3154239499)) (node (lf 134153036538004) (lf 7527172400960118521908) (lf 134153036538004) (lf 134153036538004)) (node (lf 136354006221000) (lf 76968229961736) (lf 136354006221000) (lf 136354006221000)) (node (lf 2023647) (lf 14496235556) (lf 2023647) (lf 2023647))) (node (node (lf 14429905047) (lf 1080973874818842696) (lf 14429905047) (lf 14429905047)) (node (lf 516155) (lf 7896125303430559924288) (lf 516155) (lf 516155)) (node (lf 7315693637) (lf 6272559594774731063308) (lf 7315693637) (lf 7315693637)) (node (lf 3359023) (lf 8707836073776157229098) (lf 3359023) (lf 3359023))) (node (node (lf 1319063) (lf 8855256889685120040976) (lf 1319063) (lf 1319063)) (node (lf 13490512069) (lf 860285394758287372) (lf 13490512069) (lf 13490512069)) (node (lf 16175194347) (lf 8117477196528920117260) (lf 16175194347) (lf 16175194347)) (node (lf 3473761) (lf 9003074060844199149628) (lf 3473761) (lf 3473761)))) (node (node (node (lf 108861718642823) (lf 927831143905607708) (lf 108861718642823) (lf 108861718642823)) (node (lf 16174817425) (lf 981870486714220572) (lf 16174817425) (lf 16174817425)) (node (lf 46734814781461) (lf 129755190755384) (lf 46734814781461) (lf 46734814781461)) (node (lf 8255135803) (lf 129749620146212) (lf 8255135803) (lf 8255135803))) (node (node (lf 1224996691971784712) (lf 981891933365026870) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 66524279136309) (lf 981883680853753908) (lf 66524279136309) (lf 66524279136309)) (node (lf 9224371956933029675162) (lf 97859890610184) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17249018049) (lf 846770192460890150) (lf 17249018049) (lf 17249018049))) (node (node (lf 12550643867) (lf 1117005970372755534) (lf 12550643867) (lf 12550643867)) (node (lf 1597507) (lf 9150666030031676768320) (lf 1597507) (lf 1597507)) (node (lf 16040911047) (lf 972854491231846412) (lf 16040911047) (lf 16040911047)) (node (lf 3506491) (lf 111062620389426) (lf 3506491) (lf 3506491))) (node (node (lf 4362346525) (lf 9150485859658302554128) (lf 4362346525) (lf 4362346525)) (node (lf 8634004080183119200394) (lf 105013293023252) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175194349) (lf 801722100888141844) (lf 16175194349) (lf 16175194349)) (node (lf 3277173) (lf 9002956971651933814852) (lf 3277173) (lf 3277173)))) (node (node (node (lf 11476885643) (lf 878304193596047406) (lf 11476885643) (lf 11476885643)) (node (lf 8929061900174174208146) (lf 7379562416274619760686) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 65426915254343) (lf 1062957277017636932) (lf 65426915254343) (lf 65426915254343)) (node (lf 17248985325) (lf 891810587452260388) (lf 17248985325) (lf 17248985325))) (node (node (lf 14161240211) (lf 1080971125435793466) (lf 14161240211) (lf 14161240211)) (node (lf 103916399583387) (lf 918834385179476022) (lf 103916399583387) (lf 103916399583387)) (node (lf 14832853149) (lf 97860293378056) (lf 14832853149) (lf 14832853149)) (node (lf 3375377) (lf 14496235558) (lf 3375377) (lf 3375377))) (node (node (lf 85837127663781805736280084) (lf 1117012567442522202) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 112713432342661) (lf 963882476215369804) (lf 112713432342661) (lf 112713432342661)) (node (lf 1117024664420122824) (lf 93467883945996) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3162439) (lf 13288128568) (lf 3162439) (lf 3162439))) (node (node (lf 1400995) (lf 7527055294175667142684) (lf 1400995) (lf 1400995)) (node (lf 121509793849541) (lf 990896931314827284) (lf 121509793849541) (lf 121509793849541)) (node (lf 16577880243) (lf 93468420816916) (lf 16577880243) (lf 16577880243)) (node (lf 89619861889040) (lf 9003074066341757288518) (lf 89619861889040) (lf 89619861889040)))))) (node (node (node (node (node (lf 155653) (lf 878287698908119056) (lf 134153975529546) (lf 155653)) (node (lf 10847144912192639614982) (lf 6715425576528734748700) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 130305886871693) (lf 105014769303588) (lf 130305886871693) (lf 130305886871693)) (node (lf 2007157) (lf 7305712375291212873748) (lf 2007157) (lf 2007157))) (node (node (lf 1140957195) (lf 918829992434565166) (lf 1140957195) (lf 1140957195)) (node (lf 31339638579221) (lf 8855337970971087274030) (lf 31339638579221) (lf 31339638579221)) (node (lf 12618104419557713788950) (lf 13289119814) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 17248788669) (lf 103358120001572) (lf 17248788669) (lf 17248788669))) (node (node (lf 46731190509587) (lf 900827140743299136) (lf 46731190509587) (lf 46731190509587)) (node (lf 9224227824150620029098) (lf 8855401025763917086774) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1827023) (lf 103358120001544) (lf 1827023) (lf 1827023)) (node (lf 3277077) (lf 1062968266563715110) (lf 3277077) (lf 3277077))) (node (node (lf 103914386186389) (lf 6715317483540607893520) (lf 103914386186389) (lf 103914386186389)) (node (lf 1026932878448541828) (lf 9150548943038434689100) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7181262891) (lf 801717703244398604) (lf 7181262891) (lf 7181262891)) (node (lf 3342663) (lf 14496235576) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1597579) (lf 927848735286345744) (lf 8707854110164899299410) (lf 1597579)) (node (lf 7315365931) (lf 9150404801462079504412) (lf 7315365931) (lf 7315365931)) (node (lf 131405532717255) (lf 134155384815652) (lf 131405532717255) (lf 131405532717255)) (node (lf 1117027414004498612) (lf 8707745989688981749780) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 702640716170477700) (lf 878301994975412276) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 64325524299797) (lf 837768492375031860) (lf 64325524299797) (lf 64325524299797)) (node (lf 66526426882133) (lf 16376389748) (lf 66526426882133) (lf 66526426882133)) (node (lf 14093889000144529899582) (lf 945863679390810148) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 5838659603) (lf 1116998268757737507) (lf 5838659603) (lf 5838659603)) (node (lf 106115557187741) (lf 1116994970223018042) (lf 106115557187741) (lf 106115557187741)) (node (lf 1925351) (lf 14496235528) (lf 1925351) (lf 1925351)) (node (lf 3260709) (lf 107763548586026) (lf 3260709) (lf 3260709))) (node (node (lf 8117414157133615939724) (lf 7084360451406527102992) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 7896134315035445444742) (lf 105012755791880) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15906726093) (lf 9002857861673805905932) (lf 15906726093) (lf 15906726093)) (node (lf 3408215) (lf 111063291478076) (lf 3408215) (lf 3408215)))) (node (node (node (lf 13221601413) (lf 878301993364799516) (lf 13221601413) (lf 13221601413)) (node (lf 131403384971407) (lf 900805693018800156) (lf 131403384971407) (lf 131403384971407)) (node (lf 1089988771729391762) (lf 1004406082942500914) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 66528305946681) (lf 9002983966861419020308) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 11745239183) (lf 1116999922052169780) (lf 11745239183) (lf 11745239183)) (node (lf 30239992635415) (lf 9150485879449511854132) (lf 30239992635415) (lf 30239992635415)) (node (lf 67626072694859) (lf 972854491231649800) (lf 67626072694859) (lf 67626072694859)) (node (lf 2105473) (lf 990907372917112868) (lf 2105473) (lf 2105473))) (node (node (lf 118757994446996) (lf 112163272949836) (lf 118757994446996) (lf 118757994446996)) (node (lf 1564855) (lf 7896134310629814681664) (lf 1564855) (lf 1564855)) (node (lf 1941733) (lf 8707529812508821061644) (lf 1941733) (lf 1941733)) (node (lf 3309875) (lf 11945836594) (lf 3309875) (lf 3309875))) (node (node (lf 1269903) (lf 7379562399781945344016) (lf 1269903) (lf 1269903)) (node (lf 50033081294923) (lf 1004413776973873164) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040911055) (lf 129751768203276) (lf 16040911055) (lf 16040911055)) (node (lf 3178861) (lf 7969903274725300846660) (lf 3178861) (lf 3178861)))) (node (node (node (lf 1188989884648439812) (lf 963877533110681628) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 32439284424723) (lf 9150548916650155622428) (lf 32439284424723) (lf 32439284424723)) (node (lf 64327403610181) (lf 1004411581171810364) (lf 64327403610181) (lf 64327403610181)) (node (lf 16846315739) (lf 882798990016725028) (lf 16846315739) (lf 16846315739))) (node (node (lf 1204243) (lf 900827140340645946) (lf 1204243) (lf 1204243)) (node (lf 1405189058732695604) (lf 9150666023434607001652) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 6241869901) (lf 115454224138248) (lf 6241869901) (lf 6241869901)) (node (lf 3260675) (lf 458790) (lf 3260675) (lf 3260675))) (node (node (lf 14698373275) (lf 131952334995540) (lf 14698373275) (lf 14698373275)) (node (lf 1614019) (lf 9150503904843137646664) (lf 1614019) (lf 1614019)) (node (lf 2040039) (lf 76969572352012) (lf 2040039) (lf 2040039)) (node (lf 3440961) (lf 882808885621522488) (lf 3440961) (lf 3440961))) (node (node (lf 1319069) (lf 981863889644453904) (lf 1319069) (lf 1319069)) (node (lf 59928551710789) (lf 1004410478975811604) (lf 59928551710789) (lf 59928551710789)) (node (lf 2105585) (lf 9932406804) (lf 2105585) (lf 2105585)) (node (lf 3424633) (lf 9003002007648207601732) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 77978150488493595035746308) (lf 878300893047848976) (lf 120960372670546) (lf 77978150488493595035746308)) (node (lf 102816082649227) (lf 7527082315773431414812) (lf 102816082649227) (lf 102816082649227)) (node (lf 130306960629901) (lf 12818251812) (lf 130306960629901) (lf 130306960629901)) (node (lf 13724918087124272316468) (lf 9002812830075578630164) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1946296333) (lf 95663149137955) (lf 1946296333) (lf 1946296333)) (node (lf 64325524299827) (lf 981880382318870574) (lf 64325524299827) (lf 64325524299827)) (node (lf 119311441748119) (lf 1099000917913403462) (lf 119311441748119) (lf 119311441748119)) (node (lf 15906611389) (lf 118753161838628) (lf 15906611389) (lf 15906611389))) (node (node (lf 10182981059645083369476) (lf 918841539252813888) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1548349) (lf 7527136375461634375738) (lf 1548349) (lf 1548349)) (node (lf 193522637176864) (lf 12616957960) (lf 193522637176864) (lf 193522637176864)) (node (lf 3391773) (lf 8707664936990316838954) (lf 3391773) (lf 3391773))) (node (node (lf 121508719730843) (lf 7526974222785304559632) (lf 121508719730843) (lf 121508719730843)) (node (lf 47834057990151) (lf 1080977167783460942) (lf 47834057990151) (lf 47834057990151)) (node (lf 15906726059) (lf 8707664920497642422284) (lf 15906726059) (lf 15906726059)) (node (lf 3244363) (lf 972892974139195448) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1089541) (lf 963877532305375248) (lf 9003002018643323879512) (lf 1089541)) (node (lf 7315169293) (lf 837755298235498524) (lf 7315169293) (lf 7315169293)) (node (lf 999912930287337614) (lf 860285396771553322) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7986667575) (lf 111060607123476) (lf 7986667575) (lf 7986667575))) (node (node (lf 918820095354028164) (lf 900827139937992756) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 134702322573461) (lf 7527136372163099492404) (lf 134702322573461) (lf 134702322573461)) (node (lf 5973385289) (lf 1099000918718709842) (lf 5973385289) (lf 5973385289)) (node (lf 2105567) (lf 1098986069003108388) (lf 2105567) (lf 2105567))) (node (node (lf 1237127) (lf 927851485340483656) (lf 1237127) (lf 1237127)) (node (lf 12685107357) (lf 900825484228100160) (lf 12685107357) (lf 12685107357)) (node (lf 1990891) (lf 990907372917112840) (lf 1990891) (lf 1990891)) (node (lf 3211559) (lf 8707755008982864412714) (lf 3211559) (lf 3211559))) (node (node (lf 270359) (lf 810727103401459728) (lf 270359) (lf 270359)) (node (lf 1646665) (lf 1826824) (lf 1646665) (lf 1646665)) (node (lf 1080994218402152652) (lf 7969876222341210996748) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3391835) (lf 120958896275516) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1006706695) (lf 864780749122306076) (lf 1006706695) (lf 1006706695)) (node (lf 1974447) (lf 918820091528314908) (lf 1974447) (lf 1974447)) (node (lf 48933972369477) (lf 990896933328093234) (lf 48933972369477) (lf 48933972369477)) (node (lf 16712130805) (lf 97859890626596) (lf 16712130805) (lf 16712130805))) (node (node (lf 11745222791) (lf 900827140072210486) (lf 11745222791) (lf 11745222791)) (node (lf 93696104730988573316399126) (lf 8043699249423435006004) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 121510733439179) (lf 81367618715656) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056881) (lf 1062968266563715108) (lf 1056881) (lf 1056881))) (node (node (lf 1269787) (lf 1117004870861127756) (lf 1269787) (lf 1269787)) (node (lf 11806492703664705601592) (lf 963875879145603136) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15906676933) (lf 801717702841630732) (lf 15906676933) (lf 15906676933)) (node (lf 3178809) (lf 9002857882564526833714) (lf 3178809) (lf 3178809))) (node (node (lf 1564823) (lf 7896071233846752313360) (lf 1564823) (lf 1564823)) (node (lf 120410416455883) (lf 1004421473555382284) (lf 120410416455883) (lf 120410416455883)) (node (lf 1974385) (lf 9002956940865608237068) (lf 1974385) (lf 1974385)) (node (lf 3408241) (lf 118760409858116) (lf 3408241) (lf 3408241)))) (node (node (node (lf 5033517067) (lf 1080971123422527516) (lf 5033517067) (lf 5033517067)) (node (lf 133602945179827) (lf 810743596075876398) (lf 133602945179827) (lf 133602945179827)) (node (lf 51132995510293) (lf 1004411581708681284) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846119099) (lf 972870983906312228) (lf 16846119099) (lf 16846119099))) (node (node (lf 10134659219) (lf 927848738104918074) (lf 10134659219) (lf 10134659219)) (node (lf 32439015923739) (lf 7600923349557583544374) (lf 32439015923739) (lf 32439015923739)) (node (lf 51133398229021) (lf 107756703236104) (lf 51133398229021) (lf 51133398229021)) (node (lf 3350935) (lf 1062952873400696870) (lf 3350935) (lf 3350935))) (node (node (lf 51129505521685) (lf 981902379597906006) (lf 51129505521685) (lf 51129505521685)) (node (lf 1613893) (lf 1080973869248577608) (lf 1613893) (lf 1613893)) (node (lf 1974501) (lf 972854491231862796) (lf 1974501) (lf 1974501)) (node (lf 3547567) (lf 909834881834975288) (lf 3547567) (lf 3547567))) (node (node (lf 1581217) (lf 8855419019271705673744) (lf 1581217) (lf 1581217)) (node (lf 59928551710733) (lf 1004413777510744084) (lf 59928551710733) (lf 59928551710733)) (node (lf 8255332435) (lf 1062930883167944724) (lf 8255332435) (lf 8255332435)) (node (lf 3219847) (lf 118760544075846) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1335429) (lf 878304191582781456) (lf 129756868477016) (lf 1335429)) (node (lf 1053944579064422562) (lf 8855247889082935050268) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1062970472097464460) (lf 122609103093796) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 13724918087123332661300) (lf 1098959680723943444) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 5167620109) (lf 963877534318641198) (lf 5167620109) (lf 5167620109)) (node (lf 33538930286629) (lf 6863008549512073887796) (lf 33538930286629) (lf 33538930286629)) (node (lf 9076798002144061571270) (lf 1062972121162809418) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1153058959399813308) (lf 882808885621522468) (lf 1153058959399813308) (lf 1153058959399813308))) (node (node (lf 12147925139) (lf 105564055699520) (lf 12147925139) (lf 12147925139)) (node (lf 4094124085) (lf 8043645209526441345082) (lf 4094124085) (lf 4094124085)) (node (lf 942183) (lf 945863679390810120) (lf 942183) (lf 942183)) (node (lf 3522845) (lf 11408965674) (lf 3522845) (lf 3522845))) (node (node (lf 121506840682637) (lf 6641611572038928285712) (lf 121506840682637) (lf 121506840682637)) (node (lf 118211393167559) (lf 1117010363385823316) (lf 118211393167559) (lf 118211393167559)) (node (lf 16846250155) (lf 9395699724) (lf 16846250155) (lf 16846250155)) (node (lf 3408207) (lf 1062970465587003448) (lf 3408207) (lf 3408207)))) (node (node (node (lf 4630585349) (lf 1080971122617221136) (lf 4630585349) (lf 4630585349)) (node (lf 1351139265865924620) (lf 7527136358968959959068) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 1728595) (lf 14966669354) (lf 1728595) (lf 1728595)) (node (lf 16712130743) (lf 120956211920916) (lf 16712130743) (lf 16712130743))) (node (node (lf 1140973575) (lf 98966985932852) (lf 1140973575) (lf 1140973575)) (node (lf 1098981675319574676) (lf 8043645206227906461748) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 14564384969) (lf 1098999268176199772) (lf 14564384969) (lf 14564384969)) (node (lf 2056415) (lf 13556596772) (lf 2056415) (lf 2056415))) (node (node (lf 14429642899) (lf 963880284506996808) (lf 14429642899) (lf 14429642899)) (node (lf 12685058205) (lf 9150485886046581620800) (lf 12685058205) (lf 12685058205)) (node (lf 1990819) (lf 1098999263142838280) (lf 1990819) (lf 1990819)) (node (lf 3375405) (lf 129753781469226) (lf 3375405) (lf 3375405))) (node (node (lf 188431) (lf 7084369458605781860368) (lf 188431) (lf 188431)) (node (lf 48933166948361) (lf 860268902083624972) (lf 48933166948361) (lf 48933166948361)) (node (lf 7584211023) (lf 108861046964236) (lf 7584211023) (lf 7584211023)) (node (lf 3375457) (lf 9002956967253887303740) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4765048839) (lf 900827138327379996) (lf 4765048839) (lf 4765048839)) (node (lf 1581201) (lf 9150503880653881835548) (lf 1581201) (lf 1581201)) (node (lf 64327672045651) (lf 122608163455032) (lf 64327672045651) (lf 64327672045651)) (node (lf 17249018073) (lf 108856349081636) (lf 17249018073) (lf 17249018073))) (node (node (lf 1187857) (lf 107214598209590) (lf 1187857) (lf 1187857)) (node (lf 1107989974220161174) (lf 8043708256622689763380) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 120410684874907) (lf 1062930883167813640) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105585) (lf 1099008059235991588) (lf 2105585) (lf 2105585))) (node (node (lf 6107389979) (lf 981897981551394894) (lf 6107389979) (lf 6107389979)) (node (lf 12953559201) (lf 8855401031261475225664) (lf 12953559201) (lf 12953559201)) (node (lf 1958119) (lf 891789696731217932) (lf 1958119) (lf 1958119)) (node (lf 3359035) (lf 108863597101106) (lf 3359035) (lf 3359035))) (node (node (lf 8191210140627507527822) (lf 7527172381168909221904) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 120410282221707) (lf 1004396185324437524) (lf 120410282221707) (lf 120410282221707)) (node (lf 1657395039200723052) (lf 8707854071681992327180) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3506545) (lf 7969939303522319876164) (lf 3506545) (lf 3506545)))) (node (node (node (lf 13624254603) (lf 819750800632234030) (lf 13624254603) (lf 13624254603)) (node (lf 6863008549520194945170) (lf 8043600166933097791534) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 102762974726248130400632852) (lf 1004418178778546244) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16846266589) (lf 97860293378084) (lf 16846266589) (lf 16846266589))) (node (node (lf 12013723795) (lf 963877535123947578) (lf 12013723795) (lf 12013723795)) (node (lf 94905178124558541550600218) (lf 900819986669961270) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12839352759550854397980) (lf 11408850952) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 3211529) (lf 1098986069003108390) (lf 3211529) (lf 3211529))) (node (node (lf 51131384569869) (lf 1080983768276009050) (lf 51131384569869) (lf 51131384569869)) (node (lf 97926681079912863791333380) (lf 9150666034429723279432) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 2040049) (lf 6936741460621285212172) (lf 2040049) (lf 2040049)) (node (lf 3260741) (lf 990899676335603768) (lf 3260741) (lf 3260741))) (node (node (lf 319523) (lf 6862972507520915324956) (lf 319523) (lf 319523)) (node (lf 59929625468941) (lf 1004418175557320724) (lf 59929625468941) (lf 59929625468941)) (node (lf 16443662547) (lf 945837291111497748) (lf 16443662547) (lf 16443662547)) (node (lf 3408255) (lf 8117513257211776352326) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1335431) (lf 900827137522073616) (lf 134156257230956) (lf 1335431)) (node (lf 4093992997) (lf 7527091322972686172188) (lf 4093992997) (lf 4093992997)) (node (lf 43435743043599) (lf 122610042732580) (lf 43435743043599) (lf 43435743043599)) (node (lf 16712114405) (lf 107762072190996) (lf 16712114405) (lf 16712114405))) (node (node (lf 86321394720901) (lf 1080971124630487086) (lf 86321394720901) (lf 86321394720901)) (node (lf 64325255864357) (lf 819754093865517108) (lf 64325255864357) (lf 64325255864357)) (node (lf 9076798001593970114710) (lf 14967046232) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1056879) (lf 1062952873400696868) (lf 1056879) (lf 1056879))) (node (node (lf 12147925125) (lf 981890282822516800) (lf 12147925125) (lf 12147925125)) (node (lf 35738221977629) (lf 9150485882748046737466) (lf 35738221977629) (lf 35738221977629)) (node (lf 1925349) (lf 1098986069003108360) (lf 1925349) (lf 1925349)) (node (lf 3522847) (lf 103365502009386) (lf 3522847) (lf 3522847))) (node (node (lf 121508719730829) (lf 8043564121643404345360) (lf 121508719730829) (lf 121508719730829)) (node (lf 118210990497927) (lf 9150566962934502342742) (lf 118210990497927) (lf 118210990497927)) (node (lf 7584194661) (lf 7453331359479384997900) (lf 7584194661) (lf 7584194661)) (node (lf 3539279) (lf 107764756545596) (lf 3539279) (lf 3539279)))) (node (node (node (lf 2483200005) (lf 878297595318222876) (lf 2483200005) (lf 2483200005)) (node (lf 11142328850567594819598) (lf 8043645193033766928412) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 102158438002440724053245970) (lf 1098983323848310826) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577781943) (lf 8117513229723985657876) (lf 16577781943) (lf 16577781943))) (node (node (lf 3154239495) (lf 981891933230809140) (lf 3154239495) (lf 3154239495)) (node (lf 1499191) (lf 7600959377255090946100) (lf 1499191) (lf 1499191)) (node (lf 1794139) (lf 765688905285599240) (lf 1794139) (lf 1794139)) (node (lf 2023615) (lf 14764703780) (lf 2023615) (lf 2023615))) (node (node (lf 14563860629) (lf 1117002671837872200) (lf 14563860629) (lf 14563860629)) (node (lf 516151) (lf 8043699256020504772672) (lf 516151) (lf 516151)) (node (lf 7315693605) (lf 7231790286609372577804) (lf 7315693605) (lf 7315693605)) (node (lf 3408175) (lf 8707854088174666743850) (lf 3408175) (lf 3408175))) (node (node (lf 1319055) (lf 9150404794865009737744) (lf 1319055) (lf 1319055)) (node (lf 14564270279) (lf 105012756152332) (lf 14564270279) (lf 14564270279)) (node (lf 16175194343) (lf 8707773006888699510796) (lf 16175194343) (lf 16175194343)) (node (lf 3490145) (lf 108864805060676) (lf 3490145) (lf 3490145)))) (node (node (node (lf 40133315338245) (lf 927848736091652124) (lf 40133315338245) (lf 40133315338245)) (node (lf 131954281660560) (lf 1080949679992766492) (lf 131954281660560) (lf 131954281660560)) (node (lf 64327135158293) (lf 129757338239032) (lf 64327135158293) (lf 64327135158293)) (node (lf 2056435) (lf 134148203528228) (lf 2056435) (lf 2056435))) (node (node (lf 1224996691971768328) (lf 1080963977066709046) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 66524816023607) (lf 1080962874132299828) (lf 66524816023607) (lf 66524816023607)) (node (lf 9224371956933029609626) (lf 3758391304) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3162371) (lf 882798990016725030) (lf 3162371) (lf 3162371))) (node (node (lf 14698127515) (lf 117658683621460) (lf 14698127515) (lf 14698127515)) (node (lf 565315) (lf 918844280784126024) (lf 565315) (lf 565315)) (node (lf 16577781959) (lf 990868890009763852) (lf 16577781959) (lf 16577781959)) (node (lf 3522875) (lf 118759201898546) (lf 3522875) (lf 3522875))) (node (node (lf 270365) (lf 918813494458548240) (lf 270365) (lf 270365)) (node (lf 8634058123378647646346) (lf 122605479067668) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16175194349) (lf 81367618846740) (lf 16175194349) (lf 16175194349)) (node (lf 3309941) (lf 8117540277710028996676) (lf 3309941) (lf 3309941)))) (node (node (node (lf 13624369291) (lf 864786796906020910) (lf 13624369291) (lf 13624369291)) (node (lf 8929061901273685835922) (lf 7527136368864564609070) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 48934106488855) (lf 1062972120760156228) (lf 48934106488855) (lf 48934106488855)) (node (lf 17248985309) (lf 11945787428) (lf 17248985309) (lf 17248985309))) (node (node (lf 14161436819) (lf 1116994973108994106) (lf 14161436819) (lf 14161436819)) (node (lf 138001394393259) (lf 9150503894947532996662) (lf 138001394393259) (lf 138001394393259)) (node (lf 14832738461) (lf 882803388063301640) (lf 14832738461) (lf 14832738461)) (node (lf 3408145) (lf 14764703782) (lf 3408145) (lf 3408145))) (node (node (lf 85837127663781805736280076) (lf 1117024659922944112) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1026932878649893058) (lf 981896874993287244) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1925227) (lf 7969759128750899150860) (lf 1925227) (lf 1925227)) (node (lf 3211591) (lf 13556596792) (lf 3211591) (lf 3211591))) (node (node (lf 1466531) (lf 783712102706954268) (lf 1466531) (lf 1466531)) (node (lf 130305886871749) (lf 1062954525352886292) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846315731) (lf 8707628896098669903892) (lf 16846315731) (lf 16846315731)) (node (lf 107212852977692) (lf 115462277578826) (lf 107212852977692) (lf 107212852977692)))))) (node (node (node (node (node (lf 286725) (lf 783715955024183312) (lf 8117513259410799607882) (lf 286725)) (node (lf 1400875) (lf 6862999529118679597084) (lf 1400875) (lf 1400875)) (node (lf 130306960629957) (lf 122606955348004) (lf 130306960629957) (lf 130306960629957)) (node (lf 66528306045013) (lf 97866467393556) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 42332338626571) (lf 918841538044854318) (lf 42332338626571) (lf 42332338626571)) (node (lf 64325255864371) (lf 9150485876150976970798) (lf 64325255864371) (lf 64325255864371)) (node (lf 12618104419557713690646) (lf 14966898758) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 16443613405) (lf 107756703383588) (lf 16443613405) (lf 16443613405))) (node (node (lf 29139004465157) (lf 918839882200645667) (lf 29139004465157) (lf 29139004465157)) (node (lf 9224227824150620029082) (lf 9150548930943806783542) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 193522637176920) (lf 458760) (lf 193522637176920) (lf 193522637176920)) (node (lf 3293461) (lf 801734195918815274) (lf 3293461) (lf 3293461))) (node (node (lf 121506572230805) (lf 6862891436130552741904) (lf 121506572230805) (lf 121506572230805)) (node (lf 1630279) (lf 8855419052257054507084) (lf 1630279) (lf 1630279)) (node (lf 16040960235) (lf 7231925394598193938444) (lf 16040960235) (lf 16040960235)) (node (lf 3424585) (lf 14764703800) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1335443) (lf 89619862028304) (lf 9003002015344788996178) (lf 1335443)) (node (lf 7315218445) (lf 7084387479601361141788) (lf 7315218445) (lf 7315218445)) (node (lf 131405532717199) (lf 1564710) (lf 131405532717199) (lf 131405532717199)) (node (lf 2023543) (lf 9002893894868871446548) (lf 2023543) (lf 2023543))) (node (node (lf 7526974222789667537028) (lf 837768497676632116) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 64324987297813) (lf 8855274923874838855732) (lf 64324987297813) (lf 64324987297813)) (node (lf 5973401673) (lf 1004421478253002834) (lf 5973401673) (lf 5973401673)) (node (lf 2105595) (lf 972885277557686308) (lf 2105595) (lf 2105595))) (node (node (lf 5838659591) (lf 1116998271643877440) (lf 5838659591) (lf 5838659591)) (node (lf 12953559227) (lf 9150666026733141884986) (lf 12953559227) (lf 12953559227)) (node (lf 1990887) (lf 14764703752) (lf 1990887) (lf 1990887)) (node (lf 3309861) (lf 7969876238833885413418) (lf 3309861) (lf 3309861))) (node (node (lf 8117414155484147122316) (lf 7379508356586416799760) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8486430125394151096454) (lf 105015977410568) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175177957) (lf 7453367388276404027404) (lf 16175177957) (lf 16175177957)) (node (lf 3424599) (lf 8707773033276978577468) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13221666949) (lf 837759151358033948) (lf 13221666949) (lf 13221666949)) (node (lf 1071961176664260750) (lf 8855337961075482624028) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1089990970752647314) (lf 882810542271004722) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 13872528070710259515480) (lf 9003001981259928535060) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 13892722831) (lf 837769597188259894) (lf 13892722831) (lf 13892722831)) (node (lf 65424633258023) (lf 7600977391653600460852) (lf 65424633258023) (lf 65424633258023)) (node (lf 12765561280206010400794) (lf 1062926485121237000) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 8658034801) (lf 1062964968028782628) (lf 8658034801) (lf 8658034801))) (node (node (lf 14496743572) (lf 963882483530252364) (lf 14496743572) (lf 14496743572)) (node (lf 1564847) (lf 8043708263219759530048) (lf 1564847) (lf 1564847)) (node (lf 2007269) (lf 9002677717688710758412) (lf 2007269) (lf 2007269)) (node (lf 3359031) (lf 1062947375842525234) (lf 3359031) (lf 3359031))) (node (node (lf 1564827) (lf 7527136352371890192400) (lf 1564827) (lf 1564827)) (node (lf 99740291179273090748661770) (lf 14966423564) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040911023) (lf 134149814779916) (lf 16040911023) (lf 16040911023)) (node (lf 3244397) (lf 8117477227315245695044) (lf 3244397) (lf 3244397)))) (node (node (node (lf 1188989885118226436) (lf 981874339434151964) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 92487031319406406334308386) (lf 8855419025868775440412) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 48933972254741) (lf 1004413780195098684) (lf 48933972254741) (lf 48933972254741)) (node (lf 16846315707) (lf 891806189405683748) (lf 16846315707) (lf 16846315707))) (node (node (lf 3422724115) (lf 918836589504331834) (lf 3422724115) (lf 3422724115)) (node (lf 1531963) (lf 8043618185729653817398) (lf 1531963) (lf 1531963)) (node (lf 6241869853) (lf 118753161674760) (lf 6241869853) (lf 6241869853)) (node (lf 3285391) (lf 120952453529638) (lf 3285391) (lf 3285391))) (node (node (lf 8043618171440365453450) (lf 131954482479188) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1630403) (lf 927851480038883400) (lf 1630403) (lf 1630403)) (node (lf 1892553) (lf 846753699786440716) (lf 1892553) (lf 1892553)) (node (lf 3473729) (lf 12616958008) (lf 3473729) (lf 3473729))) (node (node (lf 10805813393) (lf 1080943082922999824) (lf 10805813393) (lf 10805813393)) (node (lf 42336231399437) (lf 891817739512496148) (lf 42336231399437) (lf 42336231399437)) (node (lf 1990771) (lf 945837291111481364) (lf 1990771) (lf 1990771)) (node (lf 3449251) (lf 9003074065242245660740) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1106053) (lf 819744752043212816) (lf 129756465823826) (lf 1106053)) (node (lf 129205167055019) (lf 7600869292068403839004) (lf 129205167055019) (lf 129205167055019)) (node (lf 1062970472097464516) (lf 14965735460) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 13724918087124272185396) (lf 882786895388934164) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 42333143965709) (lf 95668451049518) (lf 42333143965709) (lf 42333143965709)) (node (lf 29140480991253) (lf 1080959575597416494) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804250415303) (lf 14966931530) (lf 135804250415303) (lf 135804250415303)) (node (lf 1153058959936815324) (lf 120952453529636) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 83418980840616371454885892) (lf 927847087293972544) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 35738222026805) (lf 7600923351756606799930) (lf 35738222026805) (lf 35738222026805)) (node (lf 193522637144096) (lf 1062952873400696840) (lf 193522637144096) (lf 193522637144096)) (node (lf 3440925) (lf 9002812842170206535722) (lf 3440925) (lf 3440925))) (node (node (lf 88521223348365) (lf 702640712344371216) (lf 88521223348365) (lf 88521223348365)) (node (lf 98531217785703672605851654) (lf 8855419053356566134862) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040943819) (lf 9002812825677532119052) (lf 16040943819) (lf 16040943819)) (node (lf 3342667) (lf 990907372917112888) (lf 3342667) (lf 3342667)))) (node (node (node (lf 872488965) (lf 981874338628845584) (lf 9003074076237361938520) (lf 872488965)) (node (lf 7315365901) (lf 8855274910680699322396) (lf 7315365901) (lf 7315365901)) (node (lf 1071978770998050958) (lf 122606955462698) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16712130803) (lf 7969903248337021779988) (lf 16712130803) (lf 16712130803))) (node (node (lf 918820095555379332) (lf 918833290969448500) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 134702859460757) (lf 7600923348458071916596) (lf 134702859460757) (lf 134702859460757)) (node (lf 8120901717) (lf 1062972122102333528) (lf 8120901717) (lf 8120901717)) (node (lf 2105535) (lf 13288128548) (lf 2105535) (lf 2105535))) (node (node (lf 1499287) (lf 927851487487967304) (lf 1499287) (lf 1499287)) (node (lf 106115557138589) (lf 7896107289032050409536) (lf 106115557138589) (lf 106115557138589)) (node (lf 1925315) (lf 1098993765584617480) (lf 1925315) (lf 1925315)) (node (lf 3309863) (lf 115460130095146) (lf 3309863) (lf 3309863))) (node (node (lf 270351) (lf 8043591143241168617488) (lf 270351) (lf 270351)) (node (lf 48933166964805) (lf 115461539381256) (lf 48933166964805) (lf 48933166964805)) (node (lf 1957999) (lf 8117450174931155845132) (lf 1957999) (lf 1957999)) (node (lf 3473755) (lf 129754989428796) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1543577607) (lf 864776894858919964) (lf 1543577607) (lf 1543577607)) (node (lf 12953444497) (lf 7896125283639350624284) (lf 12953444497) (lf 12953444497)) (node (lf 64327403610195) (lf 1062954527366152242) (lf 64327403610195) (lf 64327403610195)) (node (lf 16712130777) (lf 3758407716) (lf 16712130777) (lf 16712130777))) (node (node (lf 13892706439) (lf 918841538581725238) (lf 13892706439) (lf 13892706439)) (node (lf 135801968418967) (lf 8855355988668131672116) (lf 135801968418967) (lf 135801968418967)) (node (lf 121510733439131) (lf 882786895388639240) (lf 121510733439131) (lf 121510733439131)) (node (lf 8657969217) (lf 1098997064119549988) (lf 8657969217) (lf 8657969217))) (node (node (lf 3959660571) (lf 113262784577614) (lf 3959660571) (lf 3959660571)) (node (lf 96718788228421268288241696) (lf 981890277923520576) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16443547845) (lf 76969572335628) (lf 16443547845) (lf 16443547845)) (node (lf 3211577) (lf 107764085456946) (lf 3211577) (lf 3211577))) (node (node (lf 1826967) (lf 8043645186436697161744) (lf 1826967) (lf 1826967)) (node (lf 129206509478091) (lf 1062972117002059788) (lf 129206509478091) (lf 129206509478091)) (node (lf 1657395039200723052) (lf 8117540246923703418892) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3441009) (lf 120959433146436) (lf 3441009) (lf 3441009)))) (node (node (node (lf 9597722763) (lf 1116999920441557020) (lf 9597722763) (lf 9597722763)) (node (lf 133603213615283) (lf 8855247898978539700270) (lf 133603213615283) (lf 133603213615283)) (node (lf 64327672045589) (lf 13154902084) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846332141) (lf 990885382684229668) (lf 16846332141) (lf 16846332141))) (node (node (lf 10403094675) (lf 102265520816186) (lf 10403094675) (lf 10403094675)) (node (lf 67623924949035) (lf 864791189650931766) (lf 67623924949035) (lf 67623924949035)) (node (lf 6241820749) (lf 311304) (lf 6241820749) (lf 6241820749)) (node (lf 3482023) (lf 13153894438) (lf 3482023) (lf 3482023))) (node (node (lf 33537050976269) (lf 1080981571400237142) (lf 33537050976269) (lf 33537050976269)) (node (lf 46734412161093) (lf 1117002666804412488) (lf 46734412161093) (lf 46734412161093)) (node (lf 2040037) (lf 1062926485121449996) (lf 2040037) (lf 2040037)) (node (lf 3178821) (lf 13153894456) (lf 3178821) (lf 3178821))) (node (node (lf 12953329809) (lf 9150666003643397701648) (lf 12953329809) (lf 12953329809)) (node (lf 59929625468997) (lf 12819005460) (lf 59929625468997) (lf 59929625468997)) (node (lf 7718199347) (lf 1098959680723779604) (lf 7718199347) (lf 7718199347)) (node (lf 3416479) (lf 120959567364166) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1597573) (lf 864780748316999696) (lf 134154915053656) (lf 1597573)) (node (lf 1053937981793255562) (lf 9150395794262824747036) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8707854107422429315212) (lf 1564708) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16712114419) (lf 103364025614356) (lf 16712114419) (lf 16712114419))) (node (node (lf 86321394720907) (lf 981880387217866798) (lf 86321394720907) (lf 86321394720907)) (node (lf 33538930286613) (lf 7084369478396991160372) (lf 33538930286613) (lf 33538930286613)) (node (lf 8191327264458147414166) (lf 1099000918181838922) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1126034063100707004) (lf 12616957988) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 99516339626131) (lf 107215269298240) (lf 99516339626131) (lf 99516339626131)) (node (lf 33539064504349) (lf 8855301948771138011194) (lf 33539064504349) (lf 33539064504349)) (node (lf 942187) (lf 972885277557686280) (lf 942187) (lf 942187)) (node (lf 3359007) (lf 1062942977796014122) (lf 3359007) (lf 3359007))) (node (node (lf 103914386137229) (lf 6862972500923845558288) (lf 103914386137229) (lf 103914386137229)) (node (lf 127007486189767) (lf 1080983764853276756) (lf 127007486189767) (lf 127007486189767)) (node (lf 15772246187) (lf 1062926485121597452) (lf 15772246187) (lf 15772246187)) (node (lf 3440975) (lf 1098999263142838328) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1409392645) (lf 1116982327450206224) (lf 1409392645) (lf 1409392645)) (node (lf 1351139265865875468) (lf 7600923335263932383260) (lf 1351139265865875468) (lf 1351139265865875468)) (node (lf 50033618231379) (lf 990896932791222314) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880279) (lf 129752305074196) (lf 16577880279) (lf 16577880279))) (node (node (lf 3154255887) (lf 107214463991860) (lf 3154255887) (lf 3154255887)) (node (lf 134152566751380) (lf 8855301945472603127860) (lf 134152566751380) (lf 134152566751380)) (node (lf 16711885015) (lf 1099008066416705644) (lf 16711885015) (lf 16711885015)) (node (lf 2056383) (lf 972888576092618788) (lf 2056383) (lf 2056383))) (node (node (lf 12282159239) (lf 981894683016511560) (lf 12282159239) (lf 12282159239)) (node (lf 864795044787683484) (lf 7600977398250670227520) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 8929278100447367282850) (lf 1099008059235991560) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391789) (lf 134151828045866) (lf 3391789) (lf 3391789))) (node (node (lf 10551816850932691550222) (lf 7379517363785671557136) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 1477229061188665412) (lf 122604942032908) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 7584210991) (lf 8707754992490189996044) (lf 7584210991) (lf 7584210991)) (node (lf 3408225) (lf 8707836083671761879100) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13355835527) (lf 918823944650850332) (lf 13355835527) (lf 13355835527)) (node (lf 1974465) (lf 927827290783072284) (lf 1974465) (lf 1974465)) (node (lf 51132995624981) (lf 107764957872184) (lf 51132995624981) (lf 51132995624981)) (node (lf 1153058410315284696) (lf 311332) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1224988445433233416) (lf 963870386754863158) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 135252682399894) (lf 9150512901047276126260) (lf 135252682399894) (lf 135252682399894)) (node (lf 9224371956933029675210) (lf 1098959680723648520) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105537) (lf 801734195516096550) (lf 2105537) (lf 2105537))) (node (node (lf 10537361555) (lf 1080977171206242382) (lf 10537361555) (lf 10537361555)) (node (lf 17248559293) (lf 9150548936441364922432) (lf 17248559293) (lf 17248559293)) (node (lf 2023655) (lf 9395535884) (lf 2023655) (lf 2023655)) (node (lf 3391803) (lf 8707755013380910923826) (lf 3391803) (lf 3391803))) (node (node (lf 1318945) (lf 900799095949033488) (lf 1318945) (lf 1318945)) (node (lf 8634058124478226456770) (lf 860285395295158292) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 202318730371182) (lf 9003074034455920082956) (lf 202318730371182) (lf 202318730371182)) (node (lf 3539313) (lf 8117513256112264724548) (lf 3539313) (lf 3539313)))) (node (node (node (lf 11476787339) (lf 878301994572759086) (lf 11476787339) (lf 11476787339)) (node (lf 8929061901273753084066) (lf 837765193840148526) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1761367) (lf 1004421477313478724) (lf 1761367) (lf 1761367)) (node (lf 16846266557) (lf 846774590507466788) (lf 16846266557) (lf 16846266557))) (node (node (lf 14161207443) (lf 981891933633462330) (lf 14161207443) (lf 14161207443)) (node (lf 103916399648939) (lf 8855337975369133785142) (lf 103916399648939) (lf 103916399648939)) (node (lf 14832853197) (lf 972870983906312200) (lf 14832853197) (lf 14832853197)) (node (lf 3293449) (lf 13288128550) (lf 3293449) (lf 3293449))) (node (node (lf 85835946946058649289785356) (lf 1080983770423492698) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 97926681115941660810297348) (lf 927853679062138956) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1974473) (lf 7231889365801174908940) (lf 1974473) (lf 1974473)) (node (lf 3293509) (lf 1062957271447273528) (lf 3293509) (lf 3293509))) (node (node (lf 352291) (lf 7084333436405832597532) (lf 352291) (lf 352291)) (node (lf 12249124504285601153036) (lf 972882532805312532) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16443662515) (lf 1098959680723795988) (lf 16443662515) (lf 16443662515)) (node (lf 3506559) (lf 8707809067571555745862) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1597575) (lf 918823943845543952) (lf 8117540285406610391122) (lf 1597575)) (node (lf 2885984269) (lf 819740899725983772) (lf 2885984269) (lf 2885984269)) (node (lf 1504245711217672206) (lf 122610311200804) (lf 1504245711217672206) (lf 1504245711217672206)) (node (lf 16712114357) (lf 7748515297854340235284) (lf 16712114357) (lf 16712114357))) (node (node (lf 112709673787525) (lf 1116988376039227438) (lf 112709673787525) (lf 112709673787525)) (node (lf 64325255864341) (lf 8855256909476329340980) (lf 64325255864341) (lf 64325255864341)) (node (lf 1777753) (lf 14967079004) (lf 1777753) (lf 1777753)) (node (lf 1007735) (lf 1098981670956531748) (lf 1007735) (lf 1007735))) (node (node (lf 99516339626117) (lf 981891934036115520) (lf 99516339626117) (lf 99516339626117)) (node (lf 4362575901) (lf 918836584202731578) (lf 4362575901) (lf 4362575901)) (node (lf 1990885) (lf 13288128520) (lf 1990885) (lf 1990885)) (node (lf 3178789) (lf 7969840210036866383914) (lf 3178789) (lf 3178789))) (node (node (lf 6936696433977169445004) (lf 9150368766067990708240) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 127008023109831) (lf 9150666042126304673878) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584194637) (lf 103363488743436) (lf 7584194637) (lf 7584194637)) (node (lf 3277139) (lf 7969876248729490063420) (lf 3277139) (lf 3277139)))) (node (node (node (lf 4630683653) (lf 810737553593761820) (lf 4630683653) (lf 4630683653)) (node (lf 11745452175) (lf 8855301932278463594524) (lf 11745452175) (lf 11745452175)) (node (lf 102158438020455122562727954) (lf 1099000916034355242) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577650871) (lf 9002956945263654748180) (lf 16577650871) (lf 16577650871))) (node (node (lf 5301985295) (lf 1080962877555081268) (lf 5301985295) (lf 5301985295)) (node (lf 31339772796967) (lf 900818887158333492) (lf 31339772796967) (lf 31339772796967)) (node (lf 51133398278219) (lf 846753699786227720) (lf 51133398278219) (lf 51133398278219)) (node (lf 1958111) (lf 15838576676) (lf 1958111) (lf 1958111))) (node (node (lf 14563942549) (lf 927853684363739212) (lf 14563942549) (lf 14563942549)) (node (lf 516143) (lf 8855355995265201438784) (lf 516143) (lf 516143)) (node (lf 7852564549) (lf 81373255860236) (lf 7852564549) (lf 7852564549)) (node (lf 3506479) (lf 9003074050948594499626) (lf 3506479) (lf 3506479))) (node (node (lf 1564833) (lf 7379535378184181071888) (lf 1564833) (lf 1564833)) (node (lf 14564270277) (lf 122604942196748) (lf 14564270277) (lf 14564270277)) (node (lf 16175194319) (lf 115458116829196) (lf 16175194319) (lf 16175194319)) (node (lf 3514795) (lf 7969885260326791331908) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1188959098322862084) (lf 89620667334684) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1466419) (lf 1116978477548601372) (lf 1466419) (lf 1466419)) (node (lf 51133264076869) (lf 134153237332024) (lf 51133264076869) (lf 51133264076869)) (node (lf 2056427) (lf 801734195516096548) (lf 2056427) (lf 2056427))) (node (node (lf 9731956877) (lf 1080971125167358006) (lf 9731956877) (lf 9731956877)) (node (lf 66524816023605) (lf 1116991671688134708) (lf 66524816023605) (lf 66524816023605)) (node (lf 9224371956382669815962) (lf 103358119837704) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3187075) (lf 1062942977795899430) (lf 3187075) (lf 3187075))) (node (node (lf 14698111123) (lf 117660831105108) (lf 14698111123) (lf 14698111123)) (node (lf 581699) (lf 7896125307828606435400) (lf 581699) (lf 581699)) (node (lf 16712081639) (lf 1062926485121433612) (lf 16712081639) (lf 16712081639)) (node (lf 3350935) (lf 129754318340146) (lf 3350935) (lf 3350935))) (node (node (lf 4362346513) (lf 8043699229632225706000) (lf 4362346513) (lf 4362346513)) (node (lf 8634058124478159274122) (lf 860290892853379092) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1974511) (lf 846758097832935444) (lf 1974511) (lf 1974511)) (node (lf 3342709) (lf 8707836088069808390212) (lf 3342709) (lf 3342709)))) (node (node (node (lf 13624500363) (lf 878307492130979886) (lf 13624500363) (lf 13624500363)) (node (lf 1482805) (lf 864786791604420654) (lf 1482805) (lf 1482805)) (node (lf 65426781003847) (lf 1098986074036666436) (lf 65426781003847) (lf 65426781003847)) (node (lf 17248985277) (lf 972875381952888868) (lf 17248985277) (lf 17248985277))) (node (node (lf 7748434236364146507923) (lf 1116999922454822970) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 102816351084699) (lf 981884780365381686) (lf 102816351084699) (lf 102816351084699)) (node (lf 121510666272924) (lf 11945787400) (lf 121510666272924) (lf 121510666272924)) (node (lf 3457297) (lf 15838576678) (lf 3457297) (lf 3457297))) (node (node (lf 85837127663780156267462668) (lf 1117024662070427760) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 918844288368394372) (lf 1080976068271833164) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7315742795) (lf 8117333081340843999244) (lf 7315742795) (lf 7315742795)) (node (lf 3227975) (lf 990902974870536248) (lf 3227975) (lf 3227975))) (node (node (lf 10773348927598900822020) (lf 7895990175650529263644) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 112713566560397) (lf 1062972117538930708) (lf 112713566560397) (lf 112713566560397)) (node (lf 16846315699) (lf 801722101290909716) (lf 16846315699) (lf 16846315699)) (node (lf 107215269134371) (lf 118760812511306) (lf 107215269134371) (lf 107215269134371)))))) (node (node (node (node (node (lf 548869) (lf 878297594512916496) (lf 8707854105766852788298) (lf 548869)) (node (lf 3959808043) (lf 7084360458003596869660) (lf 3959808043) (lf 3959808043)) (node (lf 121509793800333) (lf 105015306240036) (lf 121509793800333) (lf 121509793800333)) (node (lf 66528305913909) (lf 7969795161945964691476) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1140957189) (lf 927837191689322542) (lf 1140957189) (lf 1140957189)) (node (lf 33538661834789) (lf 918829987132964910) (lf 33538661834789) (lf 33538661834789)) (node (lf 119311441748167) (lf 1004418178912763974) (lf 119311441748167) (lf 119311441748167)) (node (lf 16443613373) (lf 111055640920100) (lf 16443613373) (lf 16443613373))) (node (node (lf 46731190509573) (lf 918839888039215168) (lf 46731190509573) (lf 46731190509573)) (node (lf 9224227824150619963546) (lf 9150666024534118629430) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 193520221224992) (lf 120952453529608) (lf 193520221224992) (lf 193520221224992)) (node (lf 3326229) (lf 6936777505910978658346) (lf 3326229) (lf 3326229))) (node (node (lf 103914386186381) (lf 7084252365015470014480) (lf 103914386186381) (lf 103914386186381)) (node (lf 47834058006599) (lf 963883575726997582) (lf 47834058006599) (lf 47834058006599)) (node (lf 16846266603) (lf 97865930522636) (lf 16846266603) (lf 16846266603)) (node (lf 3162443) (lf 15838576696) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1597587) (lf 107212048072720) (lf 9003074072938827055186) (lf 1597587)) (node (lf 4093943821) (lf 7379535384781250838556) (lf 4093943821) (lf 4093943821)) (node (lf 131405532684431) (lf 122609640030246) (lf 131405532684431) (lf 131405532684431)) (node (lf 8121147479) (lf 108861583835156) (lf 8121147479) (lf 8121147479))) (node (node (lf 918813498284261508) (lf 878304193998700596) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 103915996995733) (lf 9150422829054728552500) (lf 103915996995733) (lf 103915996995733)) (node (lf 8120901719) (lf 1062972121699680338) (lf 8120901719) (lf 8120901719)) (node (lf 2105591) (lf 990899676335603748) (lf 2105591) (lf 2105591))) (node (node (lf 5838921751) (lf 1116999922857476160) (lf 5838921751) (lf 5838921751)) (node (lf 103916399665309) (lf 7527172407557188288576) (lf 103916399665309) (lf 103916399665309)) (node (lf 1892547) (lf 15838576648) (lf 1892547) (lf 1892547)) (node (lf 3326245) (lf 8707746001783609655338) (lf 3326245) (lf 3326245))) (node (node (lf 8117414157133615890572) (lf 7527082309176361648144) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 8486466154191170060422) (lf 107764957872136) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175177933) (lf 107761535320076) (lf 16175177933) (lf 16175177933)) (node (lf 3473751) (lf 115461338054716) (lf 3473751) (lf 3473751)))) (node (node (node (lf 107762072780933) (lf 878304192388087836) (lf 107762072780933) (lf 107762072780933)) (node (lf 1581231) (lf 9150485866255372320796) (lf 1581231) (lf 1581231)) (node (lf 8929206034056095482002) (lf 1004410480989077554) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 113643749955258445950812216) (lf 9003074038853966594068) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 11745222795) (lf 864791194952532022) (lf 11745222795) (lf 11745222795)) (node (lf 65424633159703) (lf 918833285667848244) (lf 65424633159703) (lf 65424633159703)) (node (lf 12765696388745191374874) (lf 81366276538376) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 1056889) (lf 1098993765584617508) (lf 1056889) (lf 1056889))) (node (node (lf 14496825494) (lf 981896882039767116) (lf 14496825494) (lf 14496825494)) (node (lf 1581121) (lf 8855365002464456196160) (lf 1581121) (lf 1581121)) (node (lf 1876165) (lf 76968364376076) (lf 1876165) (lf 1876165)) (node (lf 3424567) (lf 1098976173398360114) (lf 3424567) (lf 3424567))) (node (node (lf 1826971) (lf 7600923328666862616592) (lf 1826971) (lf 1826971)) (node (lf 99740291233316286277107722) (lf 945860934504169484) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040714415) (lf 7969939272735994298380) (lf 16040714415) (lf 16040714415)) (node (lf 3285391) (lf 8707773037675025088580) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1138699) (lf 981891931620196380) (lf 1138699) (lf 1138699)) (node (lf 92487031301390908245950482) (lf 9150666010240467468316) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327403610133) (lf 12819333180) (lf 64327403610133) (lf 64327403610133)) (node (lf 16846250203) (lf 11408850980) (lf 16846250203) (lf 16846250203))) (node (node (lf 5570207763) (lf 918841538850160698) (lf 5570207763) (lf 5570207763)) (node (lf 33539064487979) (lf 7379562420672666271798) (lf 33539064487979) (lf 33539064487979)) (node (lf 51133398294605) (lf 129749620129800) (lf 51133398294605) (lf 51133398294605)) (node (lf 3293443) (lf 134148203675686) (lf 3293443) (lf 3293443))) (node (node (lf 1286173) (lf 136350381572180) (lf 1286173) (lf 1286173)) (node (lf 1663171) (lf 963880277192114248) (lf 1663171) (lf 1663171)) (node (lf 16712081637) (lf 882782497342275596) (lf 16712081637) (lf 16712081637)) (node (lf 3506497) (lf 1062952873400696888) (lf 3506497) (lf 3506497))) (node (node (lf 12953329821) (lf 1116971880478834704) (lf 12953329821) (lf 12953329821)) (node (lf 59929625469003) (lf 1004411578487455764) (lf 59929625469003) (lf 59929625469003)) (node (lf 7852679251) (lf 972858889278357524) (lf 7852679251) (lf 7852679251)) (node (lf 3539321) (lf 8707773038774536716358) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1138821) (lf 878301992559493136) (lf 134154512400466) (lf 1138821)) (node (lf 129204361715851) (lf 810733700471226396) (lf 129204361715851) (lf 129204361715851)) (node (lf 990904631520952460) (lf 122608163455012) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 112434528969722038816768052) (lf 9932570644) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 5167521805) (lf 107214061338670) (lf 5167521805) (lf 5167521805)) (node (lf 64324987412517) (lf 1116988373153251374) (lf 64324987412517) (lf 64324987412517)) (node (lf 119311441649815) (lf 1004418179181199434) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153058959936815292) (lf 129749620293668) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 10182981059645553156100) (lf 927848738507571264) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 4362575931) (lf 864793388674187322) (lf 4362575931) (lf 4362575931)) (node (lf 942181) (lf 891820483057057800) (lf 942181) (lf 942181)) (node (lf 3473693) (lf 846770192461004842) (lf 3473693) (lf 3473693))) (node (node (lf 103914654638229) (lf 8855139796094808195088) (lf 103914654638229) (lf 103914654638229)) (node (lf 98531217821732469624815622) (lf 981902372551442516) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040943787) (lf 846753699786588172) (lf 16040943787) (lf 16040943787)) (node (lf 3391821) (lf 1098993765584617528) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1409359877) (lf 981891930814890000) (lf 1409359877) (lf 1409359877)) (node (lf 1351112876378849292) (lf 9150422815860589019164) (lf 1351112876378849292) (lf 1351112876378849292)) (node (lf 1071978770998018190) (lf 882810541734133802) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16712130791) (lf 115458653700116) (lf 16712130791) (lf 16712130791))) (node (node (lf 1171471) (lf 918841538447507508) (lf 1171471) (lf 1171471)) (node (lf 103366241173652) (lf 864790090139303988) (lf 103366241173652) (lf 103366241173652)) (node (lf 8120901705) (lf 1099000919121363032) (lf 8120901705) (lf 8120901705)) (node (lf 2056439) (lf 1062958370958917668) (lf 2056439) (lf 2056439))) (node (node (lf 1761431) (lf 109962102210632) (lf 1761431) (lf 1761431)) (node (lf 12953559221) (lf 8043681241621995257920) (lf 12953559221) (lf 12953559221)) (node (lf 1925283) (lf 1062968266563715080) (lf 1925283) (lf 1925283)) (node (lf 3326247) (lf 118758665027626) (lf 3326247) (lf 3326247))) (node (node (lf 221207) (lf 8855247882485865283600) (lf 221207) (lf 221207)) (node (lf 40136939708425) (lf 134153237331976) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584211051) (lf 8707745985290935238668) (lf 7584211051) (lf 7584211051)) (node (lf 3178845) (lf 134153036005436) (lf 3178845) (lf 3178845)))) (node (node (node (lf 2617319431) (lf 878307490923020316) (lf 2617319431) (lf 2617319431)) (node (lf 16174817455) (lf 8043699236229295472668) (lf 16174817455) (lf 16174817455)) (node (lf 48933972369429) (lf 1098983324385181746) (lf 48933972369429) (lf 48933972369429)) (node (lf 17249018101) (lf 103358119854116) (lf 17249018101) (lf 17249018101))) (node (node (lf 13892968591) (lf 927848737836482614) (lf 13892968591) (lf 13892968591)) (node (lf 104465887019158) (lf 9150503893848021368884) (lf 104465887019158) (lf 104465887019158)) (node (lf 138003542139083) (lf 9932275720) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056833) (lf 1062970465587003428) (lf 1056833) (lf 1056833))) (node (node (lf 6107144219) (lf 963883583041880142) (lf 6107144219) (lf 6107144219)) (node (lf 11806492703664705601568) (lf 1080969471202066496) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1892455) (lf 846753699786424332) (lf 1892455) (lf 1892455)) (node (lf 3277113) (lf 8707746006181656166450) (lf 3277113) (lf 3277113))) (node (node (lf 1564815) (lf 8855301925681393827856) (lf 1564815) (lf 1564815)) (node (lf 113813212455051) (lf 122605478903828) (lf 113813212455051) (lf 113813212455051)) (node (lf 1657395039200723052) (lf 8707836057283482812428) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3457393) (lf 129755526299716) (lf 3457393) (lf 3457393)))) (node (node (node (lf 10403029131) (lf 810743601377476654) (lf 10403029131) (lf 10403029131)) (node (lf 133602810945683) (lf 9150395804158429397038) (lf 133602810945683) (lf 133602810945683)) (node (lf 64327135043605) (lf 14966882372) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846332125) (lf 1062942977795899428) (lf 16846332125) (lf 16846332125))) (node (node (lf 12013707411) (lf 107214866645050) (lf 12013707411) (lf 12013707411)) (node (lf 94902964506261946789871642) (lf 8855301946572114755638) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 6241820701) (lf 846770192460890120) (lf 6241820701) (lf 6241820701)) (node (lf 3383707) (lf 945863679390810150) (lf 3383707) (lf 3383707))) (node (node (lf 51129237020685) (lf 1117010366271782998) (lf 51129237020685) (lf 51129237020685)) (node (lf 97926681115943860034904130) (lf 9150548940839411433544) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1876169) (lf 6567806579146423091212) (lf 1876169) (lf 1876169)) (node (lf 3195205) (lf 945863679390810168) (lf 3195205) (lf 3195205))) (node (node (lf 1335331) (lf 6641611578635998052380) (lf 1335331) (lf 1335331)) (node (lf 51132458639373) (lf 14966489108) (lf 51132458639373) (lf 51132458639373)) (node (lf 16577896691) (lf 801722100888158228) (lf 16577896691) (lf 16577896691)) (node (lf 3359103) (lf 129755660517446) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1138823) (lf 878307490117713936) (lf 129757136912476) (lf 1138823)) (node (lf 1053944578863022218) (lf 7084369465202851627036) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1062970472097415308) (lf 1826852) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 136905641320629) (lf 7969840197942238478356) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 112709673787531) (lf 981891932828155950) (lf 112709673787531) (lf 112709673787531)) (node (lf 64325524332597) (lf 7379517383576880857140) (lf 64325524332597) (lf 64325524332597)) (node (lf 9076798002144061571222) (lf 14094426194) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1153055660864929980) (lf 972880879511109668) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 10537312389) (lf 963875884313002048) (lf 10537312389) (lf 10537312389)) (node (lf 4094124061) (lf 9150449853951027707962) (lf 4094124061) (lf 4094124061)) (node (lf 106994141370981130044981282) (lf 990899676335603720) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3473695) (lf 1098971775351849002) (lf 3473695) (lf 3473695))) (node (node (lf 121506572181645) (lf 7084333429808762830864) (lf 121506572181645) (lf 121506572181645)) (node (lf 113812943986823) (lf 1117012562409111636) (lf 113812943986823) (lf 113812943986823)) (node (lf 9224444023324234301610) (lf 1098955282677432332) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3457359) (lf 1099008059235991608) (lf 3457359) (lf 3457359)))) (node (node (node (lf 2483134469) (lf 1116999919636250640) (lf 2483134469) (lf 2483134469)) (node (lf 1433647) (lf 864776895999770652) (lf 1433647) (lf 1433647)) (node (lf 47834460741651) (lf 1062954526829281322) (lf 47834460741651) (lf 47834460741651)) (node (lf 16577880247) (lf 134150351650836) (lf 16577880247) (lf 16577880247))) (node (node (lf 5301739535) (lf 963877534721294388) (lf 5301739535) (lf 5301739535)) (node (lf 1098981675319574676) (lf 9150449850652492824628) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 16711885001) (lf 666609712007053320) (lf 16711885001) (lf 16711885001)) (node (lf 2023663) (lf 14093533220) (lf 2023663) (lf 2023663))) (node (node (lf 14429642887) (lf 1080973872671359048) (lf 14429642887) (lf 14429642887)) (node (lf 532543) (lf 918839882737614912) (lf 532543) (lf 532543)) (node (lf 7852630117) (lf 666609713080860684) (lf 7852630117) (lf 7852630117)) (node (lf 3457325) (lf 8707809052178392956970) (lf 3457325) (lf 3457325))) (node (node (lf 1319067) (lf 819734302656217104) (lf 1319067) (lf 1319067)) (node (lf 119310502125765) (lf 1004396184787566604) (lf 119310502125765) (lf 119310502125765)) (node (lf 7449731119) (lf 111060070252556) (lf 7449731119) (lf 7449731119)) (node (lf 3440993) (lf 8707854098070271393852) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13355901063) (lf 918841536836894748) (lf 13355901063) (lf 13355901063)) (node (lf 1974417) (lf 963856087936303132) (lf 1974417) (lf 1974417)) (node (lf 64327135158341) (lf 1564728) (lf 64327135158341) (lf 64327135158341)) (node (lf 8255332443) (lf 118753161691172) (lf 8255332443) (lf 8255332443))) (node (node (lf 1224996691971784716) (lf 963877534855512118) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 35737953558581) (lf 963869282075836468) (lf 35737953558581) (lf 35737953558581)) (node (lf 8191345281055680184474) (lf 93461307228168) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 17249018097) (lf 93462246801446) (lf 17249018097) (lf 17249018097))) (node (node (lf 10537361547) (lf 1080977173353726030) (lf 10537361547) (lf 10537361547)) (node (lf 1153027620231151776) (lf 8855419045659984740416) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1892551) (lf 945832893064970252) (lf 1892551) (lf 1892551)) (node (lf 3440955) (lf 9002902918560800620594) (lf 3440955) (lf 3440955))) (node (node (lf 2214830097) (lf 8855337954478412857360) (lf 2214830097) (lf 2214830097)) (node (lf 8043708269824413548682) (lf 1004400583371014164) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 202318730371180) (lf 765693303332306964) (lf 202318730371180) (lf 202318730371180)) (node (lf 3178869) (lf 8707809066472044118084) (lf 3178869) (lf 3178869)))) (node (node (node (lf 13624270987) (lf 837765199141748782) (lf 13624270987) (lf 13624270987)) (node (lf 8929043885775664726162) (lf 8855274920576303972398) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 48934106587207) (lf 990899682979577924) (lf 48934106587207) (lf 48934106587207)) (node (lf 16846135485) (lf 882803388063301668) (lf 16846135485) (lf 16846135485))) (node (node (lf 12013756563) (lf 1080966176089964602) (lf 12013756563) (lf 12013756563)) (node (lf 103916399648923) (lf 9150485880549023481910) (lf 103916399648923) (lf 103916399648923)) (node (lf 121510733389981) (lf 1062942977795899400) (lf 121510733389981) (lf 121510733389981)) (node (lf 3326217) (lf 1062958370958917670) (lf 3326217) (lf 3326217))) (node (node (lf 85837127537679366701088780) (lf 1117012565295038554) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 97926681115943859833552900) (lf 8043708269816829296716) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 2040009) (lf 7305676342096147333132) (lf 2040009) (lf 2040009)) (node (lf 3342661) (lf 1098986069003108408) (lf 3342661) (lf 3342661))) (node (node (lf 417827) (lf 7379481341585722294300) (lf 417827) (lf 417827)) (node (lf 12249124504285601103884) (lf 1004421474092253204) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16577880275) (lf 6567806583544469602324) (lf 16577880275) (lf 16577880275)) (node (lf 3539327) (lf 8707854103567829532742) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1204363) (lf 918841536031588368) (lf 8707836095766389784658) (lf 1204363)) (node (lf 7315218469) (lf 8043600157037493141532) (lf 7315218469) (lf 7315218469)) (node (lf 1504262753983479822) (lf 129755190755364) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 136905641205941) (lf 7969876226739257507860) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 112710479126669) (lf 1116999921649516590) (lf 112710479126669) (lf 112710479126669)) (node (lf 33538661720085) (lf 7084387492795500675124) (lf 33538661720085) (lf 33538661720085)) (node (lf 5973401685) (lf 15839518828) (lf 5973401685) (lf 5973401685)) (node (lf 1007727) (lf 891820483057057828) (lf 1007727) (lf 1007727))) (node (node (lf 810733704834072708) (lf 1080969474624847936) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4094074909) (lf 981886979388637242) (lf 4094074909) (lf 4094074909)) (node (lf 1876163) (lf 13556596744) (lf 1876163) (lf 1876163)) (node (lf 3195173) (lf 8117414162626811232298) (lf 3195173) (lf 3195173))) (node (node (lf 8117288054694580748428) (lf 6715425569931664982032) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 118211393151111) (lf 9150666044325327929434) (lf 118211393151111) (lf 118211393151111)) (node (lf 13429734148749317144652) (lf 7969840193544191967244) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3424597) (lf 8707746011679214305340) (lf 3424597) (lf 3424597)))) (node (node (node (lf 4630814725) (lf 878300893853155356) (lf 4630814725) (lf 4630814725)) (node (lf 16040452267) (lf 9150449837458353291292) (lf 16040452267) (lf 16040452267)) (node (lf 1089990970954113218) (lf 105015306289202) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 9150697582724241866934) (lf 8117540251321749930004) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 9731956875) (lf 1080971125033140276) (lf 9731956875) (lf 9731956875)) (node (lf 31339772796951) (lf 7896107282434980642868) (lf 31339772796951) (lf 31339772796951)) (node (lf 67626206978123) (lf 882782497342062600) (lf 67626206978123) (lf 67626206978123)) (node (lf 1958079) (lf 16375513124) (lf 1958079) (lf 1958079))) (node (node (lf 10738647188) (lf 927853686511222860) (lf 10738647188) (lf 10738647188)) (node (lf 1581247) (lf 9150503900445091135552) (lf 1581247) (lf 1581247)) (node (lf 7852564517) (lf 7748299120674179547148) (lf 7852564517) (lf 7852564517)) (node (lf 3162419) (lf 846774590507515954) (lf 3162419) (lf 3162419))) (node (node (lf 1826977) (lf 8855274904083629555728) (lf 1826977) (lf 1826977)) (node (lf 118760746303684) (lf 882810539720867852) (lf 118760746303684) (lf 118760746303684)) (node (lf 16040943823) (lf 118756651761676) (lf 16040943823) (lf 16040943823)) (node (lf 3539297) (lf 8707755023276515573828) (lf 3539297) (lf 3539297)))) (node (node (node (lf 9740205138888510980100) (lf 107212853379100) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 32439284441139) (lf 8043744272225569259548) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327672078421) (lf 134155384815672) (lf 64327672078421) (lf 64327672078421)) (node (lf 2056411) (lf 93462246801444) (lf 2056411) (lf 2056411))) (node (node (lf 10805715085) (lf 864793393975787578) (lf 10805715085) (lf 10805715085)) (node (lf 1405158271937331252) (lf 8855401024664405458996) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1810525) (lf 107756703219720) (lf 1810525) (lf 1810525)) (node (lf 3195139) (lf 97860293378086) (lf 3195139) (lf 3195139))) (node (node (lf 12550627467) (lf 119857706909780) (lf 12550627467) (lf 12550627467)) (node (lf 614467) (lf 8043699260418551283784) (lf 614467) (lf 614467)) (node (lf 16175128777) (lf 1098955282677268492) (lf 16175128777) (lf 16175128777)) (node (lf 3375425) (lf 134152364916786) (lf 3375425) (lf 3375425))) (node (node (lf 270353) (lf 9150503874056812068880) (lf 270353) (lf 270353)) (node (lf 1679437) (lf 1004406080929234964) (lf 1679437) (lf 1679437)) (node (lf 17248952557) (lf 882786895388770324) (lf 17248952557) (lf 17248952557)) (node (lf 3252619) (lf 9002983993249698086980) (lf 3252619) (lf 3252619)))) (node (node (node (lf 7453250302387237781643) (lf 900815593925050414) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 33538930286643) (lf 8855301942174068244526) (lf 33538930286643) (lf 33538930286643)) (node (lf 47834326425623) (lf 1099000917779185732) (lf 47834326425623) (lf 47834326425623)) (node (lf 17248919773) (lf 1062947375842476068) (lf 17248919773) (lf 17248919773))) (node (node (lf 1220629) (lf 900825483422728227) (lf 1220629) (lf 1220629)) (node (lf 138001260109995) (lf 1080963973643927606) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827035) (lf 1062947375842476040) (lf 1827035) (lf 1827035)) (node (lf 3490065) (lf 16375513126) (lf 3490065) (lf 3490065))) (node (node (lf 85837127663781805736230924) (lf 6420169578360718196752) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8412634141899923931268) (lf 1117004865827668044) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315742763) (lf 8707628891700623392780) (lf 7315742763) (lf 7315742763)) (node (lf 3260743) (lf 1062960569982206008) (lf 3260743) (lf 3260743))) (node (node (lf 10846928735012479320070) (lf 8855220867485170778140) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 130306960629963) (lf 1098983322371915796) (lf 130306960629963) (lf 130306960629963)) (node (lf 16309182643) (lf 6936777493816350752788) (lf 16309182643) (lf 16309182643)) (node (lf 13086916643) (lf 120959835799626) (lf 13086916643) (lf 13086916643)))))))
set_option maxRecDepth 524288 in
private def p32257 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x387a777ce3908de3f4a6f9c65f09f21a42221c369088537c66f88df308de3bba6f8c45b08ae37c28a5c31d229313bc8964399825e0e628a3c45b1fa945163639141086a1ea43d587f10fda1ecc3d190ed0356120a8a1c6c7095a13bc899871383b61efc0bc876b0e2544b60f0912ca283054c32c8435098d44fe0f4813ea27b198418150a9811642a40bb4de99bd23a8c6ef84551d4d16ee28084b88b7316ec2dc8534a2770d0c09682cea273076c27791378d8e43b432291358f6e1f8e3f287e2a267076c2778508a26338947ef844f1fb13c067228fe308b24092779c6a70d5e1a32383c35b007a042c3838374888717fc2214a2f962e28fc1878a2e8733140431c8399093137d66fa8f0108b23bca221c0fb088544be27784ed14a544b6367850921260d3a895c14f086a1312894c927062223f2893c3670b2a14d2892c04120cd0e0e0218382860b0d041825123836e070409f5121837e073409f511fa22e44760f181c10341446e0788444983b307422884491d493076760845d1d45306e60e8c190892306a88cc4ff0a0210fa133c1f704cd445e0f1813e962f0c5c18e8b16a22b2974591831116a1444e1b480f10885444633083049bd344446f284511bd1444623584591d85443e36a8356a21b0da422146f58f621bd2885c1e9028d44261b283bb0aae0e92831c33f03d60cbc1ab4739a0c61ce2883c0b5047544160f2832b09f64402183c341060d440e1a08661060d44060ac81a2a1ff165403e82169b7717142e0853486e30d6c1b84db993a6022c5204da59b4a36e46d683e31ba536e66d28db907c236ba6dcc3e71b4b36ec6dc83ed1b4943f60978496a1f70d042f885f5061143e61f483e51fc143de0db81c1028143d61a085f10bea0c0a879c53906ed1dd63d88774a1e306dc0e081468e071c0c08547058f621c12699c5e30bba1b02383c7770eba1c1a68bcd2b1a66115c68b470b862207640a983390f661ed43f887ed0ea61c2c845817904ba03fc15950ef821205e2876c4ad0a1143ae36a8692a1d31b2c2da90e78f7243963e887cf0ba9438e2da833d016a08e2870c6cb0a15437e05686d10d8143761b285030a020ea239fc7e90e7d436e0f490d9818a038286bc1491f9e14f480d41498a6e14e47e84145828a06e40a450d581f6111a164c33b0591434e019837300bf017c3b7c6f30edd424619b9090a1a300cc1b950cf9f960fc46df50cd80e60f5a865c15b02ae0f5a864c75f218f1fc439c50c5837a073c07050c38a1605dc860c7b5217f1fb438550bd83d642ee0978146a1731b2c2d98421216f175485ad0630f2102b632e865b0a6902a6054800f015942ce03983d8a16342bc7e790a31f8142be85783e507c6370a857d00107e236da856cd112157349c1f18d1ea15306c406b50a78cbe13e434950a5829e1322851c3eb07c6369a216c503019e10b2850c07307b5427e6888d2707e2330284ed09d1f9e0fbc6e1509d87da0fcc6d3509b9b82405c1f88fcca133150c2c485aaa12f078484890958a16424e3b387bb8f7a1eea848c1e106a1423e020805b0051423609681eb028d422e32c815305e142261a086690b721b02843c4ff068219ac36041a78bfe03ec13b41a5834a06dc0d3438f8aa2014c1c7406180c2421638f86f38fd61bca841c041032a047a840c05100c541fe369868ca0fb1b743b6507b88da184283cc1e3028541de0518181031a074a3b8c7710f8b1f7c3e2507585421842372c6e50fb21842839c63d02720b4a1c0c023001e0e02838c53d007a11bc1bb4383880e0e0a2efc5df0bb21b02837c5fd0cd609e2836c1db036a142438a87f10f651c0e39187c70e0541ae325864f0d8141a632f84d8a0cf01c4051505f8c9a194c36040ed86ce165403e83d881d70d8c1de8380800b0014001906680b703b407581d2800302d402d80b7000110b62e3842ca0bb140c2e384308d2f088c736437d86c60df2000d05f006239542a383630056000482e46958d2a1a9434b504183f60aac82050678bd2099a397c12d027d1bae281842c800f1bac3974001800e0014000855104020e3439687818f621e02832c6a30baa1fbc831c7f10f911e1e3f487868ef30d8c1c146dd8dba1de282dc36320b51cc63f487308f13007c08f46e18dc21e223cec12f03a51dee372879c8dc31b843bd506186c60e0282fc03300623a82395c7eb0e55417675683b90701416e2a68382a0b300c40168d54a0af03bc08f47298fd21ca282ac7290fd21d2a829c0f1023d414606d904f8f721bf63e886fca09b04cc09b8028a09704d40988028a09304ac0948028a08f197c0ad84d8a08b02d406c46ef89fe0f2c216434f866e0d3a376c5b50d9602d40ef850b0f661ee437786ed0f521bf43e784c901ae0fac2e9504386262c3a4f0c9e7094e2782820c0ef0bea09da81fc1b90382068a81ec1e3025a051a7ccc3f11f3140e60dd81c3034540de23484511f1d3da681b90391ed140d681a903d04fe0a4c73d503d9e920a0474a5039a0723a741408f4aa06f40dc14b827f05263a0281dc435128940e6142829b1ce93da67b49037a06e0a2c1508e72a06f3a441438f469ed33a0c79f828f1ed140d67a18e89050e3d92819c4ad093e2e6a818c041023d40be225845d1c7532de01a8cb7005a00c469b4cb7806a331c01b8cb6806b00bc01a803b1971) (ReplayFast.packedGroup 6 0x2b0e8ea8ab70d9e077c185917f0ece1eec28690a9228a2b0a8efc20705e5475612a90a8a30346243b287cf0ba142a6854830b06622adc0f0917923aa460456751d595c60c2c8548331156e07848bc84df0d9647548eecad523b2476e5708add89c22b728ecc65f23af056c8ca51d5a312474e3b287cf227147460f2809f21b1469e0f09178a2c7458c2e95175848e29ba854ca150616076c8548ae304aa095c1258ab7136229bc04586cf235d2b0e2ba8ac2a1531b2c50a81db061645d456790a913620924129833514de2adc33085b5231a45e43b384df09ca1d7457091a702c62b5426d80bd239b0f0420f50a9942a1b2c8ba8acf03b60c2c8e684df09ca2b8432f91d1156e022c85451d1942a091c1928a6f154e473e04591bea39b28548e5c30b22f94726021837ca3571b348d551c7838641a2854c335235a469c85451c583e2470e3938776a383413c28651bf816a081c06b90e3237b431c37c51bb839204fa8dcc659078613228dbd04b05a946d605e8420a36719ac26e517d83b6022c8af917d0f7206c437e80d6a36312941c3862b024e12128bbc5b322ed46be05a91ad869e461406b51aba31a46a68b285d2a34f0f2c0b184daa34b08ac6bc51a382a619641794d7b9af608ac79c51a1822200a28cfc12d05a946762a5837aa337056c26d51998b66107a8cbc1c301c145c68b89178a32b0f2c26d517d83b645f28c9c3cb085946463e985d4a31f0f2c2ebc1630cd6136a2e8c5d70d3617428c6c1d92311462e0f09182a2eb0c2c0ed84f10a1645e43da8ab7217e45d28c4c6cd069d461e1038208a30b1bfc3b35183a2f246062768adca2ff1b3c1a7517da2be45ee860817aa2f31b3c84a834ea2ef02dc20f5175864a2a9c0499173829a05ea8b8c4ef15b945be03980aaa2db05ec860850aa2d7197c26d51698b660e1c21051678d320d3a8b2c7690fa9458e89b850ca28b12ac56e51398b66175289bc7bb0fa544c63c886f8a20f052c0e950f98b6e08ea83dd07b0ba943ce37e870ea1db16cc2e650d38f6e1e9424150d18392051a861d04f01b142a605b8ad4a13b1c643d95051a0a2457a84dc1b50e35425e06b85d320f71c043ea50778b7a10ba83ac39309311d6e3ad87bea08b03ec2ff827884631cd411847f7801a006408f47f583ae42a23f9c04120ed1c2e272870a8ddb138c37647f18c4e45123f7c4ad226d1fb60ed90c28fd70d6c86947e9895a44e23f2ceef22611f7e36390ec8fb314dc83d47d18a7e41d23dec337212d1ec684e909a8f330fac87c476b867a441a1e4c35b21e50d461ad90d084730cdc1a84209867a08e20fac1f504110f161af83c885970774822420383e6080a100c1f3040107fe0f981fe84770cf411d426586be0f120fec33b059507c60f881fc83ef07dc132434d866e0d321a5c33706950d2619b834886e70d6c1b9436f86b60dba1bbc35b06ed10ee1b0843a871b0d741c6439186ba0e4238ac76b0e291da63b587688eb71dac3ad47498ed61d22380c76b0e0106d63de81b48e231ef4388475d8f7a1e6237fc7bd0dfd002e3ae800a8e4f1d7439346f78eba1bda373c7b10dcd1f3e3e887ce8f2f1f443cb47378fa21cda3cfc7e50f3d1e963f287a48f0b1f943c247ab8fda1eaa3c7c7ed0f1d1d563f687548e6b1fb439a47198fe21c62374c7f10dd11ea63f887a88f431fc43d047918fe21e423a9c7f10ea51d163f887448f8f1f1c3ec474f8f8e1d3a3c5c7df0f151d363f5874c8a2f1fa428b46db8fd21b6a351c7f70d451f063f986a28e371fd435147198fde1a8a28bc7c10a2d06d638c81b48e2f1c5c0da47158e3606d2374c7150369002e374800a8dcf1b9c00546e38dc6002a36fc6df00151b6e36d800aa2c301143bc42ef86720bba178c33905e10bce19c82f2878f0d7c1e3443d86c210f2817c465205d45660fc9158a29f07848a7513d868244f2834c4ff20d1443e19f910e87070d8c1c150fd8a0243f2893c1f9224d44461a09110a20b027c882511b86d2446a8afc1df21c142463679090a1970d9c86550cd86ce433286ac5ff21a942861b390a0a0e30d6c838506f83f641ba845c339211542ce1b390b2871f0d741c7515d8a8e03aa823c4f9208d09161a282448863140c218421183f2084210ac1f90429084e0fc821286ff0d8c1bf44d589fe13521bdc36306f50f761b383dc87af0d9c1eb43d586ce0f52215c503085510a62818428885f140c21742d186860b4216ac34305a910fe1b4843e86130d04184430386820c0a180c3410601085e0fc821684e707ec139427783f609da223c369088d11061b48440874f0d941d3449b8a02126a24cc5010931125e2808496859f0d0c16742d386860b4a13dc1fb04f509d60fd827484f307ec13c421983f208621d4c36507510e961b283a487430d941d043a386ca0e8a1ecc36707b10f6e1b383da888b0da422244938a02124a24ac50109290d5e19f835689bb13fc26e44d989fe136226bc4ff09ad136e27f84da873312cc1cc511986d2446287fc1f921fd069e0fd81a6a0e70d0c839505b808a416a3a3c7e50e8d456e1ba8df58eea1f6a6f8cdf11be9456611e80750429455e38287daa2ab07ec330865b04f5454e06580c700510dd61ad8374a2a30d0c319812d05a5453e36785089ddf3bbc226846708c638728a6c31122913bbe777845b08ae)) (q (ReplayFast.packedGroup 6 0x4a6e0cb9030a53301c410852978a9610141bd5293839606f494983bd028d4a5601d9286a527151c0e581bd25014a461a2833f04b54a3e2439112a51b121c1dd928b8aae0e9a21dc5ed01d210ea944c1cb037a051a943c70303e14a163e38722a50717a43075281a0c2011409f527f8be6446a869c46b08b2434c8a7527da09e498293dc5b50ba549e636691ad83ba46b28fac5fd23e909be7078f89054a3a2207ec26f01fa17cc15a52778c4e12a432252758b6a17528fbc0bd23ed49ce0978140a423077c05b92110a191e9e04f81e503451a6e05b87a70f421e5c3d984210d364982938c0310a7e0a6c937c06324db42140f84371809e00cc031876f06e149ae0b1866b09b149a605f80c10051499e27183c31ffd49963679260a4c7077c90f526183be14323e0c7550f81497e2a08374a4bb494c014508f80e207e4847525b83b6053c272917ba2f6142292cd0ff03f2137403c815d042e14b401452578272126a92ac6270c8d3f166d287991f8a0fc4803525381f203d40e95101834644040ab8216a4a30d040ac81d2a49f0564183524d83c642ea537c2150b7e29ba8bfc1e10ebe45fa6fac5c7019e10ba304cdf50c11492e1879249840e468a923c42d019e171c922d0ff0489490e13e91e71ed149060f082f3840e0c3c32c815322fe0bcc3aa8760a47f01c491c523d84b648ee0f38331221d48e62c582148e6716d4187820704661ccc39b90c70eca08240d69188a193432410452038656480a91bc1e122fd48d61478f16a3b313d48ec523382b244424ddc2d7137548c62fa8622a45f053c27490eea45b070c8ac830695c7196457152078e32481a90bd04f01ad1b8e36581df242d10f6371877b08791c5e38b80d6a43348640ae8272a457013c1015219834e486413a52278b26085a837c27920de17fc26c52198bfa1362908c41f241f1e5c3dc51ff84be422a3a4c1270e9147f63e985d2a3cf03bc13951e1827212628edc12f09311d2619c862b04be0b243a486a2a32b0da41b384d695c7081c8718ae305e5460e1e9816109b542d6045909695c71d5439d4ae18082028a56ac12f20e92b3e12e82d29587053c2634ab78386136a553c31d244129be2ca86ea942b156c1d349b18cbe4652461c397085523064d88ae3142a26c485a809f159e037404d809514de2adc0f28ac3118623042ce8ad523060c3c553834102b2444488191db09c62b8427f9047241e074a8edd0170b16462e1248214a30726c450a90b5013e2b3c537918b156d2b564d88a15216a027c567859d14de2adc36781e101ba020426f84f90a162b843da87b90f1e1f3c1fa85d307820f0c2d686eb15a942d64d890b515c7095c57150b5942a1b2c4d881e51586038486c80af20722b5427d84f9159e2b842ce90b495bb086c6aa4a15942a26c456e831d242145c628d852b0c452b7650a81db14de45c455b4a6f84a626c64d891e103be489c55b8add159e29bc0ad815915c22a9c271830f22f129be56e91e1244e2adc53791db1586460c1878aa70cc20c1c03880a70082078c0d051dd8f4a1eda8c1c9b103be489c55b8add23062b3a56ed227156e47848ee830f154e19848fe8ae302b247fc9138ab70d9e476c04089b103be48ac90c922b23ce2b845378add202d48ae8f38ae123ba29bc1148add1d75479e9138ab723ba0c3c553866114de476c04089b123c2077c8ec84db15aa0f042d980b723ce107a8eed1e1244e2adc3678a6f23b602044d881df22f246b405b91dca3ff47849138ab70d9e29bc8ed80811362077c8ff825aa43b087c78d520584523aea8bace6704523cca537d1db010226c48f084df14de48148ba8ab6a3b747840f18ac323c2489c55b8a6f23b64872537d1e10d9e26c40ef8ac309be13ec27c91790a162b3c18787b9011e2a9c37e920502b2198418380d714de083410580b707b610b456a5227958647840f3910ea43b37047d582271d7547864d88ac3142a075c045921d15c61b4c9138ab7063a367405485a723c148a62a28622a3c347848bc5227a44e48764d88a1501162b0c2e59229156e096c18e86cd1b3a48740545229848e1b544d88a150116075c5618a6f016a46fc06b8aa70df2431c8718205220606dc1ab522784aa2b8a912d04f23c9488e3d587b4a4430d3c0bd87110ecd48764d881d7235a45e405b84e5243a2b5290fc0b701ad48768c98ae0a437470c1ba5219880610b456a92178b6602dc84b5215825e126a909c5f90c7d48461298ab68e731ce42e9520fa096069a906c15502ae00a26f9cdf30342482e2f99112a16b16cc1e190b48e2f1bf438b50b58ba642d420f52098f561e4a903c7c90ba548160ef8ac3016a035c37c86fd218e1ee4285869b041208141038aa72407056488151db8346056c8ed51ef8b6a02d43d987b9218e1bf43e790e323de035a376c1530cb21bb2900c6a70d5e1a4a8ffc6d3158629bc8d7830f154e056433091030d2601c42d08214a3fb1b4c56184fb0b4e1a4a8fdc6350d8147e61e191f78b6e107a8fac5f90d8147ce2db8208a3e3079c88051ef844a174a8f6c7670f7614328f5c669060d47a605a85b5212d479e89880d6a3cb02d406b51e38d6e09128f0cac309be1394349865f15c1475683481a7222142a62c58212958742a412b8ac28f3b14043ce51a183ba023c8d64ac3958626c28a2c1172341) (ReplayFast.packedGroup 6 0x140427f84412232006429290dca63b44d432446e58dca1dca98dc4050a96458298cc4ff0a064c5e03e859507b94c562fa8278a627005c051531189fe140c1eb83d5001e146c3bc530f8a0213fc86a530d85ea0cd2985c3ef06ed47ce05e91f2a6131acc35591610332416c2a5868ea60f076c873850aa19302f42db90c8a60b1b342d981dd25f608e2981c6cb21ce457a97fc6590f8247fa97ec04f0fd54bee8728764a5f31bdc84052f781e2111a979c50109fe4b3a975c5f322314b3e0788440a1ab0da486a52bf854a07c295ec4ff0a064ab62c483d4a4af19ac0b183068fb714f43eb87db0e7e1dd40028374a44344d432351c5865244428cbd253221932fe0db91969967014c1004cb1843a33da654cca9051e0a446634ca999920a9466c45eb8bd617b41784c978aae0e92636c52b042d316617a90fe989f14fc97b4bf597ea0e92626c2f5042d312e32f84d4987712f45bd4c358b1616aa615c6390a692ffe2ca83da97eb10645fa4bfb851e38125fac0690afa2fd25fcc6610d1d2fd61f5826497e304bc24a4be98d5e1a9c5f2c6210d1d2f7631e925697ab00dc0188cbe978f0aac9184bbb80824bfc08f47038e0607c25dcc72b0e3d2ece265911a975f1b3c28545838a8200fc0f8435b982a04345d7835b188a2f8401d828d01ca160c5d18c7d17661c740f8853b0d0e31e25d9cc250e521cfc13385130406013c5d34ba38a7e17a40f882670e071cfc38e4583821a31146128511857a31521adcbaf182a0434612803f0a820d6c5dc8bb3051a03945dd82bd03e21c74394873f04ce144c101804f17450d6e381835b17aa11ac2378c4b0d12313a1adc703178e0d6c235846917fe1a1c10f8bfa86b71c0c5e3835b08de14446598687043e32c2288c19b0d120d0419f82b506690d6e5fc868918b22ffc2318bf508ae2fc42a0803f184a07c41ad871d0a22153c2a8878717ca0eec24383a1074e106400c84410976132c5f4806b07890d6e2a0803f06b630940f985e9051e115c0f88bf10e3a145c2bd858317ba2fa25e8c1d924412f1e9528bd108d611bc61a868918751c0e952870317a24a945e38c2a8e0731246268c6d18b2150401f870298db31646368be9043e2fec20185e1213131b62a0803f18da0ddc1f183e117f61a2c5fc4c6d8a8200fc8e24c59851e0a345ff4c4d843e1a1c5fd8c4d178f150401f828d0e0707c40728702975f319c60a810d037a07145e38bb9033a0a1c1578c25175e0af45dd4bc7982a04345e3821b18b1317615e82e098b34a946174bc7855e0d045e38c5917aa0a1c55182e718b931661a0833f053e2a8c1878aae978f3124612834106860cfc143821b18ba11bc2358c59057a2f1a62ccc6d04523162636d2eb18761a1461a4c5da54a2f423f3c7690fcd2f7620092bc97b31f9c3b48238978f2a4c1878a94975f0d041a1833f15262a541888a02800f001c3bb4bad8a26099a086c10d182908662f085aa821b097408685410a7e14ec5df92cf18fa31e415492eb257e3182086d2ad043231b401f8bad021a2f1c5d980e708b22f646368219175a04345d992ad17ba2f1a086c10d175d2f7601f92f897b32f64943410f8022007c053410da55a043422c8c96821b00fc08682a503e21c94382877520e22f740b3810e97db005c053410d807e32a45ec81f10e4a1c143ba810d06ee059c5eec3df01512f661a0834304fa0a6413a85f518b92ebe5d78bdd25e608a45fd4bafa55a0d041a18baf0bea0aa413a4baf97e200fc5ff8bd908ae07c4392877506ee0f7c9798bfb01520fb40cd8bf8975b08645f68c2518ae034c636803f255a0a640f887250e0a1bd497a92fb25fa2ebc22c8bac975f309401f80d3053207c439286f525ea1dd43828baf06ed32a60718ca8975f0f7c14c803f255a0d041a18bad175e039c2fa810d04f6059c980c01125ff007c05552fda55a11bc0858baca5f7309401f80d3053207c439286f525ea2e8a97cc2a525ef07c422d80e70e054bd6027805ca5e70d1419f85e104b54bc622d92d78bce18423e8c485070a10ba10cc34106864b5c8f3852b054e1f445df8c6104324afe10d8c2e8fa30d0c1a091e704fa00fc3e88ca1a57e1f7210cc341068a08623e8c3430682479c15392d70bca41049788ca10fa2319a978c34320824ab4977cc9708ae3282976c04f00c5042e073810aa583100c96052eb86820d142c58218a5d32efc10e8c2ea5cf003483052e58be64432075c54501d52f6614d82a517b14b8e0f891c306e54b861d78c82a5bf19442bc4ca981ce0d041a192ad04f617d465452dd853607c202fc03300be0dd2964c03325914b6e37a9080a5b3146429185aaa5af0d041a192d581de09ea969c58921654b4601d926ea437486c0f852cf86820d0c63e929f188908660388218a59b172c12d52cb8b2a01f410c52c98eee1bdc0315285a50a1f62963c58304c91dfe25e8a4e8ef71dec3bf52c58a7e0a3c0f85085a10a018a961c0bd03694b062c490a0a57f1c9c0f852bd8996428295dc06b0b060f1a95cc54d07054ade39187c70c154ad62048778a5670ef41bd52b1877a4abe2a3837aa55b0d041a192ab81f617fc13d52a980861de28aec04522b90dfe204837ea54f072c0de813ea54b0d041a29298a5470d041a290a8a2af042c8ab860ea543065419a529f8bea09d294ec5f32451))) (q (q (ReplayFast.packedGroup 6 0xbdc139544580aa0e929f0c627070e4f8424254438b1e0852a20c07903a550fe2ce84ed0b9b173489b8e02a8434124a108028a12b12b484a543d8232447aa1dc4a7024e41b2a1cc18101554fb613493ed238950de0068017015550d60fc81fb12364f1c46f5433802e0e92a18c12105a5427684e9370a0db13940a7906ca8035004284542f8b1e084aa16c3c320011d6e0ed814d27ca1d6c177542b8d621aa4347840b0d2150a630c8600a45f0c6c9175427870e143490791b4a84b04b48855423827e044c08d9268a843044c09f53d585ba4f52a0fc5250a561722a0dc1592835057e0af8214a83b14b42e4541b8d620c9c9279415033943be0a6831521dd50660ac832704d20c12a0bc1fb05a150562c79336a8271ac435483330d1d50462a98578a75316142d5536d8b864db27d2cfa527523e7aa07c015004602aa9f1c2d727c5503609784b52215502e0fd83690bfe14d29d6c2db275909ae13582d0a71319640a984c6a63b17cc311522183b6261a84ac6c70c0e13b491047e189ea136a3a2c1e1063642520d5c629275a097c98e87e103561d149c4540983b65022674cce90a0d502628387b5012642fc9ae540780ea0852a02d10d09b948268dc920923f1500e0499172a8031ed404990bf22e548869108504a33713e48cd53ff85ea084a9fec6c70a194fee8609172a7f3049c24152ff86764bfa389c7130a152fee5fd8ebf1bc64d661488e7a99d343049ac41a9835233a29fbc325065e09e23c0c78119654fd618e8f9ca7e70f0c7fd53f184d247129f7c09309e245ca9f6c1c105a51b7e37986dea2e7076c18b9172a7d7136c26a815d22194fa60f093dea7cf0c649d8509589e242549cd53e58d961432701c6cb0a0937867018de09d630c5c75853e386364ec29f0c1b3084149b6936805ca7bf12bc9ed53dd807e0dda9dfd3bf1a4d2bd657a8b3105b62dca9edc6cb22c54f661c985c8a7af03dc0e953d586364eca09cc13905a94f4e3f186449e5b115c79653d186561a4a9dfcfcf075e3fba659c55119653ca67b68d05075e3de277bcf231e520ebc6794d0181ee4efa654cef1075e3bda0d4cca919aa0a34680417f85ea0ad20bec17d035205fa5f2c6b10d522f929e7c14d228704248a14eb1829a450a4d9c9b305b2268a73ccb99169e0b6c57f4de19d6237841488e78a79b1b1c98e53cb89ea1a329e4ceb91d420ecc67053c782c60c229e2c76f00c933a66548ce8a7874f0c1a653bb99c24eec75053c38fce19229e0c057091e0e9a9dfc2f704f14c4e0069312a77b3afc1428e7a8f031cb43c0838ea76307849d853bb875e3ab202fc05100bd4ee617c8216a76f03bc13b53b5833602a29d9d14f21264e6a9d8c6cf23da4e6a84ec65921394ebe00f80a2a63b12bc98e850ca75b18a432453ab880242ca6cdcd9b07c636629d4c3e51b414e9e03880a6a74b065c5dd5197a5d6465a869c49f21a54d6e270935aa5e30a8c9784ba3851e2e8a968c29925a146be0ee91ae8fe3129c3f8539388c64e4a9bdc55326f54dc60ed9370a6d7077c9b5535d89ca4d729a4c03b26914c2627d9308a61700e498552c3867a4b0a9d1c1eb027d47e605e91f8a373054c8dc53a183ba47928bcc1df22f144ae274912aa73315049cc539f826a0b529cec31d23192f5601f8bd4936313d44d851d789ee475a9cdc6cf069541de0629076a0c71b54831504789fe411a9ccc03f06e54e5e0ac8308a72b010c1fe916ea72714f41d98374a723132c1ed538f80b6047a9c6c3cf019210aa8f0c63d23c14e2e2a985550d8131761408c5ca71318a4164538782b613629c2c299053a33a29c1c5270a3e15e29c0c05707454dfe0e081b9033d4df62c683dca6f716142a18534a6f315641d2537780aa074a20ec0b708393d5e7ab8e07050e379a7abc29f051239f2714c1e50182074a5fdcbfb051a0a947af4bfb97f638da701ce03051e0a347144e039c060a947ab5375a3ea09e29b9c503018a074a9b8c4e50a114d5e2539356a6df165403e84fb09f20f6a9b6c5bf0a694dae05a921722bd2a9e0ed86cf154d1ef636787bca6d302dc2d9842089a301ec26883daa6cf01c410b53658d521ac434653638cc209a4194830503820b3a9b0c1e706ad4d7e2d99302a6bb053c9ac535b893e4504911850682f3076c0bc535983b605ea9abc6c724a94d563df876921214d4e152829118114d4628084ff09e213945c04a5f8a0213fc52684e314bd4d3e27289e2a69b0654892534b896e188a9a4c29903e14d1e363925aa233140427f9119088214740089060a68b00bc84052e7a5ce0e8a9a1c19515c14afe01d92bea683116c307533f8a02140c1db83a0a50f00ec07392868f8b1f142cf533d832e13f299dc457190d4ce639486f0a43700fc90d533780e20852621d33705020a4c621533798a60a1c6204c3b88a20f8461d526f8062013c9374b9b88ee2e6a1bfc54b00860dfa99ac4ff0a0601cc1ee4bc3808641825dbcbb726322f0a828c1df20a14cce02792c9a5920d42649cc93097a329a998d2eb17e54cbe2f3860e987308ac10e8c38a65b18a438c532b94ba022c4f353298b16085a993c1e10d9e08e4849914e88731b6c21c8516a38302dc0ef91c101b14bde28084ff25ed4c960778278a64744dc2e953218bea03bc1558278871b014c2a8838ca56b010c2a592b4a63f) (ReplayFast.packedGroup 6 0x126c97d940109ea134c2065401a23605942959400a5f70ff4830842b28a1458e157868905693c46788821f1d09394e29c803306a2513c3bb8051009e1c9c0f88e529e4301440278ef496230b6c3de4a7f962228c418b8b08943f287c0f2c249066608cca0981e51e420464a4081c9025a458a50fc2570492094c11986b10d521adc50f861d0ada1954347868d0aa615dc185832909be07a4a06837b14fe436458a4be58d96439a58ad41d28e62f9253fd42f093a50dc1d392fb14fe2c2c58a8b26a847076c6744b158b3a1c3253fca7f16622c541038ef6a5f71274896518d8d9a4bec8c64b0b9dee4efc10f93ba943f095c1248b0b283a51cc50f8be4a25f431c8f94e9b896642ea50fc24904ae2c2c0f4941f04a608cc35886a90b5a5054a4881c1025204bc0968e9b0d261a3418582ad221a051426c849d143e439489784ef28ad44bea4c8a32a1cb3aec798821f202d287e8968a1f09de13c4758c4e516f5287e0f08a1f28fe44bc52e4e9ba92204bc09481c1283e1ac488684fd09ba16349d54be583d20384a4b942296230c741878a269617095c12482330d621aa4585868d0c42186486d946b26e64db2585c24904662f94a1781e9018a095c12986b10d5216b426f90db010213f458580ab003e51340378073025e10ac26e83850866443430c868f0616469c588849d028a03fc74d8eb11672129c59f4eb18d9652740be90e50e1d3a6e7588b5896233a6c5198b3f03b62c4274dce9b293b28944fa8a3d0b3a081c799549b895a292a3b0d0bf0ec248da9fdc14d17a12c2e26f8be5023604fc0a2812d093a458c185912d29362c2c5198b3f166e2cf436293fb2265526e2d694991d37076c8a48e9b16b1526651f8a37147a1b14a1f541b827e051409784b897cb16fc194941b17ca510c0119402a8371ac4354832924ae13f4349525586520c1a8b1c6b10d521a3c157861924a9452636591629e43506c15592329d371b1c8a44da19b423c8410e8e9aa92b370c7d682211e65523618b8b0aa8571afc35e9429a4a611029b9c013004202aa8b1c59d22c54bf610391f2a26f439c9f251079c76115c7104179829e13940bc47338e66244a572c54125f9249643484e512e523b635886b728511f2e36682388e6b053c0a68ae48e1b380c2e7d1370ba108ce11982570492094c2c285990d7e1ac435485ad0d6e51aca4a85a903d223b42a985c9018a4744a0190d90102100c2058097013a10ac1c289250aee1874a0683a70caa1a44095849d061604fc9b980ff02961c3436585cf0fa61f2c3888735220e076c0ba510793ea5234512470d95de28f45a981db024e18ac242870d220d24962c285530b9251541dd916d072e43c4a1089b1124a212c48988df122e246c27787f09d6328f458a8eb1169d500e194815f280207ec9b65401865209b40af5149967a28f48a494011629452659e84f114792c4636385090f6e1ed43d290bf291e2ce451c940316211c363d2870c846708cc1999149231313eca1e514984ae08cc19985850b56188408c82b895fb0784532c6cf0a1a424c91b423384ae092412985850b321adca35949503d223b453285770aa6172406290db0102100c2058097013a10ac1dd916d072e43c4a1089b103f64714399823312df127c256896e846716b41198afd145d08ce0f09165229208ca57ec1e10d621aa418586910c062bf416d830f1189441e35f86bd01020374883817494cb1adc2c2824904ae52540f485990d7e1aa42d6855328aa172430e80c521b61954a15808108060c2c194842b278204fc9b980ff0296078491b91650ece08cc3888174945b1b342e742f38c3a1952119d2370ec21cd451689ff040e0bcc1198a65010232fc4d851658d9a173c8b2918891db0b54a0b88ed292d2bf636482390ec61d9c3f187bb0c8e453c3148a1f26e244cc57e4a1f943a138450f48ed812e0274825473392c6223439988eca8fb05940e9415fa27a057c888525d8d7e1af435b904d24ba074c24b855901f21724a3e8028a92f06e40e480e0a92b095ca49c58527b1524609f944d023602aaa47c627090152361038232a7b3150c2d553d786ca0d8c1df5255a7ae09ea8b6c55927b13f1e13b853120913f160d782f09b4b077c8b647999b4a3f143cc83f307de3f1a8b6c08d09e245b2029c05304051f9e3f39254a9170a7c71b548983c21432a43c4ef27a952169eb80288e8b1b3c3a24ad589662b52a41c0fb088926ee9dd829b13673f447f883af1a51267e4cf89b313a1267e4dd82dd05b6267a4ddc9bb1181520608c9116a8ff18a416d93c2a8fb0334826839f00b151ee30387eea8f30e5c02c547783720b52a3acf891c1e0a8c7b24ce9829a33a29ebc6bf0d7a03cc9eb54738a5214bc2e454718d920d32a35c36528d551be5588a9f15664504557546d8bea09daa35c367283a51a6062842aa8cf00c40178ddea7871b249e1546581820162a31c53b25a12c0e3138629160551866918fcb075e3faaa2fc4e509de2da2a2ec5472821516e2ac83a0a8a31464a2854598036005c006904b00b12bde16e8af6965b12bc2538b2ca8af13c459b54558a865042a29c6bf0d621af4354938b2822514628d85c8a89f14e43f5525d8d7e1af435b805909360da492e541d8a4e50721ecc58d07b1513635f86bd289701bc03681d2a893010c051544781ee)) (q (ReplayFast.packedGroup 6 0x1cc05354e984fa4b8aa73c19715c153962f4828f03ed538e03680730dd5538620480a8a9bf01142a583fb0ef153760ca8f38a2df01040cb916ea9b7150496445ed8bda099a1e3c57d078d53661fd9098a4571ca491554d78b6613bc98354bd896a52f2a6ad3e523ba1212965d42f25961baaa69c6150c364db2a68c3430c661b025ffc07d17fd159e19986948abb159c2ae8534a99f004c01080a69bbf377c152828f1c01489e17d92269bbf377c1488e76a56747d413a45fb880a4aca2fbc5fb0bee1b02a66c4531d453b0e22b8ec28be317c42f786c08fcf077436487e70471532e3308308a16b075c85a54c983ba0c3c1a750f9817a43e2a63c5430af118be317862d0a6952462c593669f231b64a484f8b9f163e4422b8f70a2731b2c89c54c58c66467a923d24704b54d5e365926097b31b1c16e8bd926ad530e368868ca9830e4c6fa54bf8d8a49843db87b90fc61f3c32286a10ba930de10e8c36a97b18c424c474985ae1d22a5dc0432973151c83054b78b120f72a5ac3a128b652ce2ad86c0a9634e2c2bc54afa1ee067aa56c413081e52ae2a590608f9b411c32f920b0d1912a625487cca953045c088834522a6074c0ab9144874701541d154a783ba0d3a9f0c6c50ba91f362d986c50baa1f343e987a527c14f0e0ee93c2a94b14a4290857881fb14c407e53e18eba4f8207ec53301fa00a2a4ed49d0851528e2f9843ea94314942bc5043a0860c641878aa2a087410c5574fc783f604a40968fc6a93f0e84a4ec3a700aa1baa1bec04506f952662c883d4a9230cb49b04fc58ec61d7c3a387531f8a0b222b4c55f0ad202b289bc6c5226d47b636481e1212212bc8f65485a3e647dc3ae873ca90715842b580aca3531b348d4834aa50f150422c9286a60f1b2c983547f88d611646e454558aa64b7aa27c4ef09c228ea97ac02f25e94bc629b92f08fe313843f852558cc249529c9c5d928a946d62db91b4a46700cc9c9426b8c6e09aa8cdc65f233504e631e813896df0cac919443986c210e25b3cb67289e127c5b74be597ca4f92a3ec2af0d0e0ad2a35cf871b260fc47b65467844a3c4aa2bcd9328a73c4c10e8e88a8a30fbc6c94da19a9e3682a27c4ad16cf2db42538b66a34b409c8d28dc3043a3af28b7c40122dd5136a26822b044a398aa26cd75043e3542730c96d12ea10d44b24d4f9cc2353aa15c58d07a939861168223045235226a7ce611a9e087c6b94e6184563982a0ec07905fa03dc0b247db8a7a1f6aa0ac5530b91504e3f28eef08ca112c71e540d946e13945a65403a1fe103a9fdc4e5165d4f161f08db6a64701ec2698164a5f7087478d52e38a8200fc97152c788b636a26f2cb37063a292a58acde5162a37b26f2c45708de379201ec03d007e378a92ec53d007a11bc8ad86128fb71f6c3084f3980e6100c055423384663ce2850d0a1203d46968138f328b9b1b2c2e6516d8d964c8c28550a19cbe08946a65027a04e087c8d250279aaa0894733501f9d1e365410e8f149cc308941168e6083cb407c0f24233846639ac1128d58a03f08941158cd69e733ce46e7821d1d953ec6234837680d701ac9634f37889e11848124e9f88ce117c2268e3a9a5b11a42288d2c83db07b4197910e9c1b152c9d44d7ba09244fa671c44b1d8d33567068e1308ae3842668c4070d19333675e83e31d6532ee65d846f08b23e3a65dcf7708b63dba658ccb1199a334422b8cd4996332c423784591a5932c668d845b1a252c5622c8ec6943f3a8c6ef845b1d55259e90a84b8922f0c449fd48f18b7e4284a3441e59976087c65c406580ca0794a4b910a85e733146588ce68467087c6bd41e580ca079435486b705e507960698233143e019404f8097013a094c124825701ba037ca3586b10d520794349868d055a0512030c03100c207c20f2d41501020f7c27a840708020794a3982e690c33aa4793821b1f3d0b9e824814683cb137c2df842b19c60eac2b7916d072e500ca158cf522c6079417388f112b640cc24f8861122e053c55348f191e214ec29c8ea492b7259c253895a91e32c543998ea5043e3c92399c35100664f12173c7331bd20ab474f90331e6e3d3c7eb8f271f3e0b9c21a88f09e6f112c7628f3704363ec274fcecb1ca73ce410d8fb49bd337a47ee8fe5089a3f5a6f4cde90896118c8134de9a05a115c80f4cf583f65212671c5530af2148492e8cd3874e015c0a34b1599ea087c67241e58b7e49749b6942b11d901961198a1f0d621aa4124825700ca1874a09868f0d1a0ca427a81e503d21afc35e809701ba0274a358b15022604eca3e4b15827e0ad40fd90488e0f179c30546f38bfe520a032c257049201940f2d0db1629019612981e503d2095c1248233143e0f7c06986bf0d7a020404b80dd013a5054a358065022604ec0e986f30ade0eeca3294210a5e51cca01842b07960592379c4b92822514c97d8521073e00a2032c27d0d6204fc891941b025204bc824925507560eec1de81fb0a6651cc8b1910d0832334c03287070de600fc01d8ccc8e0f37a46718cdf198e039c29c87068de7500438e87250dba1dd49cc8d0f071a33aa032ce5328ce019437886f30dba1c7ca008e9f071a3942a00c53b03e1334e3998de92802503468c8cd308d634c2a06c03100c9500637886f70dba1ddc9cc8fbf071a3bc297dc6b70972) (q (ReplayFast.packedGroup 6 0x44de24a89189fb70db448a47fd895e44da378c9211e3e243c40b83691fb61bc44819169123254bc9c146f18aee0eac36581df0b661ff41ac89272ac2246431384a70a1a48443db87b30f721e943c886fd26d2498c0288069005a018c37889150db610de0918437090555861b283692abf04bc25984949fb7205c4908f1f121e3f6c48e80b703be036437e87b922be138448a4fdb86ce0da48cd865f109e135426f84f5121602348284f1f8b8e3c7a7dbd1b312391a6e1c391b1094a1a6a78fc36506ce033c2184e99a03a3f6c22b902a8d2f1a5c7db8f1f043e3a6234bd55f0d2e3b3aaafc21b04523ceaaacc2072379424e367926521265322aa6c65124511b0e42f824f849e1b0c0ad89612a9a209c1b18367081e5562aaec36506ce16b42d98431129955664a184e3011e3702aa6c24f0d86056c4b0815911de55341298914aa9b0d8c1b39241111e094420790978a3e14b41b183672a9a250a127c6c302b625840ac88ef0386093c48a9097104e027c4a184e3061e3eaa84bc6cf0102473418791ac849f0204361815911de0d941b39559104e425c127888f040e46f44a6955b8b7a10a28ded263237a47ca84bc6c30386556441391cd03be02040ad896106c60d941b389650d9610ac4a692670b66250c2068599212d5566361815b12c2147c2968259013e25944a185ab0b3a138c80b51cd86ca0d9c05a80b723991b0e361955711694176067905caaaf078c08c81a0a737234c5ee895ca39b253482e888ea32b092c10a46c384fa14c428f852d06ca0d9c8ca89690c461a54aab86610d221b0c35486d30daa25942d589150632441421482dd03c24e6c41391cd1299555e13e851f0a624654311802704f23da28cac27d232a25842988027298a234c13b8b6f11de196412f83692a1e54bc48a895d05ae0c343158fc527354c5698a904501ee41a21bed1c906fa067a0bfc17f057155560f19250aaa73e2475f82931f5d554625784ab16a10a2e14582a11c150a2eaa88ded05163762aa8c28905463a02aa7c67f0ce61b02aa6c5ab0f31552e0a684f1062e024c8bd4e319f9640542378e30aa93076c2728712aa8f38dc22c900e9bbf138c27884ed14b101ee03d83dc977f377c5df4e078b0a161c3604de79c86379c1478e06aa8b277c25689daaa871a94300554187c63deaa9fc4f520d154f67528ec108b2379aa9dc5f3088954e603a80770b2d40b630a861b0a692fe636a8bf89c8f3dbc2268f769c8340b472084631c8d40b6232846f2059371e5d18dc708ae3742a9bc2150422164c18255358332047a8add15b0c214b4e20192d2aa6712b459b5531894e2ce27fecffd07ca36fa90dc541243554be0978631096a125a8b4c0b7094a45a49079356aa5b076c272850aaa574bec74a55298b3a13c48b6546f8f5251ba9fec1df27f92efe5df8eaaaa4f132c379552583d61cbaa4cc07d0b2a08527a5c5f70889133e26794989c33132c2224dff851e0a841528dfe9c17382c146829f1e95382e70c82871c15548e25b8144a30b461406a550f8db2543aa72c0a323494b2e10880c925954a862039160a3f70d0419f92a0a39b1d9c3ae85b3016e473405b87670eca1bfc3e780d721da02042cc8412a2af14048fd47ada3ea09ea3cbc09317a113261e1865902a646e426487ad035a1e5c20f42ef829a0bba073c5e701ce455a06dc2f704f5035606a81ad01b506ae25786cb035553760e08304a96f02dc93c522389c60f0c264c50b24461322a20c69d05e150ee363943aa5d31984875527f8b321a3a2e7c5cf22bd473e363850a9ea313ec2b34f27842201d4a204cd58b6a31f636590e726ad31e60eb91ce98ef32ec66a4c6198c23712638c6f317b917b64858907005103a607485ec98c33f441f8901a98ab16241ed4c458ac615b429a4c2f881e52dc20b4c11845a35325f0c6f324fe0ac25dfcddf1ea20a347124ba787e23af25d1c44b08c6372a539c5230a3615e2381c1f904891446a268f271d5208746d740038006304435a81c506860d14a91870318c22efc1ad8195254a1444617821f040e31e44f894dd0d1631dc26d84e514e5000e0018511984a1c0c08685111889000e381810d06b6000c62247039822020411592e9254631e2001c0032a4631846088703055a31f45d18031174d1c0e1a1834118222a4c1408c548007548c6308703188a000c62a470381c60d041a192ab04e60a9c63880e717c1000e608800306820d0c072828117c22a4c1568c7d0a7e1c0ca725523982208a410d8c79254630baa6ecbbf29ba0d6aa83c61d2a0d54862808503077253ca96bc65112cd328629f8ca125ad547e9ab90930f952b0e2748ac2aa3b02d438b47a38f561e8aa8dc3450b8a1b028bdc1db22f5546625990fcaa2f13d48c1550982c25422a8ac12f20f1544e0f1819ea9431474a50551182c619ac182550f83d60d5a83ac631096241d21bdc54d06f554362e1839d085d542e1c98ad50d6e10a2a84c15d0051541e3688654aa0b0f4427a85a30819540e1ca85c3085d5406214842b0d6e072424d54ff8cbe137255bc42908561ac455b51b382c646caa7ec32f06ad53ee2ee94108cc7198c3338534a9f316f4375519d877a4672a7bc0c5085d53d60229060a9e7155c1d054f18aae10baa77c48709964e44295843e985718d461554dd80825372a76c40329d7) (ReplayFast.packedGroup 6 0x23040849425217e1ed4283470b83b625a427089330a0e169c369896909c224cc83184210e160c2c896470b8d1e1c2c33088fca84b169c1b1836702ee50260408410a7eb0d8c1b48fc908de403a9ebc4571b890946128889ea6ab4d54a4450c3926621ac66a883a919724cc9fe87b90dfa077c1b18367119622048f28cd50102430c49c48cb92664ff43df87690d8e1bc4a6492372122238c18e82db0cc2214c9eb941911954f9e192910ea7af24cc455937185ba4f9a904c31d281103161b28367018947363639370a35302dc05a885b1e3e20ea89bc6c726e21ed485f81db09ca053c9a3829502ed430e2d3841491470d941b486270c52228a7fec08b268d3f6e0ef90c29f8716dca134fbd8d4e467a7cec36506d2233c5ee894e9f1f0d941b4957890eb0d941b4887517ba224a7b8c36506d2189c314956a9eaf0c0418181b70d4a0d5a792c96b17ba236278bd12d08413bde9fb910e889f113c7ea4eb58b664592745c4491c39391e723846308963e3a721c5ad0851031606284309c5b02bc8e64bd18d9a1752499c933094a127c7164885816e02d44424971864a543a499c49d17a2257425684ab12e215dc4994e2d926212749eb4e179e3e223a6f3ce911e2e08746cb4bf191e646cc4b54bd186ca0da45f8493f81162f4248ec22b1d2d228e4518bdd116d24666e38daa922b0ab448e472b857a1cac07447418de2223a395c7410e56014a1e2c00b0f1a0f12487c01507be008c053406186c60d94a308365121e09f448a8d231d723fac2a092e307be008c00a836700a201840698918927709a416882cf0d5e537248cc0a71ff924561b1890f1ee20da41b18fd306ce3f0c9eb80230a5a245437884211102095412982151272206c7928207126a238c25e83211f3a08849b5491586c63a941b18d1506ca3ef402893d724e205147ef8119055a4fd4429490fa7ae22ac298802706c60d9c1b489191d6a3b0448788cb04ee39f412f893511c612f476489151d2e2474a9e8930923b009c00a9534922b24547ab490fa7ae24644558e8b121e4f5c378842104aa094c48e881a924f06540514919a7ae22ac48c824b04aa095c440842110360c6449d89270b6e5604496493b84aa108412b881b03ba243c1a44927816a1d9c3af86ff218e082410e958124c624b248cd3d7115624e448c8f1f0de2092449683191036243ca5b85b3045646a248cd3d712322474a12881a923b034c846825a923314c401382771eb614c40138277119622ac1b38369050e0a3412f89351232379c7168e171c7212f43448e3e9233232c455825f11c614c40138277122b009c00a8b6f023d243e16b82dd1196531449d490b8b6a16cc442c8851e3e24fa481c5b50b66256478f889e91c31abc352865480a7154402948c99c861164810487d8d5e1a3a427c1df0d9e14343df87690f721bf43d990c70aea560436780230a5a0d8c1b2824b042a529c4278889125a21f49d0484f804614b410a836306ca498c427887d84423bda427c881044247ca40bc40d2b1a10422f6c255084114de011852d09870854901447f89c64822210c47f102e0d8c1b2836728d2243c261890b0842213c8cd891d07863f6c7e044218986242c23f8365102e0d9ca34890f0de221f405e85b72ac60cf4298802706c60da40ed84f10a0e1ecc3c8842123f20e1c48e89192366504c5ee827b122a052c464836d0dd23bb41618f4c898711fc1b2881706ce51a448786f110fa02f42db9563067a0d8c1b487ab11c241b448e884f09ca076c28387b30f221ba4210841f02420e1c48c849b0c4a18c449386c70e32130c69083af1f9111fe40b8027003a008c00a89030f2611fc2f6906d109e076c29b9582a0db1eac011836309f6248604f8c2e91c31eac48e88170296053c0a9884f11c213ec19587a68a6f007400a80270046240c40b879308fe17b43d5891d0de221f448780bd01a60cf49eb849d096e245449395650d8e10d43f884e111c224843f79105109e41b41b18369024a403429b90a59a421fac7e447ab89ea55a23c9c36506ce51a223fc6f110fa0cf41b4890f0b6e02f43c9891d208e55a4a09884f09be24540a581b703b61eac28387b70f661ed43cf87910dd242fc210841f2ac2246423f812711921cbc07f817707ca11c23d5d413038224541b28369093a127c89b4793921e1bc443e84e3078647e490487930f2223843d587b3214a213c90182052909429685286992a59205e378825b004e00740118363002a0d9c40b85ed0b4e104400e8015004e008c40b85ed2b16563627d80a2ab17007400a80270046205c2f695878b4e561240bc8172b0d504e1b3836929fd3ede24e9412902f205c0ef86f110fa0d9c1b4808f23ca46f437c82070f2223848fc8fb6ab13077c06b5587ab02243a90bc1df242e142aac2c36306ce1032ac1d561123156061b283672ab524862cc85a7124216cc8b646f184921bc2705c36306ce027c27d84149bff37fc705557f8662543aabec5ab216124d61b3836911c646cc49a50f3a1e64d72abdc5990ba555e64078bdd105555de3638505095e129c40d9561105555d691d80a2aae7439c28255718d8e1b2c4be556fa02e3f34ab6c3e31ffd1bc612386f0aad7210c5ee8862aad30d9c1b48c4aaacf16cc9ed556586ca0da4314862711922f7448c556389562452378c24b0de1))))) (q (q (q (ReplayFast.packedGroup 6 0x215c3fd941302960ce41ac956110c61ba406c80d7009a0214044812300c71b7c031482f9ee220bc41f909505ba17b2417c6c720c6532421047f1817a1eacab484df035a24cc3f8882f0d8e076c89987b5217e43bc457906311f920be0d6882f0d9217b4ab8482f9266552a3f8c0bd2ad2137ca0981c102961eac0d68943104e1b1c6d2808d06221fb421080ff27451c6e1b283670b5a16cc214885a8993369c9eb8dbc849f147c29685aa817b06b405e824f0992258238ac933109e20ba264c6c712660d8c1b384c9128e169cac089530e2a20bc2088e0b081a020443384df029a0c5c8bd4715926649843d987bf218e1da4a6486f125fa225a264c6c7126613b4264882f03be1c5428688970f7e1bc43b494c889930964210830f234d093e05e824f099217b238ac1df27fa023c91244c98dda24cc8a787b30f521c548dc958109911c5637681ad12660d941b489430fe225145ee870b11991bb627084e3128513260d68933129a1fc438a424f817a169c0d6893306c60d9c12784c910be473427287b5217e104404091728993169c128c36306ce0942127c5a706c60d9c127825189f61032127c4e1035a1fc436395810cb20ce4499836506d2093c7b8885b10c62f74421870b0de220ec2db87190f661412127c933049e4534378424f89c2076c49981ad239a1ed485f90ef0fe2560447e824f20c621c2127c1ad0d8e0ce4499824f1f3a16dc84e90631145093e49986c7067218a484e85b720c622c205ec1ad06ca0d9c1b4957104a202f44b289750fe213844b68bdd11ba093c26486f1113616dca808956899324cc16d830f2765093e1b283690fe225b45ee88dd0c521964270833912660d9c84e871910d61ecc3ef81df2a0241b441940bd84a255c4499824f12c202f44a98f1f0f26132205ec6ed218e16cc05e893321ce522205ec6f1112e02f48c346ed8b6624cc3d987c922664d5c433882f2af6382a23fc43527f1093eab881ad126611fc3768793049e16cc2da894d11121fc427086f10e2b3e74385c2db264d093eab881ad06ca0da4385824f0c4e18a49cd424f8cb20ce44998719213a1ecc42f948909f6093c19884208e1755c427089332ae51bb632c8339035a209c3f884e11f1e18a424d87190f6655da24dc5b30b6a208c78f880688ff054c32c8339035a24cc0ef93570f6611fc313935b093511fe49993570f6606b41b2836908fe25745ee88d30c52126e38c85b30b6a385c4a6447f92664d5c3d984e108fe126c31487190b6616d44a78f1f1125126e385930288ff24cc9ab87bf0f66077c1b2836908fe1c2c38c86250936048438a80b5016e1bb2385c5b30b6a1bb67ce8f1f10e911fe49993570f66077c31487190b6616d423f86f105b6547a23fc36506ce0da4a80888884a355c419c81ad06ca0da441b8251128625244858947103e1fc4270865922be21b44a24251835a0d941b3836908fe0944376896512ea1fc4a80896c8ddb11fc1288f1f0e16196478f9571067206b4499836506ce138c28287bb0dda390c38d46ed8c4e18a443a86ed1f1d1c2e49984c9912e3354417447faae224cc1b1870b0de211fc2d984c912c2225c41784ed03be48449b5916d0102428a385d57112661c2c264896112ea20bc276850503c248443dc916d0dfa248247ed14d084111fe4ba847f113520de3c9825111fa20dc4a585b30b6e226a4a5d571126613244b0943f12e9240e1b283690c4e18a479248fdaae20ce40d6893306ca0da44a189491216251c3f884e10cb225144368e02906f55c419c81ad06ca0da437888371286252448589470fe207842708659128a1f7c436cbdd0f664cb446648378de21e4c128957112661c2c264897503c24522264c4e309911c2e34f85b312ea07840a9922284a355c419c81ad126625344ab89530fe2138432c8f9d0a0a18a43dd871b0b6a222458886f0835b06b441b88fc835b0da41b391b312f224cc385894b04a225f44b484ed1c061ecc3c8890310da227c4ac83c3233206b48a4489f9e3e14da41bc9330e16252c128897d12d213b470187b30f5221b441b8367233625e48dc942684a321b41b48251208e25e2128c70b12960d9441b907712b225a4276893304b210848a787b30f2247e4128486d906e1c2c4a5836506ce44a427e897910da41dc933895890db21b48948979029e227c0ed89690e16252c276897d2ae243843f687bf02121da44609063273a1082894c86d0e16252c499836706d246cc47e91292ae2552a894c8fd113e21b40ed883712d21c2c4a584ed126633a412c9128913f21b43858093129520de41b870b129625a4276893303be141c3dc86fd011e479444f8f1f24c62562490c3eb24c51c2e4b4836306ce1c2c4be95710f5625e427094dd0f721f3c490889f2a6a20dc9b5940924f554d6490889f29ba1ee43e787b3218e1eac4bc870b12fa240cab889330f2625642e991f30b32088c112925b1c1621b2490c70b12fa53743df87690de224849ce886c924313ec49054dd92d21eac4bc84e10e1655c44998504a84f1e4c4ac49218f561c2c4be893300460d8ca139357106e1e4c4905427ab0a1ee43e785990e1625f448195710ba51c2e3d5870aa8131664a04470bab0e25e4298851f09f621b43858623284e418c2105427863a25a4270893322591c2e436814f03b625a427089330e16) (ReplayFast.packedGroup 6 0xda4473894304b246cc3769561128a0f0c05e881f03be1f7c3db825110ae13f40528386817b018400e95610786251412c86ed010a239c49980bd04a21edc8a7853684a3007404288e702b20cac0d6862704b21bb43638943126614c428f83690f4a1e7c3f1847f119a4fc431188af0c0e3ecc323829508e502f6030801d01a606b4ab089450c4e0f0c12c86ed0d8e0da41b3808511ce46cc1d5893306c60d9442b84fd239a3fcc7ea8d2b0f6e01443f587e30a7a1912030c06104ae4e0a030c061003a06b405e8929103613ec46540bd83c6007404281ad1266008c00a80bd11ce029c1958159033a48ec08c842126e222ba05ec251003a02140d6859907ee207c40985a7240602f4419923f09364fa437843f7a706007404285a711ce14dc499884e817b147c296836306ce16ac27d840e80c300740d680bd10ae214c40181df00c216642d3886b0e364f7a030c085108e217c00e88570f56219c27085cd035a24cc9fe87b70fc60d941b483f712ce01822e6c93306160c9478b43f78d4e02144238661035a1b1c7b889330d1e180c32240bd803a02140d6802306c600541b38369017a239c4a18259103e02948d984e90d8e053c27e808b1b5a51fc3f640bda706008c1b1801506ce169c05e43c3803a250c81d8258870f022c6e4436d86ce0da45f84259803a02141b3836911ce46cc4a3424f866e0cf43a040898d8e141200ec01d04b20d8c1b383691f823fec044845908a2400c7158fff122a1a147598fa304524002044c36306ce0da47e084571ff5007612c84ed07be02140d6893306ce0da412791b30d8e14143dc86fd070e411ca0988eb003a0f94044836c803b0da41b391b3010a411c42381db2826052c32f81ad0d8e24cc28287b50f1e42fc1b483672366211c1ef801d06c6005492c940f012635d41fb822302f50db69318812849f093cac0836c870f5604127436d84b20f7c04281ad126614c428f86c70a0a1edc3d287e3070e23ac4a983c309fa14dc330836d0c06188ca0c88cf09cf18a416d864686db1984195920303c605641a083df1266008c2968015042a0db430388b1023250640ce88cf014e18a423f80c30f3a253a1b6c3631fa20da41b6892d2ac2253c21a900e87870214475824f04b206b429880270a3e0d8c00a83690cc21b4c1e1862311621a44303832b023e3c021e1c93320c60ca4210920910b60564aab4387835a1b1c49985050f6e1f8c1278259010a14c428f83c3120623d41c388d90b9a198436984e70d22180c311864720c60b6c21044e792060c9419484e68e170564298802706562dbcaab82768b9b236404288f5035a0f7c49984fd0e1614da1c3c3c30b9a0e1a273c4e70841173604288f504b206b42e681ad120609641ef836309fa219c7e684570fd117363308903283214dc273c5cd11750e1e1e1836506d22f744b581ad0d8e24cc28287b70f4a093c042948f070e15d449a424f84b202141b38369049e23e48d9897509ce39841b1836506ce0da4a80895707861e5c7e044e7849e0da41b3808511f246cc4ba836509ce25b4a8093f312ad1e5e1b695611271139e1b483631f9206b412c824f010a23e41b48367236625d427387970f42189c0ac85310a3e1fc431191c527e22f1c46e923b024e108486982db1c211e86313836906ce46cc4ba89330c0e22fc330832b2832237423f87a10f66453c3ef842103aa443a3f8c369201d1e5e127836906ce021447c91b312ea21ac0a7825909ce0f7c0d6893300460d8c00a86c7226613f43d987910fe2226c8fc89570f2602944198797011a36b422c87ec8fe30da41b391b312ea3c7c9338956849f093c1ef86e98a3e14b41b183672af9093e1ef8023002a029c12786e90d0a02141ef80230a5a0d941b39469281e466c3f8836711ea23ac2ce942c8dd30f7c01180150156021412c824f121e0d941b39469004614b48cd81970dd21fc68c592028dd323d4475836706d20f0c8018e2b08b63fea127c3df0a3e14b42d5824f0cc255a412c83df035a14c428f836306ce1e643748695240243ac311842109da1fc43fdc933264e0b6c9f688d88fe30964273859d202d1ba6195940e849f55a412c808511ea139c12786e906c60d9c1b490051faa0f8c81146e984b20214ab488f509ce10d4479859d06ce1ba4803424f87be093a3cbc36306ce0da48028fd507ca3722374c36506ce0da41e1950111d51b7e33094188b9b0b7484a45098d5e1a4212cc1ad04b22594362808511de24cc28492030b9a223c378823d03c255748a445cd8656059c361893309be14143d9879106d20d9c8d9896123f2227c4a6450984b20da41b3808511de46cc1ef84fd281e425a12cc1ad04b21b241b48367010a23bc8d98961004614b4275885f232a480a275c14f09d60c743cb4259810a23bc1b48367236625841ef842104b2209c284853710be0234ac0894d078636da29bc6f10a6d14260118015014d048e07f9122817b028c20840858246021405e956909be24cc1298421062244b2091c085017a55a426f8369208e1eac12b885710d61e4c42d85b3126616742e64089804600540558cbe810b02f4ab484df06d2411c3d581ad12661fc442b885f10061b1c0ef85090f7e1da4417808507564e0a042c7f106d202f48238853100646a40ef8933035a1b1cab484df0a121ee437e87b30f56)) (q (ReplayFast.packedGroup 6 0xa949ac44218c060fdc437816707b221dc0fd80250026047ca62887304be376414d8dfc8593097ca2082c887ef07ec19782b087b307ec0fc83251ead06be0b181ae878713bc446438b83f607e4194913c871321dc41c8311234d0e1e2e0824486eb00546bd436d8b8e0f62082c33121d504060808105087907de101851303ed0da61d78033057a014c96d872c86cf0c1418083658b264cda179ceef0fca3edc4644269a8c20bcc13483ad1a390d8e00a86650cd21572179cd1104d30ec41d98fba849f118c2268fd483cb117c22e84491fb105be6ce8fab02de38520d7c1fb03f219ac18440c58a7a0dd2013c20704be3c12011c6cf26a90076315847e802b0054062801d004e07944998369004620cca97958103c21b3c41588231f86092c403402384ae00741b4952f0f26031401381e51266255c124896d03c21b3c7e1889a802b009c0ee80c512660054011909314ca23e418e831910d622fc27d93630e15008e00a80d30b4e093a00ac027018a24cc00a884f12910056069801d0ae6005401180a70dd103160628027126649943dc87cf035e09a42cc85d084d3034c127c02306c600541b38816835f24cc01392650f721bf40ee8a6501a6172c28f80230a5a0d8c00a8367014e16ac858890b110a4f6c11680d6818b172c013893303c229940d68319063a093c1248933004e1b34a4487bf0ed20784532830b003a1b44011852d042a03149018661035e20fc2da861d24fe4f6a062c02703c2079400e893306d221e4453952f00ca23cc0628fc311d5093e011852d049e204c2618802804f007429880270de2108436c82532a1e07ac1798269100e4fdc8a8880f29fa202c1858933064a48ec4098803040e097c3ad42f388421bc412985ed1066259400e950f03be0c2c4998325247623e4861808b09de33a2134c5ed003a1084a8781eb0de21b644998cd503be4d5c3da90bf111e0c94a7e923b10f221c4861825989de43ba127cf1f03ca00744998369104620cca9794c527ca20ac40791dd236107960f2824f003a094c210893303c224c428f914b10a6095c0d68a6511c60c2c18c815911561b4430e92550cc2441461a868e849f079440d824f12661bc4210888104aa335449c424f926224cc40d81df14ca0c2c011801522960c6418788531156238c08c81e3223e13ec0ac80a7033907962bb801c835f4e7441d41ad861e29920bcc1e505e504963a6871e817b1ac434840a5861648da042c63305a901861919360803b06b436381af017a02943c9906d0f5624cc092801d12c2217c0bc84e527aa1edc45a87e3275a4d8c469401d817a06bc09281e100c20294ab081ad0d8e1e4c83687ab010a24cc127914f0f6e1ed43f190bf275a00741b6886311ae48bc09688b704a309a4167401d814a1eac05e879320da093c0d7812503c206b4313801d0fdd04960f493e7084100760d680a50f5602f43c9906d049e1b1c0d789330c0e04943db801d0fc622ec8318421275a4d8c46c41259266453c899842120c620fa00ec435035a181431380a50f5602f4030879320da093c06983ab003a24cc1b487b70f4a1e7c2418121024a44fc07f84710fd634820d7c0bd00c202943c9906d01a60eac00e8085035a24cc1b1836911de211c0d788eb0d8e44ccab087b711e61e9431384810fd20e2c30290a4817b02943d58061010a06b41b18369017a13ec128836511ea204c0d786c709c2077cab08fd50fbe23cc3db862704b2181c23788a7023238ea1b7c60705ba1f9a1b2c0a5017a13ec0ac832b0cc214c428f870b2aae188c7de869084a3059c04288ef06561b0a05ec0a50f5602f4127896109ca217a127c4e109de219a05ec0a50f5606b405e817912661b1c3ef913303be200a0bcc1ad126625848e6885e817b02943d581ad126605e40d78251017a093c4b0882710be38b4a1d88d304ca10849ea9363116902f6128847502f206bc05287ab035a14c42938435017a181c45d906308424d8c31f87fa84cb07ac9f3425180c20214ab0836d12ba06b403086c702f206bc3df87690f6a42fc3db87e3014a24ccab0882b10c6053c128826501fe042445b90630842448c9f884e711ad09960ef87b5217e022c0bb425183be06b4303845b116e418c210942512da4d8c3e582db11ad06be05287ab00c2021447788f5086a558447941798f6a42fc3d987a90f6e02943d58085035a06bc477884711ea1b1c561869d04b2181c12888a708de418c0bc831d084106be0d68061035e1b1c3da90bf0f661ea43db80a5010a24cc1b183692ac220ac4ae836d10c6077c0a78ac30d3a09643018607116e418c210936311ae0b6c65d951f284a25b212cc7e304b206b20d7c9330f6e1e940d686270906049c33087b90f9e02943d5836506ce06bc4b088d904ca180c30388bb20c60ca49f893ed0842070c353871508561a3c4ba89530b320d662d98a2c84cb06b436387b70fc609664998644835f02f40d787b712661e940d6862709060944302812500c20eac00e836925923482128c60312661e7c9fa8470835f1ecc3d489330f6e1e940d68627090606bc2638657098a160424087e300c20eac1b1836910be3f243ff81ad0d8e189c00e893306b214f41b7876d0ee61e1c28b87c707121844324826500d244da05ec9330f6e06b431386c727a50296030801d010a06b4011801506ce) (ReplayFast.packedGroup 6 0x533c472808f1b390fde0f683f7031e07ec0fc913d04ae23dc12988df0b6a239417581e10b3a45921fbc09f09f632fc3d342eb89ce172c0c785210a5e07e4378820705d616ac8ba42eb87ee0bac0f646f187ee07b437882eb813e0baa378c4e70b9607ec0fc913d0a4214bc2d588e50b3a07e475e821b1e65139e1fb81fb03f244f4378825309cd1bc612b83f685d707e41758add1af10fde378830f0e061bc418983f711511bc60fd81f9227a1c0c46f83f70de11c0e12a81ed2476130a378c31911490fde1fb81ec8ddb237c0a6884a8c67063c19e81fb0d9e48dc3b3875f036a18cc38c453183b64382176c1b502420b3a0f6c1ed031e0084009820705da1bb410e821f0a62028c6ce453184ae07ec0fc913d108a063c0fd81f9227a23dc2da85308ddb0bb474a453184a646ac46f42ed83f607e489e818f040e211418e82ed20c6237a261c18f046e096a0f6c1fb03f244f40f684c30a62237a261c1fb03f244f40c780210026094c05188111a9e1ba412a88f683db07b418b81f91e3507b626181fb03f244f4376830f05da07b442546ed83f207ec7838ed91e1e0af489d8840898707ec0fc913d031e008400980a31a9e14c4261884b10021ba443486ed20c60bb2376c1f91b4235cc2d3808f10a91ba62da86cb0e72438a261c1fb03f20c5c7838d7301162054261880d04be418c404453183f607e489e85311e351b0e462864511f51a763af90c70ece0cf405a81dd0ed60b1c0da464583f64542319c6252861130e0fd82d1059e1a9c0dc8356869321140458810866f07ac88742ed85da0c4c18f884485db229418b883c859307ec89d42c5825e52f20d6c6cb0b6641ec931418f8692063c124824703f620541258831035a20440d784c3105a0c2c8d384e516de20020d6c3d9104216cc36781e103f600840fc8013061e06b48d3923722ca137c3b187670ebe166481387470eba1d4c05182c5101a41cc41484a7298a20d2162c3d910420b1405781b103661c0c35486b10d260ccc40482d705910b1620f82c507820ccc8cd880923fe20b2162c33b03f607e47a48f1b058a3ba20c7c18f06920f641258247123e243405b85b303be034c01081f900260cdc2cc859d204e5394483808109f6035c31986f90f220bb219bc0b70b661b2c0ef85d3216a45b43e9884b0eba0bb620f83c12336246c2708912831f0d24176818f066e1b3c91b87650f9e191405787030b5a1752322d2370eca1f3c0fc92790102409c2e84337861e0bb20c7c2e5068e191412584e7016e1b3c0fc818f2a5646b20c7c0b70d9e0cdc0ef834503f607e48d3923714ca46b43b3808101161d748d288690d0e0ccc45e8bfb031e060c34e87030b5a1af420f81d3078204848cd81b5098225ca34ec1c90caf12740a342ed86920bb432b830b0986092c47b465786920bb48d3824b03f623dc0d78b6f124919161ec824b12a90bb636783d903f60bb48d3923723a623a40d7895109ca2dbc42c42ed87b20c2c26188e903f20bac37182230452399a175c1f90442089c73342c585d60bb416182c5213518ce0fc90e48c0b532c19a45ed9cf63a241418de28b9b469c27789628b0313bc412455d83f607e49cb45378a6e2194270885c8a6f1394277895e8a630c3c18e88448a5b07743e544e7923e0c3c47b44c383f607e4180830303861ac4381448180261484830447f83ba3ad2239c5210a5e07e42d591a487b3033c2e3870287871e8c8a04389a21a4e1a1a4c3d910f60d24441847f234e13b444643498692169c296434987b221ec1a4883911324e743b287cf0786139c2cc8359110e436c12d4349878612041c4847f07b221ec0fc84fb066621bc23983490ece1eec29885a7098621fc20b888d077a08cc25685711139130e1ec887b0a6e4994261453789562232298c89907120ccc437847308fe0f6443d848106921d943e781fb16de14b42cc8359110e4744923452d8786139e0fc91a48987095c40243c388fe0f6443d8761098620e4040847f0785130e1ec887b013e201423f848107120ccc437847306921d7c3a987670dfe07ec5b78877030e02049318887136222548ff887320e622449ad888c89030f640f0887a87874d7444a81af10ee0f0c8b94389890220e41e181fb0a5e057c1ec887b0712120626184810a4214bc273809f04ae16aa273c47f03f254ac27345278b66147e0f0916489cf11fc6ce44c5a5f63672261c3d904b61784240c47f1d2a11fc240849b843e3eb2240c1f91e3611fe1ec887b061e0c6443b838b10dd11ce1ec887b05ba0b5c44e94c510e50fde0fd83f688e314cc290934a887b13c48d343f782320aba1ecc1fb07b244ec43943d988e210f4a8783d910ee097c1fb81fb004207e4009825308e63a0472e86871cfe0894aba8d4a88e70fdc0fd802103f2004c2398299090211fc343923b1e1a028c10e8d8c890307ec01081f9043e08ac6fb8d6f24762b8223fc1fb004207e47048f0b043a4d0c6c5447383f607e47a384731e0910f621e83f707b221dc0fd81f9113a418c437825f05b23d1c79f8f051ce611ce343821f1e8910f621e8471a0c621ba21ec3d910ee0c5421e43f787ee10f691d8838884307ec6fe828f1bb50fde1fb889d02ce0f6443b81fb004207e4009906310de44ec43982d904be39cc782821d1b06094c05143f78c0607ec1fb886f0842))) (q (q (ReplayFast.packedGroup 6 0x8c2239c6310ca910860c7823703da096c198818f046e096c01281ed0042004c05181e70b320c9447b8349108a075c36591e883cf07ec0fc81e705360a146a583899cba089473f41e780d20b1c0f3821d0597089476941e780d207ec1658d8c835700940fd81e705ba0b643d5838905360a1414e8dd904760b240d58d4b011621021c4c06903ce0b1c16e82d90f5607b40c781fb040e0c9489d88c4859701a414182811bda08ec6af42c783f607e478682811ce108ee0f680210026249a0f3c06903da07ec01081f90026079c7a38e911bce0a3405181951c25079e0c7806903da08dc12d8153040e008400981690356028c6a68325069106ae19881ec82d301a40a981ed03f60084009821d051e0a946c189270841054e0fd81f91e0a48d472f402583da0c2c0c7833d03f607e441885b5004a20d43628169105a06ac40682d1059e189435781c10612204432c81530f82477a0d5c169105a20c401288350d8a063c2da81ed061608dc31492ff10220c9412d4169804a20d40d78811031e07ec0fc913b101a0b64013402580d209f401280130c8a20340b481af1022097c0d588e1028a047c0a281ed0a6600940f1819921760e220d5c49d035e204441881ed0616063c25a8825105220cc40a81e71002081c3ad416983da0c2c4168169035612d4412882910660cc440a41ab8c8a203403481ed061623842ae8577102220648ff87570f4a078c85d88251052128400e4169906220040c785b50a6e4c1a034c27d0a661484311857304fa148429980690c45054616c81aa80d307b4343818f046e1484009857700d2418412d81ed0d12008400983310146105a06cce3f205e3882034d4cf08e5002e0f6830b031e002c06c815100d1036636585b5216d01a600582cb01b245dc9b4806926be12fc26081df031e02d466a83850d96063c2da833d03f612742ea90650fa61f2431284792586431c090823b058e0b4c24c88d480d30b2c005818f0d9616d4034919081b307b40c7890d06620c9442c8c7911d101a60ef818f016a07b437f80d700d22434198808b10b101a60ef80b50dfe035c06c86cb0f76142c9ab833d22ee4da403483e90762160423d849f036a05a427987af0f0e0f1c95d86e88b0302d42da92750f92431c871823b25761b841c742cb83da063c41082cb102a0cc4192832f10022044404820723e61cf4388825910490b2e0c7800b03da0c2c0a8d2370eca1f3c3cb400b831e160405a82cb001617340f6830b004207e400981510b6e212c36791a110aa169ca7245b783be07b4185818f0b6e022c8f286fd0eca48dc46f8661286916de0ef81ed0616063c04590f323c91606165800b03da200440881af105a139419281ed0616469c40a42cb8596002c0f6830b031e200441081db029a081c8f9873d0e761eec3aa91df0d32160428542cb831e02d400585cd03da0c2c12a82cb10b224343678866859707b4185818f040e46f48f9808b218e45fc425400b8016054612a85cc801717340f6830b031e002c4108815246e1d9c3ae91f7078207b40c7832b23362044920882c801721a40c780b503da0c2c0fc86cf235e020400591a1127a169c8d2400b831e07b418586cf235e48dc3b386ff059600b43af90c70eba469c57e85b723ee46d48f990f907d201a400584bf0f19002e1d8805106be07b418592370ed21b3c0ef818f016a0cf40f786a308f20e3c3c1877d00161e2c95d815109c218cc34e88d090d307b4185818f121a0cac46f8207290a47cc1e0873b23361d54924891a8f1b47dc8da91f307624aec97c878c8b9b1734434895503da0c2c0c783310656247c47b9237040e43222e6c83112aa07b418588730b9a247a439c1ed031e0c9447b808b2ab121c63f0814090df2afc24f8abc90db015c9bb486b82c619ac93584430609219e04591ac90c7058c8ea485f9046067a42ec1e32246067242dce9d052239d20f3c1e70daa0cc40ad904709f237ca42bc0cd0051214e199815b09f2555a427c31d234d211e04a809b0fc118d624991e10c6a09da421c03f210a160a41fc5290aae0164014483b80de50e241cd26b275646ca41bc1db2a5120ce24f8afc8ab31564a5943c38786007200ac015205920be00a8c448cc70054331482b802a30aa413c0152a11208e00a920c903f0054a41462f802a18ba40dc0152951205e00a91b690270054a694569802a15a2173c01505cd203e00a8cf490170054a2c4807802a5082402c01526d9200e00a937a8fff005493447fb802a45123f8c015211d1fae00a8dba8b7300542dc47e7802a437a056c01501591f9600a904a8fc3005482447cb802a4132014c015005114d600a85348f5707ec89d88c68f4725bc4ad47a189ca2a9a3cfc1f9214109660ed8258849f117c12747978b6a2f42145c30b05151e4e0f0951e8f23032c02c47738a8a51523b5c6cf2911036e07b80da8ec3197c3f0474d8256442a3a0c6d929f917ee2a585fa8e7301c4913471f802a08dc0c791528e27076c389471b91e253da38cc5f3232d1c562338f368e170334a3c47038d924eb2378c5390b3d0bae0c78207114907b60c781ed040e07e41758f1a89cf13ec20943f782a62b8a0f6c18f046e0fdc273825b247607b2273c25509ce0fdc0fc81fb227a0bac6d080811022063c46f86cf235d139e0fd81f9227a0fdc40882eb0b4e) (ReplayFast.packedGroup 6 0x13fc5c78ad906622d340f092370eca1f3c1a485a70d1a105c301804517b241842b88b96869313fc2818b8922722e52176c16b09be150c2a3841685d74bcc163819502d6137c176844908a611441a4915d05d631fa1a4cbcb195e1a1c656822b18350bb697982c7032a2f241768ca508be32ac3438ca704563062176d2f302d6137c8ae8c7308d232ac175c687082d0ba63dc86fd2b110b1e26f81bf038e0684979816b034602043d386b30d561a4c2cc84030b4e102427f8503191a31bc64c84bd08a22e245ca86e313c50b0631582d704be3f141a642bf85820afc98c8c39058730841128c04857f324c11582be85832f345da8bc9043e12f45db42bf982612f460c4203992212f4652416b82d6137c15f85750ae6071c0df837d0a0212e45d58c6f19360ecc5b3416b857e0b040b582030a0604641618599058e13845be8b75158e2cdc2d983190a3d0b1e10184ff16f62b2c59d8319058d0b0e0b5811909be080c16086b30d561a4c185832b05860b1e101850109fe13845c0883316750b0e28086b909fe140c5be8b7916f62dd45638b37163a1b2c2d986590e92467c57c42c182d6137c35986ab09fe140c0828331255a07bc34892f720b6323464c8c3b18dd05ae26f81c7037e05ac0cf82be82d70b04359816b0d56137c34684ff0a0643345f58203057e0b0c5c284bd26610b0e35986ab09be1a4c3468bcf06162ff4082832b09fe140c8668beb0102080c10f8bd300e208449758bf3097a2ddc59d94b704922772160c4df02d60b0435986ab0a0213fca51868c85830b0427f820305d23262160c4ff0a064334646416b89fe140c866820309be1acc35585010b3205ac348830b057e0cc419982c30582435495a82c705d60ba464a82a518250bae65582a518310ba625e845516f50b1e27f8beb17e630ec5f142c1858230045e7828f17ad0b0e2818acd158a149c55542c1a6a631441468c22857f080c27f8209841213bc7584209949e138452541ef8a5614742d5416b8b3213fc26f8501037e071c2a486870b560684291852b0b164c04a1b844721ba137c0df81c7034213fc28190cd040608240b58be718c6321c0b8877e82d72fbc26f81bf038e06840f78c99040613fc28184bd08ee2e145278b770b6605ac9ed42098d66071c18384df037e0684101850317422fac6328c31191e32040b88a5f14522924528847d05d21b2c2d990648407080c64683e1041231ba133c50109fe12f45cd42098412080c64683e9256a2f12101d2bd040508ee0068bec8463179c2f48c73261e311a104c203193e0f9c646420389fe140c8669311040631ec1f98bc084070fb41f78bcc83df4d4452f41e7895a44ca0d7c62b27f104ce6ea821d1e79039e2d185a90c5d02ee30f86170a6902e60c8906681230a7407340698a8200fc22b915a804b18d40998494802710049da400b804a07b4185818f00162024197838b06662054408880103b2053400987590ece459c8ef4013831e01a405c80bb0016009440481ed066620041c58811029a081c197881503b2008400980a30ff20c2c0fd81ef03f21c440d781e70122098c164880c83cf002c0f6802510120ccc4008093103a0cbc0c7838b1022081c11b81fb03f2397412d822b0b4e3c2a048c1ef001607b40128809066620040fc81fb06161fe4010801301460cbc40a81d9031e0e2c4088207029a01a405d80b9035e024437387430e5a1b6c38e8093103a079c10481f10a1e099c101901f057a3b72101c025001620240f6832f031e08dc1014209804a002c40481ed065e063c1c58811040e08dc0fc8e6f0407169c12d41e783f216641158e490f3e0af45d68202835f35246b7817501fe00ec072947d0db635fc052c71d280101a60058025101207b41998801071620440a6832f03ce063c103881503b20cf40fd81f9014a20340d780691da906be0c7833d03f208c40da40a58016009440481ed066620041c58811029a0cbc0f3881503b2063c19e81fb05d9002e012800b031e0cf40f681fb004207e400980b5014a06bc454832506620bac452883d014605340eb808b03ce35bc0da8d7102420afc16788a0835f06bc36686c9117a15cc46041af868e07b418594a70ece1d7c3888753041220f419a808b035e4d7445c4209831e02d40f6830b0656229492588b923b2468445640a5831e02d400581ed06160084009832f07160ccc051823b014a211410386cf294e1d7c86387530412492c34f886523be052c4d891a110a902960f6832f07160ccc0108013014608ec0c7808b014a1d9c37f93a0814b02940f6423b8476063c05a833d03f607e4376884b11be022c10381e71ade35840da82c302420b3c463423b83ba075c4254231857e0b0c76b41e7831e081c0f6830b0e7a1d640b4c2090d3e477a034c1b505823c12012c0250bc201a40fd81f9234a08ec5fd41539a9a365c1478d82804b07b4261833103da009403480210026028c19281e702a60d240b48d4c83cf07e46f3415382a6081c0c741ab8cbe4f2a012c1ab004a002c0f6830b031e07ec01081f9002608c415d915105a20b3c4bd86af03820c2436183f703ce25dca6791d7014508c6034818f03f607e4210823111b6097c10382c705363972118c18f046e096c21081ed0042004c19880a303cf009403481ed0616063c10381e721c60b1c2cc873b0536)) (q (ReplayFast.packedGroup 6 0x12f413b47498e921dfc6da821d1e551dfe10f822b1aed1df62c883dc8ef7198c26d476586820d8c14a41bf895e06fa3acc2290eaf089c6e747558eaa0a641408e048eab383c1468f428e93354c75782251cc91d0e7368d5b044a3b3a39ec6550c5a09da39dc4a5156112462488a148e5b0c3c57e46ed8ffe0382374c1bb23751b9e1a1812d03a51b8692b86f28db704bc0f18527027d1b0e089811b0e3d1b066ff885b1bb91af6893858b08211ae638f824481d30a1407446b3a2761aae09c84428d4713cc34ec18103a51a6690585f30962188a32bc631096a1952322c6450cae38f42348e1c8caf11442298e248c8b441c72246358cc20c94348463380f2074a30fc53f051a4a0c3ee8727269101a6034886c8ab301a42ac461780d24aca307c0691c0d17de0348f4a8be301a4aaa45df80d2553a2eac06920bd174e0348f268b9b01a43d645bb80d2546a2dbc0692851160603493748abb01a4a58452780d2206a28fc0692895145e03485f68a0701a42f8450180d252d227fc06929a113ce034938e898701a471444c180d24e2a25fc0691a6512f603491f4894301a4928449980d21fc223ec06924a511ee03487f2888f01a43f3438b80d241aa161c0690bbd0afe034908880b701a402d429580d21b020e9c06903a5099e0f194ae849b18bc32a42319cfa0af472b4203885a29ba0e6c06910da0e920dfc4a7157d06d62528b9282d7154428b4069975601a41d5824d037e305c01882950a0212e43209121036a4bcc8ae82c30a7e07c439187c702d6183c0e6820318d507361d7933a82d708c42f383af190d01a60b58c9d09fe073427e806926124482034c1bf182e099c2238295182e486c034846f052a160c39286f50a8200c49379081184e4bcc98f8be684cf09340df8c1700620a5463f853f03e21c9437a8266839b305c14a83df25c6073401881bf18fe14fc0f887250dea0934133c1b5210231aa0e6c24d037e0e2c6518c1700620a5429f81f10e4a1bd48408c8480d3179c03441bf982e0a540b58c9d09fe06fc890847b039a099c63a92e307be13f43428197195a08ac5e541cd89fe05ac64e91210942126427e82bf182e06fc23d81cd0a061944a4092290a560f54858847c894305ac3428c9c89330f7c60b81bf224211ec23ed2eb052a1ae40da865112ce0eac9718c6e88f701140758c9a857f05ac64e84ff2679099e1d58267057e322223cc14f2a9111de2538ad6888f0a546148c7f0a8249ba21dc407239106fe0e681bf0cad10862b2853488371494311438b8a02140c99f83b70a324b9a1a4c03124be1dbc01892ec852b0a541c58c5f0692314c1508c0c86930a5420d8c2d069231041c58c5f181a0a945ed80ef04fa05ac64e868b2536316c1128bbc88370a541c58c5f181a0a945ed8349188209f40e686b905ea0b548f343f3803e085a1c5d121052a0d2462081cd0d720b548204349852a0d241438c0c86b30ec40e8434986920a54606828f02d63274344829518bd0d2614a8c5285872ec463f83af19150a560b58c9d05860a54344834918460a745e7434985320a6c60042c38d72073416a827d02d632741ac834905860a6c1498c5118d2479c34582f5196a087c61e42c386b20d240b58c9d04fa308c604829701de479c607929b05ea1a2c1618bb486b305ac64e90410d12310c604827f181d0d5e15e8052869b00c46504295852a0d345ed829317bd0d3614c829f18a50a566068bcf052a303a074c2bd01d10d26142828118450bb614092e2858f155c1d441d188ee07443bd843a857f326c1d88baa84cf140428194f2840731bc1d78baa83a311dc1c741b58a02140c1dd94f282d706d40e681bf02d619440a3416b839a06fc0b58146838f160c2a091c327b905ae0da8545040613fc0e8853702d61acc35581bf038e44842dd8bc70aca099c34385a3060a14d430c82bf1886303c1ab904284cf06d489082c709be1acc35582670d250b1e163824c85d7295c2538a5c858f06d41de854d039a06fc9404267855a06d40b584df0a8a1944311852b082e4cd4206424d839a06fc0a34203836a4bac64c845504062fbc0e681bf22ba051a101c45118dd06d635586b309be1a340da93190a064b4c6198bc5043a305a0dac1b5049a32649798ca308da080a126c453194506d62cc81d102d6137c35986ab09fe140c34885a7061632340da8a5514b2296c25f84c10b66147ca06832514560ce42818a550b661b2c2808a57039a1ae42e992070f9218ac3a98a1d159e0bc20dac6b30d56137c0e88691061605ac2d385990a0213fc28184e503b62e3c5c48b950d9616cc8b2940d064a2c7c19c814d049a106c8fe87bb036a11ec286424d89fe140c5c482670fa61d749b491b513c60934545426789fe140c1338b88857f074427f8ad909ca283a101c2bf040507460e89120857f3004229846917e62f8c1de91188407117c5fb41d182320bac16392f3032a0c2c28082ed057e080c3ea8769246e0cc40e88b4a84cf1b2c8764203858e065497982ed057e17842cc85010a060cc40e88b8717220d645a541d18bc24bcc0e881bf06920d340b584df081e4574a908203094e3264642826719190d262f0816b09be07440df8349081e0d3698c80e10d7a0744122825a869305ac26f83fb008a15dca5642ed858e0654176830b02d6137c35986ab0a02) (q (ReplayFast.packedGroup 6 0x2e4ea3685f5128703dc079894304e92e3e7508ba71aa90e361c6939892bf1b544af4b89a83e140a2c8c58d0b2113fe3be937d09fd2e169938aae9703132c22043e99b4e0fa47e04b7b888e20e40f64b0f961e52625bbc6d10d21226e1a1889a82db3eac6e0816d1c652c7e6fa88188d7b148c28d852b0d792c4605d88b4961f37d40764af78c3a1a52571c42f15bb1adc358860110090e3683e838c90ff104443f841695af11448104acf900a10ba562c5490cf2183c2d54ac380ca20e20cec1b903391d9636b8764869b0a6c1a64abf87624202433c31d10cd024622d809086df128c1b74aa783764342293c1e30a4d253e18c894e9157072c45547c98bb21f22532c6c524ed297e09694808c6b1b5431a41e78d8e079a3c8c12b0f210f1626583f90a360f6c00f851d08890d7e1af83c4927f0c7449f47cd89f21f3240cc3df10312966867901294ab55047c3459784ae002c2cb4a4faa662cfa137c80904dd28b67d78f9b08de3852514c1c71f95288e7ff8dc107ca3f32449c45511263f6250ad11309b9278e16782d503f621b240bd417102d20d641a82d715ed27764ee8a990f4e2aaa4eec9b715f62cfc9f18a52936f0b7416c8ae892fb3e1c7b683ed1f0925ee00a865492f30f8c7be497781ee074a1d6cf6d075a3de23ffc1ed0ffd25d6aa88b33095a2caa4b9c52b0b2625be47282948b2f16e42cb48919e0222448a38644836b12ac25781b48f971f2c24380588c7318e414a496d8da61a4a055c041023202aa4b5c2b5065209ea4b4c095013600a24b2c5032451258633088da92bf197c14a411d8d621a4a08ac115023a00a21a5c6c9069522c635788b092bb046c089802892b3538c45f4957a4d6110c33549558ab2227a3f2cb0f062e28da03fc1c100fe1f924a9c317140d2546187831d1451253e187831d1409253657e8b368413377c104494b9e62087475d49178d92245a4a4cb5d094e2d8a4a3d4511f0925166e2821d1e69250e1a081d2925324a467344f3808213ca44ac03124d90ea649e8499112a0ea249ec057025e0ea248ac9151cb1247e48f821f04523b62494c92919ed24e67878e83043e3d9a49ac93519ae088c66e4935843e08a467749339b863af41138fac8eb335643ac8d9e926335541148d9c9197232c1734091805e0242496cead1d720ec4670492984363432493cf3304363eb2492ce6704463a52490c09d005109861308052923f39241118e4e92373c5410d8f66922b3b7410d8eea92273c8c750821f1f9d243e679821f19c124362c9821292170d6c4858c37183d242e112822b1805241e9938aaa86b311341ac49038bd23afa47ec59305291d5e7da87571d9523ee75c9013045636fa47cc2271b2923de114822b1b1d23d61158f7491e73a246c9822b1f0d0fae6cd83eb1f3123c6672822b198523be80f94671a9a087c6b848eba34e2c9a474c12f0c7d0be617d88dd0682156446e82f90399239ea4088a891cb155431f48e383d222fc89f48df802e325a46ec2130422148ca1948db8da61a3a15bc503097a0ada46cc5fd056116962d085a5015a226a46bc8c1095e2af246ac023164d2026404878d8f1a0a6c71b48d38a3e4d0a168c86d05a1234602294aa919f01e49dc48cd85ea09d429593668b2f165c29a48cb80820512400c801081923263628648918f33fc7aa83af1e9d220e04e809706e9052629e854102923b4a332c5450ce21572184c3090cca220a462cde1177e06a402f8de1177e0ebc0d448bf8236201a45ec2dd05ae288a45dca3f140e0b6450b48b98a861a0433a855c9077010441d48b78c62541a45ac6b70d521952334c6650cd220ba446c341052a0afc44648b18b2e20aa457d0131a4e0ecc7e748ad8d5e22b2420c8410ba50bee2c982fa915b165c43648ab81e61dfa335c66b278d22a628f80aa914f16a42d1886c85f70bec10948a58a2e4432451c3cf0dd522860458a12913f01a41d3489d8a06188c28c863e90eb19dc43a443fa7d610fa44dc86d052922660328334912f12cca8a489589660502012c1a70049224e2358644912319142378f00911f161c446c6650a6918e68ab86390a6903f63f080fc911311bc6e848879392279c16d89b6910b290c5b38b6d268e2da219dc33b016e50ea441c6690a6922060f584f290b3085c291885890ff132c98b487b88b211bc6e5487988fa443243bcd3b1a8a115c69f48758d060a52439c559074921b631d86370a6921a6338829490cb085c295827a8b23164414a485b9c823f7242cc52b0c7d212e2c58534908b3a14746846b1bb5210617c81d2907b08dc0c783450d02168c2d485170a6920e633a8681052920d657382d9166520ce40f8692906306ec0e486c3027d124602b8490905b078c0ce48298cb614d2412d45f14852086049808f131120760458a30903704ec09e81d2903303b4858436780e20d9c1084815a9fe13f2408c61d101b1b443474193838606ec0d04189832606240e948098f1a378a400c0710b2a43fc41c83dc8ff31ac43b986908fe70a6494a47f183c61e723c1c7831f5d1f9e7d08d0b075e3e6a3eec62f088d1f5633c85028f93507c40147c181de00a23d7c0df01ba074a3d6c0ad0d191eae4da89d905b6270a3d3c2db11811e7e03284468f2f198c26a478d85320a7475f478b8a7e4afa24ac7cb09291e0e1528e148eff) (ReplayFast.packedGroup 6 0x309c8d242b7837a15d417d8561056e095c98985e12836304c1d28b0a8b2f20c412242b78aea06f415b827d07be095c25c941b025e30dc2bdc00325c6305217dc257224a506a15bc27d07be06f42ba928921e242ec44f826905f506f612b81e304aa0adc3e2824b0bc2211424e81bd0152469412b80a90bc252649868bdb2276277447941bd908a178c2b085dd0ad6095c00581e304aa0adc3e28335111a189412585750bc215ec8d281e304aa0adc3e283350cc215ac2b085dd0bc215d412585e304ae002c4468625108a15ec0de81b7061212f42cb840112ca3bca2e5c21f1bf115ee1ef813d093a078c18581bb03aa095c2e59499261a1bac206841109be1a2498980b9266e0e94015857b11b62fec86b93bf27761c840f848dba25a2cac554947b166521160f18255056e1f1419a824b0ac215ac0db85750bc2095c42280a9234a095c05485e129324c345ed913b11f623cc46d84af15f6230416b8b3e91b720d455c4845828a095c00585e1108a0c24077903123492116a4c8c1708211f1615b81bd08f7178c2f085dd04ae002c4b2881f11b50f2654b82db15510b8e22c9030856f0adc17185e123490ade17182b7061615ac0f181bd036e15d412a85e30bc2177412b800b015211641ef847b093a04f4194881f097e12e431281390c721224458848d0b9a15ec0398401014600ac58583c88e431f1439043c984fa17842e5884507922bf49718ae71dda0af47a6447b83c6095c05483df26260b8c15b827d0ac215ac0de85750bc2177400581452686304c03983a5081a09a443a88b105f72d9c7e592e31d710b8e15b830b049615842b581e3037a06ec0db81d50aea09542f185e10bba0814a4c82fb0dd60afc2088bdb05c6127409e8cb70652084c108857b003e11ec83f84df12f111ee20882570016172c344877b0bee08241e48dc10456405a171c2fb06160514156832920fe237426f826911d50afe1949298856f11ec2b0856b04ae002c0de85dd0bc60b8c09e82b70a6a0abc0f181b70aea0afc8f58459187a173222cc011275d0afe0f1825701520f7c98985610ad6002c0de85dd0bc60b8c09e82b70a6a15ec13e824b037615d42f0929906ca5264833893b057e1bac015897310e612242e584590fce0f24620c229277d11662e588ad079208a49718fce87933af47508de31d6e11641e448ad9c2a3a547cd92871f4d0b8e2b0856b03c606f40dd81b905c611ee2f0893085c7051408985e30bc2177412b800b182e11ec054807305c6103462082b10b9a22b48cf4c418bc617842ee85030cde165a61fc0a101321f8261ec139097130e609d8c378a3e2b82410c8211b7130ce69484571a4130c680684591c6920ce12b800b106524e640f907e908b09f412b925514fe30c442292e3127130c659589d527862db2605c01901a203ca49acc0b050e30fa40ec81d138524a6a4c840e91b324d4494488991b2307a378c8891a810f2637883c891fb4a9447e9366985b0a447a043db83564c5a03bc07707b501fe0e4807e9857023c0498afd130d30a63308334984f092ca4c49798a0e44b43d98b35225e29ea3b8c771184e0fb44bc47719eea3e4c1f08f7e8de31dc437849479eda4b8c74449399e223dd247cc8f9128e24e24b5c96b0571309e7b983e71ed5308e7238f8a93d334241528cca93c327a44f04c219e823a141478f76983f0ac496a82b893d312b424f89e894ab13f445294fe88ef23042568476860729547b642e384ae002c1a0888d0d5e165c25e8302824b0b8c09281f09837306c049808f1319306e525808b13b5306620580a897972f2c7a1489d913a0a5260bcaa7028a303403881e9119510c62488430982716f412b94e315c130460ca81ed108d303e0fc8bc4981b07e40208071254a1f8423d4c0986aa0bec14a439b8736016244fc557113d11e6365847896372c6c3968b32980b0a9c9864c039cd2355c1128ec4841f083c1224c01852a13042e4447788ee23025fec97304252fde2e3905d019e49125f9c4c10a692fc60ca80a897df21b416a4bed82720e849c0855b05a92fae1158daa97bf171c5ef4be7845640a25f1c21f1e5d2f265e48e530452087c78e4bc997923b2a5efc0cf04892f6e2f090b0977b08345de426d84da43fa165cd5f059639c24a3c2230452397a48dc58f0b260e2a355c6ab255523e648d8e8e8c27184c4a388f91d1d2f660e1824497af03cc13d48f7808a52e2309c94711ee3042306c17f26cd143e309850f0c190a861508f6497a701c45e8c23f28852f3e7898f87179b087c7444bcb9f120a3c7444bc99cd6088c74b4bc58c96111a5e0c31922592eae045935c962b03cc13c49479b1e3a0c1158f6688c3251c7b6444f900a10a206cd02f01b2118474540d9a05e113c06c49339c3e38e42288e3e8eb31334269840e8eaf1d5c4998758851b3d241468e1494470a84a4547838f063a5250fcb15143d0fa65118bab07d12ef638f8386926708b448e4931926624c4115822d1d29240e4818e7a976f353ca4a4bb59d6e115c75f46c18d823aaa5d8c44d1b511b06752844d1d450a2e14586c0975b2ffc2164bab87de4f125d3d32904890e561ca83cd0a6906760e0819c80f7056c03d4ba18cc613624bbc191030e074a449c6b71159224613c941f0b0103ce07989768c8b2244322846d11252e6e9c8852b1c31)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x96c1d5800b00f60a5c0d183bb18e602f46fa8345056209b42cb434598d21fc44318bac8347002c04480a7081e1624096919f059e17e4639407b83c640fc1a281a30e1601ea63aca0f155e0c7435d4345a23e40fc2934089814e096c26f8345093a166400585430aca168c33f85351062088411f84bd05623da404488c095f72bec5144c738a86108262ac5c7072e228a624c5d70cbe460c9944c43989214748894c1d85464edc7b44397872e310a5d6cc1d04412e9e7e692e31d7501fe436807e94570c3c51547819df61e047f64b859f364b8c74a4a259046068a4a7c31f129e0c4c5124ad785aa0724122416f97a20a520b6c16f02d91b8e07786e2953f40dc7bb46e3a76e2b5c13940a7814e0ae408c86e285a710b412d407f80fe0b4a54bc46319c5057e2c5815f21512a4e08780a9240609ea4a9c3f30529236e5d68bde814f029c371c543186a02a411044c58dc62b4207bc27704ea03dc8814221844231cc26247f1929e254c54f44eb941e2b6c5638aaf15b21b3427544e3811e2602121c243280d055e120825a814f07bc0ab88db032e010428494ed274e466c901911b2a3248ec0c0818d0082029c03686e7052e1fc454b84e291b7055c08781ef03c648ec44b82a30e5e09dc5b7910d08ee411c3f88a972086236c35d47f188ee17c462a802311820b6c3968a928be3236c5c2415790ba044408b81e303de48ec12d871f0be22dbc3f880bd0346055c5d347f190ba045c088871f068a078c2cc84df030a1fc43738297118211dc04445f1a64a4edc09685f098e7089c10d8d788443355473382211d29223624f888c8543077c4d142978542554c14b829b1d29297688a8a5d16a210f45bf4b13a4aa09ea150d55305423a22447c1df24410c1e4478306811302243db87e30e1a2a743818ab4943b287452e82db146d274e4e98d168e6b1cd40a7814d05b62c4a637c0f304e531ae0e786bf0dd531a674a8d0b1f5e311c7744c65894e2b22631c6eb0856170c1d34c5398a611b42298e2e98bf13c44c04171900a1baa0b7c17102dd316e6f18eb708b63afa62bcc532016116c7194c55953e2acc54a83c31561314e71b900f08aa4062628ce3f2056116c80e4c49a59e056c5fe45058a0a40e402c4c478a7e49ba24ac0f109293116808901508a64022621c857085d309e1a08272904f209c4854a2994523ae260ed317081d228e01488571145156e2ad9212982f1e047dd4b5f8062017256fc00325c22ea2419c82b23b505ce2538ade82e305c40b98d3c853f19b433c855c851b20cc0144287851a0a7c1438e049447076c286450583da288c13342e985d21412323c6c70c8d13a65208b5b09d22d7a609cb7f094e2de2603c67917132e243114bfda2264b3c292877a97b7121c22146bba7622aba24bd0fd0d76125a144c2891bc5215e0648856817b1aa405e45cd81e61732284c6a70a112e7660e8ec896072c0c583862b17392d7676084571d991826062853d0c112d562aa85de960b4bbc0014afba02240542348fca95e302b43484ad78bfa493a228cad708a22bc2127c517222507960f2824e95e353347554ad79da23b0c75349d39a5a344c2298d1a89c72b642718ac683cb079456b846913a52b5e0f28ad71fbd2a5e27684e11595125e097849708971a9c54b424f9d32093c7f1844b20492a6e805901908ae3f3254bc6af0d6e18e2511c1a302ae1fea0dac1b516cd03e607c932288a311a42288ec6867b0cf4a8e4943928609da4e9c4531fa51b8637092aa8f0711a475f43e987be315427e83e885471e0c5118ebf0546378a4dbc7fb222d09fe13f8293180d25e657e8aa892a3477400e43f38b260bfc1f985cc9217198c26e410d8ae604323b2c5dd0ec921ee48588db05ba0b5c580487790f621da485c8db15da0b645a8487b90f64b1c6d848fb92a2523451948f3802e4ca246eca1905b6291a46dc8c1155e0b6c54d48ab815a1a3a446cb0505ae2d52422c06903a607340648028906b2bc459382db16c520ce3f08058906321b48cf47c580a2518a1e4d27118c10dbe5938b5b13a62d8c5ae836f15710bee7918f2d1e690b8e08c885c837b1f8488b410d821a17840de91a4856f20d41e441bd8bc215d40de82b7021a0bec12a82e3097204e424e8c2717b624c4479830b15fa11ee59f89b715550bee94490f12176227c1348b6711f50b8e08681bd05f604642ba81bd056e043417d85e105c604ec8d2847b068a0d04612800312624b2c46e82a71906312462b8369175118ce03a863288f724c412583290ba50bee2f185e10bba095c005813f0e5e4a9c09791a512e615ac2b0824b0a6a2ff4281817e85c7095c94490f12176227c134882116ce36fa086c2b704ae043c0548081037a15d412a85e30bc2177400582e305f61f1408b8195027612e49d380a70272005ca71851f192e0434585847a8f8b06f42ba941a88f723e481a83c98792230217dc257037a0adc054857510610b8e0a292892176305c81e8119032a25943bf8bc91ed211da15bc5e10aea06f415b941b05c6105c2088199184e2eda171c2b70aea06f4a0d85e10bc606540cb8832856f17843e282b70bba06f412a85e304ae002c17d82e3027e448c39788ab0ad6158423d8309066911ee2f0890b08f50bee0de857505f50ade2ba81bd056e20c608c941a856f178415b87c58822) (ReplayFast.packedGroup 6 0xf7c86b891300d63afc670805d176a11a496784cd1d7501ae1ef81c70b061c7439287870dea2d7c6798d2900d611a468f84011a4906a602084f303461fdc0d4849ba5162b7a07ec253018604ec05f875501ba07a406980fd07560eec24d8545178e51942f8827d055a07b445f80730a3e30940018c150af6150493790aa8be313cc5dd81c5184a000c60a83df0c0a2b9446c449b81fa0eac061813b017e01043aa80dd03d2435c0d4827d0936172645480ab184a000c60a807324de42ac2bd449b818602fc3aa80fd075607a406e81a9091b0f7c13e90d701a6244c3998343a5c633820d4c04109e6415c5dd8343038a0d040018c1507be181444092e281fb030c09d80bf00821d5406e81e904ae528407e85452a9a0ab415585790226155c41f806f0a3e2b7c5838c6681fb030c12b8c95294a04ec05f875501ba07a486b80fd04fa06a4a3288e30a3e309460a8adf08f749bc5d441a983d202fc06e80c3192a03f409d8041035250dc45480ab22121afca7141a98972123424385570186095c0f480bf01ba325407e827d0eaa435c12494a514e60f7c04b88bf00920e7c2e481a9054e11ec17d849b1226086c5da449b89363a5223dc0d31226071c02e8ce083530f7c13e81e903521e740018c15160a071a0d4c2b107be034c0e288750352114454d82fb1226087c234901a8353435c63f891281fb01042799057038a0d0430288810fe2319a061c2530185017e5df81a900be3782061c1e9027e04a4891872f017e1d5424e80c3096e0eec23d85650be203f415785f5191503f62a281e9027e04bc95391230e5e0aa407e93730612226405686190cfa25ba07ec1e9027e04bc09592a722461cbc04b809d01fa2394032867d10d117c606184b7093a02fc3aa83bb08f64a9c0f4813f025e037438c812922461cbc9148c9128da43ec2f885ed0fe117c62f688ac88f7448c0f4872f08f60ae4151869509be17c488187f1145911ee1d581e9027e04bc09492a722461cbc06e808108f60ad40fd88830bf2019464f896a8bf3110c322830b065241a439a447b861607a409f812f254e448c3978257191e181429585330bf2110c441871b09be21d42d6877118ee32c46f88a1f009e44b4938847b117620dc58187e916b11dc613785f08e3741a4322871b07aa082443d87711939030e0f480bf0eaa1274a0d86510c9a07a4953813f025e448c44f941b0ada158c58581e928364a9c06182b503f61e7a061c26f01851d561de94ba8e9318742d48c888e6b13f41048a5d0d8e32744be8a1d0e6a45ea2c9cf35043e3afa1f4c54d29e9038629b89210411030e5048aa922962af205fc1e901c2030c06080bf292e44fc86c90c5197e127412b915d07d207e4a038243293248e440c88bf0a46146c2958593082255342ea8a7304a612cc3e59113041213f464e43e984ae43140f490d901c2030c8d285110eaa12cc06080bf292e44fc129856507d2019445f853303da0b24472883887d3150c0f490d901c2525c89f915d018602fc8628cbf180e0fa43458749060f07b418343e9896612743a48b7512ae110c61783e919451d2619a82208a23150c32686530c1e158c1e4c5c916f505e62959324829323bc0bc8749029201441e48b8e829305e428881490e65328e1048c9d953632723aac1e901c2030405f9497227e32fc12b94a504a622fc64a87550c0a08825bac605060112a65ad8b7516fa2de42548b7e99431a0c8b54c9f8bf221d264ecde51299326e57e8b30993308b466e4c958272531425c4c9390f2507c452441b8a32106a648c72f22462e4c3024c8f8e5e448c4a18604991b197c9f54c8ba20609ea644c1ed015a2dda643cafd14611c4e277871290cb01e407982fd10c9301e12b854921b6301a642d12d1569320e1d78e2699034a2c1344b07a22229fa54ec097013a1f8218cc319063e28c216bc2d705ba2c1a0b9c17311811e9e3d38a9c98ff01741bb81c719c11dbe68c821f19e10dde6948ce1051e33f202ec03306ee1dbc02e4755a9424eda2f6c7550bd931ee1098523278131d60bc8511075e1d22274c4e911d531ce30281ec98d309145ef945a87d70fac7d246e58a7a1b92632c1ef1429253e4a787f0984f1ef455a4667a4d643fc10b866709a91cee39d8aa885170a2c18287f0851307bc61a8b12850f0a1c73d82891d29307610f8d8097f331944604bad843e3c62012d1e10049285696c863f158925ce96c81ef275218fc41c49639aaa37141528d3c8eff309c3bf495f947e129c51c406d80da034231dc63b0b7524de3aa8de3050639ea49ac2b10fed230e16383be8d8706ec0e486c3028522c615193251ed116961a185a49103490c151427f84fe24d206cc49d01b1218e06688c286470c8c8f8420f867e257a063c0c7041d212e1928bf88487163c12147c183f61f023fcc1f910950ea60058257126d0e96005825712c50d861d483a481fb14cc07e410186c204023e5c66314291c2e00687ca8d471adc45846658b1e25ca2d2c6d30b490d1633e8664861b1aa43fc42c180821a8a136c30d0581068e19f888080f70cdc03d80a70806102420584b3093a002c12d8543077602f43c881a308b209b42c58c49224a20c422082b90c8a21ec1518c7484db1ae412280410dd1068e61f8527223d01ee1de833700f5022613e8c1c80f70224053840f0b12)) (q (ReplayFast.packedGroup 6 0x26c088811900be072c12b80ab03da030404a896928ca4a241dd809e818302ac001809b0222046402f86b50d5a025494d86908157017c04d8003032a431204fc65106c9026e02f81cb227d0256862805f800607a40a4809b00be0464055405f8006052404a809b028a017c0f6837480bf000c0a4819b030e027c02f92af012a026c0f4825701a61ba488b83750f3a04ac29781fb0a66529494593d910f2194432282b521ae11e202fc149000603040f6819500be0512060c0030292025404f809b03d2030202fc0030292025404f809b03d2017c0f680c1908e26dc1ba88e701820b0202fc56f096e0eec0a4875503d23a6c0018095013e026c12b80d3061606540cd872f06ea094c4b983330a6607ec374872f096e127474d83ab08e2080c86b887b00bd0a268d38aaa8293000c0f4825701a609241448119022e0444a4b90d9197e1bb40a384c3221207e4299915d2a9a0ea4a52851118ea05221d4c1e9292e051c00182890232044408b86ed0a6655348ae825721b20924a3982c903da32fc261910901a60eac2bb84b311ca20e40a4c1f902910c2643d8477095a2232144c1e9292e04fa055c111015506a635486b10d1d02ae60882c121061ffa02ec44908be403a001c0032512092402e406589222d74360405d80ca02ac47b80650156000c0f482570e9a051c55390f1025204b4a4b8499206201740fd82a720822a740d4856d11c20a2440841a9a9422c4a02ec00303d2051c094949720621d3485d8c81154e126402e82ad03da2a7430e825714e64f64275405d800607a40a38129292e40c43a690bb19024a2c158830b00ba158c2b688b529ee1b440d4892b07522144a6b892e8353000c0f490bb049e1d340a39497008204a48188c8121e203fc12b88bf153a01cc52a88270351017600181e9028e094c094949720621d3485d8c81025a2a9c12b94a5294222e445f8a9d10f201cc631805d184637a457a859d106902ae001814480cb000c0f48257028e2a9c0a290f1217604a4a4b856f0aee01941dc93950706147ca3481ed0936135c29b87a3202101960f48003028e525c2b2814500822a9c279874d077e24f405580650f8102ae001856503d2051c1df893d154e525c0a284f30aee15bc129874d01560ab40f688bf00cb0194a7140ab83d2000c0a39497154e0514279874d093204b485d90f1056215ec0558a9d0a6618fc1ef827d061207944ad8a288613019443a40aba6e602ac184889929c515ee0f48003028e525c85d81450e9a4b3c889866b0a6622644ac451fa92e2a7495444eb96ce2f22254cdc71761126e9678ca11925124654b86c0891b15641d3447b8f7a2caa23cc8c511650d96a509228835307940d44361999a3a8217fc4ef140d017e02f86ba8517013c681427fa26a2322101d2a710f2191205fc5b5017d06a65b58a4308f22da207ecfe51a6a0ebc7fc40e193762f2a05fc1db0ff901266389072800702fc0018049096a12cc07e404983d202fc06e8003254a0124279813b049248fc1b28841102212e402480bf00064a9406e81e9027612641dd946480930a2c1298049017e000c0388bd1254a09241b285d4809302fc00181f90352220c58781e904064a9406e804904fe0ae438c807103f20dd415781e9027e04a415c85f50e5e09ec17f91b304fa010c0958bd1254a092491f93370a4618fc14a867b01c20afeab78ba684ff012405f800303d2448c39780dd04924cdc1b3852b1285012605f80030092092415f404983d2000c05f8071244e1cbc5e892a5261a09fc05f800300e207e41ba80430352220c58781e9027e04a489192a501ba092491f933721ae14ac2f6940500910a2e097913e835302fc001807117a207e406e81e9027e220c1dd81a884ff19f444e4203875602fc001807117a24a9407e864d0ca6175433088fc81fb095c53980fc835304bc0958071270212440d4820311b643fc84386d1097106a69528071266e29bc291836081fb092499b40c395f22dfc16d8b36813b2cac57982db16d9025e2368de280bb12a45958af316da0b6c181404983d2095c06985b709d632c450f8df1009e2252001c0bf009201740208f3902761d5406e81e901a6027413e811300ca1bac04b9437115244246128003182a2b7c2a0847a812f09f4124875501ba095c1ef8097107e030c25a84b70a220e8456f857a818709f42a182570af20eac25983bb0af65194471853303da0b244728ac2813b010479c875509e6415c3fb8bbb184a000c8fd8c1518d60f7c8848adf25c62b9413f8ba480bb01242a180bf03d2095c09f872f224604a402e947d03f6220c144405d83d204fc0978129017e0124891872f04a61d54040835b0a86037412b805d26e607bc96c93a9015a443464789430baa3194145806b854622b202ed123012e02744418fc718e501260f480bf01ba1d5406180fd096a12dc32881a904fa435c09d8041009212342e4404981fa12dc25a80c3027602fc020875503d20124a1b849b115101260f480bf01ba1d5406180fd096a12dc32881a904fa435c09d80d307be025c035804928ca0174a7986bf0006305463586ef038e225420092cf13a501ae13e90d701a6238c94585332776444c0358f21112901ae13e876f1866071a02ec0c3017e037440d80fd096e07a43aa84b50ca206a413e813b01a60124a3294f30832) (ReplayFast.packedGroup 6 0x7361ad81cc80d30d6c034455986b61562161c35b0585185e1ad86168c1f0d6c30745f786b617da2efc35b0bbd17561ad85d48ba70d6c2e945b786b616da2c0c35b0b01145e1ad85168a070d6c281450186b614023cec35b0f3913061ad84c0897f0d6c25f44bd86b612f223ec35b08f90e2e1ad838a80b70d6c02d429586b60a520e9c35b03a5053e0a787a0923327540458a429003090c400490d85b6286246dc46b11b522461ad8891003e302a101d367040523f60458a448f13003c3c445c18b822c42478c8f11a5d061e0c387fc91eb022c93148e780062712327c6190c4214d223fc26f253e17b21cac385291d05c61ca817088cb118c2328e36802b0d6c327864b0ac6183c00a43e188fe40041f09016848737d4a4c824291cb0ff4a7548e386b6259246dc4691c6d001e29e80069043000c410431986322aa418e8a0888b7116c46d8e9d04563ee246dc227045a3b4a22dcd5f1baa08a46d1410b88b6042a43ec91d1f69218699c805289271c8c3e3849286b74a4c1ad43c587f20f1242bc6290c8d0d8e001899e86b70d6c1b14669890e53ca1b1d0c506c50d6e040866906b5088e1118229043637ea111cdeb0446375a420c84110c11c5642b842a8dcb121c5c0801f29dd0ba636582e888ab21f438a846d08aa4082062c6e501890d766418cce82d70d740b54841908208a45d648419cc6088c749483f924e3af22e5ce350b96378a01dc03b1bc600bc670433fa85e0cfa3bcccb91932339a218d4990ba62434a17843105291d263a48af68d2714d4056860f0d25101e20393b4878b0f143bc800f00222e6a3ebc05124e10e4638e87230dba1f1c1c885130fb11e8e3eb92f08efb000c054470b80064ed2160c0170e15073e33482c082bf1a1c0af4021804220fa03ac1cf00e907160e181c48b1f163c42046a58cd21df21cbc0330f450b2616488308037006c1cb43f38d4a0fca469c00318191266334849888631adc21848c9864a4ba2063c5c1018d1a760c686690d39223e0f08003111d14160f18504918b15145e241018212040245fc3f118610cfe19f8c088e17006c3854397801a0e5a459c4f5189122ae33488d29153155ca4f43f38d620fca06cc0d912651fee2a28c0e8fab0054a6146d783da078c512463f808a414a2c3c56f08410b3ea4890ff059e4ca22aec5a90aba130424844dda922500a167c00f2959057e95187d50bea08fc0af40cb8bc21b5c31f85e127b2161c2978543213207bc065877103d6418c3978265264a44ea065c1ef02724ea461a92d90492091441f81c303920b3c22184dd019607240dd872f0ff630dc27e8209113118fe2f0857727b2161c2a193a9115218fc12484b303de25cc50a807a8c7f4b640f787710daa0a54259863e915315dc2f088a90d0219e400180a69153178496c857727b2161c2a193a903de0a5431f88a9217a1dc2454c5e10a864ea461a8aa70489227614992e290bf078c42f4899929637022c9c593203500ee018803b199d223636386cf1665220e93e9588910326940458a0890fb1c546284007875e32cc003835090f30a047af486f8a864e4c5aa857890db251475f43a397be0e8c63448699fc234c41d78ff6826b04d416747658eca2a7c7ca47658eca3e3422b8f728ecb40dc2298f6e8e7b0ecc29c92c88dc7065c34a4447a402047422346698cd21b5e00192908cd315d447b810c8b93065c60c4363821a4a4214fc5490a3e0a7a1a0c02508850c060f190f703410186180806102890c8e437897880eb01d42e44305a34e2722180d20303c6018408b82e7060201c41058323000615cc12d42e78006002c17343018232044403081590006002c0cc950f298a0c141808771022e078c001800b04160b9a180c1590dc60c02182c6d706c60c14820873c848710a4121842a80c3000c1a08061001619a42ea823f2405018632980610006002c12d864d0ec9210611f9414838b07040e2884085170a2c770485190a208ac1148d6490a33bac1138d6c908f2fa4436483f8a6a1fac06344938bce4d02225c44b092520a62c38828904f007c007820b0d7120462a68bc28fff0a6494347f18a8a4b7a3f4c53f00624b723e5c5470f5b0ee4a7a47a387664bb23bec13d0ef91e7e001811108b11df60018c388ee3000c12d474d8c72123239ac5450ddd1cce8c2852c8e3707b436885630ada22aa38cc6a710f91bbe33d866f0a062fca1f1ce8707c63a3a376c66127a11b06291851b22e21eb235fcedb043e3bc235ac66b0d191ab64d58a6b15b22b6c1fb8aa28cd7197432d882e8bf31adc35f80bd158a04722f8cbed17b917269138243052915eeabf825a8a6f14fc14d92b703e110c60e4843086cb0d9448c4533a21a079228fc6d30a8a19b42d085d90faa2fca288c1a724d64862275c4a727f9135e1398275003e31b2261ce8511ea3642254c591180105be913816e893734e46a1821f1a6d124636880e70b4625ea052c72901490f9e7e78fc107ce3f3223fc3ed2ad90476354811c88f3413c06a41438a861f74a6340f5a21a444c07a814288e30a9c82b445f89f606921d4c46324350dd65b58b2b16ca11fc4ea4365974612a46d84203a1fe10520f4c4fb0d29072e3539542830f1a849e6414989ca2b62060c409080e1a52055c40919a1026e6298c56812b122c43c405f83561df434640038006))) (q (q (ReplayFast.packedGroup 6 0x16842dc896722461a8c485821102fe25843bf830b17f623048d38a0713463ff455945b98aea15cc25c45a18be212e22c0c96f0bc215d4a5d824b082652648d245498ad615d45e185490bba178c4b785e10ac2095c0058413079a1fcc49c4549a2ba1cb41fc86e929f10f9e1f083e689ff198c14a44bf87a21e5a1a0c6510ee629cc39a43238a7a3ec2154c9990b02007c0c480f28343247c48a419d9036011a012c025055217d4a629228804b1a1c00182a9253e0bd401291a482b317d4154862281b318ec0104025855219f433881550bea0564192845904ee067412d863b004a15340109448804b0aa40aa815908b240c419285f504ee067417a825b17be4c4c05480811a021a2433e86710616103403981a10fba027c1348341004a41a427f80d883430aa42fa8577245106760aa815908b219c40ce40d9836a22141918c87021203620cec5f5055209dc17a81fb0a8a12fc4499395021905662fa82a902aa116413c41558bea07ec223815506620ccc33e868906564c5413c801f033a056408783fd021a491c0d04383a01a3af47c38e350ffe3f3a0d0c6c107b9034612080d102ad06762fa815506660cac13a827902620b540aa832b0bea0ccc13c801f04ea04c40ac891d0312043c34481fb112615342064189847a08420acc15506564c842fa83330d1209e4008801903f6217a0aac5f5031218840ac827902aa4c840f1882d034213ec08740d18b7a03420acc15924060624310851b03c645643738b9283130624369819d070613ec4b7810c87071bb499081a4833b07ec0c4819d103e25b20cec189070604320c4c19d0cf60622166d04f26ad0676a1e84472461062616190a70a9219bc14a923b04b606742fa84470c4613ec2a481fb0586043c0c48a9304f60834377418989f607ec42382cd018e062411e80cf07ae224a0cec4470bea188c5e3819d290115262fa86a90b72063c9b0825a858719b433c85a1052a0b0c2a493a90d0e07b434281e3287a17bc3178241187e073c88f462f8cf2168434381e30d0a183c88082208bdf000c91e45a18b421a14343943c8b4317bc2a48623088f186c223866d0d0e07b43f585a10c5e0b0a3f5c6d10c3a111c33689730c2a186c0c78a148b73095c00585b8888f111c30d861513f6063c3f54a15800615ea4fdc61d088e19c4368897293a7003400b82e6938b53dc42c497d832a05123f5c3310c2a186c001800b12f9063e11b818f0fd5266611f942e92fb16e412d444783da185430d86d10c96000c223866f052a1fac2dc857a888f07b42b1844692f719f43388294833b0674344937e92f3043ca9d49778c32188440249738716238a4b7c575255d25a619982b892cb0ccca1e495b83c6448c0cf46b58da21ad24acc5e114e64f624abc5a30b4e155c0a146e3832a1b8a414d2d90a86531c41485d491d3219c0d8893e8fe71514281853481c7038c3f948cb8a9219e42d185590a69222e0ca86a48abb11cc88941f7857a0a040fb433f8aba3bb2109c213067e174c291852b025a23a2250c4a112410fc674283f11d1d21666fa825a8e5b4ac408645eb800608ea288c5e110dd0bc642c816e84bf204c14a41019116000c12d8101000626644458a8d05e21cb4538818f2a1e07ac1989063064a0c2c4fd8a6b14ea022c8be84e504be137c2788a8b150e197c28891831196361a080c88b151a1b2c3968a7105e2127425a8a890c5617ac53e950f03d60cc483189fb020229aa2f5c00313324d5c3df876905e2424c9ce85ea911715cc178472da98a0bc22f5c9fb00c229d2178c5eb0aea0bc22f5c771151a418c54781eb05e23a6c54484a70c4e1b145358101247627ea080c00313324d5c3dc86fd0f6a42fc3d987530f6e1e940ef888b01160c7cac4925b221e06c40d980b301620c940ba848314ea17ac08046df80d2325a178ca81151e12bc54786df151a1cb45478a81066e0c2c00189990d8e49843d9875303be2f94a5f81870d3e0cbc192923b14d629d44fd828505e11cb6546800313321b1c93087bf0ed21ee43e787b70fc629f40118afd297e174438182dd0616180c2cc8a7114d61c649f694c914e91b7e12a8a7d15fa2a3c53e802305ba0b6c396831d14d629c453a86df13f525562d991aa92a70c74515448b8916074a428c8511a8d1fbe44787ee853f1a1c0f6829e929743fc20944558d2a30a4346445388a6115474f8e36928b226c3bf4225893608941158dd6928722044d28aa9158252dc55d42f1829a0bc2229c45518a238dc2298e38927b26ac56d8aaf296e2b422aecd6907e23bf21adc35b0ab91a4e1ad869288630d6c218493386b62f5a223c35b088d0a7e1ad829e90df0d6c437463386b618ca377c35b0ddd1d361ad874c8e6b0d6c39a451f86b6147a225c35b089512a61ad84a882df0d6c0b7414386b6050a246c35b091924be1ad8b8890cb0d6c432409586b60252279c35b09e50f261ad83c892570d6c637492786b6254a127c35b049d17361ad85cc83130d6c0c4484586b621121f9c35b07e523161ad88c4914b0d6c452492186b62c5244fc35b113d1fee1ad87fa92370d6c48d40f386b603ca48ec35b12ed16461ad859090730d6c41c466586b6199231cc35b0c7122e61ad895490eb0d6c43a434586b60d1240dc35b103521ce1ad88b88fbb0d6c43947af86b61f723d0c35b0f5d) (ReplayFast.packedGroup 6 0x206c29987e108a614742208c4307a60862053c003032a04640f1800b039e30fc2bb80a68fd702042cc82971356131456d476583c6000c005895b03e6026461f89b688a707944688452873704dc1cd41f3825604fa0b5c1f302d5177600787ea8ae3155c2b84155858605522ecc5d9292515362a6931c838b06dc0e2458f8bba163a0dcc1c3037102560e480948037006400d4505a07e1412378c4650de106e60db8864812b06e404a43d987b231520a9c1530af21d946af485b8116269a42cc09308f5215604780931321211e89892628a634fbc8608530907f0c7c8be482d82d21be240fc1eb28351fc62a59161233a05123bcc071289115ae2b587790456089c68643818702489a3f5c01f00e21ae2251c83f124a08a490e4299888e128a136c65904d90a4e14c82931c291f9614e829b1bd51f7604c81e305cd1f0647c864317911e9e77680531f751dfe89d863726490b5e16b877e8f430eac640477f95de2ad416c8b5885af0b5c3d347739ba6087479d4765850a352a3b1c85b1c82388c2338fe48e9726ac66a8ada8e2b17743f946ef8af22f2a015c577005a00aca5c402d80722f5466f802d1aa1039e36880e7052919a6207807b082118e62b188c4887f17cc21f4169a18e1d4c0b442198b120862318c0032699177e1dd86688bb730b47bb45a5824e5352224c4290e2a03bc56e4367961e2eda0c0c1ed224a01c40c0818d0f8200a41b3823d00b5074622481d0879b0f34227449389261e2a1cbc3972465156e75c8fa904363cba266d4b91901001632182bd05c21d2c3a8873f0dea00149764055890e4b3c266928d00aa206a297c651077a04c42ab855512cd0e5e3bb86f7072d14862ab86ee8a23155c20344e38d0e0cdc42c449b8a5e14842d543ffa98a0ffc288440b803e209c13c44058a86101a1ffc18900f6000c34581ed0d0a15dc05385db0b4901ee345807b03da229c8cf407b8816169c001868b066e096c24d83ff00061a2c19b85a704b610b427184fb080a16a42d181ed0cfe19cc34285df0c72039c03d8145077e230c2ad893489c71a2c19b85a30d1607b433f86730982169c0a1840b0006096c24dc23f044111ee2718238849f178412742d3800601ea127c003049e0b4c345868508f6029a169c577049f1a1434582d30cfe19cc2608543080e190494b824f1c1e3e247b6947524b9093e345824f08f7102c7b28d93044e3a221d6c003066e18f2127c67f0ce613042a18407049e17542ec93a8849f4a5c33f86730982150c20382d30d161a1426f88b508e6093c611833708f50b4e33f867307560b4c2a1849a85a70eb42ec83ab0d0a1a2c45a92970a864ea41ff8003066e12d479482d329e50eb61d592970cfe19cc26085430d1607b42ef85d50f5e18c47c1858911520eb23a4c5630e9118be001862e8e5b0ecc1d447219e52251a377c3bb27811bb63b2857908a11b9e1e5950a8da7148c28d84068d83175424dc4c1080d0896112849b1bd608746fd46a3a50a1e2a337d4d91c1a10a2333c07d0cce2ffa325c2a7276d19264a987e48a0719b433c8503119515e614d8878870f0e1c12d444d8d0a1a2c053440784ae15e2060c0030a8e4aa420380c080bb0174805844d2031101e02184070c92192ca70832f20ce18f49b286b88c9752ec1de897c8c93010c00594bb077a007c22c9343032221c231ec25704b518be02188e48c43116483386b88bef013c03145f1882242c411c45198aae04c20c4c0030016146429188308263095c3f840b985ea4d9c03888cd0a56062413c8d011242004409887a1017100fe32585910fe500e601c8033007e32e22dec5bd0f1a27a22deccdb270a331a2b8c3bb0fe1128e00586b484bf1b44223847282d305341038168847316f4519825f0ae2293411c84a3149508e62b88a4d0be2097c36480031316077411c87630fc6189c32445f18be216f451945f184be0b6c16e8a1b14160d1c2b88a4d04be129c57e830b127623ea2b8c5bd146617dc12f8571148216f48f68a328ae315c42dec62f04bf294ca628a5304be28cc31085770b7a290212fca1b04ae2944001898b03be294c12f8a4d024e18ac31e8a410be249948b494d514920e146fa90e913f118f62bb8a528be3294c25285f1149918be31781eb1d362934253862184aa2944001898b19aa188231dc4a726ad18be520800313161b1c25792610f721f3c12a8a5124ea188612389f88bef0d1c2b88a410be2294c16d82dd1436282c257863d27da23ec57e45f184ae17c22b8ca330bee294c2b885f08bef28cc2fb82db0272286a2fbc6c90006262c0ee82390ece1eeca4d92608be3294412fc5f10f7e1da425a800313160b141c285f71492215431886cd068e529c47d86d10cc2097c23945f1825e000c4c582c5070a17dc52490750be229022fbc0b7217117c63b585bd8956292a2dccc13095a127c5c14581888604e40d3457583be559a23cc47927f915ce36388828ad7331465c82291979158629d87210f15095e12b8575021a152647b814489ff252425284af17050f8e1f18e8484af04342b585730aea17842b08257001645742ee85e30b0210ec830801109fe16842a48689126116860f1941a89ff17dc452848909fd15262ba85490ad61604830800d192e095c1258011001e1cb41fc84df0bc6177412a915d093a15cc2f085610016)) (q (ReplayFast.packedGroup 6 0x4fc459042fb80b2445a162ca0f09c22842161c0590c7d0ace1c983c285331194718428b982e3bb212fc661129d07be2f187148317151c1dc851080d7062c12b806b04be07bc144c0590ec9097e0c5800b0cd60c0410c406b8316095c22384fb09f21a2c94b83ff00b2018416392c12922043c2bd81ef085a09ec22282b300d61fac62d821b05f5062e02c82192afe0a6412b84fb09be111c368825f101225a425a81e304b61c6c185818b0cee066c14488b9234a4ac458f425f84ae0a6427d84df093a111c4b4826f1f0e309c2ce8906830f1b4425a82c52a5e097c32b85f30c3618e440293790fee0512061c003030e030c0548c1b1b25061e91d8b37018609b401140c381862cdc0c3825516f9061e0618b370006276c123810124760cdc11c832518f22c72061c0c30006276a061c34701a6030c11c8c1b1bca07741a3894d0d9e48dc24e88670ece05140d8871101fe05d2061c347030e2d6c16a805903c61cbc061421d816a0dd20c3c25716fa0eac00189db03be08745bf8187095e33540808247018625346f28059192a051210ec25716fa000c4ed821d166e091c0808cd5093a129485e8b78843b095c5be8347043a2de42528afd1bca01841878b1c843b1b444a084b50cae114c12f8639158e08e42d6831b2319057e02c8896802b01fc00a80030aca057c005864f0586168c054415f802a01fc2b2868502be000c005864f0b1219a20afc0150006002c2b2807f0a8a0ef432785a322c2051203fc07f002b0a7c34381ed002901fe2bb917104ae15dc0018687066e0a2c36b83bd058653842a694d90cf2002c2b285450a6a4f643f9844b02be17d41bc85ad21ea01fc4a785b11e1e3a0c10e8d8e8517095c2bb80030d0e0cdc12d82c300160eac2a2929d0b4a1adc2d688030b0a176411f85f505a20f7c87a894f2a3216c47418d030516536c7b145b1933e0b5c1848c7c8b4b15dc33c88e2898f4154170444d8a864ea44144439889a21ba19ec127067907660ec84e5175d0b9e02582571cf1012e00188870096027450e8059001621eca408145093a4d5c57e87b906161f3c42e8c3f018616742e8409d8d9a0774045939d063a219c3b38afd03621c4424e817501fe0512025c003110e2d44576887b05ce287421c804b013a030c2ce84f10b9d10e600192cc85cf0b9c43d409d83be02745a081ad011628dc1999188813b18a4a608df516960e1425385a48097000c44381df16a21b1443d809d12ea4f943fe94bf0f661ed43dc869f0b6216bc2d986030f5242fc37e87cf168217442cc859d01863d4450e808b110611e40d880b1009600043bf84b9087213d432f83cb09aa121c82e44398b362444a068b4d22fa1fd426384390f451dfe3bf81b713620514a06878181fe1fd23bfc97502ce022c44181b1283643c407f89b1281a1fb23b9c62d0c011d0e2d986cb24211bbe02c90788daf0ee4299449f895a127c5314693859608ac60e4275983e09d2337c27d116119a620780ca8bf307b457845278006149c2fc83310656178492345f98da219d42ac8669074e0034a5586d10cea156433483a70fee1a2c29385f9028919a636886568bf30e9c2ea84230bb24c4c20745278a66149c2dfc5df2a5e53ca299c5570809149e368847329e514162598442892b4d3c4c6447b81de016408f417182e22b3a229c6d10c3a195a224c47b10b2216a214cbcb0dde4ef21ecc35304b50f0e21485bf078610ac0e481bb07a64f6433488ab0dd10f4e2a594d9085a10ac33780c906f2002c21581bb10c617bc37488070c7e11221e1c00b100607bc03d80bc871307b436a86950d22196c284854b0d250dd6123810086df02d441691e4861b04c42aa855312f50c0640185d485cf016400194810666447415c815522c50b5602c9522859f01644ad42c780b22172133c05904cd09b624e821980b205120f0c0590601073e2bb88f680bb017462241c1803e12520ccc5c7124d060e167894a823315e40a982cb050a0e2208bc7430ee6087c1158d7c82231dfc16a40a783c2077c4e84059822e04640f180030016095c02c85770aca15bc0c1903d05ce2a9c74d923b015a18f40538f83133e21ec16b8c7d26ae16b42d987b9104e177412287cf00fa17448cd86eb0b321d5c1858afd168a2d0c5758b0d09c20f0a053c111022e078c87882e7000618f406382371d362a9c08c89d308ee27841848199049e0b0c9ec80a707b2460c36b82c70656073a0ccc309033223e4038861283330c2423b82370332065419581c1047e01f48b586eb058e073e0ef81cf0432129c5a88b23172e2c04367826c84332d2c5c393051721073e1d59033093e13843c041c1848a23bc2d686a910f60b5c98187cd09c240ca0c1d23b00b204ec1dd8183030b095c3b841838006002c3c88526828f26ec794409f90fa367a02cc059022e52e412b811103c6000c91d85ef0e3e206c3ce82e713a64a2c04f830b033206541958bf70f42051c20b85990586073c1ba414783c60164088811704ae17bc38f879d103652e408c89d300060b9c04f87a1032a0664063923b27b20a643d8836e813f17bc063928b022e046404f84fb274a4f64498409f8bde14143ee85f90bb9016612b81170232078c001800b0382070c0c281831046051c02c809f061a1a544ab8828839f2344088811703c6000c005879d03a6) (q (ReplayFast.packedGroup 6 0x8dc23a82ab1262204439080ed02f60a2a076d3bb18821f9a066c015000600cc066953b09ea466c32f9183081a512420940cd84ae15c41218015000600cc00880eb10fe103427d845881931fbc5174033800600cc18680ed006604c42a985290ca21b4c39a8059034a032485980330262155428c8651233625e44b340c98262154c29486510da6149439a85190a8a2b3c06480cd03260454aa640ed806604c4328841b053e154c29486d30a4a1cd428c80f5029603b48598bb68297052c32f84db09aa32340e1816122460b044ae414b84fa0dec1048fed1a4a3f341d782be81eb00cc09885530a32052c01980f482970cdc4e240338776000c0a5868502ea00cc34480a906cd00ce1dd8003006637d491d863c82eb0eec0198df50296000c0058545089e556c21585f3038617bc40a40338006052c342803307760ef41d58175215a42c434481b702aa065c1b0828706063c8442181d8836f052c0ba80030d0a00cc1de80a9216105d6001814b0ca205d405480ed02961a243428bb682eb1a2427c83d5219a0b8c8b8414b800605d4005851f0ad20ef401987b112da157c0548333029607ba0bac00300660ef40ba800b0a8a00542b287b1015a04140544175800618f400183bd006600543d883bb1bea0f9c859807301da1ec40058387015208ec0e489b6806700cc328801507760ef41d58545036e2f1c0a0c419028207640ba8fef1d7a0e3477e41758a7205d49718281043e090c78441d9814a3f3a0dbc0330832194400a83bb077a0eac2a2814102f63eec7e78d111d421f1470d417b82f63af467085391e424b220bdd2e3126e056414941419eda3de4744838d1dc500ce1dd83ab006605040bd81b70a72076401d83730eee1bdc0f9829325c507ce6708ead268a378a0ecc1410ca200542a28bc7094624c441d8071008254dc12493a6836f05ec01983bb077a0eac32885451f76344475080510a764b4470d8bc7014905ee0a08033002a0ef41d58fcf1f5a227475e41418066194400a83bd075615140ac81411f9e3d741768ebc828300cc32883bb077a15140a081590756029429c817525c609f449b8281043e1a2434c8f590cce3c220bacce11d5a395473d83510aa20af4915876c828319442a2815900660eec1de8565028202966888ea11dda3d3401882bd050202943d34141821a0f040ac83ab093a19c433e8689000612cc89d800b087e1e5c0a0827d126e24bc02c824713b905069718ba718763ada019c651002a0eec1de83ab0a8a3e1c6828f6d1ef200cc29c837302821db43bb8f7b0e4e15f40ba8f6502b23d0c74487291dc605ac130858282eb08a4744414b8ca245c20a0c0ed179a3c4a07ac37b02190386237835c80db04b417d403faafe00fc123898d00be002c0808cd50aee290c25281d914ad00fea8781eb0db2091c83189710ac6059c036810100be00fc24e84b70e96038466a89d481c312dc00581d9298a0e9c07a91e7061a073c07040f5896e5314186813f17f604a4139406d8fee07ca01fc00b03b204040b3830b0aee03d4356814100160764a62814b0ce2185430d86890d0e130429a8cd3079a00fc989806d09e611fa01fc4130b1a00fa0a5c8b50c2e10a20a0c0a9183613f41048dc081eb002c02f80f5018616d441b40f58cbe130427a849102461f5430a861b01ea12fa091c8b50caa23840738ef280bf017c5a786cf02f6296c18e800313ca529c3b387bb02460e940ec8b91043a050202fc17b14b6017c18880c282472e640bd8a5b0006279404581d705aa418c5a7831d0d92529c3b387bb0e221bfc0db9263172a2e2c17784f1018626c40a5812302e90bbe00189e502f6296c0eb850a85ab2e6400189e515b61b1c16a8247020202d40bd8a5b00062794045805f018613c490b42d582f6296c18f8b990006279404581d7169e096c0a782dd28e22e543b386ff24c62e2c3a2919301850876252926083b3114c2bb8186836f1eec0bd81d914b505ee0bd8b6b000601ac5cc84af036e11145a741b797320d1c01182e705ba0bbc56d417b83c601642228b4f04da008c16a872f05cd05062bb8b6a80bf05040bd805e8283418c0f5800313ca075c1d28b6b01164f9c590814d02822e64a628aff048e061c080833d1721050600189e5095e08742b9405f8006279404581eb27ce2c8400189e500be2e2c05b85771732053419c81b703ae1c5cac481210df61bf485f87b902ea4ff407f849d0281017e02f85771731017e0f593e7164206dc32086c7062a2e5432f86e70796017c26a8b91156e1e9421984a707290c5600189e52a5a1ed485f8baa82f7137c8318adb063e000c4f2808b03ae05ec0d8814d01ae2c8437e89710f72473c5cc417b8006279404581d702f61c3c37e91e506e90c468318adb063e000c4f2808d03ae0cdc123832502020dbc59041b786220c545a7906315b5017e5cc86c70f6e1e5400189e5074a197c27a9183036e0f041e583d1171602dc930841d083e127425784a7070a16b45b58b9123b60e6441586a70b521fcc02f41b797321b1c3db800313ca49843b081b7173212bc2538b6b1d362e42222c2470bdd0ffe1c9830f87962ada177d063169e53145cc86c900062794096825b233e44ec35982510d6e0974590830f29921d7c3a9908b172a411c52d83ff05de24fc10284df238e09121ffc14b029a) (ReplayFast.packedGroup 6 0x1c743c3872903f63c8c10d851b22b214740fb8fcf1dda013c2b780a50a4202ec11b824903fe0aec15e8f4d0372074c1158da703c611649b3912502fe09da05dc1fb1e46526410a93371f82005c5fa8da6814b3bb46888ea10fd21c743948fcf03f63c8c7dd80a5196608dc9ff80ba84373a8468880151fa2101c1d58eed009e49c47b641f79d4200547e8853f03f63c8c2c585e10a863db42d5829b00f63bb40c984dd046e0b9468887e9009e1c7439187290e7e1f1c659820103ee3eec2a785131e9a14cc308940b077601720fdcea1043e3f3c7b6821b1f3600547e8853f053608ec0fd840507563bb49378d1083f7087c7e7821b1f3607ec11dc5550aa620e20fdc21f1f9e3db475080151fa234443f487230e9e1c9437a80310c820a6c29f85430bc2081411d8fcb116a15dc55f812505c23eec7768347057a013c7a6889503f6034c3d7863d070e2f7ca22423b843e3f3c7b68ea1002a3f443f487230f8e00c4320829b0a7e150c329864d0c1e14dc38385e91f92502c7a642238bc23f447b68ea1000601ec33f86730872344401887e90a6e1c8c2f285e70f8e0c047e4850f0aba050210dc21b1d41087e10f8ea0843b190c170420b87be1df20f9c2c7142507be105895d012a05fa0e0cce10456349a0dbd177241e457a0d2cc7b0ba5065ea35824f08c1064e91f892880f301e440d417b801625dc28184e282eb0ae415a8321255503c607883091fd63d6c80490151df20a1439541618006002c006801700322a9c14641598006291c4ec8b33013a2dca0a5c7ab011a237451841238da2048a0a0ce3105323f442338e1a82630bcc01f411d847e249a08bc3bb1be904561f88d4c81f71b4c10a40f5894602ee99b8930813f197ca8b402187623de200ac033028a008404f80bb002a01641f4800301522b843cf8073081a187494d40bb8042151412b8059013e000c8928033080e0d142aa855723b606d42ad409f804200cc0a283e9021a1514010809f0aae00cc203814500b22a9c8788003001603eca97928b113e1fdc0f580f5017503ee0198545013e00842ab8407028a2a9c001800b0be6482c41790bd01eb246c1c3409f8042000c00580330a8a051487883e900b20434134809f0da650444188833002a410490583450e6a0cdc88887b1082e41a447d84e8813f00cc55380030016027c409842e813f005404f838b01db163c8d2409f8ac6005435887fb23490086001800b0066151404a80590aee027c1dc905b008a43c45538bc701da449400a85652276008407d80f4804300cc55380030016151441981c1217a14ac010828c81eb482ca9f80f481f737d4a4c842a81eb163c98b84130cf6199439a40ed81da15142bb8095178e00cc55390f100b2000c0058257002a03d431e8387048a161c30c8605023903d600a809f0d124ae45db40ed812a027c0198aa7008a016483181a2813f03b404a8033013e15dc85e920b21e21594123801500b2000c0058545224a526448590b12416016407a84150b72030c1048b9d17ce373207ac689066d03b604a8033013e43c4001800b0a8a159485e920b154e00540f5805920c6443c056868909b213cc20b8209022d027e04a80f50c320164001800b0066095c2c38aa7013e44941c3409f81ea0254155803321e24714001800b0a8a159455386190b0e005412b8059013e18f41c3818f224e1bac40c86bd11f5027e01980f50c32005404a811b022603b42bb809f00662a9c001800b0b0e159400a82570a8a18f41c380c7224e00a41f5839b0d7a16e207ac0ed0aee025402c8003001600cc2a2929d01ea00545e3917122220b4424b80fb129e027c184861281f701643cf903081eb00cc87840ed806643c4001809500b20ab433e8671098203b4005863d066a08fc10687f281db15dc2a28159012a0ab4064c0590c09025601981448043008431e407d893e0baa019c0950a8a00cc001800b04ae15c406480ed0bea0eac03e852f002a0f7c0a040ed879a161a075c2231c29032606490630192095c32885450daa091c49740c981d6032404a83ab00fa14bc12b8571002a00cc1ef86510a8a128c48991a5179e06540bd40eb800602542a286510066005406480eb075601f4297862322e217d40768689094503b61ef8417081a116403983dd206249ac2f6894f066a2e12075c0c9002a128c3288257012a09f41d5807d0a5e15c400a803307be15140ac82ad07061c840bd80a48193095c00180c904b60054019807d0a5e0324a4c84110ca24cdc8319170819303ac34480eb002a00cc03e852f01da104403886510cf603245e888e281930054019809500fa14bc0768411000603ac27d80710cf6002c2a28565015a539c26f86510c0609f430c864f031e083414a8625048e22b4064864881db03ac01984f5262d03ae03e852f04ae15c400a80331002105a066c5b327c10256098855500fa095c2b892d680fb17cc04a86512452151412b8003001600cc03e80cd0eaa03aca9d84f52a0a161c5f783450dc250f435282ae81d703ec078845906660aba066c07d0be6005412b8003001600cc06694a32a76122400880eb0822105c1a0867b0b22161a066c01504ae00cc32884f5082e0ef41a2822080fb17cc328922904fa151412b8571002a000c005803307be090c066859500fa0f7487f94990b0e13d4194886b2a22))))) (q (q (q (ReplayFast.packedGroup 6 0x42c6de848108ea12240ac80091b0e039494a40098756064c69e878b0e3a369c01a87250e0a0a9429f810b1b7a4ac41ef8dc3198252e4006928d1b66014437a8787093a1bcc0048db707f2370435183910a2a35a42b0874325e9002625d8dc307be0f1c004929482b34ac401d85fb07f61bcc2ff85d7100609e441c82b88297151c1de838120c21754007814a8247000c0918ac102b20c6c8d384ef00bd048e001800b02ee2d840c18a45063a0d1c64d91a7093a137c30e81228307000c0354177800603640acc06b1489036618e843c8153023490f406d846e000612b8001111a02a409c80d9000644ec12e806d063205640bb8bdf040a060c57e82dd037d060e4e18b2d166228c440e917d0eb6496c26f84f116122cbc8c78b2682ef250c16e89c3166220740d68b2880db01b400040d9800204b48cf82510d6e165c06c814b8da6085a06cc001233e1adc096825105f629fc35786a704d6092413e85dd01b215140a581fb15fa20720a5c001027206d2054c00114f22a140548afd095a0402054c12d05f629e418e89f68003000405480a511b902a605480030f56000444688e88153000415b84df0412259446e4001814a080453c824b1662000c5188001106a052c0fc84f101523702000ca3100061eac0c1820114f22ccc57388ff120220741258b3103f20854594821b093a4ff423c81fd0f6a1ee485f86fd01ae06c405880010bee0b9c08181768437000c3d58183103a28c4599897527fa1ed43dc90bf0dfa051406b80ff05ce06c40bbc4ef02ed08565988003035a1eaa0feca31030618a447f890127fa11e43db87b50f721d1c85f86fd01ae06c40d980b1016600040fe806304c603945848177231e4fea0fcc00316661eac0fc84df1462457c3da87b9217e1bf43fa80030f56414447f890105ce25d41748107820e040c05880b300c5082627782e68403080412b8b308403000c3d5897519a907ee6e28cc11aaa311c6b441f9903a022c486419f8006138a0c1c1d703ba28c2052c0590b41025e468803a812b22844d7403f86fe0b1c1bf868b12b500ee052837f0fe2169c001803b012a117c0358872807700543f885a7014a000c005803b0b464a5c1bf8183044221cc320882f0bca00fc4369457113214dc04b4183a52e18d43f8837f0305025600a82b5014a02543f885a70006002c2d183fb252e0dfc2cc863d085a067c11f81430476158c0b688c1142628345038a0903ef16cc9f4419f802a029415a837f0442448c30240a5877a051204ac27d00fe10a2022c577297201140a281ef01da000ca5c8045012a051401984b522461ba400586b50aa61ac4958864d0066151c1fd83010ef6029204ac57711ee051425b80ed0006002c09f9123012a067c61f837c812b1ba4397813f025603b40a284b50886448c0fd81f7012a190413781f883ef03cc04a8145096a110c25b849d01da000c00582090da207dc8aa83fb01ce2ddc246842b0f920c2c123809b15fa50320fdc4d924d617f449941f99c66406475d900b0a7e124a0fbd4c30e5e4552076c5770a9210ec25a929729724574957800d0dd20fe463180ed03df000c2ea800b0cd507b60da84b91f05038607089b283b33fa422b8ff083a30c2c12f880c8397150c2b1864d079107066f48365045601920d1c06901e2064c0b0854703461a520b0c1c103da01142a5931b0006005405e916129be169c2d1915d0772161c2b285f90712016441990f1154e2ff402e81cb04b6192482b816103de0912038c071038b000c57041c19eca342c1dc8fa100a20eac00a8faf24e23a520dcc253007d068e9508930832723dc034418b80b21a920a0c1c11981047e2a3840681e3008403440df8006419a06ec8cf103502ee3cf9082806f011423d40218a8e457405d827d055a0a9c06080211df23e0c69190151eb63ae43f482bd0e3a1ca402987ad1fd500868ae80dd0f9600846828ced19fa34746708cc1057a00dc0298bb92589008606f905900423a2472a8e7b125a0012010c53f03e21c9437a8021157e3bd2010c53f03e21c8c3a787250dea008455f8c5d1ea5008629f802124dd037e3218ee31a0a00846238e8881bb151c7c48d291dfe3d7c75f9059057a0374320818b1fe2218455f40dd98ba1d4437a94f507564bb205dd15d0176000c00580590586151c1858045039e52e4238818b154e43c41d585652abe44ec0d18ba101ba21ec184901115fa513a06ecee31f063e047c28f4303a23de205dc0590586457402281cf297211c408f818b0d122a9caaf913b034603c47718f831f0234147c48f4306b23de205cc64b085102962db860080d307ec79181f91d4200547e880a50c823db414d825700d2150c61a82230326137411f866101cd01a60fd8f231eda3a847e7822b0452369c7cd80b901764d3412480dd01be07640e28069093102ee05c8f4d03f63c8c7508fcf0456369c5e980a504523e6c39c85d51eda190400a8fd11c36050430f40b983f63c8c00a80a51f9e3a841158da704523e6ca628f6d1fa20a6c320853f05ea02e495582a71f92124c70d40a583ee00547e880bb0a46155c0528f6c8177086c28d81b9046e3444776804f1d4200547e8853f1eda02ec14d87e91f961c7439186430e521f1c10085130c1506e60fb8fcf03f63c8c75093370456369a05dcd111d4200547e88f6d0fd2) (ReplayFast.packedGroup 6 0x32c2f087710b5201ec07b818f0a122b5a1e3c5e110e50e862f081bb019e443c3b8416b9fb64d5a065c0cb02d50e061bd8034868701643be416b8bc205ac2a1834284b30e0411c808b04b10d0e2f085ab0b124ea496c8343078a005401a83c70da211cc2bb949d0742060c1348820878f032c4ac43438bc21df491d87710bd6043c00a8145032a03941a18041017a1ae21e2c01506d6068c0a241fba25607ea1e1c7ed0362485a1aec5e10c2a19b41ae819e81c3038403441d983b20ebc619400b8b8a002a069c0d300d10ec67728f7306e2341a1d2c91d05dd01de2658bb30a56134403b881a836b111c8b8400b80161702001c0030369039600180e4812b000c04a417b800605ea098c0030261061e00581868567000c159439b801619aa053c003014d0e5600183c28723000c24a430180160c021c7c00311010e3600189188717002c327438980060f621c3c00307a5039e00580e68707000c5f84381800621521bec0030ef10936005824c86f7000c224437580064caa1b9c0030c410dbe001838686cf000ca7040d1800603420aac00302a90d96005894486c3000c49e435d8016232a1adc0030d590d6600586b486a3002c571434d800622420dec00b037905c60058170868f002c2c3434580160d6a182c00306090d0e00185c88683000ca24433d8016257219cc00b0e990cae00584908287002c0a1431f80162b72150c0030541055e0018156863b002c210431b8006317a18cc00b11450c5600584968623002c415430d80061162184c00310390c0e0018c2a85e7002c61f42ef80064c4a176c00b11350bae00588a685d3000c9a142e580161b6a171c00b0f5d0b8600587c885bf002c43840138006004a16dc0032a890b56005866285a3000ca73410f8006043a165c003248d0b1e0058802815b002c05640a38006028a161c00313290b0600189aa857f000c4d042bb8006268a15bc003134900a60058028855f000c4df42ad80062702155c00313790a7e00585348533000c4cd4295800625fa149c00313250a3600189968517000c4e3428780062752140c0031385098e00189b484c3000c4f3425f8006272212ec00313c1096e00189ce84b3000c4ef4253800626a2128c003135d093e00189d88497000c4ce42498006269a121c003130108a60018986844f000c4c7422380062612110c0031305087e00189908437000c4c44215800627b2109c0031371082600189ca840b000c4e84201800627aa0fec003135907ee00189cc8017000c00541f98b3a030a0eec25700d506fe7cb828f1e8904ce1658693026502be05781b30fa1048e277810080d706fc001806b0246077402f8a45021206fca87830b00be2914277800313ae091c47e8a8302fa02d4384816912e22c62091c1bf02462cc20dfc05f16e6029452281bf166212b48a541bf837e07768318ac0837f017c5b980a5148a079c3da90bf04b2099458c41b596de0cac0aa8694835b08a41138dae8333513ca0641819caa3bec77f8469243505de40480250bd905ae24d844c82b309f41a14125921e349a086d4671f0d042e0ee918081cb01040c040e383d6084a06dc2f50551034eaa3845708de38ba042c3db082100d601a800906d6043201acd93002a37140048d550a820a6c01a80d3198222540278d68806b00d4660405388c6071a01ac0091aaa15041b5802d002a371414d81f10e461d3c3e387250eea03949198db31b7e014c17080351ad20af45ed8d8680a700246aa854106d600b400a8dc5053607c43928775246636fc0728db30776021438e87290c820b6c2998053001248cc6df8d5501ca36cc1b587ff20e236f41ef90af0dca1ec2042c085001235542a0836b005a00546e2829b024a190c6df8cc101ca36cc1dd8d55002a371414d80090a820dac01681f10e461d3c16f82bb01ca36cc6b482bd1b0e049432094a10a66370c1148d9d0c960562042c0151b8a00246aa854106d600b414d8347024a190c6df81f10e461d3c16f82bb0c82002c0428cc101ca36cc1dd85210a66155c6b494a11b860af46c382291b3a0f6432580db1a7a011c422846f01c502160428dbf0012042c23180151b89042e0048dbf1aaa33041d983491ad103961d787d6810b03940858641001235542a08cc11b2600cc290864d0ca637146b4808505361fa439187c70e9e00d462e85df1b0e06645ef410b846e03946608247001235546c9803307763714a508d690fd2013c38e872903fe0aec08581599a7a11bc173410b80120dac94784c905cd03966d980091aaa15040198d931b8a33046b4829b075e49ba029cd3d1ad2095c6e2800906d6014c6d983bb29424a3c6de84c9069900d66e2800906d636f4264932e801300d469e80091b7e00546e28d550f16258c23387230f8e364c321850e806b03c46d3819302c224c2004c0331aaa37146d380091b7a457469e8cb712c6313a004cda71b8a457495883bd297234f44b1800d0f164a3438e87231b661b743e3803508861bcc23a8d69071e002423684f51b8100d61de94b9001a4a346d9915d1a7a14fc6c3803b0bd2370c3ec8dc1078a36dc2be816b1ad100261d581931a7a37146d394b900221e2c01a87250e0a0a9429f87230f8e042c6de8009088644346c385252506190408f40098756064c69e8dc51b4e52e4008878b006a1c9438282a50a7e)) (q (ReplayFast.packedGroup 6 0x53148f38772805300a471b8e0f050a38046f78371199100a60148f5f0506176c77383711a1100a6148829d0bb633e41b88ede80330084065807b00361a1c2f0803b00ba171c3b886350052003c91d801102ca006401f8c6307f6100c0ce4029807601742e18019074e006c2f080cb0b8e0e2434385a9271a00a4407847d063d006606585e1007601742e3807b00361a1c3b886350b521adc025802100324e7c1398441063d017601f801b0cea1a0406585a90d81012e00d86750d0200ec06585a90b46178419783290ee2171c6fa83a311e60ce201fc01b0076001401ec32f06521784165401b8076032c03d85e1074200fc01e800502f602f4025814500361bac1e7833c809700ec06583a10bc200fc01e800502f601ec05e8533085d00fe06583a10b5201ec1ae8c89017a53c201ec4b90bc20054169403b802a00ec065807b0b4616a40048749007a0b2419b827d00420f7c01f8145259e0eac0d1805d25c60b9c744403f807a00840f6814505ce4b3c47b81e4807b178416984b880770c2c004832f0666032c2d185a9007615dc2f0823b053e09ac010803d007e223c2f086cf069e1d9c3dd80210096299c11384eb14c1012e025952d0401012e0458867016e053c5c6403f96ae2d6412d8b4716a62bbc19d8a3c807b0c2c004832f0666223c01d85770042166401e849d0ba246043e9895f0e221bfc0a281990f02097201ec5990ba21f4c3dd93e48077032c00485e1065e16a42d1823b053e09ac33a868106660c2c2cc8345028612742d6888f00764f6c0ee403b8b324f6c2f08afd04b62d1c5a9869b15dd008601d80cb007a008432f803f000a002401b83cb13621a44625815d25c900fe32f85e1002a142405e8b77041e0b4c00a85e10ee243c43b083fb0d8602f4122886b09b90086343803d01961784010800500120eec1e58394804300f406585a3068e1a1c2bb83ab00760f7c13e832f04d600841dc83bb15f6251c0348ba708ba0b9a010c5e1065e1dc406585a3013e0ca410b803d068e1594343865f007600fc15a82e9009620f40ab806b00420efa035c3bd0eb2206a025c65f09b223b45ec403f807601f201ec03b0196178400a8543007a21cc11d864105aa460c01f864d0ca60c040b785e500961dc41d18bdf001201ac03ec2a70bfe448c26c406b84fa0f7c15a809700d6068c03e818080d709f41ef82b5012e0ba439089b3277600b429b404b819600ec2f0803d10e600fc2d18015048e0cbc0e58527061d00fe06585e1007a08ec1958872807b150c00a803b007a158c644403d802a032c1ef85e10a660cdc3b88df5001209f415c88f70e4201b425c8268807713d406540378bc219e434086d105a50026002803b00d61a1c3408675007a0eac004826f006e04f40a3855917da511c0e64009807601ac06583df007a0eac34380090216149c2994009807a0eac035816d0cea1a0400286c10b320dac2f0803d075600ec0358037007e032c2048009012a0c2c170824700fd00f60b6806b0cea1a0401d80cb0b4600f417a84d713320bb201ec06b01961a2c144803b00d6036c06585a307be05b434586750d021a1c002804b06ce0c34352806906ca00f45d392e311b63afc06285e5058d012e06d8035071e515c2bb804b007601ac34085e101364f9c123834c8137001403580cb0b4605b4345830b093a0b2407388988097178401a8095007601ac06585a302da1a2c343800506a604f416485052a46026c025945681b700ec035868704de068c002803701de05b434586750d02032c2d18365027a036c02c86a5081e00b401a86b70bc2058475f8ebb1caa14f4234930b0eda1ca425482c7046e179465986091d5a19041dd853282db16a40654161a8ae0a6c436406b80d6032a04ec77d070101ae1ef8015007601ec2d4850900d6196c3308275013a09e2035c015052e00ec00285e10b322ddc34888c10daa0b4c035853302160daca7a837f007e00240b68095141a07dc503410b80d24eec0e3858103b101fe03f824305762554129407f8ba21f4c37f810b140e23d4556403b80fe00ec0b080050b7e14ca0b0c03b0196025c034842900d60f7c4d993bb038e11a403d816080d7001424e85e10b3201ac15b8575157505866928fed07be025c75d8069075e4b8a073c87b15fa0b3c17f403b80fe001421483bb007601a41d585e10aee0b4c345818100fa0f7c065407d885201a439092e3174e39ec4818ebf08d20af43ed403b877a001603e801501960f7c07383ab02c20014010803a82c3039c00a80cb07be01f40a283ab02c200120d3c07d031f005421440e781ce14cc03e80cb012e0f7c00a8269000b10a4034894725c639ec75c8ebf19c2001472a40f7915209a2073c0150196238445a80e6819343c4064409d8022007c40b407d81ee063c13b8525019601f4195840480fb032c1ef80f7031e09dc139946d0a5614740d383150bc20eac0a2857721e2016403d953f0c6a11ec1bc81e510f6017c1d88f830722066404e807c85f701ec31a42eb97be06120c7c0ef028903de84680f683131b5425e40f781ee032c2f08771028a43c48cf812d05f606242b781110c6e063c3fc8306831f0cd413886610b52168c17586810b760a7a07bc015019603dc2b1832a81ef03dc2f094a1276e051207bc0f70b16150c16440f78bc252841e38337078e) (q (ReplayFast.packedGroup 6 0x2b405284b7167e02f459e88e7003a08e4061808b08f102b606a814500b202b206ac8e7167a1b2c0ef80bd0a1a1ee437e87b5217e239c0a280ff00b21fd411c40bd817a293a062c08b0069030e59e86cb11ce02941d58905121202f459f801d0472022c061953309de006c08383c2803b0294473815f03c6016459c95310e5e18ec3138ae90f6e049c3d284830866411c59d801d018502f62bb80a591ce2c9c06288e7164e2cfc25793fd0f721f3c0ef8257167a02f43fe80cd14f616b459a89c5070a029401a80e70efa17ac1728b38814b022c0528238815b02b411c40bd846e1dc2056c4ef0185018605682bb04ae2ad40308a07155e13bc05b808b0d96485a056caad030a02b40308a06815b095c0568df4811f31f49f286a104fd018602c814500c22aa425b88c10d8e1274150850d0f6e1e9455784b31562189c02c81e3027e1cbc0908a950906007421990471565018605e808f03c601643978a95027e04bc558862b01b60a8428687b70f4a048424283af00c20eac9578068817b0eac02c81e3093a49cc39d408f811e018606d83ab00b2078c1508145027e127409782f30a1a168416787b300c2137c27b946e811f036c02c82a105762aac0a2849d0a1a1ee437e80d5011e0aea056cab502ce02b45548167070a281c15080090576022c0798aad07262ac407388c1002a1b440e880bd08a903ce423936881cf129c31394d50366006a056ca07070a2ad436582bb054202b446084af0a1a52fc3db8785076a039c2778aae81cf1b2c15d82a10a1a1ee437e87b5217e1fd42378aae81b70aec36380c51181033e12b8a3c818b02b4062827d0152095c03f8329116e0eac13482cb29e5031605683ab012e1522056c3ab015a0312065c01506b1031600a80050da2238434680ed08e60eac0c181450fee1e82056c257015a060c44780a9093a031402f84ef0212141c3da87b9217e1bf43fa40c5801200541ac80ad00fe0c2c05ec4df22f902b63688009002a02a413e818308aa137c447849d00fe0c2c5e085070f6e1e940568303047206ac51b8a3b093a12d4a628a39003a285a056c49d0306223c3688009002a02a413e845509be2f0411485070f721bf43db87a500fe479493180d713ea28d42e38875030e18940578a388153127403f830b096e060c04b80a9015a2bf450340ad8da2002400a818308aa137c03f830b015a095c64240ad909e45f415d40a9812e12dc0c1849d001201fc00a8255064a0d6426f824700fe0c2c00a86d1015a076c0548507057e0a4c3d99423040e1d4c1bd91a3035607f2056c243142633544f740a9811645f4a118aa4812f025c03f8329096e002400a835903de02a44cc91a4815301fc0c18009002a1b4438586a5087606ac8b186f301a5025e25b8096813706648be4097893a0054004835904ae137c03f832f03060c2c02f830515fa45f451b407f802a002438d407d84aa06e203dc1d7015101be05087dc80d70bec425405d896642f202dc0090dc5012e00481e88093002408240478012159a001c009000500fe13e81a6807b095c1b7403b8012206201bc31702d100a62578572804301640de4019839e047a004c5e1006e006406580210cc2168c2d4800902720c443b880290cea222201bc0090196168c00c85a9062217840108771005200ec340803d006e43f41cc940b056100f601d86d10196168c00c85a9062200f42999214807b032c2d4803d29ea00ec34086d10012168c00c83110bc200843b88029027201ec13e83df294214cc1588be1183e1b8445984d3245a00fc40d8268807b00ec34080090196168c00c85a906221784010877100520ae201dc5e1019600843b885a30b520064188803b0b76101425a83448077008400480cb0bc21dc42d485a300320c44014813900f609f41ef83ab0aee00ec01e803f80d2251c5d392e30f060b9a01ec36b034500ee00c84b3028900a633c866d0b760e2a010d0630013006406585a3001200a41ce85e100761dc42e38021028500ee01d8687066d00ee06580190012168c01085a900520e74056839f0daa0ce4002848700f6108c625842724760a7c247831105f61a44300835301e6074c0b2800f00de52b2014c0cb003216a403d80090bc237d40cf87710daa00a42fc83a12a1900a600c80cb0012168c2d48311000a20e42e184b50196006420280218b4616a4188807b001200142f084b10726530400a877105660ffc17d82d32476012441c8353009624ac1a880f90915006e16695888033178401d801b00d600fc01d80190bc2008408b87708043006406585a90b46091c18e803b0196006400d8687007e017403d802924761a9420783cf0c6a04f4010803d084a016c0b2881a807b006c34081890a2e0064065801b0d0e01ec01d803f00ba18d401483ab061600841ef803d08a21bb497180f0807b1784214835a805300ec00d8687007e006402e80cb0b5201ec01086e9007a00a41a986352a4a04fc2db892b025204ac18f83190dd6100c0234029819600ec00d80190b5200fc3748171007a540c03d8687096e01741d5849d0cea1a0418585a307be17843b885c7107a0bb425e864505ce00a435d406b865e0ca4165405d8bc20edc1c3404b8bc2109421383948033032c03d801b0d0e178401d8019019e1dc431a81c90376012c01f8675004204fc25c92cf0602) (ReplayFast.packedGroup 6 0x39da061c009261a03bc94d91a4814b0cd4025801500120124a7a80a51d1e39646738ed31d520a141cb8e7b1d960bdc2ea87f70f12034440d40a58012012c02480a51f2e15e498680ef210604ca052c04b00120a6c1478f45261a03bc84188ee8093030c74780a51f2d000e0008009019500065b680090002137c27684e109de01245b18b71148e000c8cd90ff07fa4692000c24f03be0774365915f23de2a14123824f03be0774365915f23de2ccc00087bc8093137c27084ef16e2291c32f804900062c6c22e8068815b02b46cc40d5801224c205ec2b517f6012a05cc07b013b01643cf906320610256971876f25c649bc35f407d8c8a01f203dc26f009501be00a806b85460ae402540618daa0c9433080090d1e01840aa8b6e80c31df400a806a80bf0b6442b404b813a0184025806f02ba017c427406f809601ec04e8061012a059c03f88c1017207742578023031205ec61e806e80f70274030804b0252025406a80d902ba01ec03f88c080f7078c02c864100f61efc3b490910e5e05ea05cc1e300b201840af872f02da05ec011409d812a0cda03dc6c703be142c9fe84df093a0782025c09500fe230404e804b00f61274081407b80f6012c084809500fe230404e859d0b36002405c811508f2006c0598757017a035a08ac0810ead02e604a807f08ee045404a80b929820eb208ac09500fe045205cc09500fe2304256807b00961b2c5078ad1016e219c0a4407b8096077c084809500fe230404e859d03c605cc0938ab900262b2c03d849d09664d5c56480b90f6e10d49ad86270f4a06bc55084831532480c5b7812104e208f4250407b813a167409380131596012c04a807f03c21bbc26f812f025a457c05c8ac917f2254454c404b813a167404a8009049204dc121804b09f6000c02c81e108be1d5416081b5040601ea09bc09500fe230409b86cb029d052619b80608213025403f88c10d9612bc08481490486053e51187bf0ed20cdc9ce8060829302742ce81090492049e04a80150095042604a807f118212bc04e81038b3a0024a5f93570c061edc34a8719066e1f8c26f8061109e1c0c8cf8a0300962a6204ec103012a027426f8109093a078403f88c1095a002490082c108ee283c56a808b0989040e04a81028213027426f8095001201fc34a88c10c06042415b81df022a4ff466a93db0f6e29a435087e3048e00043234115918212b446b410980fe230425781038ba21f4c3dd93e50ed607548878060813b173c04a807f118204dc38640138026466a04ac09d06aa049c0848095022a092204ac09d064a042415f80950206059c18d8530826f12b416041098212049e04e8325012a1b2c081830b024e0c2c15f81fd029a1964a9687b30ea6477c0ad4127a2fa13bc0a4410982060c2c04a917d0012197c04e835509be00543464095820602741238137025202d40b3809503b6479437c8325006e053a02fc4ef00bd040e081809d24760572081c09d02b2027491d809d06160c94502810302122842081c09d064a28140b8812706f646fc0814171813a077c0ac415b848e0a4a0acd23b0485049e04e8355022b002400a81aa82130fdc081c24713dd027618580610d9e48dc3b387bb0dfe040c19a91a7013a0424162952d03fa23d4569410980c2469c26f92370ece1d742eb83c1021213bc160808b02e10426121815d22ee283204ec30b00c2040c8d384df246e1d9c3dd83350212463c04e410980c21b3c162952d09de2b62081c30b00c248dc3b387bb043212743b540eb8aee060a06bd2c900d102c6444868e814f36546ea8d5d1b9e36bc662829b0e5901ee075884108d61a5a017c877117e01a2010c0a7040a049c01084f5005e28fc8ec919b16920f0405b874322ee12743cd870101ae0204133402f80420814093807b024e08140b18b17005e45f2046c1090e2501ee3b089b107822d240db802f89de2d42010c205024e00740178061004228fc278883e8043007401084ed16a100868cd83c102b613e400e8127014e43843da878f024e0084040859d07e900be0178853147d00be00e8b51040a023409380a709da43843dc86fd0f6a1e3c36584bb1246035c828807b078620dc2ce80b1016600bc08185af06be0fd2087c2052396049a050c36b022a0f8c1f6916f1d19011e06d808b0215008602c9512802748ec00a805b05d60024010801309f2133ca1583d507ae54e401e401380b60bac01090cb24060b3c023810f219a41bc009402189f60b3c050802080b74dbc00190fe802709b45b790ff0012016c00984a280b7016c004869506160cc45fd8afd00c100860398020800f09f40ac92e31d7e39540038eac833f010c1a081e305bd02e60fc805e8113022405c826e833b08dc0c24199895a0a1a04ac2570129062612b81f28263095c098405f84ae017a0c0c257071105ee12b82d682e7095c2f7417184ae0d820b6c25702e505a612b94a082cb095ca0f416184ae51720aec2571425055e12b82ae829f095c552414384ae2c9209bc25714d904ae12b825a8253095c128412784ae2d6208fc25716ad045e12b8a908217095c10a410784ae084a082c25714ed03e612b89fe81e7095c51040e784ae2e7a06dc25714cd035612b8acc81871e343f28ed2817b0df45e440a3826e0e92010c021014502b60d68d50814b0a94707401d84ae)))) (q (q (ReplayFast.packedGroup 6 0x814010809a8007010c016800100120054001813311de190c11940038086005c47b802d000600249e488af003f08ac01a4017808a000432086d3002a05a40168003017a0bd410b800f002e007c13d81390999010e02280010c821b4c00a80430c624d9c17a80bc8087005402280010c82015c02180c102c20dcc025819504dd015e5ef802d0006015c12281c303761b7c134405797be01140168003048209a464b80a30745011601680010012005402287570c26190c22d40458002000c0168045047a005403580d90c8205a4072808910164edc0608268808b005400487c10b2500b6016804500ae00540c582b880af011401680010c82222c00a86d30c1a01140168057002a222c3be83df05de09f43aa800317be442403480e1038e4eea02bc02d03220114193888b000219040b4801514be1ba40614045805a062c01cc01500f500b606b802d0096005400086410da605a411e8039085208fc17a840b042d00e6025866f1ed200e4035402d805a035201cc2fd103500b606b80010c821b4c11e88cf1036000432086d3002a05a400180bd02fe085c007801f04f60344a5c802380124eec01a822b277d000e123800280170cbc025400380021904036800300123e1a001c1dd0b3a000c0058023010208b4016882111d6137c133402d80021904036834b0ece1eec0408009005a104c01c805b021900e60008afd095a0e32016c00109be13ec44787df0719008e00581dd0b3a000c000864100da00b401184df0f7900b646a803509fe49343be40238016000c000864100da07740048035005a10341b5819300461e4c3de819f095a026404f882480470004320806d004500b600580010c8201b401680238332008a016c1dd0a5a1d9c37f859d0f2656243998035016618bc39e8068801707742ce8281003a002c5ef842d2326016c5978a310612139401a917d08024812005c0010c8225d40ee800905022ca43a180b70782006c04084e70611000e24e80010c8201b40ee80230502077c0474001808a061402b800300020024005804b01d6061c368801501960e6c19a80ed0ac615b40168501028d00b65ef85c7041a0b8a00cc0091fba2fac752400b84fa01140018185046e015c00480150016006411f8039017a073c03c90d7005900e6a6282a707e617540a2401981ae52ec034400b808a00540058003298a0614000800906d6435c00c82b5028a194c32684b5023a0e8c221807d075e2f3c2c985cb01223fa200cc01500120dac86b804504fa000c0c2823700ae0a9c03c803901523e0c478801903e21c8c3a780dd18ba3c0c1158d6a81bb00247b0822b1b11006672b8231009e03ba005c27d008a000c0c2823700ae0004004849d00161b0c12280150ac608640a28019180a234c86b802d07660502016c02d0012130c06e80f703e21c8c3a78c5d1ace08ac77840f799be394402782bd01df131c0ff40dd80123d3c6c2822b1ced01f6004812480f30ba444588b50bb901d657e8228808b011403e809d01ad011600a807d00ae000c36c80450c9a05bc03a8078808b000c36c8473116a01140008247293203da022c05706a60114001407d80ae0d4c0018045002a000ca628057017a000c03d8f9106420d4c36c8001001205d409880dd0392148449985cd1332091c63a81650efa10ac200807c81bb015c1a9813e80af037406a800300020054a87806b01b222d40c2804101de0dcc38f86b900ae23dc13440dd81ba0352063c009018d037600a818b00d5031e0d680ad045a3aa2044c23d00ae01c2001c0090006061404480c7047a005403588d31261031e00484a28113000c0c2800901120374374801502d2031c12286b726ca09bc8d2919f0096066c186896a818f000c04480dd002a02f40b486d3030a08fc17a9367042e102c19980c681bb061402c86a50da6035c11e80dc81af00248d240898002000c0c28009028a23dc0448269115e035c81340898006051400a8219154e234c602913b02d2022406381038652012a06dc00900d61a9409e8bb7047a18cc0e9821702c6507406cc2b11ed2012a02bc18d0d3a015c24c40d78c620ba45ef88de81a304e41d1928b002e313409a40c7806a0964185800921fe104c26f91a7021e28fa061c933017902360048e951b3208ac7cf4003848e000c91d80c3043e07ac365910f06160cbc192804b055a053404682608187000491d80c300063354255800903be1b2c8f7850b09be23245918375237d030e001803794020cdc185812322f9000e08b923b021602d402380db2b121be401b8265028500060008183000502962bc81be805702f4374892a8007000400480150ada000c12386d92a1e060405287411096012c061802b013a0c345fd94c504e5030e02580091096060415484288057012c004807f11de1a4c822829d053600ac1128c0329ea179ca2684570c1102960c080090e82212c0258049013a1e24a628211012f479c03fc11911dd000e000807f030a00042b680150006137c004830b014a030ca7a86d1012e1954239824d0c5a031c88982d103820a1c8bc8b2a8187025c0a240a5800215b400a80030012012c1cd80a501862fec9868177179d030e0ee859b0b3a012ca7a80c301a208ac0a9830d25350346025837701a2396c9998eaa81a3012c1bb80d118424ccc72640d180960a1466c8e4b2666) (ReplayFast.packedGroup 6 0x7c018800504fa001c00a80d921ae222c0f881970e3a1cfc01290b118c20cfc3d886e51eba03a402340258062001413e802b001e007c019801521ae07c438e873f0e52001c06c888b032e0f7c01b802501fa231c65483e507de0ebc0748fe710d201dc7fa4033803e00c4002827d000e00ac019801521ae07c439287230eea1d3c01c9399003e22ba01ccf751e9e3bc47ee8fe5057a0872019c02b0072001c007801f0066435c018800504fa07c438e87250eea00fa020cf4f1fca3bc40748fd6807f1cfc0198f871dfa01a480d8f5d01d20c8c8068055202d00e6015801f0062001413e80070066435c0f8871d0e4a1ca43ba8037277e4e6201bcf751e9e3efc1ab8ef0804b35b46d78d8b1b2a0da46da401f802a00941ef801f005600c4002827d28021c943ba800f000e03641c1800d005601a2012c025005600da012c01f005600fc00a8025046e00c4002827d28021c74394800700d20ecc7c18ef900723d6a012c00701b20eac002818503020d54190802508620be201fc02b04d2007e007800700660364445801e8073013c15e81fe806f001413e92e300d100be3218c5c804b01a41d98be2801f001c00a80bc801b31849198a58800b012c0078011000a009404e800c804b012c00390350096003c0088005004a003600a800c804b004400386310191003e00385ec801b001c0a9822b0149001e01580070096002400a800d005e01ac020847a800f003400a827d001e000c1d58007006e002410c8024806f002401b87570752116a01bc0c70119003e007800d002a01140258011000a061404e802f88b60a6c3094023a21e1c64a3b400f80de00360118037001a091c007864b009a05a2007c023054e00e2006c023054e11ec007802f0176160400a80370022012c01f800d03820b9c477402f854e0bd40bc8216801b00bc09c8023054e11ec006801105d6230a017c03700460a9c0088169264a0bd40c28aa723c6467a011c145006605140048023005e01a401d8061000e000401086410efa0c340b483df29d209e201dc007003900be0348023005e018401d80b904fa0cb410581c680771aac069402f80f609f40118069005e071c0708bdb01a500be0c283df0e160f840398c5906da165a011c00900d2008c1d58007007600bc2de878d009208ac1a48d628047008c3c680091c1e0124152822b1b2d00be01d921a80470514004802300d24b8c90d802f0f61008e025801d000646941908353034a008a017d0b12a4e00ba01dc6f104561d8a012d0d70efa0f7c0358071034223649998840802f015c0288015004a001c045800902ce016401d802b014e409c02d832921fe1e6420a801680b7012c98681528077016402b8051030a0054045803b17be10b462c90ff02a6040a01dc009002a01640128007011600ac05380570d06059c813803b0012021400b405980ae0c2c0288185046e005401280070756022c00481670efa0c3417783df00b21adc2d686a90d6208fc9b285c7035602ac26f88c321ae15dc0a280ff05d24a6c0be806704fa43f4384870f012a10cc3d48737045e08d42bf93030b3e1f0c39881f52712047c48b80e680b3059c0288185004a001c02c814480af005403581670012022c012801500a206a40c2800700ae01662ee81c480af116c3ab88510ad600ac1cb80ac80a3009401ac24700990096045801d00a20cdc00e832f004a012c01a809d0bd90146045801d0012000c01a86d500a20cbc05c40518d1e197407a404d801215dc19b906304ca038c0258043000e051404e8015012d004e0098184808f0024806401b825a044409f4013806e006c00940378c8215dc0004013830a045c0098021006d006e00d90630095006e009801b02e6099407c89f3008e27f431d84a70f6e1f8c080860714ca017c4fb89f1000e4232023c0f900ba04e44fb815113e1006e009833704ca0c2c08084ad22864f3c0d881050116006a009c24b008a040402584ad008e0a3416e804d052a4c9c2708013053101362569486808f012c13282c306264f3c91d8294808b418c0c24043aa4a00e6008908c805700ac1de83c4805723dc0a2803311ee151c03580bd005653ec01c80430096165c40f8184808700cc47b826e80730bd40a5402b8c820002008c02b002201643c48007027a012c01c8001003a19040b48ef68073000c000801d0c82005407d80388057012c23d818e803b000c0c24017818a08e2003c021003a00ac0c28009002a001c38c806b01b2467c09d82750a56036a003c02b077a0eec00a8185003a08dc1d5830b066a005c01a80690efa0f7c003401d8056061400a802100860c2c19480170096007435280348087002403586a502762edc10680da8057099400a9063096e07ac36a84b3066e010ca92802a8087012c0108789027604448f382f10073002405e809d00fd00b61118cd513e5008602c806f066600e200ec01504dd005e24e80210116005c57e825e802f06140018021011612dc00b84b301261274021802d085a079c8a583c10f6600743d4919303f5010e8a58208805b022c0f3914b0f7204ac14587cf0199008624e8075111e061400183ab093a020c043802115fa033c424884d26ae1b2c25b84b30f6e005c51c87a50c4e10dc01691c102d628d42e380ae805b018c026805129a9008657e8a36802f12740238afd147e)) (q (ReplayFast.packedGroup 5 0x12740008003000e086c01681510441003600280010006002400382d903d6099400d8263017e0882004c009001700d40024009800a002c0008007002e00240ee81eb24760994257801b1f060b640794009800a005c00086410006001c0f58337001248ec13280550036003c5138a1903be00348df400f895e0002005c005004200043208003016a001c00b81eb066e099402a801b001607740798029001b0b64a29400b893a002666a8002800f002400a800500161b54011884b009500160048007033a00ec01580150432435c0a28aa7003a15bc2bb8005001a04b44f18057008e00f2006c049002e22f40264007801200ac01d819d002a435c0a28039008a003400e856f0aca001400380d90e32467c17380532816013c9554007801200ec0a2802b002a435c00e83ab001a00e410c8103001e005c00380df21fe42c4009841105b5004e478801926660102007c02b007600240a281030072086400380df21fe17c2003c03b04320514004802b002a435c00e80070756409c3be83df024a03c49998032801b15dc00e4007804a00340078037072e001a002c3ab1a0a00c401f801f000a4cca001c003002500b611b802c803709f400d401184fa0042021c27d0085001600280a0809702c4025405784fa044202ac23701c5014e002806480a309f4495404f977a004a026c27d1175012613e8362808f083400940458226012a020c0051cad00fe0028e848073046c0254037800a3aa2019c0051ca900c60028e8e805f001472f4025800a396200fc0051c99003e0028ce6801b001476540079da600160068015000a001c06c83830179003601583df001a0054012400d802a001400380d9111602f2002c00900562f540068d05000a09f4003801521ae07c438e87230e521d3c00f803119d633ec68d800f077600bc68a4031803e0eac015800d000a09f484f92e2803f007c0158bd5000a09f400a90d703e21c943ba871d0e7e003484f8007017a00ac5ea800d1a0a064c6768d2919fa009407483231a4201546924025801a001413e80691a52014c691401f80562f54002827d002a435c0f8871d0e520034682800719da34741ab8cfc801f0034682800719d633ec1ab8d0e801b002400a803307be003c1a18031000a09f401590d703e21c943ba802500660034012802b003e00c4002827d21ae07c4391874f000e00e2012c02b00660f7c00f800f0062001413e8007004a00dc00a80d921ae222c0f8871d216231843d8946b0e7e1b94020921b08ae011a01bc00f005600cc00f8031000a09f4003801501b2435c44581f10e3a1ca401b946b067e3fbc1b48f5c804b003c015803307be) (q (ReplayFast.packedGroup 2 0x52009c005000e00340048001001f0b640218106801b001400086410006002491d800d066e099402a800f0556081c017400f800a000491d800f001a12bc7c1400f800a00840038011000219040018009001a07ac19b826500aa006c00786e900a2004c00a80bf055500560138006802702fc131400f8042) (ReplayFast.packedGroup 1 0xb000a00340ee80010012001c2578003001e3e0a001c0050002003432080030012001c00881eb00260cdc132805502ae006c374810700a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32257 : (runProg 6 (evenMask 217) (s32257,get4 s32257 0) p32257).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h22 h40 h48 h76 h84 h86 h88 h104 h106 h116 h126
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u116 (R u88 (R u84 Z1003 84) 88) 116)
  have u82 := (R u116 (R u88 (R u84 Z1009 84) 88) 116)
  have u92 := (R u116 (R u88 (R u84 Z1014 84) 88) 116)
  have u68 := (R u116 (R u88 (R u84 Z1015 84) 88) 116)
  have u24 := (R u88 Z1182 88)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s32257 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3978,(R (R Z7801 u40 40) u104 104),(R u1 Z3 1)⟩,⟨(R Z940 u20 20),Z5100,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1959,Z6168,Z1959,Z1959⟩,⟨Z2961,Z7097,Z2961,Z2961⟩⟩,⟨⟨Z247,Z4332,Z247,Z247⟩,⟨Z1290,(R Z5466 u106 106),Z1290,Z1290⟩,⟨(R Z2210 u47 47),Z6572,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u126 Z3218 126),(R Z7226 u82 82),(R u126 Z3218 126),(R u126 Z3218 126)⟩⟩,⟨⟨Z465,Z4515,Z465,Z465⟩,⟨Z1494,(R Z5636 u106 106),Z1494,Z1494⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6817 u68 68),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3399,(R Z7387 u83 83),Z3399,Z3399⟩⟩,⟨⟨Z702,Z4754,Z702,Z702⟩,⟨(R Z1762 u106 106),Z5802,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2717 49),Z6945,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3649,(R (R (R Z7667 u40 40) u92 92) u104 104),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4018,Z7836,(R u65 Z29 65)⟩,⟨(R u22 Z1084 22),Z5124,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R (R Z2002 u40 40) u47 47),(R Z6228 u82 82),(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨(R u126 Z3009 126),Z7133,(R u126 Z3009 126),(R u126 Z3009 126)⟩⟩,⟨⟨Z291,Z4370,Z291,Z291⟩,⟨Z1306,Z5523,Z1306,Z1306⟩,⟨Z2244,(R (R Z6650 u40 40) u104 104),Z2244,Z2244⟩,⟨(R u63 Z3241 63),(R (R (R Z7250 u40 40) u82 82) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z512,Z4544,Z512,Z512⟩,⟨Z1527,(R Z5690 u106 106),Z1527,Z1527⟩,⟨(R u113 Z2529 113),(R (R (R Z6863 u40 40) u68 68) u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3491,Z7442,Z3491,Z3491⟩⟩,⟨⟨Z720,Z4814,Z720,Z720⟩,⟨Z1812,Z5922,Z1812,Z1812⟩,⟨(R u126 Z2781 126),Z6990,(R u126 Z2781 126),(R u126 Z2781 126)⟩,⟨Z3716,(R (R Z7698 u40 40) u104 104),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4138,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 Z1165 88),Z5148,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z2131 u106 106),(R Z6404 u92 92),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3071,Z7165,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z331 79),Z4414,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1349,Z5548,Z1349,Z1349⟩,⟨Z2304,(R (R (R Z6724 u40 40) u68 68) u104 104),Z2304,Z2304⟩,⟨(R u127 Z3263 127),(R Z7278 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u76 (R Z613 u68 68) 76),(R Z4594 u106 106),(R u76 (R Z613 u68 68) 76),(R u76 (R Z613 u68 68) 76)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5725 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2551 49),Z6896,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3555,(R Z7568 u92 92),Z3555,Z3555⟩⟩,⟨⟨(R u79 Z747 79),Z4847,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1871,Z6064,Z1871,Z1871⟩,⟨(R u127 Z2847 127),(R (R Z7018 u40 40) u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3765,(R (R Z7741 u40 40) u104 104),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4166,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1239,Z5180,Z1239,Z1239⟩,⟨Z2149,Z6494,Z2149,Z2149⟩,⟨(R u127 (R u126 Z3154 126) 127),(R Z7191 u82 82),(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z4472,(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨(R (R Z1418 u12 12) u20 20),Z5579,(R (R Z1418 u12 12) u20 20),(R (R Z1418 u12 12) u20 20)⟩,⟨(R u48 Z2349 48),(R (R (R (R Z6757 u40 40) u68 68) u82 82) u104 104),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3320,(R (R Z7332 u83 83) u92 92),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z659 79),(R Z4656 u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5758,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u116 (R u84 Z2680 84) 116),(R Z6917 u83 83),(R u116 (R u84 Z2680 84) 116),(R u116 (R u84 Z2680 84) 116)⟩,⟨Z3615,Z7625,Z3615,Z3615⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R Z4883 u106 106),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1929,Z6130,Z1929,Z1929⟩,⟨(R u116 (R u88 Z2898 88) 116),(R Z7044 u82 82),(R u116 (R u88 Z2898 88) 116),(R u116 (R u88 Z2898 88) 116)⟩,⟨Z3858,Z7764,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3994,(R (R Z7818 u40 40) u104 104),(R u1 Z12 1)⟩,⟨Z1049,Z5105,Z1049,Z1049⟩,⟨Z1969,(R Z6184 u82 82),Z1969,Z1969⟩,⟨(R Z2986 u62 62),Z7105,(R Z2986 u62 62),(R Z2986 u62 62)⟩⟩,⟨⟨Z260,Z4340,Z260,Z260⟩,⟨Z1294,(R Z5488 u106 106),Z1294,Z1294⟩,⟨Z2218,Z6584,Z2218,Z2218⟩,⟨(R u126 Z3222 126),(R (R (R (R Z7231 u40 40) u82 82) u92 92) u104 104),(R u126 Z3222 126),(R u126 Z3222 126)⟩⟩,⟨⟨Z478,Z4519,Z478,Z478⟩,⟨Z1499,Z5653,Z1499,Z1499⟩,⟨(R u48 (R Z2477 u47 47) 48),(R (R Z6828 u68 68) u92 92),(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨Z3451,(R (R Z7416 u40 40) u104 104),Z3451,Z3451⟩⟩,⟨⟨Z706,Z4758,Z706,Z706⟩,⟨Z1782,(R Z5818 u106 106),Z1782,Z1782⟩,⟨(R u113 Z2732 113),Z6966,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3663,(R (R (R Z7672 u40 40) u92 92) u104 104),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4026,Z7844,(R u65 Z34 65)⟩,⟨(R u22 Z1094 22),Z5129,(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨(R Z2024 u104 104),(R Z6292 u83 83),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z3025 63),Z7144,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z297 u86 86),Z4378,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1321,Z5532,Z1321,Z1321⟩,⟨Z2250,Z6670,Z2250,Z2250⟩,⟨(R u127 Z3250 127),(R Z7255 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4556,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u126 Z1533 126),Z5709,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u113 Z2533 113),(R (R (R Z6868 u40 40) u68 68) u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3498,(R (R Z7454 u40 40) u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z726 15),Z4818,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1817,(R (R (R Z6002 u40 40) u68 68) u104 104),Z1817,Z1817⟩,⟨(R u126 Z2796 126),Z6995,(R u126 Z2796 126),(R u126 Z2796 126)⟩,⟨Z3733,(R (R Z7713 u40 40) u104 104),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z88,Z4145,Z88,Z88⟩,⟨(R u88 (R u84 Z1214 84) 88),Z5157,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2137,(R (R Z6422 u40 40) u104 104),Z2137,Z2137⟩,⟨(R Z3096 u52 52),(R (R Z7173 u82 82) u83 83),(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨(R u79 Z341 79),Z4428,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1364,Z5553,Z1364,Z1364⟩,⟨(R Z2319 u47 47),(R Z6735 u68 68),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u63 Z3271 63),(R Z7283 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u92 92),Z4612,(R (R u76 (R Z617 u68 68) 76) u92 92),(R (R u76 (R Z617 u68 68) 76) u92 92)⟩,⟨(R Z1627 u24 24),Z5730,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2572 113),(R Z6902 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3579,(R (R Z7581 u40 40) u104 104),Z3579,Z3579⟩⟩,⟨⟨(R u79 Z751 79),(R Z4852 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1897,Z6080,Z1897,Z1897⟩,⟨Z2855,Z7023,Z2855,Z2855⟩,⟨Z3826,(R (R Z7748 u40 40) u104 104),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4178,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1262,Z5421,Z1262,Z1262⟩,⟨Z2153,Z6532,Z2153,Z2153⟩,⟨(R u127 Z3165 127),(R Z7196 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4482,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1456,Z5599,Z1456,Z1456⟩,⟨Z2355,(R (R Z6763 u68 68) u82 82),Z2355,Z2355⟩,⟨Z3327,(R (R (R Z7346 u40 40) u83 83) u104 104),Z3327,Z3327⟩⟩,⟨⟨Z680,(R Z4668 u106 106),Z680,Z680⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5769 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u116 Z2685 116),(R (R (R Z6925 u40 40) u83 83) u104 104),(R u116 Z2685 116),(R u116 Z2685 116)⟩,⟨Z3619,(R Z7642 u92 92),Z3619,Z3619⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4892,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1933,Z6138,Z1933,Z1933⟩,⟨(R u49 Z2921 49),(R Z7049 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3866,(R (R Z7776 u40 40) u104 104),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4002,(R (R Z7823 u40 40) u104 104),(R u65 Z21 65)⟩,⟨(R Z1070 u86 86),Z5110,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z1973 u104 104),(R Z6194 u82 82),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R Z2990 u62 62),(R Z7112 u92 92),(R Z2990 u62 62),(R Z2990 u62 62)⟩⟩,⟨⟨(R u22 Z264 22),Z4346,(R u22 Z264 22),(R u22 Z264 22)⟩,⟨Z1298,Z5506,Z1298,Z1298⟩,⟨Z2235,Z6612,Z2235,Z2235⟩,⟨(R u126 Z3226 126),(R (R Z7237 u82 82) u92 92),(R u126 Z3226 126),(R u126 Z3226 126)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4525 u106 106),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1503,Z5657,Z1503,Z1503⟩,⟨(R u49 Z2514 49),(R (R (R Z6841 u40 40) u68 68) u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3456,(R Z7424 u92 92),Z3456,Z3456⟩⟩,⟨⟨Z711,Z4766,Z711,Z711⟩,⟨Z1791,(R Z5840 u106 106),Z1791,Z1791⟩,⟨(R u113 Z2743 113),(R Z6972 u92 92),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3680,(R Z7681 u92 92),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4038,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u22 Z1098 22) u24 24),Z5138,(R (R u22 Z1098 22) u24 24),(R (R u22 Z1098 22) u24 24)⟩,⟨Z2029,Z6320,Z2029,Z2029⟩,⟨(R u127 Z3050 127),(R (R Z7153 u40 40) u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z302 15),Z4392,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R (R Z1336 u82 82) u92 92),Z5536,(R (R Z1336 u82 82) u92 92),(R (R Z1336 u82 82) u92 92)⟩,⟨Z2276,Z6694,Z2276,Z2276⟩,⟨(R u127 Z3254 127),(R Z7264 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4564 u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u126 Z1542 126),Z5714,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u113 Z2537 113),(R Z6879 u68 68),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3517,(R (R Z7470 u40 40) u104 104),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z732 15),Z4824,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1827,(R Z6028 u68 68),Z1827,Z1827⟩,⟨(R u63 Z2811 63),Z7000,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3756,Z7721,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4150,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1218 88),Z5162,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2141,Z6448,Z2141,Z2141⟩,⟨(R u116 Z3111 116),(R (R Z7178 u82 82) u83 83),(R u116 Z3111 116),(R u116 Z3111 116)⟩⟩,⟨⟨Z349,(R Z4442 u106 106),Z349,Z349⟩,⟨(R (R Z1389 u83 83) u92 92),(R Z5559 u106 106),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨Z2330,(R Z6742 u68 68),Z2330,Z2330⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z7289 u82 82),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R u15 Z631 15),Z4630,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R Z1631 u24 24),(R Z5736 u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2610 49),(R Z6907 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3586,Z7596,Z3586,Z3586⟩⟩,⟨⟨(R u79 Z755 79),Z4857,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1905,Z6110,Z1905,Z1905⟩,⟨(R (R (R Z2882 u24 24) u40 40) u52 52),Z7030,(R (R (R Z2882 u24 24) u40 40) u52 52),(R (R (R Z2882 u24 24) u40 40) u52 52)⟩,⟨Z3830,(R (R Z7753 u40 40) u104 104),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4316,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1274,(R Z5436 u106 106),Z1274,Z1274⟩,⟨Z2158,Z6546,Z2158,Z2158⟩,⟨(R u126 Z3210 126),(R Z7201 u82 82),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u65 Z441 65),Z4490,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1470,Z5608,Z1470,Z1470⟩,⟨(R u48 Z2363 48),(R Z6783 u68 68),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3351,(R Z7360 u83 83),Z3351,Z3351⟩⟩,⟨⟨Z690,Z4688,Z690,Z690⟩,⟨Z1734,Z5781,Z1734,Z1734⟩,⟨(R u116 Z2690 116),(R Z6934 u92 92),(R u116 Z2690 116),(R u116 Z2690 116)⟩,⟨Z3635,(R Z7647 u92 92),Z3635,Z3635⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5089,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1943,Z6146,Z1943,Z1943⟩,⟨(R u113 Z2943 113),(R Z7058 u83 83),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3881,(R (R Z7781 u40 40) u104 104),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4010,(R (R Z7829 u40 40) u104 104),(R u65 Z25 65)⟩,⟨Z1075,Z5117,Z1075,Z1075⟩,⟨Z1977,(R Z6212 u82 82),Z1977,Z1977⟩,⟨(R u126 Z2998 126),Z7127,(R u126 Z2998 126),(R u126 Z2998 126)⟩⟩,⟨⟨Z282,Z4358,Z282,Z282⟩,⟨Z1302,Z5512,Z1302,Z1302⟩,⟨Z2240,(R (R Z6632 u40 40) u104 104),Z2240,Z2240⟩,⟨(R u63 Z3232 63),(R Z7244 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u76 Z497 76),Z4532,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u22 Z1511 22),Z5669,(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u113 Z2525 113),(R Z6846 u68 68),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3465,Z7434,Z3465,Z3465⟩⟩,⟨⟨Z716,(R Z4806 u106 106),Z716,Z716⟩,⟨Z1799,(R Z5850 u106 106),Z1799,Z1799⟩,⟨Z2753,Z6982,Z2753,Z2753⟩,⟨Z3686,Z7689,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4130,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1153 u24 24),Z5142,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2102,Z6344,Z2102,Z2102⟩,⟨(R u127 Z3061 127),Z7158,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z314 15),Z4402,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R (R Z1340 u82 82) u92 92),Z5542,(R (R Z1340 u82 82) u92 92),(R (R Z1340 u82 82) u92 92)⟩,⟨(R (R Z2289 u106 106) u112 112),(R (R Z6714 u68 68) u82 82),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R u127 Z3258 127),(R (R (R Z7273 u40 40) u82 82) u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4580,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5719,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2547 49),Z6886,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3536,Z7481,Z3536,Z3536⟩⟩,⟨⟨(R u79 Z743 79),Z4835,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u116 Z1847 116),Z6050,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u127 Z2834 127),Z7012,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3761,Z7732,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z4158,(R (R Z139 u68 68) u83 83),(R (R Z139 u68 68) u83 83)⟩,⟨(R u88 Z1228 88),(R Z5173 u106 106),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2145,(R Z6486 u92 92),Z2145,Z2145⟩,⟨(R u63 Z3140 63),(R (R Z7186 u82 82) u83 83),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4452,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1398,(R Z5567 u106 106),Z1398,Z1398⟩,⟨Z2344,(R (R Z6751 u68 68) u82 82),Z2344,Z2344⟩,⟨(R u127 Z3297 127),(R Z7296 u83 83),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4644,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1659,Z5750,Z1659,Z1659⟩,⟨(R u113 Z2632 113),(R Z6912 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3595,(R (R Z7605 u40 40) u104 104),Z3595,Z3595⟩⟩,⟨⟨(R u15 Z761 15),Z4866,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1920,(R Z6122 u92 92),Z1920,Z1920⟩,⟨(R u116 Z2886 116),(R Z7040 u82 82),(R u116 Z2886 116),(R u116 Z2886 116)⟩,⟨Z3847,Z7758,Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4324,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1286,Z5454,Z1286,Z1286⟩,⟨Z2197,Z6562,Z2197,Z2197⟩,⟨(R u126 Z3214 126),(R Z7218 u82 82),(R u126 Z3214 126),(R u126 Z3214 126)⟩⟩,⟨⟨(R u65 Z450 65),Z4504,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1481,(R Z5618 u106 106),Z1481,Z1481⟩,⟨(R u126 Z2384 126),(R (R Z6806 u68 68) u92 92),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3392,(R (R (R Z7378 u40 40) u83 83) u104 104),Z3392,Z3392⟩⟩,⟨⟨Z694,Z4704,Z694,Z694⟩,⟨Z1751,(R Z5796 u106 106),Z1751,Z1751⟩,⟨(R u116 Z2694 116),(R (R Z6939 u40 40) u104 104),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3642,(R (R (R Z7653 u40 40) u92 92) u104 104),Z3642,Z3642⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5093,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1955,Z6154,Z1955,Z1955⟩,⟨(R u113 Z2953 113),(R (R Z7075 u40 40) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3895,Z7796,Z3895,Z3895⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3980,(R (R Z7802 u40 40) u104 104),(R u1 Z5 1)⟩,⟨(R Z941 u20 20),Z5102,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1960,(R Z6174 u82 82),Z1960,Z1960⟩,⟨Z2965,Z7098,Z2965,Z2965⟩⟩,⟨⟨(R u22 Z250 22),Z4334,(R u22 Z250 22),(R u22 Z250 22)⟩,⟨Z1291,Z5470,Z1291,Z1291⟩,⟨(R Z2212 u47 47),(R (R Z6574 u40 40) u104 104),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u126 Z3219 126),(R (R Z7227 u82 82) u92 92),(R u126 Z3219 126),(R u126 Z3219 126)⟩⟩,⟨⟨Z466,Z4516,Z466,Z466⟩,⟨Z1495,Z5640,Z1495,Z1495⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6818 u68 68) u92 92),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3417,(R Z7390 u83 83),Z3417,Z3417⟩⟩,⟨⟨Z703,Z4755,Z703,Z703⟩,⟨(R Z1763 u106 106),Z5805,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2719 49),(R Z6959 u92 92),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3651,(R (R (R Z7668 u40 40) u92 92) u104 104),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4020,Z7838,(R u65 Z30 65)⟩,⟨(R u22 Z1085 22),Z5125,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2015,(R Z6232 u82 82),Z2015,Z2015⟩,⟨(R Z3015 u106 106),Z7135,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R Z294 u86 86),Z4372,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1307,(R Z5525 u106 106),Z1307,Z1307⟩,⟨Z2245,(R (R Z6652 u40 40) u104 104),Z2245,Z2245⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z7251 u82 82),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u15 Z525 15),Z4545,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1529,(R Z5691 u106 106),Z1529,Z1529⟩,⟨(R u113 Z2530 113),(R (R (R Z6864 u40 40) u68 68) u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3493,(R (R Z7446 u40 40) u104 104),Z3493,Z3493⟩⟩,⟨⟨Z721,Z4815,Z721,Z721⟩,⟨Z1813,(R Z5954 u68 68),Z1813,Z1813⟩,⟨(R u126 Z2787 126),Z6991,(R u126 Z2787 126),(R u126 Z2787 126)⟩,⟨Z3718,(R (R Z7705 u40 40) u104 104),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4140,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1171,(R Z5150 u106 106),Z1171,Z1171⟩,⟨(R Z2133 u106 106),Z6408,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3087,Z7166,Z3087,Z3087⟩⟩,⟨⟨(R u79 Z334 79),Z4416,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1355,Z5549,Z1355,Z1355⟩,⟨Z2312,(R Z6726 u68 68),Z2312,Z2312⟩,⟨Z3264,(R Z7279 u82 82),Z3264,Z3264⟩⟩,⟨⟨(R (R u76 Z614 76) u92 92),(R Z4596 u106 106),(R (R u76 Z614 76) u92 92),(R (R u76 Z614 76) u92 92)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5726,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u116 (R u113 Z2568 113) 116),Z6899,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨Z3560,(R (R (R Z7571 u40 40) u92 92) u104 104),Z3560,Z3560⟩⟩,⟨⟨(R u79 Z748 79),Z4849,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1873,Z6072,Z1873,Z1873⟩,⟨(R u127 Z2849 127),(R (R Z7020 u40 40) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3810,Z7743,Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4168,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1247,Z5181,Z1247,Z1247⟩,⟨Z2150,Z6500,Z2150,Z2150⟩,⟨(R u127 Z3162 127),(R Z7192 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z406,Z4476,Z406,Z406⟩,⟨(R (R Z1420 u12 12) u20 20),Z5584,(R (R Z1420 u12 12) u20 20),(R (R Z1420 u12 12) u20 20)⟩,⟨(R u48 Z2350 48),(R (R Z6758 u68 68) u82 82),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3323,(R (R (R (R Z7336 u40 40) u83 83) u92 92) u104 104),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z660 79),(R Z4662 u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5759,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u116 (R u84 Z2682 84) 116),(R (R Z6920 u83 83) u92 92),(R u116 (R u84 Z2682 84) 116),(R u116 (R u84 Z2682 84) 116)⟩,⟨Z3616,(R Z7633 u92 92),Z3616,Z3616⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4884 u106 106),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1930,Z6132,Z1930,Z1930⟩,⟨(R u116 (R u88 Z2903 88) 116),(R (R (R Z7046 u40 40) u82 82) u104 104),(R u116 (R u88 Z2903 88) 116),(R u116 (R u88 Z2903 88) 116)⟩,⟨Z3860,Z7765,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3996,(R (R Z7819 u40 40) u104 104),(R u1 Z18 1)⟩,⟨Z1063,Z5106,Z1063,Z1063⟩,⟨Z1970,(R (R Z6186 u82 82) u92 92),Z1970,Z1970⟩,⟨(R Z2987 u62 62),Z7106,(R Z2987 u62 62),(R Z2987 u62 62)⟩⟩,⟨⟨(R u22 Z261 22),(R Z4341 u106 106),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1295,(R Z5489 u106 106),Z1295,Z1295⟩,⟨Z2219,Z6600,Z2219,Z2219⟩,⟨(R u126 Z3223 126),(R (R Z7233 u82 82) u92 92),(R u126 Z3223 126),(R u126 Z3223 126)⟩⟩,⟨⟨(R Z483 u12 12),Z4520,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1500,Z5654,Z1500,Z1500⟩,⟨(R u48 (R (R Z2478 u40 40) u47 47) 48),(R (R (R Z6832 u40 40) u68 68) u104 104),(R u48 (R (R Z2478 u40 40) u47 47) 48),(R u48 (R (R Z2478 u40 40) u47 47) 48)⟩,⟨Z3452,Z7421,Z3452,Z3452⟩⟩,⟨⟨Z707,Z4759,Z707,Z707⟩,⟨Z1783,(R Z5820 u106 106),Z1783,Z1783⟩,⟨(R u113 Z2733 113),Z6969,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3665,(R Z7673 u92 92),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z35,Z4028,Z7845,Z35⟩,⟨(R u22 Z1095 22),(R Z5131 u106 106),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R Z2025 u104 104),Z6298,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z3037 63),(R (R Z7145 u40 40) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z298 u86 86),Z4384,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1324,Z5533,Z1324,Z1324⟩,⟨(R u48 Z2253 48),Z6672,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u127 Z3251 127),(R Z7256 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4558,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u126 Z1536 126),(R Z5710 u106 106),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u113 Z2534 113),(R Z6870 u68 68),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3500,Z7459,Z3500,Z3500⟩⟩,⟨⟨(R u15 Z727 15),(R Z4819 u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1818,(R (R (R Z6004 u40 40) u68 68) u104 104),Z1818,Z1818⟩,⟨(R Z2802 u86 86),Z6996,(R Z2802 u86 86),(R Z2802 u86 86)⟩,⟨Z3735,(R (R Z7714 u40 40) u104 104),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4146,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z5158 u106 106),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2138,Z6434,Z2138,Z2138⟩,⟨(R u116 Z3099 116),(R (R Z7175 u82 82) u83 83),(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨(R u79 Z343 79),Z4432,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1367,Z5554,Z1367,Z1367⟩,⟨Z2326,(R (R Z6736 u68 68) u92 92),Z2326,Z2326⟩,⟨(R u63 (R u48 Z3272 48) 63),(R Z7285 u82 82),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨Z618,Z4616,Z618,Z618⟩,⟨(R Z1628 u24 24),(R Z5732 u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2573 113),(R Z6904 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3581,Z7587,Z3581,Z3581⟩⟩,⟨⟨(R u79 Z752 79),Z4853,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1899,Z6084,Z1899,Z1899⟩,⟨Z2859,Z7026,Z2859,Z2859⟩,⟨Z3827,(R (R Z7749 u40 40) u104 104),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4180,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1265,(R Z5424 u106 106),Z1265,Z1265⟩,⟨Z2154,Z6536,Z2154,Z2154⟩,⟨(R u127 Z3166 127),(R Z7197 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4484,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1464,Z5600,Z1464,Z1464⟩,⟨Z2357,(R (R Z6769 u68 68) u83 83),Z2357,Z2357⟩,⟨Z3328,(R Z7351 u83 83),Z3328,Z3328⟩⟩,⟨⟨Z684,Z4676,Z684,Z684⟩,⟨Z1712,(R Z5771 u106 106),Z1712,Z1712⟩,⟨(R u116 (R u84 Z2686 84) 116),(R Z6927 u83 83),(R u116 (R u84 Z2686 84) 116),(R u116 (R u84 Z2686 84) 116)⟩,⟨Z3620,(R Z7644 u92 92),Z3620,Z3620⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4895,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1934,Z6140,Z1934,Z1934⟩,⟨(R u49 Z2929 49),(R Z7051 u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3868,(R (R Z7777 u40 40) u104 104),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4004,(R (R Z7825 u40 40) u104 104),(R u65 Z22 65)⟩,⟨(R Z1071 u86 86),Z5112,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z1974 u104 104),(R Z6204 u82 82),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R Z2991 u62 62),(R Z7117 u92 92),(R Z2991 u62 62),(R Z2991 u62 62)⟩⟩,⟨⟨(R u22 Z267 22),Z4348,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1299,Z5509,Z1299,Z1299⟩,⟨Z2236,Z6624,Z2236,Z2236⟩,⟨(R u126 Z3227 126),(R Z7238 u82 82),(R u126 Z3227 126),(R u126 Z3227 126)⟩⟩,⟨⟨(R u76 Z488 76),(R Z4526 u106 106),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u22 Z1505 22),Z5658,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u49 Z2515 49),(R Z6842 u68 68),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3458,(R (R (R Z7427 u40 40) u92 92) u104 104),Z3458,Z3458⟩⟩,⟨⟨Z712,Z4799,Z712,Z712⟩,⟨Z1796,(R Z5841 u106 106),Z1796,Z1796⟩,⟨(R u113 Z2744 113),(R (R (R Z6975 u40 40) u92 92) u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3682,(R Z7683 u92 92),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4040,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u22 Z1100 22) u24 24),Z5139,(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨Z2083,(R (R Z6324 u40 40) u104 104),Z2083,Z2083⟩,⟨(R u127 Z3051 127),(R (R Z7154 u40 40) u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4394 u106 106),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1337 u92 92),Z5537,(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R u76 Z2277 76),Z6698,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u127 Z3255 127),(R (R (R Z7265 u40 40) u82 82) u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4568,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u126 Z1545 126),Z5715,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u113 Z2538 113),(R Z6880 u68 68),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3527,(R (R Z7472 u40 40) u104 104),Z3527,Z3527⟩⟩,⟨⟨(R u15 Z735 15),Z4827,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1833,Z6030,Z1833,Z1833⟩,⟨(R u63 Z2814 63),(R (R Z7002 u40 40) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3758,Z7722,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4152,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 (R u84 Z1225 84) 88),Z5163,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2142,(R Z6452 u92 92),Z2142,Z2142⟩,⟨(R u116 Z3114 116),(R (R Z7179 u82 82) u83 83),(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨Z353,(R Z4444 u106 106),Z353,Z353⟩,⟨(R Z1390 u92 92),Z5561,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2339,(R Z6746 u68 68),Z2339,Z2339⟩,⟨(R u127 (R u126 Z3292 126) 127),(R Z7292 u82 82),(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4632,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u88 Z1646 88),Z5740,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z6908 u82 82),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3589,(R (R Z7598 u40 40) u104 104),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z757 79),Z4859,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1906,Z6112,Z1906,Z1906⟩,⟨(R (R Z2883 u24 24) u40 40),Z7032,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3831,Z7754,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4318,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1282,Z5438,Z1282,Z1282⟩,⟨Z2159,Z6548,Z2159,Z2159⟩,⟨(R u126 Z3211 126),(R (R Z7215 u82 82) u92 92),(R u126 Z3211 126),(R u126 Z3211 126)⟩⟩,⟨⟨(R u65 Z446 65),Z4492,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1471,(R Z5610 u106 106),Z1471,Z1471⟩,⟨(R Z2373 u62 62),(R (R (R Z6786 u40 40) u68 68) u104 104),(R Z2373 u62 62),(R Z2373 u62 62)⟩,⟨Z3352,(R Z7361 u83 83),Z3352,Z3352⟩⟩,⟨⟨Z691,Z4698,Z691,Z691⟩,⟨Z1735,Z5786,Z1735,Z1735⟩,⟨(R u116 (R u84 Z2691 84) 116),Z6935,(R u116 (R u84 Z2691 84) 116),(R u116 (R u84 Z2691 84) 116)⟩,⟨Z3637,(R Z7648 u92 92),Z3637,Z3637⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5090,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1944,Z6148,Z1944,Z1944⟩,⟨(R u113 Z2946 113),(R Z7062 u83 83),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3882,Z7783,Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4012,(R (R Z7832 u40 40) u104 104),(R u65 Z26 65)⟩,⟨(R u22 Z1081 22),Z5118,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z1990,(R Z6216 u82 82),Z1990,Z1990⟩,⟨(R u126 Z3002 126),(R (R Z7130 u40 40) u104 104),(R u126 Z3002 126),(R u126 Z3002 126)⟩⟩,⟨⟨Z284,Z4360,Z284,Z284⟩,⟨Z1303,(R Z5514 u106 106),Z1303,Z1303⟩,⟨Z2241,(R (R Z6636 u40 40) u104 104),Z2241,Z2241⟩,⟨(R u63 Z3234 63),(R Z7246 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u76 Z499 76),Z4534,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1512,Z5670,Z1512,Z1512⟩,⟨(R u113 Z2526 113),(R Z6847 u68 68),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3467,(R (R Z7437 u40 40) u104 104),Z3467,Z3467⟩⟩,⟨⟨Z717,Z4808,Z717,Z717⟩,⟨Z1800,Z5855,Z1800,Z1800⟩,⟨(R u22 Z2766 22),Z6984,(R u22 Z2766 22),(R u22 Z2766 22)⟩,⟨Z3688,(R (R Z7690 u40 40) u104 104),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4132,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1154 u24 24),Z5143,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2107,Z6346,Z2107,Z2107⟩,⟨(R u127 Z3062 127),Z7159,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z317 15),Z4404,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1341,Z5543,Z1341,Z1341⟩,⟨Z2295,(R Z6716 u68 68),Z2295,Z2295⟩,⟨(R u127 Z3259 127),(R (R (R Z7274 u40 40) u82 82) u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u76 Z595 76),Z4584,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5720,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2548 49),Z6891,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3538,Z7484,Z3538,Z3538⟩⟩,⟨⟨(R u79 Z744 79),Z4836,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u116 Z1852 116),(R Z6054 u92 92),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u127 Z2837 127),Z7014,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3762,(R (R Z7734 u40 40) u104 104),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z154,Z4160,Z154,Z154⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5175 u106 106),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2146,(R Z6488 u92 92),Z2146,Z2146⟩,⟨(R u127 (R u126 Z3151 126) 127),(R (R Z7187 u82 82) u83 83),(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4458,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1401,(R Z5569 u106 106),Z1401,Z1401⟩,⟨Z2345,(R (R (R Z6752 u68 68) u82 82) u92 92),Z2345,Z2345⟩,⟨Z3317,(R Z7297 u83 83),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z648 79),(R Z4650 u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5754 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2634 113),(R Z6913 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3596,(R (R Z7613 u40 40) u104 104),Z3596,Z3596⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R Z4869 u106 106),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1922,(R Z6124 u92 92),Z1922,Z1922⟩,⟨(R u88 Z2889 88),(R (R Z7041 u82 82) u92 92),(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3848,Z7759,Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4326,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1287,Z5455,Z1287,Z1287⟩,⟨Z2198,Z6564,Z2198,Z2198⟩,⟨(R u126 Z3215 126),(R (R (R Z7220 u40 40) u82 82) u104 104),(R u126 Z3215 126),(R u126 Z3215 126)⟩⟩,⟨⟨(R u65 Z452 65),Z4506,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1482,Z5623,Z1482,Z1482⟩,⟨(R u126 Z2394 126),(R Z6808 u68 68),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3393,(R (R (R Z7379 u40 40) u83 83) u104 104),Z3393,Z3393⟩⟩,⟨⟨Z695,Z4722,Z695,Z695⟩,⟨(R Z1759 u106 106),(R Z5797 u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2700,Z6941,Z2700,Z2700⟩,⟨Z3644,(R (R (R Z7660 u40 40) u92 92) u104 104),Z3644,Z3644⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5095 u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1956,Z6162,Z1956,Z1956⟩,⟨(R u113 Z2955 113),Z7080,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3902,(R (R Z7797 u40 40) u104 104),Z3902,Z3902⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3990,Z7804,(R u1 Z6 1)⟩,⟨Z1023,Z5103,Z1023,Z1023⟩,⟨Z1967,(R Z6176 u82 82),Z1967,Z1967⟩,⟨Z2979,(R (R Z7100 u40 40) u104 104),Z2979,Z2979⟩⟩,⟨⟨Z251,Z4336,Z251,Z251⟩,⟨Z1292,Z5471,Z1292,Z1292⟩,⟨(R Z2214 u47 47),(R (R Z6576 u40 40) u104 104),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u126 Z3220 126),(R (R Z7228 u82 82) u92 92),(R u126 Z3220 126),(R u126 Z3220 126)⟩⟩,⟨⟨Z476,Z4517,Z476,Z476⟩,⟨Z1496,Z5641,Z1496,Z1496⟩,⟨(R u48 (R (R Z2475 u40 40) u47 47) 48),(R (R (R (R Z6822 u40 40) u68 68) u92 92) u104 104),(R u48 (R (R Z2475 u40 40) u47 47) 48),(R u48 (R (R Z2475 u40 40) u47 47) 48)⟩,⟨Z3418,(R Z7411 u92 92),Z3418,Z3418⟩⟩,⟨⟨Z704,Z4756,Z704,Z704⟩,⟨Z1765,Z5808,Z1765,Z1765⟩,⟨(R u113 Z2727 113),Z6961,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3654,(R (R (R Z7669 u40 40) u92 92) u104 104),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4022 u106 106),Z7839,(R u65 Z31 65)⟩,⟨(R u22 Z1086 22),Z5127,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2019,(R (R (R Z6266 u40 40) u83 83) u104 104),Z2019,Z2019⟩,⟨Z3018,Z7136,Z3018,Z3018⟩⟩,⟨⟨Z295,Z4374,Z295,Z295⟩,⟨Z1308,Z5529,Z1308,Z1308⟩,⟨(R u48 Z2247 48),Z6656,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u127 Z3248 127),(R Z7252 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z530 15),Z4546,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u126 Z1530 126),Z5705,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u113 Z2531 113),(R (R (R Z6865 u40 40) u68 68) u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3495,Z7448,Z3495,Z3495⟩⟩,⟨⟨Z722,Z4816,Z722,Z722⟩,⟨Z1814,(R Z5986 u68 68),Z1814,Z1814⟩,⟨(R u126 Z2790 126),Z6993,(R u126 Z2790 126),(R u126 Z2790 126)⟩,⟨Z3719,Z7710,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4142,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1181 u83 83),Z5154,(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨(R Z2134 u106 106),Z6410,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z3092 u52 52),Z7169,(R Z3092 u52 52),(R Z3092 u52 52)⟩⟩,⟨⟨(R u79 Z335 79),Z4422,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1356,Z5551,Z1356,Z1356⟩,⟨(R Z2317 u47 47),(R Z6729 u68 68),(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨(R u63 Z3269 63),(R Z7281 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u92 92),Z4600,(R (R u76 (R Z615 u68 68) 76) u92 92),(R (R u76 (R Z615 u68 68) 76) u92 92)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5727,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u116 (R u113 Z2569 113) 116),Z6900,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3572,(R Z7576 u92 92),Z3572,Z3572⟩⟩,⟨⟨(R u79 Z749 79),Z4850,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1894,(R (R Z6076 u40 40) u104 104),Z1894,Z1894⟩,⟨(R u127 Z2850 127),(R (R Z7021 u40 40) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3813,Z7744,Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),Z4170,(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨Z1257,Z5184,Z1257,Z1257⟩,⟨Z2151,Z6504,Z2151,Z2151⟩,⟨(R u127 Z3163 127),(R Z7193 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4478,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1447,Z5593,Z1447,Z1447⟩,⟨(R u48 Z2352 48),(R (R Z6759 u68 68) u82 82),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3324,(R (R Z7339 u83 83) u92 92),Z3324,Z3324⟩⟩,⟨⟨Z669,(R Z4664 u106 106),Z669,Z669⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5761 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u116 (R u84 Z2683 84) 116),(R Z6921 u83 83),(R u116 (R u84 Z2683 84) 116),(R u116 (R u84 Z2683 84) 116)⟩,⟨Z3617,(R (R (R Z7636 u40 40) u92 92) u104 104),Z3617,Z3617⟩⟩,⟨⟨(R u79 Z786 79),(R Z4886 u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1931,Z6134,Z1931,Z1931⟩,⟨Z2912,(R Z7047 u82 82),Z2912,Z2912⟩,⟨Z3861,Z7768,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3998,(R (R Z7821 u40 40) u104 104),(R u65 Z19 65)⟩,⟨Z1064,Z5107,Z1064,Z1064⟩,⟨(R Z1971 u104 104),(R (R Z6188 u82 82) u92 92),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2988 u62 62),(R Z7108 u92 92),(R Z2988 u62 62),(R Z2988 u62 62)⟩⟩,⟨⟨Z262,(R Z4342 u106 106),Z262,Z262⟩,⟨Z1296,(R Z5491 u106 106),Z1296,Z1296⟩,⟨Z2223,(R (R Z6604 u40 40) u104 104),Z2223,Z2223⟩,⟨(R u126 Z3224 126),(R (R Z7234 u82 82) u92 92),(R u126 Z3224 126),(R u126 Z3224 126)⟩⟩,⟨⟨Z484,Z4522,Z484,Z484⟩,⟨Z1501,Z5655,Z1501,Z1501⟩,⟨(R u48 (R (R Z2479 u40 40) u47 47) 48),(R Z6837 u68 68),(R u48 (R (R Z2479 u40 40) u47 47) 48),(R u48 (R (R Z2479 u40 40) u47 47) 48)⟩,⟨Z3454,Z7422,Z3454,Z3454⟩⟩,⟨⟨Z708,(R Z4761 u106 106),Z708,Z708⟩,⟨Z1788,Z5829,Z1788,Z1788⟩,⟨(R u113 Z2738 113),Z6970,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3670,(R Z7674 u92 92),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4030,Z7848,(R u1 Z36 1)⟩,⟨(R u22 Z1096 22),Z5135,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R Z2027 u104 104),(R Z6304 u92 92),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z3045 127),Z7147,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z299 u86 86),Z4386,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1333,Z5534,Z1333,Z1333⟩,⟨(R u48 Z2254 48),Z6684,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u127 Z3252 127),(R (R (R Z7258 u40 40) u82 82) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4560,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1538,Z5711,Z1538,Z1538⟩,⟨(R u113 Z2535 113),(R Z6873 u68 68),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3505,(R (R Z7468 u40 40) u104 104),Z3505,Z3505⟩⟩,⟨⟨(R u15 Z728 15),Z4821,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1820,(R Z6006 u68 68),Z1820,Z1820⟩,⟨Z2806,Z6997,Z2806,Z2806⟩,⟨Z3738,(R (R Z7716 u40 40) u104 104),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4147,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 Z1216 88),Z5159,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2139,Z6442,Z2139,Z2139⟩,⟨(R u116 Z3105 116),(R (R (R Z7176 u82 82) u83 83) u92 92),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u79 Z344 79),Z4436,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1383,Z5556,Z1383,Z1383⟩,⟨Z2328,(R Z6738 u68 68),Z2328,Z2328⟩,⟨(R u63 Z3273 63),(R Z7286 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4624 u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1629,(R Z5733 u106 106),Z1629,Z1629⟩,⟨(R u113 Z2575 113),(R (R Z6905 u82 82) u92 92),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3582,(R (R Z7590 u40 40) u104 104),Z3582,Z3582⟩⟩,⟨⟨(R u79 Z753 79),Z4854,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1900,Z6096,Z1900,Z1900⟩,⟨(R (R Z2880 u40 40) u52 52),Z7027,(R (R Z2880 u40 40) u52 52),(R (R Z2880 u40 40) u52 52)⟩,⟨Z3828,(R (R Z7750 u40 40) u104 104),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4184,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1268,Z5428,Z1268,Z1268⟩,⟨Z2155,(R (R Z6542 u40 40) u104 104),Z2155,Z2155⟩,⟨(R u126 Z3208 126),(R Z7198 u82 82),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4486 u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1465,(R Z5601 u106 106),Z1465,Z1465⟩,⟨(R u48 Z2359 48),(R (R (R (R Z6772 u40 40) u68 68) u83 83) u104 104),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3335,(R (R (R Z7355 u40 40) u83 83) u104 104),Z3335,Z3335⟩⟩,⟨⟨Z688,Z4684,Z688,Z688⟩,⟨Z1723,(R Z5772 u106 106),Z1723,Z1723⟩,⟨(R u116 (R u84 Z2688 84) 116),(R Z6930 u83 83),(R u116 (R u84 Z2688 84) 116),(R u116 (R u84 Z2688 84) 116)⟩,⟨Z3632,(R (R (R Z7645 u40 40) u92 92) u104 104),Z3632,Z3632⟩⟩,⟨⟨(R u79 Z792 79),Z4901,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1941,(R (R Z6142 u40 40) u104 104),Z1941,Z1941⟩,⟨(R u49 Z2932 49),(R Z7052 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3875,(R (R Z7778 u40 40) u104 104),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4006,(R (R Z7826 u40 40) u104 104),(R u65 Z23 65)⟩,⟨(R Z1072 u86 86),Z5113,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1975,(R (R (R Z6206 u40 40) u82 82) u104 104),Z1975,Z1975⟩,⟨(R u126 Z2992 126),(R (R Z7121 u40 40) u104 104),(R u126 Z2992 126),(R u126 Z2992 126)⟩⟩,⟨⟨Z275,Z4350,Z275,Z275⟩,⟨Z1300,Z5510,Z1300,Z1300⟩,⟨Z2237,Z6628,Z2237,Z2237⟩,⟨(R u126 Z3228 126),(R (R (R Z7241 u40 40) u82 82) u104 104),(R u126 Z3228 126),(R u126 Z3228 126)⟩⟩,⟨⟨Z491,(R Z4528 u106 106),Z491,Z491⟩,⟨Z1506,Z5660,Z1506,Z1506⟩,⟨(R u49 Z2518 49),(R Z6843 u68 68),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3460,(R Z7432 u92 92),Z3460,Z3460⟩⟩,⟨⟨Z714,Z4801,Z714,Z714⟩,⟨Z1797,(R Z5844 u106 106),Z1797,Z1797⟩,⟨(R u113 Z2745 113),(R Z6980 u92 92),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3683,(R Z7684 u92 92),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4042,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u22 Z1102 22) u24 24),Z5140,(R (R u22 Z1102 22) u24 24),(R (R u22 Z1102 22) u24 24)⟩,⟨Z2084,Z6334,Z2084,Z2084⟩,⟨(R u127 Z3056 127),(R (R Z7156 u40 40) u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4396 u106 106),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1338 u82 82) u92 92),Z5539,(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨(R u76 Z2278 76),Z6712,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u127 Z3256 127),(R Z7267 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4572,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1547 u86 86),Z5717,(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u113 Z2540 113),(R Z6883 u68 68),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3528,(R (R Z7473 u40 40) u104 104),Z3528,Z3528⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z4828,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R (R Z1839 u40 40) u52 52),(R Z6036 u82 82),(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R u63 Z2815 63),Z7007,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3759,Z7725,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4154,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z5165 u106 106),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2143,(R Z6454 u92 92),Z2143,Z2143⟩,⟨(R Z3120 u92 92),(R (R (R (R Z7181 u40 40) u82 82) u83 83) u104 104),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4446,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R (R Z1392 u83 83) u92 92),Z5564,(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨Z2342,(R Z6747 u68 68),Z2342,Z2342⟩,⟨(R u127 (R u126 Z3294 126) 127),(R Z7294 u83 83),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4638,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u88 Z1647 88),Z5741,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u116 (R u113 Z2622 113) 116),(R (R (R Z6910 u40 40) u82 82) u104 104),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3591,Z7603,Z3591,Z3591⟩⟩,⟨⟨Z758,(R Z4861 u106 106),Z758,Z758⟩,⟨Z1918,Z6118,Z1918,Z1918⟩,⟨(R (R (R Z2884 u24 24) u40 40) u52 52),Z7036,(R (R (R Z2884 u24 24) u40 40) u52 52),(R (R (R Z2884 u24 24) u40 40) u52 52)⟩,⟨Z3832,Z7755,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4320,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1283,(R Z5447 u106 106),Z1283,Z1283⟩,⟨Z2189,Z6552,Z2189,Z2189⟩,⟨(R u126 Z3212 126),(R Z7216 u82 82),(R u126 Z3212 126),(R u126 Z3212 126)⟩⟩,⟨⟨(R u65 Z447 65),Z4496,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1478,Z5614,Z1478,Z1478⟩,⟨(R u126 Z2382 126),(R Z6788 u68 68),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3357,(R (R (R Z7363 u40 40) u83 83) u104 104),Z3357,Z3357⟩⟩,⟨⟨Z692,Z4700,Z692,Z692⟩,⟨Z1736,(R Z5789 u106 106),Z1736,Z1736⟩,⟨(R u116 (R u84 Z2692 84) 116),Z6936,(R u116 (R u84 Z2692 84) 116),(R u116 (R u84 Z2692 84) 116)⟩,⟨Z3639,(R Z7650 u92 92),Z3639,Z3639⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5091,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1948 u40 40),Z6150,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u113 Z2947 113),(R Z7067 u83 83),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3885,Z7785,Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4014,Z7833,(R u65 Z27 65)⟩,⟨(R u22 Z1082 22),(R Z5120 u106 106),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R (R Z1999 u40 40) u47 47),(R Z6220 u82 82),(R (R Z1999 u40 40) u47 47),(R (R Z1999 u40 40) u47 47)⟩,⟨(R u126 Z3004 126),Z7131,(R u126 Z3004 126),(R u126 Z3004 126)⟩⟩,⟨⟨Z286,Z4362,Z286,Z286⟩,⟨Z1304,Z5518,Z1304,Z1304⟩,⟨Z2242,(R (R Z6640 u40 40) u104 104),Z2242,Z2242⟩,⟨(R u63 Z3237 63),(R Z7247 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z502,Z4536,Z502,Z502⟩,⟨(R u22 Z1514 22),(R Z5673 u106 106),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u113 Z2527 113),(R (R (R Z6849 u40 40) u68 68) u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3488,Z7439,Z3488,Z3488⟩⟩,⟨⟨Z718,Z4811,Z718,Z718⟩,⟨Z1808,Z5860,Z1808,Z1808⟩,⟨(R u22 Z2769 22),(R (R Z6985 u40 40) u104 104),(R u22 Z2769 22),(R u22 Z2769 22)⟩,⟨Z3703,Z7692,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4134,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1158 88),Z5145,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2108,Z6348,Z2108,Z2108⟩,⟨(R u127 Z3063 127),Z7162,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4410,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1343,(R Z5544 u106 106),Z1343,Z1343⟩,⟨Z2300,(R Z6720 u68 68),Z2300,Z2300⟩,⟨(R u127 Z3260 127),(R (R (R Z7276 u40 40) u82 82) u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u76 Z604 76),Z4590,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5722,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2549 49),(R (R Z6894 u40 40) u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3542,Z7488,Z3542,Z3542⟩⟩,⟨⟨(R u79 Z745 79),Z4839,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u116 Z1858 116),(R Z6056 u92 92),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u127 Z2840 127),(R (R Z7016 u40 40) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3763,Z7736,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4162 u106 106),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1235,(R Z5176 u106 106),Z1235,Z1235⟩,⟨Z2147,(R Z6490 u92 92),Z2147,Z2147⟩,⟨(R u127 (R u126 Z3152 126) 127),(R Z7189 u82 82),(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩⟩,⟨⟨(R u88 Z382 88),Z4460,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1407,(R Z5570 u106 106),Z1407,Z1407⟩,⟨Z2347,(R (R Z6753 u68 68) u82 82),Z2347,Z2347⟩,⟨Z3318,(R Z7305 u83 83),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z657 79),(R Z4652 u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5755,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u116 Z2678 116),(R Z6915 u82 82),(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3613,(R (R Z7616 u40 40) u104 104),Z3613,Z3613⟩⟩,⟨⟨(R u15 Z766 15),Z4871,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1923,Z6126,Z1923,Z1923⟩,⟨(R u116 (R u88 Z2892 88) 116),(R Z7042 u82 82),(R u116 (R u88 Z2892 88) 116),(R u116 (R u88 Z2892 88) 116)⟩,⟨Z3849,Z7761,Z3849,Z3849⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4328,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1288,(R Z5457 u106 106),Z1288,Z1288⟩,⟨Z2203,Z6566,Z2203,Z2203⟩,⟨(R u126 Z3216 126),(R Z7222 u82 82),(R u126 Z3216 126),(R u126 Z3216 126)⟩⟩,⟨⟨Z455,Z4508,Z455,Z455⟩,⟨Z1490,(R Z5633 u106 106),Z1490,Z1490⟩,⟨(R (R Z2396 u106 106) u112 112),(R (R (R Z6811 u40 40) u68 68) u104 104),(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨Z3395,(R (R (R Z7381 u40 40) u83 83) u104 104),Z3395,Z3395⟩⟩,⟨⟨Z696,Z4724,Z696,Z696⟩,⟨(R Z1760 u106 106),(R Z5799 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2706 49),Z6942,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3645,(R Z7663 u92 92),Z3645,Z3645⟩⟩,⟨⟨(R Z888 u20 20),Z5096,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1957,Z6164,Z1957,Z1957⟩,⟨(R u113 Z2956 113),(R Z7095 u92 92),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3930,(R (R Z7798 u40 40) u104 104),Z3930,Z3930⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3992,Z7813,(R u1 Z7 1)⟩,⟨(R u22 Z1025 22),Z5104,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1968,(R Z6182 u82 82),Z1968,Z1968⟩,⟨Z2981,Z7102,Z2981,Z2981⟩⟩,⟨⟨(R u22 Z259 22),Z4338,(R u22 Z259 22),(R u22 Z259 22)⟩,⟨Z1293,(R Z5474 u106 106),Z1293,Z1293⟩,⟨Z2217,Z6580,Z2217,Z2217⟩,⟨(R u126 Z3221 126),(R (R Z7230 u82 82) u92 92),(R u126 Z3221 126),(R u126 Z3221 126)⟩⟩,⟨⟨Z477,Z4518,Z477,Z477⟩,⟨Z1497,Z5650,Z1497,Z1497⟩,⟨(R u48 (R (R Z2476 u40 40) u47 47) 48),(R (R Z6825 u68 68) u92 92),(R u48 (R (R Z2476 u40 40) u47 47) 48),(R u48 (R (R Z2476 u40 40) u47 47) 48)⟩,⟨Z3420,Z7412,Z3420,Z3420⟩⟩,⟨⟨Z705,Z4757,Z705,Z705⟩,⟨Z1770,(R Z5817 u106 106),Z1770,Z1770⟩,⟨(R u113 Z2731 113),(R (R Z6964 u40 40) u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3661,(R (R (R Z7671 u40 40) u92 92) u104 104),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4024 u106 106),Z7842,(R u65 Z32 65)⟩,⟨(R u22 Z1093 22),Z5128,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2022,(R Z6272 u83 83),Z2022,Z2022⟩,⟨(R u63 Z3024 63),(R (R Z7138 u40 40) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z296 u86 86),Z4376,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1320,Z5530,Z1320,Z1320⟩,⟨(R u48 Z2248 48),Z6668,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u127 Z3249 127),(R Z7253 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4548,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1532,Z5708,Z1532,Z1532⟩,⟨(R u113 Z2532 113),(R (R (R Z6867 u40 40) u68 68) u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3496,Z7451,Z3496,Z3496⟩⟩,⟨⟨Z723,Z4817,Z723,Z723⟩,⟨Z1815,(R Z5990 u68 68),Z1815,Z1815⟩,⟨(R u126 Z2793 126),(R (R Z6994 u40 40) u104 104),(R u126 Z2793 126),(R u126 Z2793 126)⟩,⟨Z3721,(R (R Z7712 u40 40) u104 104),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z4144,(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨(R u88 (R u84 Z1213 84) 88),Z5155,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2135,Z6412,Z2135,Z2135⟩,⟨Z3094,Z7172,Z3094,Z3094⟩⟩,⟨⟨(R u79 Z340 79),Z4426,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1361,(R Z5552 u106 106),Z1361,Z1361⟩,⟨(R Z2318 u47 47),(R (R Z6731 u68 68) u82 82),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R Z7282 u82 82),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u92 92),Z4604,(R (R u76 (R Z616 u68 68) 76) u92 92),(R (R u76 (R Z616 u68 68) 76) u92 92)⟩,⟨Z1606,Z5729,Z1606,Z1606⟩,⟨(R u116 (R u113 Z2570 113) 116),(R (R Z6901 u82 82) u83 83),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3575,(R Z7577 u92 92),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z750 79),Z4851,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1896,Z6078,Z1896,Z1896⟩,⟨(R u127 Z2852 127),Z7022,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3823,Z7746,Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z194,Z4172,Z194,Z194⟩,⟨Z1259,Z5190,Z1259,Z1259⟩,⟨Z2152,(R (R Z6506 u40 40) u104 104),Z2152,Z2152⟩,⟨(R u127 Z3164 127),(R (R (R Z7195 u40 40) u82 82) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4480,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1452,Z5598,Z1452,Z1452⟩,⟨Z2353,(R (R Z6762 u68 68) u82 82),Z2353,Z2353⟩,⟨Z3325,(R (R Z7342 u83 83) u92 92),Z3325,Z3325⟩⟩,⟨⟨Z671,(R Z4666 u106 106),Z671,Z671⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5768 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u116 Z2684 116),(R Z6922 u83 83),(R u116 Z2684 116),(R u116 Z2684 116)⟩,⟨Z3618,(R Z7641 u92 92),Z3618,Z3618⟩⟩,⟨⟨(R u79 Z787 79),(R Z4887 u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1932,Z6136,Z1932,Z1932⟩,⟨(R u49 Z2920 49),(R Z7048 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3864,Z7774,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4000,(R (R Z7822 u40 40) u104 104),(R u65 Z20 65)⟩,⟨Z1065,(R Z5108 u106 106),Z1065,Z1065⟩,⟨(R Z1972 u104 104),(R Z6192 u82 82),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2989,(R (R (R Z7111 u40 40) u92 92) u104 104),Z2989,Z2989⟩⟩,⟨⟨(R u22 Z263 22),(R Z4344 u106 106),(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1297,(R Z5492 u106 106),Z1297,Z1297⟩,⟨Z2224,Z6608,Z2224,Z2224⟩,⟨(R u126 Z3225 126),(R (R Z7236 u82 82) u92 92),(R u126 Z3225 126),(R u126 Z3225 126)⟩⟩,⟨⟨(R Z485 u12 12),Z4524,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R u22 Z1502 22),(R Z5656 u106 106),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u49 Z2511 49),(R Z6839 u68 68),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3455,(R Z7423 u92 92),Z3455,Z3455⟩⟩,⟨⟨Z709,Z4765,Z709,Z709⟩,⟨Z1789,(R Z5838 u106 106),Z1789,Z1789⟩,⟨(R u113 Z2739 113),(R Z6971 u92 92),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3672,(R Z7677 u92 92),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4032,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u22 Z1097 22) u24 24),Z5136,(R (R u22 Z1097 22) u24 24),(R (R u22 Z1097 22) u24 24)⟩,⟨(R Z2028 u104 104),Z6310,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z3049 127),(R (R Z7152 u40 40) u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z300,Z4388,Z300,Z300⟩,⟨(R (R Z1335 u82 82) u92 92),(R Z5535 u106 106),(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨(R u48 Z2259 48),Z6688,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u127 Z3253 127),(R Z7263 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4562 u106 106),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u126 Z1539 126),Z5712,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u113 Z2536 113),(R Z6876 u68 68),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3506,(R (R Z7469 u40 40) u104 104),Z3506,Z3506⟩⟩,⟨⟨(R u15 Z731 15),Z4823,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1822,(R Z6026 u68 68),Z1822,Z1822⟩,⟨(R u63 Z2808 63),Z6999,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3742,(R (R Z7717 u40 40) u104 104),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4148,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1217 88),Z5160,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2140,Z6446,Z2140,Z2140⟩,⟨(R u116 Z3108 116),(R (R Z7177 u82 82) u83 83),(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨(R u79 Z346 79),Z4440,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1388 u83 83) u92 92),Z5557,(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨Z2329,(R (R (R Z6741 u40 40) u68 68) u104 104),Z2329,Z2329⟩,⟨(R u63 (R u48 Z3274 48) 63),(R Z7288 u82 82),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4628,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1630 u24 24),(R Z5735 u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2594,(R Z6906 u82 82),Z2594,Z2594⟩,⟨Z3585,Z7595,Z3585,Z3585⟩⟩,⟨⟨(R u79 Z754 79),Z4856,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1901,(R Z6104 u82 82),Z1901,Z1901⟩,⟨(R (R Z2881 u24 24) u52 52),Z7029,(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩,⟨Z3829,(R (R Z7752 u40 40) u104 104),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4314,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1271,Z5429,Z1271,Z1271⟩,⟨Z2156,(R (R Z6544 u40 40) u104 104),Z2156,Z2156⟩,⟨(R u126 Z3209 126),(R Z7200 u82 82),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4488 u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1468,Z5605,Z1468,Z1468⟩,⟨(R u48 Z2361 48),(R Z6782 u68 68),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3341,(R Z7356 u83 83),Z3341,Z3341⟩⟩,⟨⟨Z689,Z4686,Z689,Z689⟩,⟨Z1733,Z5777,Z1733,Z1733⟩,⟨(R u116 (R u84 Z2689 84) 116),Z6933,(R u116 (R u84 Z2689 84) 116),(R u116 (R u84 Z2689 84) 116)⟩,⟨Z3633,(R Z7646 u92 92),Z3633,Z3633⟩⟩,⟨⟨Z811,Z5088,Z811,Z811⟩,⟨Z1942,(R (R Z6144 u40 40) u104 104),Z1942,Z1942⟩,⟨(R u113 Z2940 113),(R Z7055 u83 83),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3880,(R (R Z7780 u40 40) u104 104),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4008,(R (R Z7828 u40 40) u104 104),(R u65 Z24 65)⟩,⟨(R Z1074 u86 86),Z5116,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z1976 u104 104),(R (R (R Z6208 u40 40) u82 82) u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2995,Z7123,Z2995,Z2995⟩⟩,⟨⟨Z277,Z4352,Z277,Z277⟩,⟨Z1301,Z5511,Z1301,Z1301⟩,⟨Z2238,(R (R Z6630 u40 40) u104 104),Z2238,Z2238⟩,⟨(R u126 Z3229 126),(R Z7243 u82 82),(R u126 Z3229 126),(R u126 Z3229 126)⟩⟩,⟨⟨(R u76 Z496 76),Z4530,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u22 Z1508 22),Z5661,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u49 Z2524 49),(R Z6844 u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3464,(R Z7433 u92 92),Z3464,Z3464⟩⟩,⟨⟨Z715,Z4802,Z715,Z715⟩,⟨Z1798,(R Z5845 u106 106),Z1798,Z1798⟩,⟨Z2750,(R Z6981 u92 92),Z2750,Z2750⟩,⟨Z3684,(R Z7687 u92 92),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4044,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1129,(R Z5141 u106 106),Z1129,Z1129⟩,⟨Z2087,Z6342,Z2087,Z2087⟩,⟨(R u127 Z3057 127),(R (R Z7157 u40 40) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4400,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1339 u82 82),Z5540,(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R u76 Z2288 76),(R Z6713 u68 68),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u127 Z3257 127),(R (R (R Z7272 u40 40) u82 82) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4578,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5718 u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2546 49),(R Z6884 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3531,Z7477,Z3531,Z3531⟩⟩,⟨⟨(R u79 Z742 79),(R Z4831 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1846,Z6044,Z1846,Z1846⟩,⟨(R u63 Z2826 63),(R (R Z7009 u40 40) u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3760,Z7728,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4156,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z5172 u106 106),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2144,(R (R (R Z6466 u40 40) u92 92) u104 104),Z2144,Z2144⟩,⟨(R u63 Z3136 63),(R (R Z7183 u82 82) u83 83),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4448,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1395,(R Z5566 u106 106),Z1395,Z1395⟩,⟨Z2343,(R (R Z6749 u68 68) u82 82),Z2343,Z2343⟩,⟨(R u127 Z3295 127),(R (R Z7295 u83 83) u92 92),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4640,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1655 u92 92),Z5744,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u116 (R u113 Z2623 113) 116),(R Z6911 u82 82),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3593,Z7604,Z3593,Z3593⟩⟩,⟨⟨(R u15 Z760 15),Z4865,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1919,Z6120,Z1919,Z1919⟩,⟨(R (R (R Z2885 u24 24) u40 40) u52 52),(R Z7038 u82 82),(R (R (R Z2885 u24 24) u40 40) u52 52),(R (R (R Z2885 u24 24) u40 40) u52 52)⟩,⟨Z3842,Z7757,Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4322,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1285,Z5451,Z1285,Z1285⟩,⟨Z2191,Z6554,Z2191,Z2191⟩,⟨(R u126 Z3213 126),(R Z7217 u82 82),(R u126 Z3213 126),(R u126 Z3213 126)⟩⟩,⟨⟨(R u65 Z449 65),Z4502,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1479,Z5615,Z1479,Z1479⟩,⟨Z2383,(R Z6791 u68 68),Z2383,Z2383⟩,⟨Z3359,(R Z7368 u83 83),Z3359,Z3359⟩⟩,⟨⟨Z693,Z4702,Z693,Z693⟩,⟨Z1737,Z5791,Z1737,Z1737⟩,⟨(R u116 (R u84 Z2693 84) 116),Z6937,(R u116 (R u84 Z2693 84) 116),(R u116 (R u84 Z2693 84) 116)⟩,⟨Z3641,(R Z7651 u92 92),Z3641,Z3641⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5092,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1950 u40 40),Z6152,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u113 Z2952 113),Z7069,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3886,Z7792,Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4016,Z7835,(R u65 Z28 65)⟩,⟨(R u22 Z1083 22),Z5122,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R (R Z2001 u40 40) u47 47),(R Z6226 u82 82),(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨Z3006,Z7132,Z3006,Z3006⟩⟩,⟨⟨Z288,Z4364,Z288,Z288⟩,⟨Z1305,Z5521,Z1305,Z1305⟩,⟨(R u48 Z2243 48),(R (R Z6648 u40 40) u104 104),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u63 Z3238 63),(R Z7248 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z510 u106 106),Z4542,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u22 Z1517 22),(R Z5688 u106 106),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u113 Z2528 113),(R (R (R Z6856 u40 40) u68 68) u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3489,Z7440,Z3489,Z3489⟩⟩,⟨⟨Z719,Z4813,Z719,Z719⟩,⟨Z1809,Z5866,Z1809,Z1809⟩,⟨(R Z2774 u62 62),Z6987,(R Z2774 u62 62),(R Z2774 u62 62)⟩,⟨Z3710,Z7695,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4136,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1159 88),Z5146,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2130 u106 106),(R Z6402 u92 92),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3068,Z7163,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z328 79),Z4412,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1344,Z5545,Z1344,Z1344⟩,⟨Z2303,(R Z6721 u68 68),Z2303,Z2303⟩,⟨(R u127 Z3261 127),(R (R (R Z7277 u40 40) u82 82) u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R (R u76 (R Z612 u68 68) 76) u92 92),Z4592,(R (R u76 (R Z612 u68 68) 76) u92 92),(R (R u76 (R Z612 u68 68) 76) u92 92)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5723,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2550 49),Z6895,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3553,(R Z7567 u92 92),Z3553,Z3553⟩⟩,⟨⟨(R u79 Z746 79),Z4846,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1866 u68 68) u104 104),Z6062,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u127 Z2846 127),(R (R Z7017 u40 40) u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3764,Z7739,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4164 u106 106),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1236,Z5178,Z1236,Z1236⟩,⟨Z2148,(R Z6492 u92 92),Z2148,Z2148⟩,⟨(R u127 (R u126 Z3153 126) 127),(R (R Z7190 u82 82) u92 92),(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩⟩,⟨⟨(R u88 Z393 88),Z4470,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R (R Z1415 u12 12) u20 20),Z5574,(R (R Z1415 u12 12) u20 20),(R (R Z1415 u12 12) u20 20)⟩,⟨Z2348,(R (R Z6754 u68 68) u82 82),Z2348,Z2348⟩,⟨Z3319,(R (R Z7320 u83 83) u92 92),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z658 79),(R Z4654 u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5756,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u116 Z2679 116),(R Z6916 u82 82),(R u116 Z2679 116),(R u116 Z2679 116)⟩,⟨Z3614,(R (R Z7617 u40 40) u104 104),Z3614,Z3614⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z4874,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1924,Z6128,Z1924,Z1924⟩,⟨(R u116 Z2896 116),(R Z7043 u82 82),(R u116 Z2896 116),(R u116 Z2896 116)⟩,⟨Z3854,Z7762,Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z244,Z4330,Z244,Z244⟩,⟨Z1289,Z5461,Z1289,Z1289⟩,⟨Z2204,Z6568,Z2204,Z2204⟩,⟨(R u126 Z3217 126),(R Z7225 u82 82),(R u126 Z3217 126),(R u126 Z3217 126)⟩⟩,⟨⟨Z459,Z4513,Z459,Z459⟩,⟨Z1491,(R Z5635 u106 106),Z1491,Z1491⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6816 u68 68),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3397,(R (R (R Z7382 u40 40) u83 83) u104 104),Z3397,Z3397⟩⟩,⟨⟨Z697,Z4753,Z697,Z697⟩,⟨Z1761,(R Z5800 u106 106),Z1761,Z1761⟩,⟨(R u49 Z2707 49),Z6944,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3647,(R Z7665 u92 92),Z3647,Z3647⟩⟩,⟨⟨(R Z938 u20 20),Z5099,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1958,Z6166,Z1958,Z1958⟩,⟨(R u113 Z2958 113),Z7096,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨(R Z3946 u106 106),(R (R Z7799 u40 40) u104 104),(R Z3946 u106 106),(R Z3946 u106 106)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32257 ok32257)
