import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s26946 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424585) (lf 9002902918560800620594) (lf 57349)) (node (lf 990879889489084556) (lf 927847087293972544) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4094124061) (lf 1117010363385823272) (lf 4094124061) (lf 4094124061)) (node (lf 7852597349) (lf 6789032397843495747592) (lf 7852597349) (lf 7852597349))) (node (node (lf 40134926016521) (lf 3506553) (lf 120959835799626) (lf 40134926016521)) (node (lf 56628540203047) (lf 864770297587630096) (lf 56628540203047) (lf 56628540203047)) (node (lf 8486466157489772093634) (lf 8265042167208377647162) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 68727597867123) (lf 666609717912698892) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10035172900632860393480) (lf 1008913529116033048) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 30240126951443) (lf 810731500911099928) (lf 30240126951443) (lf 30240126951443)) (node (lf 15101141137) (lf 9127583752) (lf 15101141137) (lf 15101141137)) (node (lf 9298289549712696230074) (lf 97866467393556) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12282159251) (lf 837765199141748782) (lf 12282159251) (lf 12282159251)) (node (lf 135802102669463) (lf 927827290380402716) (lf 135802102669463) (lf 135802102669463)) (node (lf 9224371956933029609626) (lf 11946156082) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3391773) (lf 107759387836452) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1335435) (lf 3195219) (lf 909828287046959160) (lf 1335435)) (node (lf 1826977) (lf 981894683016511560) (lf 1826977) (lf 1826977)) (node (lf 516143) (lf 9298059828740921819182) (lf 516143) (lf 516143)) (node (lf 16577781959) (lf 828737101985251336) (lf 16577781959) (lf 16577781959))) (node (node (lf 5033271307) (lf 10939293736) (lf 5033271307) (lf 5033271307)) (node (lf 31338833158153) (lf 7379535378184181071888) (lf 31338833158153) (lf 31338833158153)) (node (lf 13490512009) (lf 1135012667535753280) (lf 13490512009) (lf 13490512009)) (node (lf 9298276040563618513076) (lf 765688909446594572) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 5570256915) (lf 900827138327379996) (lf 5570256915) (lf 5570256915)) (node (lf 8929061900174174208146) (lf 8043681219631762702360) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 8929206034056095482002) (lf 105012756545548) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1056887) (lf 108861583835156) (lf 1056887) (lf 1056887))) (node (node (lf 101715094462613) (lf 819754099167117364) (lf 101715094462613) (lf 101715094462613)) (node (lf 66524279136281) (lf 837768490630152232) (lf 66524279136281) (lf 66524279136281)) (node (lf 139103322218715) (lf 122610311200828) (lf 139103322218715) (lf 139103322218715)) (node (lf 3211559) (lf 120953527566372) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10000343173) (lf 3244381) (lf 13556596796) (lf 10000343173)) (node (lf 4362346513) (lf 981897979403911246) (lf 4362346513) (lf 4362346513)) (node (lf 614467) (lf 9298059832039456702516) (lf 614467) (lf 614467)) (node (lf 8255266891) (lf 8117315064743311228936) (lf 8255266891) (lf 8255266891))) (node (node (lf 42332338626571) (lf 864770297789153296) (lf 42332338626571) (lf 42332338626571)) (node (lf 837765199679471754) (lf 9150485859658302554128) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8634058124478159274122) (lf 9150512912042392404040) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9150697582724241866934) (lf 882782500026875916) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 83417800140907063963435012) (lf 98959536488483) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 31339638464533) (lf 900805692213231644) (lf 31339638464533) (lf 31339638464533)) (node (lf 134155184144532) (lf 122608700391460) (lf 134155184144532) (lf 134155184144532)) (node (lf 8658034753) (lf 990883183660941348) (lf 8658034753) (lf 8658034753))) (node (node (lf 6107127819) (lf 837769597188259894) (lf 6107127819) (lf 6107127819)) (node (lf 136902151184567) (lf 1135007169977434152) (lf 136902151184567) (lf 136902151184567)) (node (lf 1827035) (lf 122608700719172) (lf 1827035) (lf 1827035)) (node (lf 3309875) (lf 107763280150566) (lf 3309875) (lf 3309875)))) (node (node (node (lf 11208351879) (lf 3211625) (lf 8117477227315245695044) (lf 11208351879)) (node (lf 319523) (lf 1135030264486920288) (lf 319523) (lf 319523)) (node (lf 1630279) (lf 7379562420672666271798) (lf 1630279) (lf 1630279)) (node (lf 7852679219) (lf 1098953083654209544) (lf 7852679219) (lf 7852679219))) (node (node (lf 1140973575) (lf 783715955561054232) (lf 1140973575) (lf 1140973575)) (node (lf 1433647) (lf 819738698689347608) (lf 1433647) (lf 1433647)) (node (lf 61028197556295) (lf 1117015860944044108) (lf 61028197556295) (lf 61028197556295)) (node (lf 8389615707) (lf 828743699055018004) (lf 8389615707) (lf 8389615707))) (node (node (lf 12147957909) (lf 113260637044776) (lf 12147957909) (lf 12147957909)) (node (lf 1098979476296319124) (lf 819740899189112860) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 67626206978131) (lf 6980100132) (lf 67626206978131) (lf 67626206978131)) (node (lf 3375377) (lf 101159096746020) (lf 3375377) (lf 3375377))) (node (node (lf 85835946946058649289785356) (lf 102265520750650) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 102816351084699) (lf 927851479636181032) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925349) (lf 14967079004) (lf 1925349) (lf 1925349)) (node (lf 3440961) (lf 882798992701292586) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 155655) (lf 3293515) (lf 1098976173398753330) (lf 155655)) (node (lf 270359) (lf 981891934036115520) (lf 270359) (lf 270359)) (node (lf 35738221977629) (lf 1135026961187029032) (lf 35738221977629) (lf 35738221977629)) (node (lf 7315693637) (lf 76974940848136) (lf 7315693637) (lf 7315693637))) (node (node (lf 79791760605869319544422404) (lf 3375485) (lf 111057923014730) (lf 79791760605869319544422404)) (node (lf 127005875364007) (lf 1008885487810969616) (lf 127005875364007) (lf 127005875364007)) (node (lf 8486466157489704943750) (lf 9298167921729048674362) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13724936101522781798452) (lf 909804095509135372) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1224996691971768328) (lf 89620666974236) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 32439284424723) (lf 819738700165857304) (lf 32439284424723) (lf 32439284424723)) (node (lf 1728595) (lf 105012488110088) (lf 1728595) (lf 1728595)) (node (lf 114852675792889672658419804) (lf 101165002326036) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14429905047) (lf 95668450983982) (lf 14429905047) (lf 14429905047)) (node (lf 9076653869361651826838) (lf 1116978477548535836) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725987057755) (lf 12348809272) (lf 68725987057755) (lf 68725987057755)) (node (lf 3522845) (lf 108858899480612) (lf 3522845) (lf 3522845)))) (node (node (node (lf 7158066364012550996100) (lf 3342675) (lf 12348883000) (lf 7158066364012550996100)) (node (lf 1826971) (lf 1135017070347386952) (lf 1826971) (lf 1826971)) (node (lf 1564847) (lf 7379535397975390371892) (lf 1564847) (lf 1564847)) (node (lf 66527500755017) (lf 909801896485879816) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 5033517067) (lf 878285499884830736) (lf 5033517067) (lf 5033517067)) (node (lf 10920724715757726105608) (lf 864770298393133072) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 50033081294923) (lf 9150593972437638709312) (lf 50033081294923) (lf 50033081294923)) (node (lf 8121147479) (lf 101164465455116) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013707411) (lf 927831143905607708) (lf 12013707411) (lf 12013707411)) (node (lf 31339638579237) (lf 927825091357147160) (lf 31339638579237) (lf 31339638579237)) (node (lf 16443400389) (lf 122605479100436) (lf 16443400389) (lf 16443400389)) (node (lf 974959) (lf 9932963860) (lf 974959) (lf 974959))) (node (node (lf 101715094446217) (lf 878307492533633076) (lf 101715094446217) (lf 101715094446217)) (node (lf 31339638497305) (lf 927840484519739432) (lf 31339638497305) (lf 31339638497305)) (node (lf 139103053766813) (lf 134148203995196) (lf 139103053766813) (lf 139103053766813)) (node (lf 3424553) (lf 134148204101668) (lf 3424553) (lf 3424553)))) (node (node (node (lf 13221666949) (lf 3408225) (lf 14093533244) (lf 13221666949)) (node (lf 10805813393) (lf 1117005970372755534) (lf 10805813393) (lf 10805813393)) (node (lf 1663171) (lf 1135006070465986612) (lf 1663171) (lf 1663171)) (node (lf 15772246187) (lf 765686710423339016) (lf 15772246187) (lf 15772246187))) (node (node (lf 5167521805) (lf 107212048007184) (lf 5167521805) (lf 5167521805)) (node (lf 8633913991695749628042) (lf 1134986279256686608) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 59929625469003) (lf 9298140907827865796680) (lf 59929625469003) (lf 59929625469003)) (node (lf 113643749955258445950943288) (lf 111060070252556) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10182836931263069331460) (lf 100066497314856) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 64325524299813) (lf 981870486713860124) (lf 64325524299813) (lf 64325524299813)) (node (lf 12618104422856248672278) (lf 111063492804644) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3195139) (lf 93462515236900) (lf 3195139) (lf 3195139))) (node (node (lf 12550643867) (lf 107214598144054) (lf 12550643867) (lf 12550643867)) (node (lf 136901614280857) (lf 1008908577555300392) (lf 136901614280857) (lf 136901614280857)) (node (lf 1585337444088922204) (lf 108864469827654) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3359031) (lf 990883184466690086) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13356032135) (lf 3285391) (lf 13154189380) (lf 13356032135)) (node (lf 1466531) (lf 6641512492847125954576) (lf 1466531) (lf 1466531)) (node (lf 56630687948871) (lf 9150449851752004452406) (lf 56630687948871) (lf 56630687948871)) (node (lf 7718199347) (lf 891787500258377736) (lf 7718199347) (lf 7718199347))) (node (node (lf 5301723143) (lf 819744752580083736) (lf 5301723143) (lf 5301723143)) (node (lf 11142328850567594819598) (lf 927825091356852248) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12322848423038629232654) (lf 9298167939321234718810) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 8255266907) (lf 945837291111481364) (lf 8255266907) (lf 8255266907))) (node (node (lf 6641530511650192507012) (lf 119859854393384) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1499191) (lf 837755297698627612) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357895706) (lf 134153237332004) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3490065) (lf 1098979471933243428) (lf 3490065) (lf 3490065))) (node (node (lf 85837127663780156267462668) (lf 981891933633462330) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 855786745484361882) (lf 1135017065582231592) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1925351) (lf 1826924) (lf 1925351) (lf 1925351)) (node (lf 3547567) (lf 120957688315946) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204357) (lf 3490125) (lf 1098979471933276216) (lf 1204357)) (node (lf 221199) (lf 1008913531800387648) (lf 221199) (lf 221199)) (node (lf 68723839311901) (lf 9150395804158429397038) (lf 68723839311901) (lf 68723839311901)) (node (lf 6778560549) (lf 666607514057605128) (lf 6778560549) (lf 6778560549))) (node (node (lf 110511187435657) (lf 3506557) (lf 14764834908) (lf 110511187435657)) (node (lf 1035927981061849222) (lf 7084360451406527102992) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57729259986953) (lf 8043681241621995257920) (lf 57729259986953) (lf 57729259986953)) (node (lf 16980582645) (lf 76973061996556) (lf 16980582645) (lf 16980582645))) (node (node (lf 9731940489) (lf 810737553593761820) (lf 9731940489) (lf 9731940489)) (node (lf 92487031301390908245950482) (lf 837753098675372056) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12470404365078690807826) (lf 1004396184787566604) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 114852565098911132447113276) (lf 909808493555843092) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 31337759285257) (lf 981880387217866798) (lf 31337759285257) (lf 31337759285257)) (node (lf 31339772813353) (lf 8265123215508996046876) (lf 31339772813353) (lf 31339772813353)) (node (lf 68725718605853) (lf 107758515421244) (lf 68725718605853) (lf 68725718605853)) (node (lf 3490079) (lf 111057654333476) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630585349) (lf 3490135) (lf 13153894460) (lf 4630585349)) (node (lf 8191210140627507527822) (lf 119859854393420) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 96718788228421268288241696) (lf 864790089602433076) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 66527500509225) (lf 74774038741000) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 13624254603) (lf 107212047712272) (lf 13624254603) (lf 13624254603)) (node (lf 1400875) (lf 8265006115321614434320) (lf 1400875) (lf 1400875)) (node (lf 50033081278475) (lf 963880277192048712) (lf 50033081278475) (lf 50033081278475)) (node (lf 16712130791) (lf 9395732492) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013756563) (lf 1008895937198424092) (lf 12013756563) (lf 12013756563)) (node (lf 33538661834773) (lf 1116976278525280280) (lf 33538661834773) (lf 33538661834773)) (node (lf 14832672917) (lf 122605479493652) (lf 14832672917) (lf 14832672917)) (node (lf 2056383) (lf 1098959680724336660) (lf 2056383) (lf 2056383))) (node (node (lf 828750302635278484) (lf 963869287243235380) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 66524816023593) (lf 1116991671687872552) (lf 66524816023593) (lf 66524816023593)) (node (lf 16980353181) (lf 1004413780731969604) (lf 16980353181) (lf 16980353181)) (node (lf 3391789) (lf 828753594928267302) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4764803079) (lf 3514795) (lf 16375513148) (lf 4764803079)) (node (lf 12953329817) (lf 1008923977362178134) (lf 12953329817) (lf 12953329817)) (node (lf 42336097181701) (lf 9150566944242804670516) (lf 42336097181701) (lf 42336097181701)) (node (lf 8389501029) (lf 9002812823478508863496) (lf 8389501029) (lf 8389501029))) (node (node (lf 702640716170477700) (lf 1008913528579162128) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 4093992973) (lf 9150593946049359642640) (lf 4093992973) (lf 4093992973)) (node (lf 51132458639373) (lf 981897974504865868) (lf 51132458639373) (lf 51132458639373)) (node (lf 13872528070710125199416) (lf 120955675049996) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 99516339626131) (lf 105564055535656) (lf 99516339626131) (lf 99516339626131)) (node (lf 93091568007182266614972436) (lf 783712102170083356) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 135804116066455) (lf 122609640030244) (lf 135804116066455) (lf 135804116066455)) (node (lf 3318163) (lf 93465468026916) (lf 3318163) (lf 3318163))) (node (node (lf 12550627467) (lf 1008906383028650038) (lf 12550627467) (lf 12550627467)) (node (lf 1116994424628740248) (lf 105558217064488) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1585337444088922144) (lf 990902975072010314) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3359035) (lf 101166478721066) (lf 3359035) (lf 3359035)))) (node (node (node (lf 22541129293831) (lf 3309941) (lf 107759388131396) (lf 22541129293831)) (node (lf 3557072901) (lf 8264825971336519286800) (lf 3557072901) (lf 3557072901)) (node (lf 98531217785703672605851654) (lf 8265069186607118663734) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443662515) (lf 9127657480) (lf 16443662515) (lf 16443662515))) (node (node (lf 11745222795) (lf 878307490654584856) (lf 11745222795) (lf 11745222795)) (node (lf 96218744414351) (lf 1116976278524985368) (lf 96218744414351) (lf 96218744414351)) (node (lf 13893197967) (lf 105012487553032) (lf 13893197967) (lf 13893197967)) (node (lf 16980599019) (lf 747678906030800916) (lf 16980599019) (lf 16980599019))) (node (node (lf 5838675991) (lf 136350381572136) (lf 5838675991) (lf 5838675991)) (node (lf 93696104730989123407855654) (lf 9150449837458353291292) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 138003542139083) (lf 11140849702) (lf 138003542139083) (lf 138003542139083)) (node (lf 3293461) (lf 6979813412) (lf 3293461) (lf 3293461))) (node (node (lf 121506572230797) (lf 1116999922454822970) (lf 121506572230797) (lf 121506572230797)) (node (lf 9224227823600260169882) (lf 123151745384488) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925315) (lf 12818677864) (lf 1925315) (lf 1925315)) (node (lf 3260741) (lf 93465736970282) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1204359) (lf 3457359) (lf 882806689282687032) (lf 1204359)) (node (lf 1319067) (lf 109962102145096) (lf 1319067) (lf 1319067)) (node (lf 8389107741) (lf 900815588086579246) (lf 8389107741) (lf 8389107741)) (node (lf 7449944167) (lf 9002677715489687502856) (lf 7449944167) (lf 7449944167))) (node (node (lf 900803497552822404) (lf 3408255) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 57727112241189) (lf 7084369458605781860368) (lf 57727112241189) (lf 57727112241189)) (node (lf 1477237857281687560) (lf 927847081589702720) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 16712114357) (lf 765688906493804556) (lf 16712114357) (lf 16712114357))) (node (node (lf 1204243) (lf 837759151358033948) (lf 1204243) (lf 1204243)) (node (lf 100617462112403) (lf 9150449835259330035736) (lf 100617462112403) (lf 100617462112403)) (node (lf 16309215443) (lf 12818939916) (lf 16309215443) (lf 16309215443)) (node (lf 139105000128732) (lf 7453367392674450538516) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 10330428896601853558792) (lf 1116988376039227438) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35737953558553) (lf 900815587817930792) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725718491165) (lf 122609103093820) (lf 68725718491165) (lf 68725718491165)) (node (lf 3260709) (lf 852004) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2483200005) (lf 3473755) (lf 13288128572) (lf 2483200005)) (node (lf 6509830173) (lf 123158389325900) (lf 6509830173) (lf 6509830173)) (node (lf 106115624272032) (lf 900818886621462580) (lf 106115624272032) (lf 106115624272032)) (node (lf 1925227) (lf 6789149491433807593480) (lf 1925227) (lf 1925227))) (node (node (lf 13624369291) (lf 819744752043212816) (lf 13624369291) (lf 13624369291)) (node (lf 3959775243) (lf 7600959357463881646096) (lf 3959775243) (lf 3959775243)) (node (lf 1053962173398212802) (lf 1135017065582264392) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16577880247) (lf 7453367388276404027404) (lf 16577880247) (lf 16577880247))) (node (node (lf 1220629) (lf 1134996726765027356) (lf 1220629) (lf 1220629)) (node (lf 64324987412501) (lf 810733698323644444) (lf 64324987412501) (lf 64324987412501)) (node (lf 120960373522580) (lf 105015708942372) (lf 120960373522580) (lf 120960373522580)) (node (lf 8658067577) (lf 882796790993436708) (lf 8658067577) (lf 8658067577))) (node (node (lf 1269787) (lf 1008905283517022260) (lf 1269787) (lf 1269787)) (node (lf 106115288719541) (lf 100060658843688) (lf 106115288719541) (lf 106115288719541)) (node (lf 778331) (lf 990899676537126980) (lf 778331) (lf 778331)) (node (lf 3506479) (lf 11140562982) (lf 3506479) (lf 3506479)))) (node (node (node (lf 9597689991) (lf 3260771) (lf 7453376426261984362564) (lf 9597689991)) (node (lf 15101075617) (lf 1117012567442522202) (lf 15101075617) (lf 15101075617)) (node (lf 11953940561512599404548) (lf 9298276004821570879540) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7449960495) (lf 9127297032) (lf 7449960495) (lf 7449960495))) (node (node (lf 85771370446980) (lf 734172511369134104) (lf 85771370446980) (lf 85771370446980)) (node (lf 7315365925) (lf 7379400274593406222360) (lf 7315365925) (lf 7315365925)) (node (lf 12249052438445024641036) (lf 1135024762163740748) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 136905708437688) (lf 990868891083964428) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 99516339658901) (lf 109955995164712) (lf 99516339658901) (lf 99516339658901)) (node (lf 134702322573461) (lf 810733699934355484) (lf 134702322573461) (lf 134702322573461)) (node (lf 1108007568553853078) (lf 120959097602084) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3211529) (lf 11945787428) (lf 3211529) (lf 3211529))) (node (node (lf 1286173) (lf 1135014320695902262) (lf 1286173) (lf 1286173)) (node (lf 33539064487979) (lf 1008911876090232872) (lf 33539064487979) (lf 33539064487979)) (node (lf 942183) (lf 14966997074) (lf 942183) (lf 942183)) (node (lf 3522875) (lf 93465468174378) (lf 3522875) (lf 3522875)))) (node (node (node (lf 22541666164741) (lf 3408249) (lf 13288407110) (lf 22541666164741)) (node (lf 30239724216359) (lf 7379400270195359711248) (lf 30239724216359) (lf 30239724216359)) (node (lf 118210990497927) (lf 864793388137316410) (lf 118210990497927) (lf 118210990497927)) (node (lf 16846315699) (lf 74774039298056) (lf 16846315699) (lf 16846315699))) (node (node (lf 13892968591) (lf 927848735823216664) (lf 13892968591) (lf 13892968591)) (node (lf 1581201) (lf 783709903146827800) (lf 1581201) (lf 1581201)) (node (lf 1695945) (lf 882780300131205128) (lf 1695945) (lf 1695945)) (node (lf 16846315707) (lf 8117333085738890510356) (lf 16846315707) (lf 16846315707))) (node (node (lf 10268893331) (lf 810743601377476654) (lf 10268893331) (lf 10268893331)) (node (lf 101717107957911) (lf 8043681221830785957916) (lf 101717107957911) (lf 101717107957911)) (node (lf 138003407790235) (lf 891817740988891178) (lf 138003407790235) (lf 138003407790235)) (node (lf 3424537) (lf 909834881834975268) (lf 3424537) (lf 3424537))) (node (node (lf 121506572181645) (lf 900825483422752832) (lf 121506572181645) (lf 121506572181645)) (node (lf 68723839311931) (lf 1117005965339246632) (lf 68723839311931) (lf 68723839311931)) (node (lf 1597603) (lf 134155384815724) (lf 1597603) (lf 1597603)) (node (lf 3211591) (lf 11945869362) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 90117) (lf 3490121) (lf 120958225186866) (lf 90117)) (node (lf 990878240020267148) (lf 927848738507571264) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8389107771) (lf 1135024762163740712) (lf 8389107771) (lf 8389107771)) (node (lf 7047258181) (lf 630578718649188360) (lf 7047258181) (lf 7047258181))) (node (node (lf 40134926082057) (lf 3539321) (lf 13556875338) (lf 40134926082057)) (node (lf 88859811084653856798556166) (lf 900799095143464976) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7896134315035445444742) (lf 9150485882748046737466) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 68727597867109) (lf 747674506507878412) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1224988445433233416) (lf 1116999920173121560) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 63225610018867) (lf 8264952076524132401176) (lf 63225610018867) (lf 63225610018867)) (node (lf 1646737) (lf 14966390792) (lf 1646737) (lf 1646737)) (node (lf 2072701) (lf 801722104512135188) (lf 2072701) (lf 2072701))) (node (node (lf 14429642899) (lf 878304193596047406) (lf 14429642899) (lf 14429642899)) (node (lf 7010591510958326464662) (lf 963856087936237596) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956382669815962) (lf 14966734898) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3440925) (lf 1098986069003108388) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1597579) (lf 3227987) (lf 115461069619256) (lf 1597579)) (node (lf 1269911) (lf 1008916280780783688) (lf 1269911) (lf 1269911)) (node (lf 1581247) (lf 7379517383576880857140) (lf 1581247) (lf 1581247)) (node (lf 16577781927) (lf 74770817515528) (lf 16577781927) (lf 16577781927))) (node (node (lf 2885804043) (lf 95668450910254) (lf 2885804043) (lf 2885804043)) (node (lf 57728185999397) (lf 8264979093723850162192) (lf 57728185999397) (lf 57728185999397)) (node (lf 13490495625) (lf 8265069192104676802624) (lf 13490495625) (lf 13490495625)) (node (lf 2023543) (lf 765688909715030028) (lf 2023543) (lf 2023543))) (node (node (lf 5570453523) (lf 85767007526940) (lf 5570453523) (lf 5570453523)) (node (lf 8929061901273685835922) (lf 8265042148516679974936) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14832787653) (lf 76973062479884) (lf 14832787653) (lf 14832787653)) (node (lf 1056879) (lf 9002902902068126203924) (lf 1056879) (lf 1056879))) (node (node (lf 101715094462601) (lf 878301994975412276) (lf 101715094462601) (lf 101715094462601)) (node (lf 35737953542185) (lf 864790088797028392) (lf 35737953542185) (lf 35737953542185)) (node (lf 123709890977949) (lf 6980100156) (lf 123709890977949) (lf 123709890977949)) (node (lf 3309863) (lf 1098999263142838308) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221568645) (lf 3277149) (lf 990902974870536252) (lf 13221568645)) (node (lf 6509830161) (lf 1008919577168183374) (lf 6509830161) (lf 6509830161)) (node (lf 680003) (lf 981883680853688372) (lf 680003) (lf 680003)) (node (lf 7181262891) (lf 747672311913824264) (lf 7181262891) (lf 7181262891))) (node (node (lf 1140957189) (lf 878307490117713936) (lf 1140957189) (lf 1140957189)) (node (lf 1053944579064422562) (lf 9298059812248247402512) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 51132458688581) (lf 9298086864632337252424) (lf 51132458688581) (lf 51132458688581)) (node (lf 2039929) (lf 108861046964236) (lf 2039929) (lf 2039929))) (node (node (lf 10182836931263069331474) (lf 98966985670696) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 64325255864357) (lf 85767007567900) (lf 64325255864357) (lf 64325255864357)) (node (lf 1761367) (lf 108864469516324) (lf 1761367) (lf 1761367)) (node (lf 8657838145) (lf 91266444738596) (lf 8657838145) (lf 8657838145))) (node (node (lf 6107389979) (lf 878304194132918326) (lf 6107389979) (lf 6107389979)) (node (lf 136901614297241) (lf 864793387331960872) (lf 136901614297241) (lf 136901614297241)) (node (lf 1827031) (lf 909835989198389318) (lf 1827031) (lf 1827031)) (node (lf 3326259) (lf 115459861659686) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13355835527) (lf 3309929) (lf 909834884116725828) (lf 13355835527)) (node (lf 417827) (lf 1135043458626453624) (lf 417827) (lf 417827)) (node (lf 47834058006599) (lf 864791189114060854) (lf 47834058006599) (lf 47834058006599)) (node (lf 7986896979) (lf 107761266884616) (lf 7986896979) (lf 7986896979))) (node (node (lf 3154255887) (lf 878297595049787416) (lf 3154255887) (lf 3154255887)) (node (lf 25841409253391) (lf 864774695634141208) (lf 25841409253391) (lf 25841409253391)) (node (lf 43435743043599) (lf 1135030259721961548) (lf 43435743043599) (lf 43435743043599)) (node (lf 8389615675) (lf 81367887282196) (lf 8389615675) (lf 8389615675))) (node (node (lf 10537312389) (lf 113262784528424) (lf 10537312389) (lf 10537312389)) (node (lf 1098979476296319124) (lf 9150404801462079504412) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 50033349713947) (lf 14966128676) (lf 50033349713947) (lf 50033349713947)) (node (lf 3408145) (lf 12348489764) (lf 3408145) (lf 3408145))) (node (node (lf 85837127537679366701088780) (lf 107214866579514) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 138001260109995) (lf 981894675969933352) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990885) (lf 852063) (lf 1990885) (lf 1990885)) (node (lf 3473729) (lf 111062083518506) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342667) (lf 12348522552) (lf 77978150488493595035746308)) (node (lf 270351) (lf 1008911876090232867) (lf 270351) (lf 270351)) (node (lf 68723839311925) (lf 1117015860944044072) (lf 68723839311925) (lf 68723839311925)) (node (lf 7315693605) (lf 8117197971152999383048) (lf 7315693605) (lf 7315693605))) (node (node (lf 84122371432583) (lf 3391869) (lf 120960372670546) (lf 84122371432583)) (node (lf 819750800901554310) (lf 1116971880478474256) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1646665) (lf 900825483691229248) (lf 1646665) (lf 1646665)) (node (lf 16712114419) (lf 9395535884) (lf 16712114419) (lf 16712114419))) (node (node (lf 9731956877) (lf 107212853018652) (lf 9731956877) (lf 9731956877)) (node (lf 63225878470707) (lf 9150404799263056248856) (lf 63225878470707) (lf 63225878470707)) (node (lf 63228026216531) (lf 105012488142856) (lf 63228026216531) (lf 63228026216531)) (node (lf 114852675792889672658419772) (lf 828743702276407316) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 7896026202252887867526) (lf 107214061273134) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076653868811560468630) (lf 1134992876326453276) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332555816989) (lf 14966784056) (lf 53332555816989) (lf 53332555816989)) (node (lf 3359007) (lf 1098987168514752548) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1089541) (lf 3359063) (lf 12348915768) (lf 1089541)) (node (lf 1237135) (lf 113262784528460) (lf 1237135) (lf 1237135)) (node (lf 1581121) (lf 9150422829054728552500) (lf 1581121) (lf 1581121)) (node (lf 66527500754985) (lf 9127100424) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 9597722763) (lf 734172510832263184) (lf 9597722763) (lf 9597722763)) (node (lf 10920940896786378440740) (lf 7600923328666862616592) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 43435877294091) (lf 9298167925027583557696) (lf 43435877294091) (lf 43435877294091)) (node (lf 8121147447) (lf 828739304498331660) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161191059) (lf 927848736091652124) (lf 14161191059) (lf 14161191059)) (node (lf 31339638579221) (lf 963853888912982040) (lf 31339638579221) (lf 31339638579221)) (node (lf 14161584277) (lf 9932890132) (lf 14161584277) (lf 14161584277)) (node (lf 115457138689183988937637950) (lf 9932996628) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 101715631349897) (lf 900827139937992756) (lf 101715631349897) (lf 101715631349897)) (node (lf 66524279119913) (lf 963869282075574312) (lf 66524279119913) (lf 66524279119913)) (node (lf 16980386013) (lf 134155384815676) (lf 16980386013) (lf 16980386013)) (node (lf 3457321) (lf 765703200144965670) (lf 3457321) (lf 3457321)))) (node (node (node (lf 882786900221427845) (lf 3440993) (lf 14764703804) (lf 882786900221427845)) (node (lf 12953329821) (lf 1135020366734786638) (lf 12953329821) (lf 12953329821)) (node (lf 1728707) (lf 9150512901047276126260) (lf 1728707) (lf 1728707)) (node (lf 137454725709994) (lf 765686710691774472) (lf 137454725709994) (lf 137454725709994))) (node (node (lf 42333143932933) (lf 927831143100301328) (lf 42333143932933) (lf 42333143932933)) (node (lf 4093992997) (lf 8265069165716397735952) (lf 4093992997) (lf 4093992997)) (node (lf 51132458688525) (lf 9150593976835685220424) (lf 51132458688525) (lf 51132458688525)) (node (lf 13872528070710259515448) (lf 8117477196528920117260) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 86321931657363) (lf 107214597963816) (lf 86321931657363) (lf 86321931657363)) (node (lf 64325524299797) (lf 1008892084880736284) (lf 64325524299797) (lf 64325524299797)) (node (lf 12618104422856248573974) (lf 122609103093796) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3219847) (lf 882798990016725028) (lf 3219847) (lf 3219847))) (node (node (lf 14698127515) (lf 927841589735833654) (lf 14698127515) (lf 14698127515)) (node (lf 136902151184537) (lf 1116994970222805032) (lf 136902151184537) (lf 136902151184537)) (node (lf 1585320401457348640) (lf 108858899685446) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3424567) (lf 91266713714726) (lf 3424567) (lf 3424567)))) (node (node (node (lf 7305658333200028598407) (lf 3482023) (lf 13154222148) (lf 7305658333200028598407)) (node (lf 3557105701) (lf 7084234350616960499728) (lf 3557105701) (lf 3557105701)) (node (lf 47834057990151) (lf 9150485880549023481910) (lf 47834057990151) (lf 47834057990151)) (node (lf 16577896691) (lf 111059801817096) (lf 16577896691) (lf 16577896691))) (node (node (lf 5301985295) (lf 878301993096364056) (lf 5301985295) (lf 5301985295)) (node (lf 11745452199) (lf 963853888912687128) (lf 11745452199) (lf 11745452199)) (node (lf 12322920488879339945998) (lf 9298276029010826690656) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 8255266875) (lf 9932406804) (lf 8255266875) (lf 8255266875))) (node (node (lf 1237015) (lf 123156241842216) (lf 1237015) (lf 1237015)) (node (lf 31339772796967) (lf 9297996768450533867548) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510733439179) (lf 134148203995172) (lf 121510733439179) (lf 121510733439179)) (node (lf 3178773) (lf 107756703416356) (lf 3178773) (lf 3178773))) (node (node (lf 85837127663781805736230924) (lf 1008908582051905594) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1126004372998078634) (lf 113254932774952) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1990887) (lf 16376389748) (lf 1990887) (lf 1990887)) (node (lf 3178821) (lf 11409391658) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1335429) (lf 3359055) (lf 7453367412465659838520) (lf 1335429)) (node (lf 188431) (lf 1116999922857476160) (lf 188431) (lf 188431)) (node (lf 4094074909) (lf 7379562416274619760686) (lf 4094074909) (lf 4094074909)) (node (lf 16443547845) (lf 6567707497755597504520) (lf 16443547845) (lf 16443547845))) (node (node (lf 684626317392527492) (lf 3539325) (lf 884840) (lf 684626317392527492)) (node (lf 8486322024707295297670) (lf 7379508356586416799760) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259970569) (lf 8265042170506912530496) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104933028021) (lf 6272640659568023879692) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1187981) (lf 878300893853155356) (lf 1187981) (lf 1187981)) (node (lf 92487031319405306755432466) (lf 9297996766251510611992) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 12470512451469747699730) (lf 882782499154460684) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 114852675792886373586534460) (lf 9932603412) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 84626873552489231146975240) (lf 981891932828155950) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 31339772813337) (lf 9298140883638609985564) (lf 31339772813337) (lf 31339772813337)) (node (lf 68725987057741) (lf 122608700391484) (lf 68725987057741) (lf 68725987057741)) (node (lf 3522847) (lf 111057922768932) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1409392645) (lf 3359067) (lf 990899676335603772) (lf 1409392645)) (node (lf 2214830105) (lf 123151745384483) (lf 2214830105) (lf 2214830105)) (node (lf 11806492703664705601568) (lf 8265006135112823734324) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 13282128667113555558440) (lf 1098953083654012936) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 11476787339) (lf 783715955024183312) (lf 11476787339) (lf 11476787339)) (node (lf 3959808043) (lf 9150449830861283524624) (lf 3959808043) (lf 3959808043)) (node (lf 99740291233317385855918146) (lf 981894675969966152) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16712130775) (lf 990868890009960460) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161240211) (lf 1008913529384468508) (lf 14161240211) (lf 14161240211)) (node (lf 64325524299827) (lf 1134990677303197720) (lf 64325524299827) (lf 64325524299827)) (node (lf 16443482261) (lf 105014500835364) (lf 16443482261) (lf 16443482261)) (node (lf 2023647) (lf 765703198936973348) (lf 2023647) (lf 2023647))) (node (node (lf 828746454143238280) (lf 963877534721294388) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 66524816023577) (lf 1135006070465789992) (lf 66524816023577) (lf 66524816023577)) (node (lf 1135030266232520860) (lf 13154902084) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3359023) (lf 101166210285606) (lf 3359023) (lf 3359023)))) (node (node (node (lf 2617368583) (lf 3539297) (lf 120953259130940) (lf 2617368583)) (node (lf 15100813465) (lf 1117010368419266646) (lf 15100813465) (lf 15100813465)) (node (lf 11953832472922519257092) (lf 9298140896832749518900) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 8389501005) (lf 101164197019656) (lf 8389501005) (lf 8389501005))) (node (node (lf 702640716170477700) (lf 1116999919636250640) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7315365931) (lf 9298167898639304491024) (lf 7315365931) (lf 7315365931)) (node (lf 59928551661581) (lf 1008919572671742028) (lf 59928551661581) (lf 59928551661581)) (node (lf 136905775554745) (lf 9396092940) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10537312403) (lf 107215269134376) (lf 10537312403) (lf 10537312403)) (node (lf 93091568025198314593222676) (lf 6862999529118679597084) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1108007568553951430) (lf 1564708) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3326211) (lf 828760191729549348) (lf 3326211) (lf 3326211))) (node (node (lf 14698111115) (lf 1008913531129298998) (lf 14698111115) (lf 14698111115)) (node (lf 1116998273120780440) (lf 927847081589604392) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 123709958095008) (lf 111057922941002) (lf 123709958095008) (lf 123709958095008)) (node (lf 3391803) (lf 828755797172748330) (lf 3391803) (lf 3391803)))) (node (node (node (lf 40133315338247) (lf 3342709) (lf 1098986069003436100) (lf 40133315338247)) (node (lf 6778429477) (lf 9150269686876188377104) (lf 6778429477) (lf 6778429477)) (node (lf 98531217821732469624815622) (lf 8265105215404137693238) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577880275) (lf 9127690248) (lf 16577880275) (lf 16577880275))) (node (node (lf 13892706443) (lf 900827138058944536) (lf 13892706443) (lf 13892706443)) (node (lf 855780147877691534) (lf 1134990677302902808) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 13893165199) (lf 747672311309844488) (lf 13893165199) (lf 13893165199)) (node (lf 16980599003) (lf 7305658332095684329492) (lf 16980599003) (lf 16980599003))) (node (node (lf 3691175955) (lf 136352529055784) (lf 3691175955) (lf 3691175955)) (node (lf 93696104730989123407855638) (lf 9298023790048298139676) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510733373595) (lf 14966636582) (lf 121510733373595) (lf 121510733373595)) (node (lf 3326229) (lf 7248248868) (lf 3326229) (lf 3326229))) (node (node (lf 88521223348365) (lf 1135009371618508858) (lf 88521223348365) (lf 88521223348365)) (node (lf 35738222026805) (lf 136347495530536) (lf 35738222026805) (lf 35738222026805)) (node (lf 1925283) (lf 7248609375) (lf 1925283) (lf 1925283)) (node (lf 3293509) (lf 828760191998033970) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1335431) (lf 3490127) (lf 108863999754296) (lf 1335431)) (node (lf 1319063) (lf 109964249628744) (lf 1319063) (lf 1319063)) (node (lf 532543) (lf 7600959373956556062766) (lf 532543) (lf 532543)) (node (lf 7047274567) (lf 747672307484622856) (lf 7047274567) (lf 7047274567))) (node (node (lf 900803498022609030) (lf 3441023) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 31338833174537) (lf 8264961079325340647440) (lf 31338833174537) (lf 31338833174537)) (node (lf 1477237857281671176) (lf 981890277923455040) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 16980549861) (lf 7231889365801174908940) (lf 16980549861) (lf 16980549861))) (node (node (lf 1812111379) (lf 878304192388087836) (lf 1812111379) (lf 1812111379)) (node (lf 6863008549520194945170) (lf 9298023787849274884120) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14430134419) (lf 9396019212) (lf 14430134419) (lf 14430134419)) (node (lf 16980590812) (lf 107762072190996) (lf 16980590812) (lf 16980590812))) (node (node (lf 10330428900450345598984) (lf 1116999921649516590) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 66524816023607) (lf 95662612267048) (lf 66524816023607) (lf 66524816023607)) (node (lf 12839492374438441861196) (lf 115455096930364) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 3309861) (lf 884772) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630683653) (lf 3490139) (lf 990900775847247932) (lf 4630683653)) (node (lf 2214797329) (lf 136352529055820) (lf 2214797329) (lf 2214797329)) (node (lf 1597507) (lf 7600959377255090946100) (lf 1597507) (lf 1597507)) (node (lf 7315742795) (lf 747672308961034248) (lf 7315742795) (lf 7315742795))) (node (node (lf 13624500363) (lf 878301992559493136) (lf 13624500363) (lf 13624500363)) (node (lf 7181131819) (lf 7896107262643771342864) (lf 7181131819) (lf 7181131819)) (node (lf 981897982089117834) (lf 7896134315027861192776) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16577781975) (lf 107761535320076) (lf 16577781975) (lf 16577781975))) (node (node (lf 15944596496403) (lf 1135014318951071772) (lf 15944596496403) (lf 15944596496403)) (node (lf 33538930286629) (lf 819740897712603164) (lf 33538930286629) (lf 33538930286629)) (node (lf 134155184259220) (lf 14965768228) (lf 134155184259220) (lf 134155184259220)) (node (lf 8658067553) (lf 891803990382395428) (lf 8658067553) (lf 8658067553))) (node (node (lf 3959660571) (lf 1008913530995081268) (lf 3959660571) (lf 3959660571)) (node (lf 101717107974297) (lf 963870381587218472) (lf 101717107974297) (lf 101717107974297)) (node (lf 778327) (lf 107764958167108) (lf 778327) (lf 778327)) (node (lf 3522863) (lf 91266444918822) (lf 3522863) (lf 3522863)))) (node (node (node (lf 10134560903) (lf 3309923) (lf 108864805060676) (lf 10134560903)) (node (lf 8265006124671490523280) (lf 1135026965952036954) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 15369576645) (lf 7084387493895012302902) (lf 15369576645) (lf 15369576645)) (node (lf 7449731119) (lf 990866690986704904) (lf 7449731119) (lf 7449731119))) (node (node (lf 85771571798148) (lf 878287699444989976) (lf 85771571798148) (lf 85771571798148)) (node (lf 7315169293) (lf 702645109854011416) (lf 7315169293) (lf 7315169293)) (node (lf 12249124504285601153036) (lf 1008926169741606988) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16712122552) (lf 76973062553612) (lf 16712122552) (lf 16712122552))) (node (node (lf 10537345173) (lf 109964249595944) (lf 10537345173) (lf 10537345173)) (node (lf 134702591025301) (lf 9150395794262824747036) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798001593970114710) (lf 120952655151140) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3260681) (lf 990889780730806308) (lf 3260681) (lf 3260681))) (node (node (lf 33537051025421) (lf 864793393975787578) (lf 33537051025421) (lf 33537051025421)) (node (lf 94905178124558541550665754) (lf 1116998268757737512) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 942187) (lf 115455969452114) (lf 942187) (lf 942187)) (node (lf 3350935) (lf 93465736609834) (lf 3350935) (lf 3350935)))) (node (node (node (lf 40134925950981) (lf 3424633) (lf 13288439878) (lf 40134925950981)) (node (lf 30239321546759) (lf 702640711807500304) (lf 30239321546759) (lf 30239321546759)) (node (lf 127007083520135) (lf 8265006138411358617658) (lf 127007083520135) (lf 127007083520135)) (node (lf 16309182643) (lf 7231790286609372577804) (lf 16309182643) (lf 16309182643))) (node (node (lf 7600842263877932630150) (lf 963859940656201752) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12886327440) (lf 9150368770466037219352) (lf 12886327440) (lf 12886327440)) (node (lf 1843407) (lf 891817738707189768) (lf 1843407) (lf 1843407)) (node (lf 16846250203) (lf 6789203541226405904404) (lf 16846250203) (lf 16846250203))) (node (node (lf 10268893319) (lf 878300895061114926) (lf 10268893319) (lf 10268893319)) (node (lf 135802102669491) (lf 8265042150715703230492) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956933029675210) (lf 12819185706) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3473689) (lf 13153894436) (lf 3473689) (lf 3473689))) (node (node (lf 720662262378037388) (lf 900827140743299136) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 4094124085) (lf 1135020364117164072) (lf 4094124085) (lf 4094124085)) (node (lf 8929278100447367282850) (lf 630578717038575624) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3260743) (lf 97863514685490) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 155653) (lf 3162443) (lf 11946229810) (lf 155653)) (node (lf 990879889489035404) (lf 963877535526600768) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 68723570860061) (lf 1008926169741606952) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047258149) (lf 7231754255613330292744) (lf 7047258149) (lf 7047258149))) (node (node (lf 79791760533807327459983364) (lf 3187075) (lf 134153975529546) (lf 79791760533807327459983364)) (node (lf 88859811120682653817520134) (lf 79169937801232) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8486430125394151096454) (lf 9298059835337991585850) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 68727597867061) (lf 76969840771084) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1224996691971784716) (lf 1134996726496591896) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 32439150206995) (lf 7084369463003828371480) (lf 32439150206995) (lf 32439150206995)) (node (lf 1843345) (lf 990896930509520904) (lf 1843345) (lf 1843345)) (node (lf 68727329366109) (lf 9002812830075578630164) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12282159239) (lf 864786796906020910) (lf 12282159239) (lf 12282159239)) (node (lf 9076653869361651925158) (lf 981870486714155036) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810525) (lf 105015306715186) (lf 1810525) (lf 1810525)) (node (lf 3473693) (lf 13288128548) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1335443) (lf 3277139) (lf 945857083797553208) (lf 1335443)) (node (lf 1269903) (lf 1117002671837872200) (lf 1269903) (lf 1269903)) (node (lf 1564859) (lf 9150404814656219037748) (lf 1564859) (lf 1564859)) (node (lf 15503777959) (lf 882780298319003656) (lf 15503777959) (lf 15503777959))) (node (node (lf 5033287691) (lf 107214597963811) (lf 5033287691) (lf 5033287691)) (node (lf 57727112224777) (lf 9297996761853464100880) (lf 57727112224777) (lf 57727112224777)) (node (lf 110514207752328) (lf 8265105220901695832128) (lf 110514207752328) (lf 110514207752328)) (node (lf 8121147507) (lf 7231952416195958210572) (lf 8121147507) (lf 8121147507))) (node (node (lf 10134659219) (lf 89620667269148) (lf 10134659219) (lf 10134659219)) (node (lf 1482805) (lf 9150485864056349065240) (lf 1482805) (lf 1482805)) (node (lf 16443482323) (lf 122604942622732) (lf 16443482323) (lf 16443482323)) (node (lf 1007735) (lf 909808495837659156) (lf 1007735) (lf 1007735))) (node (node (lf 88520954912905) (lf 837768497676632116) (lf 88520954912905) (lf 88520954912905)) (node (lf 35737953542169) (lf 900818886352863272) (lf 35737953542169) (lf 35737953542169)) (node (lf 16980353243) (lf 14966128700) (lf 16980353243) (lf 16980353243)) (node (lf 3326247) (lf 7248609316) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10000375941) (lf 3318163) (lf 111057654333500) (lf 10000375941)) (node (lf 6510092321) (lf 1008919579315667022) (lf 6510092321) (lf 6510092321)) (node (lf 1614019) (lf 1008905279020564532) (lf 1614019) (lf 1614019)) (node (lf 16846250187) (lf 747672312182259720) (lf 16846250187) (lf 16846250187))) (node (node (lf 1946296333) (lf 900809545336029200) (lf 1946296333) (lf 1946296333)) (node (lf 1053937981793255562) (lf 981863889644388368) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 59928551710789) (lf 8265123239698251857992) (lf 59928551710789) (lf 59928551710789)) (node (lf 66528306077753) (lf 8117459182130410602508) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10182836929063844724740) (lf 98960543219752) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 64325255864341) (lf 927827290380107804) (lf 64325255864341) (lf 64325255864341)) (node (lf 65426781003847) (lf 108858027065380) (lf 65426781003847) (lf 65426781003847)) (node (lf 3162371) (lf 91266713174052) (lf 3162371) (lf 3162371))) (node (node (lf 10537361555) (lf 878307492667850806) (lf 10537361555) (lf 10537361555)) (node (lf 106115288703129) (lf 900822184887795752) (lf 106115288703129) (lf 106115288703129)) (node (lf 1827023) (lf 13288333382) (lf 1827023) (lf 1827023)) (node (lf 3391797) (lf 11140923430) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11208417415) (lf 3342697) (lf 115461874925636) (lf 11208417415)) (node (lf 1368227) (lf 5756068777307456864272) (lf 1368227) (lf 1368227)) (node (lf 56630687899719) (lf 7600923349557583544374) (lf 56630687899719) (lf 56630687899719)) (node (lf 8255332435) (lf 882780301003620360) (lf 8255332435) (lf 8255332435))) (node (node (lf 5301739535) (lf 810737553325326360) (lf 5301739535) (lf 5301739535)) (node (lf 11142112669538808283150) (lf 900803493189976088) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 61028197523471) (lf 8265105228598277226574) (lf 61028197523471) (lf 61028197523471)) (node (lf 8255332443) (lf 891794094777729044) (lf 8255332443) (lf 8255332443))) (node (node (lf 12147990677) (lf 117660831105064) (lf 12147990677) (lf 12147990677)) (node (lf 134152566751380) (lf 7084387479601361141788) (lf 134152566751380) (lf 134152566751380)) (node (lf 104575551798932480008470554) (lf 12818677796) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 3440913) (lf 990893079265738788) (lf 3440913) (lf 3440913))) (node (node (lf 85837127663781805736280084) (lf 927843788759089210) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 138001260109979) (lf 1008916274136809512) (lf 138001260109979) (lf 138001260109979)) (node (lf 1876163) (lf 1564780) (lf 1876163) (lf 1876163)) (node (lf 3506497) (lf 909820590465564714) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1106053) (lf 3391821) (lf 101162049568824) (lf 1106053)) (node (lf 516129) (lf 1008911880586788928) (lf 516129) (lf 516129)) (node (lf 4362575901) (lf 1135030259721961512) (lf 4362575901) (lf 4362575901)) (node (lf 7852564549) (lf 630578721601978376) (lf 7852564549) (lf 7852564549))) (node (node (lf 110511187370119) (lf 3416479) (lf 14093713490) (lf 110511187370119)) (node (lf 1035927981531652258) (lf 1134986279256391696) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 57729259987013) (lf 7600959383852160712768) (lf 57729259987013) (lf 57729259987013)) (node (lf 16980549875) (lf 990868890009763852) (lf 16980549875) (lf 16980549875))) (node (node (lf 1187983) (lf 783715955829489692) (lf 1187983) (lf 1187983)) (node (lf 63225610002451) (lf 7084387477402337886232) (lf 63225610002451) (lf 63225610002451)) (node (lf 50033618214931) (lf 76972189581324) (lf 50033618214931) (lf 50033618214931)) (node (lf 114852675792889672658288700) (lf 9002839851673342902292) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1253401) (lf 963865988708352046) (lf 1253401) (lf 1253401)) (node (lf 1515577) (lf 8043744272225569259548) (lf 1515577) (lf 1515577)) (node (lf 68725718605901) (lf 105015709335608) (lf 68725718605901) (lf 68725718605901)) (node (lf 3440927) (lf 13556596772) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1409359877) (lf 3424599) (lf 134152767569976) (lf 1409359877)) (node (lf 1564823) (lf 117660831105100) (lf 1564823) (lf 1564823)) (node (lf 11806208975238779568160) (lf 9297996781644673400884) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 66527500738633) (lf 990866690986508296) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10403029131) (lf 878287698908119056) (lf 10403029131) (lf 10403029131)) (node (lf 10920940896786378440712) (lf 7896071233846752313360) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 58829979623499) (lf 9298276011418640646208) (lf 58829979623499) (lf 58829979623499)) (node (lf 7986667575) (lf 882782497342455820) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013723795) (lf 963877533110681628) (lf 12013723795) (lf 12013723795)) (node (lf 64325255864371) (lf 981868287690899480) (lf 64325255864371) (lf 64325255864371)) (node (lf 16443400341) (lf 14966489108) (lf 16443400341) (lf 16443400341)) (node (lf 2056439) (lf 134150351650836) (lf 2056439) (lf 2056439))) (node (node (lf 6789122479188201341064) (lf 107214463926324) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 66524279119897) (lf 981883680853491752) (lf 66524279119897) (lf 66524279119897)) (node (lf 15101304989) (lf 891820491177246788) (lf 15101304989) (lf 15101304989)) (node (lf 3506473) (lf 765703203097755686) (lf 3506473) (lf 3506473)))) (node (node (node (lf 1105927) (lf 3473761) (lf 852028) (lf 1105927)) (node (lf 15100813469) (lf 1135020368882270286) (lf 15100813469) (lf 15100813469)) (node (lf 1613893) (lf 9150548929844295155764) (lf 1613893) (lf 1613893)) (node (lf 68726792478797) (lf 801715504489578504) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 5167620109) (lf 963877532305375248) (lf 5167620109) (lf 5167620109)) (node (lf 2885984269) (lf 8265123208911926280208) (lf 2885984269) (lf 2885984269)) (node (lf 59928551710733) (lf 9298167929425630068808) (lf 59928551710733) (lf 59928551710733)) (node (lf 13872496543863466164280) (lf 909804097791148044) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 99516071190675) (lf 102265520603176) (lf 99516071190675) (lf 99516071190675)) (node (lf 64324987297813) (lf 1116978477548240924) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804116164807) (lf 115461539381284) (lf 135804116164807) (lf 135804116164807)) (node (lf 3285391) (lf 11408850980) (lf 3285391) (lf 3285391))) (node (node (lf 12550627475) (lf 963877534855512118) (lf 12550627475) (lf 12550627475)) (node (lf 864792845495992472) (lf 1135009369000722472) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 12987084341976450695200) (lf 13556768842) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3506487) (lf 801734196187250730) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1122313) (lf 3178869) (lf 134153572876356) (lf 1122313)) (node (lf 2751766533) (lf 7379382255796850196496) (lf 2751766533) (lf 2751766533)) (node (lf 98531217821735768226848834) (lf 981884780365316150) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16846332147) (lf 909801898499457032) (lf 16846332147) (lf 16846332147))) (node (node (lf 11745239183) (lf 837759151089598488) (lf 11745239183) (lf 11745239183)) (node (lf 11745452175) (lf 981868287690604568) (lf 11745452175) (lf 11745452175)) (node (lf 12322920488879339913230) (lf 1826879) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 8255135803) (lf 81370840072212) (lf 8255135803) (lf 8255135803))) (node (node (lf 1677910035) (lf 123151745310760) (lf 1677910035) (lf 1677910035)) (node (lf 31339772796951) (lf 7379562406379015110684) (lf 31339772796951) (lf 31339772796951)) (node (lf 138003542139091) (lf 134155384815652) (lf 138003542139091) (lf 138003542139091)) (node (lf 3195157) (lf 491556) (lf 3195157) (lf 3195157))) (node (node (lf 86322065875085) (lf 1008913531397734458) (lf 86322065875085) (lf 86322065875085)) (node (lf 1126004372998078618) (lf 117653516156968) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1892547) (lf 120953527591004) (lf 1892547) (lf 1892547)) (node (lf 3195205) (lf 134151828045866) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1597573) (lf 3408207) (lf 107764488110136) (lf 1597573)) (node (lf 516119) (lf 1135012670153392192) (lf 516119) (lf 516119)) (node (lf 8389107765) (lf 8265006131814288850990) (lf 8389107765) (lf 8389107765)) (node (lf 16376438980) (lf 81372987424776) (lf 16376438980) (lf 16376438980))) (node (node (lf 7379382255801213173892) (lf 3359103) (lf 134148204101736) (lf 7379382255801213173892)) (node (lf 31338833174565) (lf 8264952072126085890064) (lf 31338833174565) (lf 31338833174565)) (node (lf 1477237857281687620) (lf 9150485886046581620800) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 16712114405) (lf 747674507984289804) (lf 16712114405) (lf 16712114405))) (node (node (lf 1187977) (lf 819744752848519196) (lf 1187977) (lf 1187977)) (node (lf 92487031319406406267060242) (lf 7379562404179991855128) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 12470512453668770955282) (lf 1004413776973873164) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 139105000128732) (lf 990873288056471572) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 10330320810210796666888) (lf 1008901984982138926) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 66524279136309) (lf 9298167905236374257692) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332555702301) (lf 108864469516348) (lf 53332555702301) (lf 53332555702301)) (node (lf 3178789) (lf 14093533220) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483134469) (lf 3391835) (lf 107759119401020) (lf 2483134469)) (node (lf 2214830097) (lf 123156241842252) (lf 2214830097) (lf 2214830097)) (node (lf 11806492703664705568800) (lf 9150449850652492824628) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 13282196222757367775272) (lf 6272640657369000624136) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 13624270987) (lf 878297594512916496) (lf 13624270987) (lf 13624270987)) (node (lf 3154468875) (lf 9298023783451228373008) (lf 3154468875) (lf 3154468875)) (node (lf 99740291233316286277107722) (lf 1008916274136842312) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16712130743) (lf 76972793757708) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161436819) (lf 1116982328255512604) (lf 14161436819) (lf 14161436819)) (node (lf 29140480991253) (lf 9150512885654113337368) (lf 29140480991253) (lf 29140480991253)) (node (lf 16443285653) (lf 105014769303588) (lf 16443285653) (lf 16443285653)) (node (lf 2023615) (lf 828753594659684388) (lf 2023615) (lf 2023615))) (node (node (lf 828750302635278472) (lf 981883685752750132) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 66524279021593) (lf 864791188308672552) (lf 66524279021593) (lf 66524279021593)) (node (lf 1826911) (lf 13154115652) (lf 1826911) (lf 1826911)) (node (lf 3408175) (lf 882796790993616934) (lf 3408175) (lf 3408175)))) (node (node (node (lf 4764852231) (lf 3162467) (lf 120953527566396) (lf 4764852231)) (node (lf 12953329809) (lf 1135024766928781398) (lf 12953329809) (lf 12953329809)) (node (lf 97926681079912863791333380) (lf 9150593965840568942644) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13429788191944845590604) (lf 828737105206640648) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 79174300680324) (lf 1134996725959720976) (lf 79174300680324) (lf 79174300680324)) (node (lf 7315218445) (lf 702645107438092312) (lf 7315218445) (lf 7315218445)) (node (lf 59929625468941) (lf 981902372551442508) (lf 59929625468941) (lf 59929625468941)) (node (lf 16712122612) (lf 9396125708) (lf 16712122612) (lf 16712122612))) (node (node (lf 12147925139) (lf 109955994943523) (lf 12147925139) (lf 12147925139)) (node (lf 101716973740181) (lf 7084360458003596869660) (lf 101716973740181) (lf 101716973740181)) (node (lf 999917328870719638) (lf 778276) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3350935) (lf 97860561813540) (lf 3350935) (lf 3350935))) (node (node (lf 14698373275) (lf 1116999922186387510) (lf 14698373275) (lf 14698373275)) (node (lf 1116998273120764056) (lf 963875879145439272) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 843877) (lf 122609103372362) (lf 843877) (lf 843877)) (node (lf 3440955) (lf 11408998442) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13745036271621) (lf 3252619) (lf 7748542346939895201862) (lf 13745036271621)) (node (lf 88255274414891845003001860) (lf 702640709391581200) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 118211393167559) (lf 9150593966940080570422) (lf 118211393167559) (lf 118211393167559)) (node (lf 16577880243) (lf 134149546344456) (lf 16577880243) (lf 16577880243))) (node (node (lf 11745222791) (lf 89620398833688) (lf 11745222791) (lf 11745222791)) (node (lf 1581231) (lf 6641611576436974796824) (lf 1581231) (lf 1581231)) (node (lf 999912930287337614) (lf 860280996443275272) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16980598971) (lf 765693304540315668) (lf 16980598971) (lf 16980598971))) (node (node (lf 5838659591) (lf 138549404860456) (lf 5838659591) (lf 5838659591)) (node (lf 93696104730989123407757334) (lf 900805692481929244) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003407855819) (lf 105014501408806) (lf 138003407855819) (lf 138003407855819)) (node (lf 3375385) (lf 134148203708452) (lf 3375385) (lf 3375385))) (node (node (lf 121506840682645) (lf 1135014320964337722) (lf 121506840682645) (lf 121506840682645)) (node (lf 4362575931) (lf 138546787221544) (lf 4362575931) (lf 4362575931)) (node (lf 1990851) (lf 14966161512) (lf 1990851) (lf 1990851)) (node (lf 3342661) (lf 9002839868166017318962) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1597575) (lf 3539279) (lf 891813888269008952) (lf 1597575)) (node (lf 1319055) (lf 927851487487967304) (lf 1319055) (lf 1319055)) (node (lf 516155) (lf 7896107279136445759534) (lf 516155) (lf 516155)) (node (lf 7047274535) (lf 765686706262540296) (lf 7047274535) (lf 7047274535))) (node (node (lf 900803498022609028) (lf 3506559) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 57728185999399) (lf 9150404794865009737744) (lf 57728185999399) (lf 57728185999399)) (node (lf 13490512069) (lf 1008911876090331200) (lf 13490512069) (lf 13490512069)) (node (lf 16980549813) (lf 93467883945996) (lf 16980549813) (lf 16980549813))) (node (node (lf 3422724115) (lf 864780749122306076) (lf 3422724115) (lf 3422724115)) (node (lf 8929061901273753084066) (lf 900803493458673688) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 16309248211) (lf 14966423564) (lf 16309248211) (lf 16309248211)) (node (lf 16980541660) (lf 882786898073387028) (lf 16980541660) (lf 16980541660))) (node (node (lf 10330428900450345582600) (lf 1135002774548742190) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 31339772715033) (lf 1116988373152940072) (lf 31339772715033) (lf 31339772715033)) (node (lf 12839492372788972978204) (lf 122609640030268) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 3326245) (lf 16375513124) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630814725) (lf 3539291) (lf 108858899480636) (lf 4630814725)) (node (lf 4362346521) (lf 138551552344140) (lf 4362346521) (lf 4362346521)) (node (lf 565315) (lf 8265042163909842763828) (lf 565315) (lf 565315)) (node (lf 7315742763) (lf 7305658325498614562824) (lf 7315742763) (lf 7315742763))) (node (node (lf 1155085) (lf 837759150552727568) (lf 1155085) (lf 1155085)) (node (lf 129205167055019) (lf 8043681215233716191248) (lf 129205167055019) (lf 129205167055019)) (node (lf 1053955576127045770) (lf 8043708267617806041160) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16577781943) (lf 8117450174931155845132) (lf 16577781943) (lf 16577781943))) (node (node (lf 15944596496389) (lf 95668450738216) (lf 15944596496389) (lf 15944596496389)) (node (lf 33538930286613) (lf 837755296490520604) (lf 33538930286613) (lf 33538930286613)) (node (lf 134154513055892) (lf 107764957872164) (lf 134154513055892) (lf 134154513055892)) (node (lf 8658067521) (lf 909818389160312868) (lf 8658067521) (lf 8658067521))) (node (node (lf 6107144219) (lf 1135006073083625524) (lf 6107144219) (lf 6107144219)) (node (lf 136901614297269) (lf 1008906378532012072) (lf 136901614297269) (lf 136901614297269)) (node (lf 778319) (lf 107764958199876) (lf 778319) (lf 778319)) (node (lf 3162419) (lf 91266713354278) (lf 3162419) (lf 3162419)))) (node (node (node (lf 11208302727) (lf 3342691) (lf 891820485607211076) (lf 11208302727)) (node (lf 1335331) (lf 1117015865977405536) (lf 1335331) (lf 1335331)) (node (lf 13490495621) (lf 837769591349788726) (lf 13490495621) (lf 13490495621)) (node (lf 1990771) (lf 74773770502152) (lf 1990771) (lf 1990771))) (node (node (lf 1171471) (lf 89620398538776) (lf 1171471) (lf 1171471)) (node (lf 7315365901) (lf 783709901133512728) (lf 7315365901) (lf 7315365901)) (node (lf 12249124504285601103884) (lf 1117012562409111628) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16712106168) (lf 747678904554389524) (lf 16712106168) (lf 16712106168))) (node (node (lf 99516071190661) (lf 10939367464) (lf 99516071190661) (lf 99516071190661)) (node (lf 101167217918100) (lf 9297969746852769595420) (lf 101167217918100) (lf 101167217918100)) (node (lf 1794139) (lf 122610311200804) (lf 1794139) (lf 1794139)) (node (lf 3293449) (lf 97863514603556) (lf 3293449) (lf 3293449))) (node (node (lf 33537050976269) (lf 878307492936286266) (lf 33537050976269) (lf 33537050976269)) (node (lf 94905178124558541550600218) (lf 1135012667535654952) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 106994141370981130044981282) (lf 122609640243282) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375425) (lf 1098971775351881770) (lf 3375425) (lf 3375425)))) (node (node (node (lf 22541666230281) (lf 3449251) (lf 134153707094086) (lf 22541666230281)) (node (lf 56628540153895) (lf 810727101253877776) (lf 56628540153895) (lf 56628540153895)) (node (lf 127008023109831) (lf 9150449853951027707962) (lf 127008023109831) (lf 127008023109831)) (node (lf 9224480056519836713138) (lf 7453151215494289850380) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1187857) (lf 963877532842246168) (lf 1187857) (lf 1187857)) (node (lf 1466419) (lf 7084360455804573614104) (lf 1466419) (lf 1466419)) (node (lf 1695889) (lf 909832137216704520) (lf 1695889) (lf 1695889)) (node (lf 16846250171) (lf 801722101559345172) (lf 16846250171) (lf 16846250171))) (node (node (lf 12282175639) (lf 819750800632234030) (lf 12282175639) (lf 12282175639)) (node (lf 101717107859607) (lf 9150485866255372320796) (lf 101717107859607) (lf 101717107859607)) (node (lf 8191345281055680184474) (lf 14966669354) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3490073) (lf 990899676335603748) (lf 3490073) (lf 3490073))) (node (node (lf 8117288054694580748428) (lf 105564055633984) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 33539064504349) (lf 981902372551442472) (lf 33539064504349) (lf 33539064504349)) (node (lf 1876069) (lf 6124949611188743929864) (lf 1876069) (lf 1876069)) (node (lf 3293511) (lf 1098976173398392882) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 286725) (lf 3244363) (lf 134152364916786) (lf 286725)) (node (lf 270363) (lf 981890282822516800) (lf 270363) (lf 270363)) (node (lf 4362575925) (lf 1117012562409111592) (lf 4362575925) (lf 4362575925)) (node (lf 7852630117) (lf 7305541231908302716936) (lf 7852630117) (lf 7852630117))) (node (node (lf 79791760605864921497911300) (lf 3219847) (lf 990902975944425546) (lf 79791760605864921497911300)) (node (lf 100617059360903) (lf 981863889644093456) (lf 100617059360903) (lf 100617059360903)) (node (lf 8486466154191170060422) (lf 9150593969139103825978) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13724918087124272316468) (lf 882782497342259212) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1224996691971784712) (lf 1135014318682636312) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 63225878454323) (lf 7379517368183718068248) (lf 63225878454323) (lf 63225878454323)) (node (lf 123159128375440) (lf 990866691188293640) (lf 123159128375440) (lf 123159128375440)) (node (lf 68727329235005) (lf 828743699323617300) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14429642887) (lf 878307492130979886) (lf 14429642887) (lf 14429642887)) (node (lf 9076653869361651925142) (lf 1008892084881031196) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332555817037) (lf 12819300408) (lf 53332555817037) (lf 53332555817037)) (node (lf 3490077) (lf 108858631045156) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597587) (lf 3293523) (lf 120958627840056) (lf 1597587)) (node (lf 1564827) (lf 1135017068199903304) (lf 1564827) (lf 1564827)) (node (lf 1564855) (lf 7084387492795500675124) (lf 1564855) (lf 1564855)) (node (lf 135255433986214) (lf 891787497707962376) (lf 135255433986214) (lf 135255433986214))) (node (node (lf 5033385995) (lf 734170311808974864) (lf 5033385995) (lf 5033385995)) (node (lf 57728185999369) (lf 7379562399781945344016) (lf 57728185999369) (lf 57728185999369)) (node (lf 1663051) (lf 8265123235300205346880) (lf 1663051) (lf 1663051)) (node (lf 8121147495) (lf 7453313345080875483148) (lf 8121147495) (lf 8121147495))) (node (node (lf 10403094675) (lf 107212853313564) (lf 10403094675) (lf 10403094675)) (node (lf 33538930286643) (lf 9298059816646293913624) (lf 33538930286643) (lf 33538930286643)) (node (lf 14832787605) (lf 122605478903828) (lf 14832787605) (lf 14832787605)) (node (lf 1007727) (lf 120956211920916) (lf 1007727) (lf 1007727))) (node (node (lf 101715631349909) (lf 878304193998700596) (lf 101715631349909) (lf 101715631349909)) (node (lf 66524816023605) (lf 98961147199528) (lf 66524816023605) (lf 66524816023605)) (node (lf 14832853149) (lf 7248535612) (lf 14832853149) (lf 14832853149)) (node (lf 3375401) (lf 134148204068900) (lf 3375401) (lf 3375401)))) (node (node (node (lf 13221601413) (lf 3375457) (lf 111057922768956) (lf 13221601413)) (node (lf 10805813401) (lf 1117005968225271886) (lf 10805813401) (lf 10805813401)) (node (lf 1630403) (lf 1116991671688069172) (lf 1630403) (lf 1630403)) (node (lf 16846250155) (lf 765686707470549000) (lf 16846250155) (lf 16846250155))) (node (node (lf 42333143965709) (lf 89619861962768) (lf 42333143965709) (lf 42333143965709)) (node (lf 1053944578863022218) (lf 1008885487811264528) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 42336231399437) (lf 9150566955237920948296) (lf 42336231399437) (lf 42336231399437)) (node (lf 13872528070710259515496) (lf 891789699013197836) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10182836931262867980292) (lf 107214463729704) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 33538661720085) (lf 963856087935942684) (lf 33538661720085) (lf 33538661720085)) (node (lf 47834326425623) (lf 122608834625572) (lf 47834326425623) (lf 47834326425623)) (node (lf 3187075) (lf 828755793682972708) (lf 3187075) (lf 3187075))) (node (node (lf 10537361547) (lf 900827140072210486) (lf 10537361547) (lf 10537361547)) (node (lf 136902151184565) (lf 102259682132008) (lf 136902151184565) (lf 136902151184565)) (node (lf 1843297) (lf 14966898758) (lf 1843297) (lf 1843297)) (node (lf 3424565) (lf 134151559610406) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13355901063) (lf 3309933) (lf 120959433146436) (lf 13355901063)) (node (lf 1400995) (lf 684626310882066448) (lf 1400995) (lf 1400995)) (node (lf 47833655336967) (lf 8265006136212335362102) (lf 47833655336967) (lf 47833655336967)) (node (lf 8255332403) (lf 108860778528776) (lf 8255332403) (lf 8255332403))) (node (node (lf 5301723147) (lf 878300893584719896) (lf 5301723147) (lf 5301723147)) (node (lf 11142328850567594852366) (lf 83567984312344) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12322920488879339946054) (lf 8265123247394833252438) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 8255332411) (lf 909808493555646484) (lf 8255332411) (lf 8255332411))) (node (node (lf 12147925125) (lf 119857706909736) (lf 12147925125) (lf 12147925125)) (node (lf 134152768102548) (lf 7379535384781250838556) (lf 134152768102548) (lf 134152768102548)) (node (lf 104576584825608357357961242) (lf 14966161444) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3457297) (lf 101162317971492) (lf 3457297) (lf 3457297))) (node (node (lf 85837127663781805736280076) (lf 927848738104918074) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 138001260044443) (lf 1117002666804314152) (lf 138001260044443) (lf 138001260044443)) (node (lf 1876131) (lf 884831) (lf 1876131) (lf 1876131)) (node (lf 3522881) (lf 115460130095146) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1138821) (lf 3457357) (lf 101162318004280) (lf 1138821)) (node (lf 221207) (lf 1008911876090257472) (lf 221207) (lf 221207)) (node (lf 8389140541) (lf 1135043453861691432) (lf 8389140541) (lf 8389140541)) (node (lf 7852564517) (lf 630578721870413832) (lf 7852564517) (lf 7852564517))) (node (node (lf 110511187370117) (lf 3441021) (lf 134154512400466) (lf 110511187370117)) (node (lf 1035923583015338118) (lf 7084333429808762830864) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 40136939708425) (lf 7896107289032050409536) (lf 40136939708425) (lf 40136939708425)) (node (lf 139104664576181) (lf 76972793561100) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 9731940489) (lf 878297595318222876) (lf 9731940489) (lf 9731940489)) (node (lf 63225878437907) (lf 7379535382582227583000) (lf 63225878437907) (lf 63225878437907)) (node (lf 12470512453668972421186) (lf 122604942032908) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 114852675792889672121417788) (lf 882786895388966932) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 18143619751945) (lf 963877534318641198) (lf 18143619751945) (lf 18143619751945)) (node (lf 35737953558581) (lf 8265105201110486532124) (lf 35737953558581) (lf 35737953558581)) (node (lf 51133398229021) (lf 107764957872188) (lf 51133398229021) (lf 51133398229021)) (node (lf 3473695) (lf 990902974870536228) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2483101701) (lf 3473751) (lf 909834881834975292) (lf 2483101701)) (node (lf 1826967) (lf 119852807847971) (lf 1826967) (lf 1826967)) (node (lf 11806492703664705601592) (lf 7379562419573154644020) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 66527500738601) (lf 74773770305544) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 11476770955) (lf 89619861667856) (lf 11476770955) (lf 11476770955)) (node (lf 10920940896786378424328) (lf 8043645186436697161744) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 50032947060747) (lf 927851479636213832) (lf 50032947060747) (lf 50032947060747)) (node (lf 16712130803) (lf 909804095509331980) (lf 16712130803) (lf 16712130803))) (node (node (lf 14161207443) (lf 981891931620196380) (lf 14161207443) (lf 14161207443)) (node (lf 33538661834789) (lf 1008889885857775640) (lf 33538661834789) (lf 33538661834789)) (node (lf 16443482309) (lf 990873288258060308) (lf 16443482309) (lf 16443482309)) (node (lf 2056415) (lf 81371109064724) (lf 2056415) (lf 2056415))) (node (node (lf 720660063086346376) (lf 927848737702264884) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 35737953443865) (lf 1008905279020367912) (lf 35737953443865) (lf 35737953443865)) (node (lf 139103322218653) (lf 909834883244310596) (lf 139103322218653) (lf 139103322218653)) (node (lf 3522857) (lf 801731997163995174) (lf 3522857) (lf 3522857)))) (node (node (node (lf 2617319431) (lf 3490145) (lf 884796) (lf 2617319431)) (node (lf 10805780625) (lf 981902379597906006) (lf 10805780625) (lf 10805780625)) (node (lf 55530505183301) (lf 8265123228703135580212) (lf 55530505183301) (lf 55530505183301)) (node (lf 8389501035) (lf 801715507442368520) (lf 8389501035) (lf 8389501035))) (node (node (lf 86321394720907) (lf 1008895936393117712) (lf 86321394720907) (lf 86321394720907)) (node (lf 7315218469) (lf 9298140877041540218896) (lf 7315218469) (lf 7315218469)) (node (lf 59929625468997) (lf 9298276015816687157320) (lf 59929625468997) (lf 59929625468997)) (node (lf 13872528070710259417144) (lf 115458116829196) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10268876947) (lf 107214866432040) (lf 10268876947) (lf 10268876947)) (node (lf 93091568025198314593337364) (lf 1134992876326158364) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 118211661586583) (lf 115455096930340) (lf 118211661586583) (lf 118211661586583)) (node (lf 3293443) (lf 990885382684229668) (lf 3293443) (lf 3293443))) (node (node (lf 14698111123) (lf 981891933365026870) (lf 14698111123) (lf 14698111123)) (node (lf 1116998273120780468) (lf 900825483422728232) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 12987084341976450695200) (lf 14966931530) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3211577) (lf 828755793951522858) (lf 3211577) (lf 3211577)))) (node (node (node (lf 13745036271623) (lf 3277173) (lf 990899677409542212) (lf 13745036271623)) (node (lf 6778331173) (lf 684626313297985552) (lf 6778331173) (lf 6778331173)) (node (lf 98530627489893313900199942) (lf 1116992771199696950) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16443662547) (lf 115457848393736) (lf 16443662547) (lf 16443662547))) (node (node (lf 13892722831) (lf 878304192119652376) (lf 13892722831) (lf 13892722831)) (node (lf 11745419407) (lf 1008889885857480728) (lf 11745419407) (lf 11745419407)) (node (lf 13893198023) (lf 630578720997998600) (lf 13893198023) (lf 13893198023)) (node (lf 16980599027) (lf 1098959680723779604) (lf 16980599027) (lf 16980599027))) (node (node (lf 3691192343) (lf 123158389325864) (lf 3691192343) (lf 3691192343)) (node (lf 93694038668630720082395158) (lf 864776895462899740) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 121510733439131) (lf 105014501015590) (lf 121510733439131) (lf 121510733439131)) (node (lf 3277077) (lf 120952453562404) (lf 3277077) (lf 3277077))) (node (node (lf 121506572230805) (lf 1116994973108994106) (lf 121506572230805) (lf 121506572230805)) (node (lf 1126004372998013082) (lf 119852807847976) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1990891) (lf 122610311331932) (lf 1990891) (lf 1990891)) (node (lf 3227973) (lf 990885383758381098) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1138823) (lf 3440975) (lf 882806689014251576) (lf 1138823)) (node (lf 86441664369572614215221262) (lf 1135014321366990912) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 68723570810909) (lf 9150449847353957941294) (lf 68723570810909) (lf 68723570810909)) (node (lf 1892455) (lf 666607518889443336) (lf 1892455) (lf 1892455))) (node (node (lf 900799099506311300) (lf 3383707) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 22542605918217) (lf 9150395787665754980368) (lf 22542605918217) (lf 22542605918217)) (node (lf 1477220814650114056) (lf 9298059838636526469184) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 136905641205941) (lf 747674510937079820) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1319057) (lf 878301993364799516) (lf 1319057) (lf 1319057)) (node (lf 102816619602099) (lf 864774696439644184) (lf 102816619602099) (lf 102816619602099)) (node (lf 14698602707) (lf 1004418175020449804) (lf 14698602707) (lf 14698602707)) (node (lf 16980590836) (lf 1098959680723976212) (lf 16980590836) (lf 16980590836))) (node (node (lf 10330428900450345598996) (lf 1008913530592428078) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 35737953558569) (lf 810743593928343592) (lf 35737953558569) (lf 35737953558569)) (node (lf 68725987057693) (lf 108858027065404) (lf 68725987057693) (lf 68725987057693)) (node (lf 3195173) (lf 14764703780) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630618117) (lf 3440987) (lf 107759387836476) (lf 4630618117)) (node (lf 4362346525) (lf 123151745384515) (lf 4362346525) (lf 4362346525)) (node (lf 12953526433) (lf 9298023803242437673012) (lf 12953526433) (lf 12953526433)) (node (lf 13282196222757233557544) (lf 6567788562548890320904) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 11476885643) (lf 810737552788455440) (lf 11476885643) (lf 11476885643)) (node (lf 7181033515) (lf 900799095412162576) (lf 7181033515) (lf 7181033515)) (node (lf 129207314800843) (lf 1117002666804346952) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577880279) (lf 7305793435686459179020) (lf 16577880279) (lf 16577880279))) (node (node (lf 7748434236364146507923) (lf 1116999920441557020) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64324987412517) (lf 9150593950447406153752) (lf 64324987412517) (lf 64324987412517)) (node (lf 134155184259268) (lf 105015306240036) (lf 134155184259268) (lf 134155184259268)) (node (lf 137455464071358) (lf 91263491948580) (lf 137455464071358) (lf 137455464071358))) (node (node (lf 828750302635262088) (lf 981891933230809140) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 94298575369917379513745432) (lf 900819985864507432) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 794719) (lf 14966882372) (lf 794719) (lf 794719)) (node (lf 3440943) (lf 891803990382575654) (lf 3440943) (lf 3440943)))) (node (node (node (lf 4765048839) (lf 3195235) (lf 134148204101692) (lf 4765048839)) (node (lf 15100813457) (lf 1008926176385433690) (lf 15100813457) (lf 15100813457)) (node (lf 11953940559313576148996) (lf 9298167918430513791028) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7449960527) (lf 945830694041911304) (lf 7449960527) (lf 7449960527))) (node (node (lf 85771571798154) (lf 1135014318145765392) (lf 85771571798154) (lf 85771571798154)) (node (lf 4093943821) (lf 7084252369413516525592) (lf 4093943821) (lf 4093943821)) (node (lf 12249124504285601153092) (lf 1008923970718318668) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 136905708437688) (lf 990868890815528972) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 86321931657349) (lf 109962102112296) (lf 86321931657349) (lf 86321931657349)) (node (lf 134702591025331) (lf 7379508363183486566428) (lf 134702591025331) (lf 134702591025331)) (node (lf 1108007568553951382) (lf 1826852) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3178761) (lf 891810587452260388) (lf 3178761) (lf 3178761))) (node (node (lf 8043618171440365453450) (lf 1135007172595253302) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1531963) (lf 981890277923356712) (lf 1531963) (lf 1531963)) (node (lf 942181) (lf 14093639762) (lf 942181) (lf 942181)) (node (lf 3506491) (lf 990885382684377130) (lf 3506491) (lf 3506491)))) (node (node (node (lf 40133315338245) (lf 3375481) (lf 9002920943954426413126) (lf 40133315338245)) (node (lf 1368103) (lf 7084252365015470014480) (lf 1368103) (lf 1368103)) (node (lf 127008023060679) (lf 7379562422871689527354) (lf 127008023060679) (lf 127008023060679)) (node (lf 16846315731) (lf 990866691792273416) (lf 16846315731) (lf 16846315731))) (node (node (lf 13892706439) (lf 107212584878104) (lf 13892706439) (lf 13892706439)) (node (lf 1433745) (lf 7379481339386699038744) (lf 1433745) (lf 1433745)) (node (lf 15101190345) (lf 882810539452432392) (lf 15101190345) (lf 15101190345)) (node (lf 16846315739) (lf 93468420816916) (lf 16846315739) (lf 16846315739))) (node (node (lf 5838921751) (lf 138551552344104) (lf 5838921751) (lf 5838921751)) (node (lf 101717107957927) (lf 7600959364060951412764) (lf 101717107957927) (lf 101717107957927)) (node (lf 120410684874907) (lf 860285396771553322) (lf 120410684874907) (lf 120410684874907)) (node (lf 3408153) (lf 891820483057057828) (lf 3408153) (lf 3408153))) (node (node (lf 121506840682637) (lf 900825483422728227) (lf 121506840682637) (lf 121506840682637)) (node (lf 35738222026781) (lf 981897974504865832) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990819) (lf 134148204101727) (lf 1990819) (lf 1990819)) (node (lf 3162439) (lf 882803388063383602) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1204363) (lf 3162451) (lf 111063023042616) (lf 1204363)) (node (lf 1564833) (lf 963880284506996808) (lf 1564833) (lf 1564833)) (node (lf 516151) (lf 8265042160611307880494) (lf 516151) (lf 516151)) (node (lf 6912794663) (lf 801715503818375176) (lf 6912794663) (lf 6912794663))) (node (node (lf 1006739467) (lf 107212584542232) (lf 1006739467) (lf 1006739467)) (node (lf 57727112241161) (lf 7084387473004291375120) (lf 57727112241161) (lf 57727112241161)) (node (lf 110514274869385) (lf 1116998268757835840) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443547829) (lf 8117333081340843999244) (lf 16443547829) (lf 16443547829))) (node (node (lf 5570207763) (lf 878307490923020316) (lf 5570207763) (lf 5570207763)) (node (lf 8929043885775664726162) (lf 7600959361861928157208) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14698569875) (lf 990868890211549196) (lf 14698569875) (lf 14698569875)) (node (lf 1056891) (lf 7453376399873705295892) (lf 1056891) (lf 1056891))) (node (node (lf 84122774184073) (lf 1135014320159031342) (lf 84122774184073) (lf 84122774184073)) (node (lf 66524279136297) (lf 819754091852234792) (lf 66524279136297) (lf 66524279136297)) (node (lf 15101305051) (lf 1826876) (lf 15101305051) (lf 15101305051)) (node (lf 3162407) (lf 120953259130916) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9463472261) (lf 3178845) (lf 1098987168514752572) (lf 9463472261)) (node (lf 6509830169) (lf 963883583041880142) (lf 6509830169) (lf 6509830169)) (node (lf 581699) (lf 9150485879449511854132) (lf 581699) (lf 581699)) (node (lf 7449960523) (lf 91268592222216) (lf 7449960523) (lf 7449960523))) (node (node (lf 1140957195) (lf 864780748316999696) (lf 1140957195) (lf 1140957195)) (node (lf 129204361715851) (lf 8265042144118633463824) (lf 129204361715851) (lf 129204361715851)) (node (lf 1053962173196812426) (lf 8265069196502723313736) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16577650871) (lf 882782499758440460) (lf 16577650871) (lf 16577650871))) (node (node (lf 29139004497941) (lf 107214061027368) (lf 29139004497941) (lf 29139004497941)) (node (lf 64325524332597) (lf 864776894657396764) (lf 64325524332597) (lf 64325524332597)) (node (lf 1098999269451923604) (lf 107758515421220) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 8658034785) (lf 11140382756) (lf 8658034785) (lf 8658034785))) (node (node (lf 3959644171) (lf 1135014320561684532) (lf 3959644171) (lf 3959644171)) (node (lf 106115288719513) (lf 1116992771199516712) (lf 106115288719513) (lf 106115288719513)) (node (lf 1843423) (lf 107759388057668) (lf 1843423) (lf 1843423)) (node (lf 3277107) (lf 1098969576328626214) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13355786375) (lf 3178857) (lf 111063828348996) (lf 13355786375)) (node (lf 303139) (lf 1135030262339436640) (lf 303139) (lf 303139)) (node (lf 1026930679425286276) (lf 8264979114614571089974) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7852679251) (lf 74774038937608) (lf 7852679251) (lf 7852679251))) (node (node (lf 1140973579) (lf 107212584583192) (lf 1140973579) (lf 1140973579)) (node (lf 1351139265865875468) (lf 810731499300388888) (lf 1351139265865875468) (lf 1351139265865875468)) (node (lf 1695823) (lf 1135026961187029068) (lf 1695823) (lf 1695823)) (node (lf 2056315) (lf 801722100888141844) (lf 2056315) (lf 2056315))) (node (node (lf 10268876933) (lf 13086851112) (lf 10268876933) (lf 10268876933)) (node (lf 134152768102578) (lf 7084369465202851627036) (lf 134152768102578) (lf 134152768102578)) (node (lf 51133398278219) (lf 12818645028) (lf 51133398278219) (lf 51133398278219)) (node (lf 3326217) (lf 1098976173398310948) (lf 3326217) (lf 3326217))) (node (node (lf 51131384569877) (lf 900827140340645946) (lf 51131384569877) (lf 51131384569877)) (node (lf 94905178124557991190806554) (lf 109956263641128) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1892581) (lf 14764728412) (lf 1892581) (lf 1892581)) (node (lf 3408193) (lf 107763548586026) (lf 3408193) (lf 3408193)))) (node (node (node (lf 40133852274697) (lf 3473785) (lf 108858899759174) (lf 40133852274697)) (node (lf 30239724199943) (lf 819734300642836496) (lf 30239724199943) (lf 30239724199943)) (node (lf 118211393151111) (lf 9298023806540972556346) (lf 118211393151111) (lf 118211393151111)) (node (lf 2007157) (lf 81373255860236) (lf 2007157) (lf 2007157))) (node (node (lf 10035172900632860393480) (lf 981891931351760920) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 32439284441139) (lf 7379508360984463310872) (lf 32439284441139) (lf 32439284441139)) (node (lf 1843401) (lf 945860934235734024) (lf 1843401) (lf 1843401)) (node (lf 16846119099) (lf 7305712375291212873748) (lf 16846119099) (lf 16846119099))) (node (node (lf 14429659287) (lf 878301994572759086) (lf 14429659287) (lf 14429659287)) (node (lf 135802102669479) (lf 9298059818845317169180) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956933029675162) (lf 122607492366386) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3375389) (lf 107759119400996) (lf 3375389) (lf 3375389))) (node (node (lf 990879889489084564) (lf 107215269232704) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 68723570860085) (lf 1008923970718318632) (lf 68723570860085) (lf 68723570860085)) (node (lf 7315726437) (lf 6272523563778688778248) (lf 7315726437) (lf 7315726437)) (node (lf 3342663) (lf 107764085456946) (lf 3342663) (lf 3342663)))))))
set_option maxRecDepth 524288 in
private def p26946 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe2621383888717109c1c543f1884a0fc21f5c42507d50fa621283e885230994148428d84ca0a32149c26505250b1e13382c6863709a418d431f84d20c7a290c44b0a410a2e132828a890f111c243455b8b86156a2acc5c30ab1155e2e185568707109c1c14387884e0e1a191c26906450c76134831c864309a419042c984ce0b22244c4470911121622384848903111c2404483888e120a25ec449097912fe22484be8aa7170c2a945558b86155221cc4230871174e2df85d28b0717042c1457f8b8215fa2bec5c10af916062e08580a033112480c517b888e46028a9c3c322f544d613391348bf317e48a950c18b864302102c2690409433621390cca337065c8ccc84b0ef321f43bc50a3846a0314851821103c1465e0ad81aea32b00ec22b5193a252115a8c8c5eb0d411ef63de888510da1a1a3d4c87d0f5145860bf9161035d20c642888308f9721f43e5518f839207ea8c6c68708ae1fcc438518b823a45328c4c2ed01660b128c3c77110e1461631186d6a307017403484a4a30301a43128488a2ff09a437a86ef064503d607a80f10051115e21e8456a2fb17b400e828ea2f7109c35a817d070d45e62db87430b9945de2d585d2a2c705fc8b15175846e0fdc8b9c1bb03c91e263f48788a2e309148ad516f8dea0faa8b6c2bd07d517462db85d0a2d7109c0be8382a2d3212c43dc87d10f52c16582916915c60e6c570516987660e845da4b05876a0e7c1d88b0492a745a446f83b312a545a61da83b111e1459e3968714a29b10f401d81452252115a585d14d1615459622584450a79458e2e186bb08ee15628b0c5c3214e452435d8558a2bf2c9403e8ac0a2bb25cc50983af1205456e2db87430b9a456687e8432a2af112432485faa2ab011404e51538bda0074148514f8b7e453a1f6c42507d9454610c82230359453e12985d2a29b45341d78399177d45365ed839d18d12c2e5858af1072e2c628a5c015003a024a8a4c05d0521451e31187368623098c1885145848e06b28a1c6f507d9450604488630ebb21143ae513f849e06d289ec42304a210e289dc0e305d10fbe21283eea273109437a83eea26f072410051358c9202ec16350798e721a143864ed9956e03145ba4ecb9d9641a4248905a9d97124c24790789d833aa40c88e7e9d733ae47608ebd098a3b62760ceb91d96130c76051338926180c22b4ecb89923ae67668ecb099e3ae2898c72d0db544be0bf8556a0df132c263906ea25b086411181ae88b3182422c47f3908a1fca895c219044606d23b8c8450ee144a63fa87738fb61dca893c5e90bd61c02853c625214d4496398872d05120e2c11582f2a247108c12c8438a0e71cf42184f83910a1ef20dbc1b70c1e182c83941b79f02181c7c141b38366086c0db5121826a14821b9c41f06e502160188455010a447e3ac87eca1f7106c87d511d8062115288dc44700c603e42445119816212ea88bc1cb038e12ea88ac7dd0f67225c3d951138b6e173c0f191119092443e4468780a21b05fc0da40db8de21bbc2fd40d781ae003c06d428f84ca0a3a885c0b10979429e13290a6a213084408251078de616a438d5105837a15a2881c0b1097d440637b851d0afd43fe2db824521f6173c87ec7e5109f214442750fb848a10d287cc17d04a20efc0da50f78dda070c1ed50f5884a1bf439b50f38b7e16b42e950f18b82109437f8736a1df012422f50ed8d221c62102c67b026a0c7a101c20304320812875c339023a051a874c3af073a318a873c60504e9439630f805708e5438e04387970eb3221c3ac50e1807e044406950df8226035286ec6f50e6d436e41588970ee943663a387eaa1a300fc86850d7887a116286ac2470361434e06881ed03e608c2868c10f01a93c2678483472015433e7b1902b05b2402a866c6bf03120e1a865c115012d431e05690c6900b201444287eaa1930b6c75450c7802e003c0558111012a43160d2819f0461430e08f8146a1831afc0c48556a17f110c32f811f0a291e663cc876f90d21dba85ec04708bd42ee36790b98efa2144440409d815e034204dc09d001a026a42fc44910bd218643081a702d121860928231034205a242fc649017612f2003c007000a2182093c0af05d60b12092c127024a08c23cfc85f0f3d13d62e284f4a16f0b4c7a7509f84d20d6484f48618cc20c423d2c17d077606b23aac7550f491ff642287fc8fef221440247478e8e1fda42fc88510bd203e435880e904b05fc118474d8e9a2092404c61b08e11d2e3a588608f7f1d343df47f98e961fe23d0c8870f411d463a88808a16b22143cf50b382121d9e426818790d61d9a0c1c183030e00a2858c185030200a2857c17b02f200a2856c6f3039615fa855c0e3020d42a632980c909b5429e03482908867106c21950a586aa04a418f50a3818a03fa850d0a1074e0e3c1d18bbea1434284634839117b542861ca83ab1769427e0948671063d408610d8223040140660e381cb097d404e80c902109a6404a80cc4cd098e406284ec449088a426e84d904709a640ba84dc4cd098e40da7fac21d044a08027f9c48d0926399a7afcf5f1fe6426c7ba83291ff93d7e7fa833f064e0cec7af509b865a0d0c7aa4ff39fe63fd67fa833306923d4a7facf69065e3fd27f9cf611fe60cdc8085099874a0e9c4814453887a114a84bc2450861) (q (ReplayFast.packedGroup 6 0x164c2c38c59220e3142924c24702b644b40fd5247838a054c0ff524588c212d2921c72d0e35490639e840f02ad48fe40984ea8d6f1adc39b523d895248ee32d84ea8ceb19d439b52398cb60b9a919c74b0f2d406680c84f4a3d7145c2bf872d0aad313654b8b5b046a311c063923309fe13ec61f8c4b01ca04140c387e3189a304417a8c351762479420691eb18b1313611a80c701ca04143b088130f66196c44282e7184b12d42758463095231346128c50a46f1bcc2d0871a984b2ec413c82b3184a30ac35f90f0a46b06ec1fb81e6a3cb10448f251a7a34e0412919ca9716b6311c063823518aa16549198c3522b710348ad5233846a108c17a8c111762038c0828761030e1ecc426922d0b9a316439182e7110a0ac415982791856309437a913907d60864114843906f61cda918c801093148be0718104a45b165c915c73b0b9948a60dd86e307b920962e18824a44f10cc912c70f244721743ef522189d6129c2548c510de6478a0abc241019247da0a5c157029600a290fc2b307b9487641684eca43701fc0835219848601fc90bc5d12332066a90ac79d0fe9484e03f810924231d9c2e8520f8f661d82906c6ed095215a2905c431241346ac0cd5207a1620e22902c0eb0969480e11b859722b5480637f8582a3ff118c8fec6ad02ee13b28fdc17d070d47e602280d2a3ef10cc8e78104a3eb039408047898f12224a8f9ce9d05b63faa8f8c1e70f0b1e1408251ef843a08ac0d751ed82fa0e228bbc73b0b26194c8bb85cca3d716fc28284ff09f6311c54b8c3f1896020412080e5020e1d840c388130fc610b421983970e46309427584b5084e12a42318c51189a1bcc35f8736a3d3473c21951e782e2066a8f2c73d0865478e0e58580a3c3020408351df8c4a121a8eec1bd0b22476e3708568a3b3091c0ad81fca3af08448eac2cd07b9474e0ea86ff0b01474612c8898a39f1da43f251cd820a039427c8c4aa39709143a1843323931f948e3c84f0ba147162d7824ca3871d0c21951c1836605f41e751bf81ca13aa8dec0e522c146ee0c38106a37302c406c51b783ce46d688885cca3671bcc2c051b188c612d28d7c0570b9e1faa12bc2570ba546b612b8898849b09342e951ab8efa1f928d4d11d012d469e4098760a34b045404d51a38cb60ba28d0c8130969467e0848785830e1e128cec74d0fe1465e370854aa31b08ac0da51778e1e45b642e8848a2c31d9c083515d909e173289dc855108d44ce3a78846a167090c06490b30b99447602c805b0461444e3a4878ca21344240f34859842e2162882c017012543fe306918ca1d7091c8cb50e78dc221aa869c0e5020d425e1ee87d910a541ce15883dca0df04d433d832096171c34303870e960b0114869495384ca458244ec2392225021621e80849137106c87f48998b7e45da44bc42922d92256266906e911b00c4899488b8de21cda443c95322b92216210913a90fb2c145854875883641ca22cc43d08b121be21e911c90d716e48824809887e2022434c25f21cd214601d90ea908b1ac436a412784ce049a21ac41b08690b9e21082e690770904855446d887e11b2239c43f08e50dd620f8374850b0984142428384c20a0a174c42105d10b9621082e486e3107c1b8436f883e0dba13ac25f04e90c5613183148627098c18947e98836425a218c41b086110be20d842e885b106c2164455887a1152289c4430a2511be21f846e88e310fc238450f8886143a288c4430a2115962dc85648ad316e42b444eb8b7a13aa3c0c7e90f011f9e3f487e68fb31fa43ec47bb8fd21eea3d7c7e90f5d085e42882168f0f21443c3481190a2204240dc8511035200e428883a8ed321443b447db90a2200a3bec8510ef9002e3ed800a8f3b1f6c3ce475f8fb61d7a3e1c7db0f851d264228748904f2114413481990d620623d5c86b0f551f1e43e87c6905b21f4416480190fa200242ec88d111520d64468834901b223440647d3911a1f4a3e2c88d0f891ec644687b090ab225c42a474f912e1d3a419c897106520ae44b882a9027225c40947d1912e1f423e4c8970f91216e434886e908721a4421484190ea2102403c875100d1f3e44387ce8f2322143c845cf910a173a40fc885103d1cae44c872a90b32274395485791361caa42ac8950e55177642c85dc8f27215c2ee479190aa17723c7c85d0bb91e3642d85dc842f1e4410b478b8f1e085a3c0c793042d1d4e3c682168e9f1e2c10b400b8ea6002a3a4c74f00151d163a4800a8b9f1d140054567847216dc2e78849111a1e040dd81e511161b8c3868847112e1f4419c83da87bf10741ef43db883a0f6a1eec41d07b9152e2dc85668a9316ec2a444ed8b76152a274c5bd09d1139e2de84e6896b16f42764441888212d2259c4410965145622185148b9b16dc2e645c98b6e17222e5c5b70b9546261339188a2f309148bc516f884a45ba8a4c265229144be2e1912ea2af099c8ab5143884a450a8c0c3c5227943ee3a190faa22f112488b511988924462890c67b2241440e2249102a1e7093487950f7883a43da885c4492215439621f90e4a1df111487750bd888a42f2880c5c1220142b62d490ac85e710a417942c184ce0b02162c26705890b0e13382c288bf111422f457b8b8215ea260c449098112ee22484ba8973112425c50a584d242921c2c4270709) (ReplayFast.packedGroup 6 0x98c21e8425084e10a467a92d919e20144018828b051a005c2f482c91a6a18f4186878d1a921ff426f84bc99eb198421284270852342c152828b051a4b643c980170bd218f41648cf49a0b34846824b5b807a2d6a690c425084e10a4690828a9a1700f42468b5b96b609d2187c425084e10a41878d051a16348600c83230bd60a32685c42708520a2a682c427085234dc67fcd85051633fc2f484250852005c16482cf1aed33fe213842905193176212842708520c7418d85eb00320a4a187c30f1013357c6f892ed05b6348226fc4df08e10c3e1878c5d10124b6467b4809901233f696c8d0a90131cc467d9313101218f46a648098e6233ec3c98669101133ee96c8cfc901300f4982842708520a2c14692d91012005c2f48cfb19fe1d1c25f848d0fd615ac22a84cf1a091e4e398843d1ab2098c3c987f910134c14213842905160a3496c804d002e17a467d8cfd097a123426f88088e63129c3984d59a60a109c21486170c360a4c02e8cfa8e631cc42128427085235642f4864b0526005c1604d59884a10a416782c31a9b4b6467a4c5d861e4b64678430f84c64c14212842708523654152828b051a34f46a18d691aca013400b85e90c2e10f40188493059234d431e830d1a9212f426f88090e8e1fe43f5879310de19a46ac8d4c861b18f421e8263084a109c26280a908aa1fac3c885cf061e0c3462e4d95a60a36cc6d68d431b9200f424993151b86131422a87f50f3a21a41978d94a62b4c1498982cf1af1356626785251ab136ce98a8db2a61f186c248930ea62b186c248843f111a4c3e98787eca627109421493118c9202ec164530f8e9618ca986c02f066e21a2984d2330c654c1e2f484bca38f471c3e64d879a66109c39a842325b24c2498386db10fa361a985c74d0ff54c2639a822d043e109c21181b5035e14d40b086d5079d226e3a1858711354c1e213873508460f4c1e686990da91e6608e83350f314c1621384290c4a01a414953038bd2005c1495301812a4bfe00b80d2a5fb30940f2446d8c3611b297dc56b22054be602f8486a5ef02a43218440a5eb184c979c0430946117a6b7c115012934ce6998d6ea5e304d433d83229aeb010c22f4d339a660b646ba52ef884a10a497252ed8852108c08982faa5d7198408e92eb06221f047c1877110da05141d98686a5d70e6c1cc8145230e1a1a974c67106394b9e5aa8b5307f22d72972c0af05811e660a2879910d111ce248861b00a211ca971c039028a1e6413a52e1a5b60f3a96fc76725794b7696e8397073a2bf296ecadf07322e8a96dc7350da94b66213842900ba0a2a96bc40b10e947de12091f68ceb19e433a52d58dc61c3a969c61321794b4635486c6a47703ac91d52cf8e9a1772417c17f035d2066072882f1056206442384b50e464af2966c23f2597065c3bc884b0ba14b260ea86ff0afd4b1e34886d8a4c31cec93051cfa39e10d2962c1bb0dc60f6a961c6bd07154b063a192bca57f090c60852bd8486174295dc6ad02ee0dd295cc419056648a295bc59703cd4ad60b886a90a914ace3e587d4a5630bf4957c67f06c94ab63088456a16342c40148319070d4aae11c81bd0b1646da94fc3a1253d4aa61d0816f0d560dd2953c6a92542220442788310ba208242a452a58312156a951c23f03354a8635486caa53f05bc94b5087838a07ea830ceb9112a41842699086a53b04cc0978230a537147c2d95299a1063b54263906a9727164c2ca858717254a5e39f9217847e485a94ac3c503594a4e11e840b0e7a0e9421852918e7a1b842c69226a51f10940e48230a51b07241f7528b80fe2ec292dc17724b54a263e987dea22b445417351c3848a470a943c1c92285442611a87690f0e4422916d22d250b1d9c082528382ee1ab410b87cd06e54a060a7815f00511e2e3c58104a4ff090c908d211020d49f601f80d0a4f7145c2ab519fa33e0782899c5b702e244cc2e85279809e0a1293bc07f033549d610783dca4e704fc11981e4a4e308e4916526f8dc21c3a936c77d0f9949ae0208094a4d32064426526785fe43da932c1890ab1498e0bf8558a4c317348b6870ca4bf112c224857ca4bb07240ff525b8d5a0dca92cc01902d1495e3a9819aa43b487440b52558f12079a3a9c7790ea5159e2cb8566a4a7145c8605251a41210d2927c041223a00a2910d11d012547368b685cca2bb1884243515b8a1214f289cce5f1f7a0a5c7b94c59a21e079a62ac17d0361314606e874e989b1d9c9174c4b906a2122623c8030ad130d62198c2b83ce30963c387e4982303940824b5ba42a115a54bca970a0a315417b82f9186a091454b850518aa311c6128b5b189a103c62c83f51856072489c82b10e8613f46258c110cb603ac17387b918a24572626ca970a0a472c62a4c3f838a071c0144c258b2a456a5d8c16f03352a5e54b8c4d239a13fc27d8c47187e312c0729221048230d46128bb10ec202040648102a44303942d680c9020a1d844098c25186a490462c871b24421bd43918c2b07ea055a612c8130f660bd4608865b24723094174524d839608023c5c1870f15205641a8814a39b313454b8c550486311c0648c51249a304417a8c3517621d0c2e690b3109a02040c391cd187d493612180e3020a1d840c387b3109a1734391873b05ce316415882b31856492e0e4913898a3))) (q (q (ReplayFast.packedGroup 6 0x1676261855f230e16744208822971b2e3426784c520852e3681984c9205d28be12c85d290cf02e42b984be90b302bc16348378b1a1b8493792911122081c6234827849610e2405c6990db91e3611c81e48ea308e40f34655846e48d2320c73f2541176e3f390fa89c7198418844e1891a4652053c0a726863472260c8591afa0b546f444558b86170489444418b7e170c2e08b83171a161c5c7418f8b122cca053c0a70c0a355a053c455233619546e785291bb2110421f861b014e1994320878d04be355a053c4550a6a34a4309919b0a5e37842948dd9088235cc30d8de910ce19546e7855f087e170426084c9145e1e3433486551b9e132408f855f19da10fc11785bf0b8608842da85c10b8a335466d8cd1031e11ac979880b035e340c596802d09c2029c005444188aa14a46ec85351a52047c2978de10caa373c2af86131ae6466c4138751106e461c28885db1bd2063e6c186551b9e157c676822f044216d42e084c9266e110427180a725e606bc6818b2d031e06449418d8b06ee31b241bc11f1af111568cd843f0c3617042e28db71b26180c41b93431a5214b49ac8d1d1aae37a46ec8d8304be00f433484c10f221fac22a84c52232373a260c6390c7613046e7535d903e144a9acc8371a52466c6db93431b2635cc84f83770c0634746ab8de91b16195401e82a31b9e131422a87f50f3a09d419d8d9ea6ab0d5c18f4837906e364c301919b1b6e4d546c1811d26b245329aac8371b26466c6db8603265237646ab811f26aa4532894c5950b1633526fac3bf036133fe2e185c10cdf19bc290483799fe35cc0c68d57106e37d468e4cffa33611842528d9319fe466a6c9cd411b820b646c94147a252051a41bc03f106d4d6e39f92aaa6b30cd41988d3a906f017441b53578d221b529aac3471b3d4c6608a93189c3f3e0c1318791062618e470f5353807e043c04b5351854a09d29a7c01701b11d5e85a8756a69b02bc1624d318ebe1ffa694cd291a6113062e085c501621302694cd291a4d4d2e05790de9a530b646944db7891a36da688cd1110b234528d5c3a5032e46ac2184ddd9baa157c6ee409d822602726c2c1230cd2361230dc61d0c36466a9a4c01f02d14d1e0d4816890df124c43753458c3a013c14f8282a68737d46ab53418352024a6bfc349066e35fa99fc6430f214cf608a8506a67709143a1843521fa45e299ccb890b16338293fcb7d0b16332a914c0e524fd33fe6818cff054a355a67fc051091a180c2df85c50a0e03f467f519b8b8617146b9917b1b8d461e2af8d94a18719c40948359064137d616b8d9e8cab17042e2911889c308fc32a84e0907b21ec42b48378222024a32ac73b0ca91f6632f91872185199e8b486ce80ab01542e740538cc21dcc306843d0672214408e86890d0e08cc0de866706260c442c8854b080a05bc41b883d0f961f643c092a900a648a26d2c171047e1cec8cd85cc9ac736946b14003898a18ec411874d100e1fc4220800308b136966fa82d91b494cde31d84c90abe12ca99acc4516b2162c6215333898e435a998c5c30b82171425d84b9003e4cbe2f78520a65b14cc38b48598b82171405d864909811516338832089c3151c2a284e309c22162995c4b50e461732994c5c30b824482993c58b16594c96397871aa6471cbc990c69d0e314c7e0a29187a30e1a2298ec22104524c6e0b281fea47303ac91c4cd98b86170466a858919b14c662df85c50a0d4456075865b22294c5e0fc80d6a447488c3865315892612446db8dc70906120400685df08bd4c4e08a8092a243112c890530f80be120a986c73b0e254c2e35481710e820ecc21a87e10ef220b443d819b09da124436743ef8dfe07541f740078c1a21b44388f830fe6001c22b52278e7a1b8491346678cce1b8c18953058d9645a42e651df80d2477a70fc3d7058d384e1668e4a9c23384c19b83391c21384e709834d1c3d1f0641387c0a6074c2c287457b8de615ea980c649097d4bb617582c4a5bb186c248805108e149e637a87168f43187493c47458f421d1296cc377063d4a9641487730289485635f92a49be317842ef84ef090a005c25e4d09861a109c2118299052e0f340d48d089b93467486b4dc39b0e1b2a6ddcf830f2936ce15d82b904f7098413d827d222530d611b8c349b5b044c06b4d95824619a428a4d878fce220a6c2c3130f861e3a051c7410869014e13080a300a6002a6bcc55f0a2935de008801f01a935a600b80d49acb00fc9804d598022007c0694d4d8b76144a6a4c6c50d0d350e008801f1a6f044c0694d358f961d92699c4910c79348630d86329a1709d490a84549a0b17bc1644cff8062115c88f808699fb06348a64cfb8ffa1e3267bc425084e10a467ac2c326060b0262ec75d0c790c366c3830d18ba18143018d3c98bb36ec3088d5e861b361c1868d32901305c49508793a172065a398d2dd173d18f60288088861f17bc350430d861e0c341928c5d0cfe109c211863d1a6e0cb49708d388c7b0c9462e842708520cdc67f430da60a0c346d68dbb1a7a186c96c8cf709220a9401784dfa61209d2186c30f260a34143308809061a350c6e484df09260a9498a930d1b861e6c26287f310dd137e9828dc90e621e4c67d863d262635e2186c809061a359467e803d091a0a949878456861b2024246861b0cc2) (ReplayFast.packedGroup 6 0x29da9eac3a727a9501e12285d0a80b217438454038e7e1aa4333540182b2451204ac03f01294ffe121936ea6bf1d049af5369846e10249b453fd825614da9fdc9c5073623aa9fcceeb006a39fa9fbc7391955406e80d9029091a4052509ca13073227529fac3fd18ed4bae0e492eb07d94fce3a08430a137162c64d4f1da1363ac2263c4c71e3946d685a87a09a6346d469853698e824da29f8c01909114fbe2d985230b054fb682690310926396284cd3ed21322a5c1d988e6a7db26a450983ad11e14fae4d48a130d0a285a9f4c3f30812102c5b54c258b32164466d41e1846e10249ea8c2503c127ee4fd8921081226aa9f3c0ad015608c292dc2ff24b54f9605b8230a7c7112c2228536a69f00349a753b783124edc1c553e1801e0b129efc3b30b2a1fa28dac67f0d99466e00b8484a27716dc89d88fc8f131b842c881bd0f11310e2c9858918853fce2cb91b523351d5e11f9111109621ec39f816f1fe61d5c94f489d8b2a22724e2c8f1074227129eec5850a7d4f669ec92baa7b709e495d53d9a4da4a8a9ebc4630ba249a490253d5846e10242185381874e4e029bbc13f081208cc21887e10fca1de43c393768f1307943c490788f2705bc3558792a7a70e9454b50dba1b64ad20c2c387070a06141474d859b0a0fb29e8c1d1058911a62349112a78f1cec09f8597278d370e1d992930d0a370a9e7c13903c54f3629484a48887098c22153cb808a05a29e4c26504d20e129e3c2330b9a212c4248779221e4dde9bb8196a78b06e42c153c382724f0633f853ca39b08ec8e653bfa33206529dec015004603629ddc17726b14ee622584470aa51d5e3ab8f7ca76f09a4225867b0bf54ed61cd8f7ca7670d2c7ce53b186723d629d7c48900ce0e2a2a5c6ed0386152a368cf87091e3dfa366c6d10e421b329d6c51921814e9e39d93a68cab033432a53ab839607f29d4c0fb04614e96342873f27494e9e2c985c8a74b1724425884910f62174365872520f11d463a885caa55703349554815a0122054817521d81d605dc90e53a38dc206f438693a18f1207929cfc40f076621d2385c87b10ba1a14385521d88c61ab490e449b8c62126a9cac593047e35f2986c5a923c5473603f93948f271e4c36551118e7e1742866c01f003203ea7aec31721993d5e0c4838a9afb473498641eb9a6235f424881ea9c6705dc2a447578eae4b2a6bcc23f04762a22698cd791eae3d747d34751a2221d42043c05108e634c404341eb83d638ca385c70b0e4a1b2a7aec339069a3d729cec2190afd487690e84b4a72b05c49ca939ba1b6066a9ccc59708221fa29cbc1390a7d3c8678d8f21091a3ca29cac17127114e4e18b9142a723088c1c5538f82de36da9c6c2fd1b6d4e2e2039230a713118c9c3c6a909d94e1642e8878a70708fc7f94f579af23bb26becd7d1ead485e2d08580a38f1f2c1ba4ff3a38e4aa2765cecb1fe53dde24984911eed404e092818a9d571aac1d086ce8ea71d4c0cb4ea78e86485a752d0131d563a942628ea69cdb39e473684cd1c194e0620487e8a6ff131422c50b98e7e066c85c86caa6fb06241c4537b807a09d29bcce7920e2123c83f526f8ece0402844c7c906e939468448edb098e41c270cc237082221d241ac8350fbd38460de925524dd07ae7088e19066a39420f4c1e9040e07aa0cec517259106660ce820903314dde10781e48acf1cec2b34f8b8e823e2a9bac0650521482e1e5809a9f1708f49054f579f163b9419c8f56a6e741bc1c55371808602527c9cf811d22131c7c9536f8e7e199a7bccf791f263e042618fa0a6db01a4147536180ca4d8285dc6ab217644a29b5c79f0c6538ce7088e32a6d310c49b3cd870d9d3fce7388ff31cc51d5e0168756a6cb1ce434286caa66708f499953638e7e4bfe11f85d0a1cb003497f47fd8f461ff4872536186fa0a42918c2452665205e9188816a6bf0914333535988c613b29a8c12502d14cde2d880d6a0bb1244249905c8fd345e487e87e8a6671d0c8e487e8a2771bb489d4f8fa53a1482333c6670ba13df635586ce9ef33e3c7be84c91ef13e3e26284cf1f1d4bae1aa81faa2d345a42e852c583920fb295bc83d0d9d21be3f9886e9d133a247bc84cd1d0d3a2626984c51d114a5605780d4a52300c42498757809e4d143ab8086a51709240fd528397ba100c5e1526580be121291ecbdd08322cfa271c11d09c548d61479213802e0b126c2c0b7058920de39e88368887110c6c2520d868a4baa899c23f2265479611d92129a9318046a451b980764cca3ccc0390f31466e11c92b6a25308ec945456787fe159a66ac13119a923f611c88fca1bb18149a850ad806e4cca270c60309c1410e21290dc9a130d6c684503384a24a52817c0eb247940260e1920c8f430a7c3d05001880a4b1244bc23723c92236129910c8dfb1bf444b443d887a22323f4c7430fd13cc62e090ac90df180c4374f23808e46e2781c56b097d3bfe0b080929bc31afc9324db78d560dca6c6c0670905018e03182309b170394274433186623c041978eea86630d1c1988f589afb35f419b83351e4535f677f834d200135e66bc9009069a3c0a6bcc337066a3cc26b9c30d05320a546c64cd58452089c636c6750641311e11e8196971f0994223862501b523f62c585cc91f723ec47e85fa94cb08dc120823d14c9)) (q (ReplayFast.packedGroup 6 0x4dc2a5ec17f2977091c0d754b98a2e15f292ad2550e1952de5bd8b23027e30f237bc3c1104d160637b85fb096e1602a5ac3b9224552ce0ea86ff07d952c61e5913c9127224c3f38432839f073c01454af879206ca85dc3a12175489691284308b0708942c1520183aa480237bc6f70df617ea8cec60d23391fde25987f7260152b605890d09b230b646c854ab816252a602280d4a94f02c406a54a5869a4372a51c5271bad467622b919d2943197c2dc85bb0a1d4c062dc85b726014dc60588028a6031c142cd474d8e9a20fa259c5bd0b7218ec259446d8b7a16ec236483f8b7216ec08f85108fef1fdc41f513f825600a27bbc05108dd0c4633483108117022c89f4b3d81d62cf276bc4270d6a1cda762c0bb2601389e0348e269d87004c01080d49d7b3aec761848d1da5389676b8ec50922123470593711d791b467128f770da1527e53e807f15bd527657f807d1525389e31284849c4b38bc712848d1c4d526e041808114d1156635d8558a933112c28d80f4a92f19d418e5495968201f456c4b0f978a01f458746738cee19cc39b5493963a2adc03e8bde8cd719b43358736a92308d420c80c503cd523e37a83f0a91b0904a45c40f0865478612091e0a91309041fa8432a34703ac8d154878cb609e444251c98e864722a42c6b10d5e17ea93bc43504261f843bc9276a9070f1c41351cf8482473aa40c17d04a61ad48a983c30362430c36c547f878647b2a3ec6b30da951ee120807d239f473c083538782e24e1a93bc23b24ed51e63969356911b1acc12c83cb02fe498c44681b1008251de2509460a8eb0ecc87d54738d661562a38c48128df188439b546d84ca0bcaa35d13505e519be2a0866f0a712cf632d923b167a0ba2a34d1cf020906b60be81ac9b0f361c2175467880e105464b5465889614e28f4d1e90211518e0ad81fea8c3017c04b5367a6ce10d2a2fc40b0e7a488c949545d8c8a12e2a2dc3c5104d516634894578b621c729b9c1891bc2430477f9372a8ab1a7438e54498e82472612291c8a22b05f41ea4b3d90361ee20a4d1152385029e0538d6282870524002814287f30fe459e5443967e2f742028bc2a0e3184483853f78e7e4fda53bc23b14ed485e3799216a71f0e849c7537d84a62262902c65b2409437601790dca61b1bcc986536d8d7e4df277fc62526d931be0b38efe98d7510c6378c6b193d31be1cb83b118dd31ae1cf8c6298c35124635839f07623182a29d0291ec60a647d94c6b98d60e5c64a4fc59f8a0a8c14e8f3e9f8b3e6414a8fc4a8a30a8c745542f9f820a547bd4f4ba85e51447a58c9ea8a30ec41da8b16a77f1cfc2e64ff1847e4efa7a5c3af16613a6e2b781d69d0f3a1c16d82d51e953a1e74d82cf1d0d3b6e7d28ff11db54ede9db90c0a89f02dc1f0813103ad51360d18230908341347dc82991ed91fbe42087eea89702e42bb81d69a17184401e8d0a9f973a0c1688f329d430b5c1658e7705323a827e4d1f31f953a5ea138f4298eb3a5c1cb83b118e93d060ac912d251538b67168f41054a0a5c7e45449979e2f9c1cd8bb6a87f2f3c5f383b315c9509ea149427287e3d42a23cbcf26762f92871c60509220144871544595ce2f441cc8bb8a8872fcc5e8839b1771509e16d94269c7f39c471f82991c5550fe16a9438a85350fca145427852e509a8f9d1f31e9a0b54745544197a24cec5f8543f85aa0b6c70e4fcb9fd63b541668f9a9e873d0c7e58fa5052e39e27a1cf431c620a647224f43854a3d0a985cfc5052e3e6274bcca9073e319a706cbd9177a0e6c6054e079c0e12347064e93847a4c2a73bc2d705963a4a720ceb11eda0b347ea4dff859637fa716ce411c5a0a6473b4e8f9d1e0a5c74b425584aa10e2a1dd43b1bf60b4470e543d80ae444aa1dcdfd059a50da6fecdfd05323832a1cce8f053e3a0a7a0cf9f053e3d028a6c60d229950be5738bf307662f4279ecf91053e3cf27a1cf45053e3e92721c04f00a23cea71cc36706ee0d92710cf431c7238bc70d829d1c4138e671c82a3052a390a71cce391ca93d0ea1782a705360a847a150718c12180c7d2460b8c0a182c30890709c730a6471c5291853e4a4279ccf7f1e720a7c71254379c920a6471a46898cbe1a2272ed4371cba388c14c8e3aa86f50dc7b8829f1e6d50de14b82a51f7550d60b081aea8670d6c0d7475184721d42a18ce53285f3d8c14b8fb2a85b0ec4645542b804a09a48b781d69f5b1a4c36a4f519ea20a7c1528f329ea33d4414b8faca85337fc1678dfaa84f0b3c7494ff1859a3fc2709ce0f1c2638c28f9c2cf23e5509677581911ec5438e01790e304e9508e165904ea84300ec87f541f8c1609d20dbc609036d5076a0e8b6d080231daa0ec40d07ea2d9a63cc40118f14fee009802101b1284e1599238938b2714509478d837a162c3c649c5a7f60ecc4e2541b8d560dc28e4d1c921f53b1e2478ec6a8331a4c36b53d1a2de4f448a15417888e11142525415826a14f29d0d3a10e1d504e93d85b29427284c48154118b261732a07c73f22d21902831cdb7041e0f6a75cc5a50e292256121940e89a33ae4830889509aa1344831516da2da41e2a07c0c70b2a46da408c81109b944ce0de9132a81b015c142540b82ca080a9e3c3ad278d1a3e3478364a8130ff41ff8b72a7ef1d049fb4789882e1e2253bc23d0466) (ReplayFast.packedGroup 6 0x20562c3881493ff008c2f882c5249526a650488f18b4a15ea461c80f0e1246b450b480f803a0054013802311ee1c2450b8785130e230c07195070b0a203c50882430b9621340c385b1123e031c082480faa0e1c242d58a168e1f090c08247098e12194c4ff47098e06546450889ff0b261cec407891f23fe4e9c42493c110ba04e40ad81650e1e1c2447889a927d60cfc50253a7aa324e9c50853c1aa3228442c9873b23fe1114225884910ba4f04384551b84864a1694285cc940b3694a7b8a04aa33203c48f85ad101e093448f51ff8892112c37191fe901f203ca8c84fd142208e439d89ff0b321e144c384490896280c2e688471092204c887885d205e48ec504920113ba079c26692d4aa33203c50882390e7627fc2cc81d90e06008c22280150892112c46180d309a217342d988492402443ca8489dc901f13ec50189ff03b2008c22280150892141446180d3018e134440784a90b3e28227b2c8391eca24ea3c2c2f70f09545e2d3925eaa2b502478250a9a15207eaa89c37f05215446128950f877e10e2a86d0b3147550e613584151c45277e224844b13be48045104e8fa8720a94747550b93a648545285501843210e2a7ec5f50bca111422585392a0214da854c1c906451e1617a87849ecb3d945304fa3804e111400a844b0a7214dc34c81689ecb162c52d4f5b8ed2041a6ffce031bfe37ea766cfa31eb60cb47b2457b8892112c2bd4eaf88263a1241cc8390b22165c52b4839926616244974785a9ea280c4618449089627fc3c289dd240228242548eae901f11247644785aa0e3b3450888c313fe16ac50b8785046a16b448f47858b0a53d450180e5101e247c06387852a11203e2c294f5140653f450484a9201220e440790a8aa13031c0f34ecd9d9a2824a8395090e76169450b5509918653d450195070b0a090ca8495050b99542646180c913fd3b36a7a8a0313fe12a44618eaf8046111400a844901aa03247448ecd05b23abaa83c9ff0046005406a844508921342a82c84d030e4afaa81c1650a7d54060b286a0a9ff14dc29c869d02d153f62d1925ea9f7111c22594f982fe1552a7bc6b327714b5620292d4a3ff2774370920114112066231881923fd53d6223844929e153ce111821b03fd4b067f790b7a0aa3f5c1678f6e9fdf3fbc85b8fa09fdf0b2c16c8feea0c311142249061147143f63a192c121fa522292fc1cb24bd53c607c84f4a9df091c0ac81fea30b0d247ac41858d6a0e148c28184a1ef06ec11c873f11fa212c423884910f61f4488790f703ca0cac19c92a082a307140a881fea9db092c0ff54eb878631527c9c247251d3a267448f92a757091c9d554e989f64992a73d4e1071153969cc8b40a9c70c5c1ea54e18c421afc97c4817902e4812a6fc3bf22d5199e355866683a706ec2ca8401019a074a831c3bf26d92f165e2906317d1537631086b325f1536e1d28393176953660b783a125454ea69f393a8a9af0eb45d153c7882e4f1a9dbc4770d7e4eda780cf2d1dd60cdc78053ad86860cec828539b86b60f529c3c6b5258d1a5e34b8614861f178418750718c163e068388f810bfe3dfa5adc51b0a791ba616282c10c8e0fb2372c6210d6612222b2c44708ee4eb42fd44e795020e6c53f44db8c222d6a234c17127364e1a074c17f0d66155a073c4a9037a21ac06685650e4e1b9437484d903c6136c28684eb09ce182401d80e701d211a2995c0e526555356345947ca223090c888543d82fa4dd28c9d19302853d5e35f8f56a62745240be9312a60750f48bd4473a60611ca2b8c6450ae212faa40c4ef1c4d02ee05d8649058951fe05a84f1097537c66f884ef08be003400793070909317662e879aa8130cdc1a4834d1df93c167828335068e3ff2782cf17065e3c129f4c6b528fd47a6120840d018a47a2973d481062e454a0f3c1bb080a079a708c5911c2137961cc8bb09af714bc0ff4d53a5ce4fa4a048b649a333794a6a8d7b25de346416d8d52a9ab0b3c6a946b78b861adaa69c675064544fe0668c349e071504781853c845b0bbc147420b8aa21222084c041227d040e081820b0211087e10f822d035d534611183ec98971cf40de8591186915a62e68c4b0ad1533e39283da85370a6c14f86cea99b1bd438d52b3819a194c16f5213851a0a2c2f49212a0c70ffc83147b588061b8c15987b50422084c1ee92b306e908060e5930d0b5207fca558200a7cb0b0405993e4a4eb0acc7a447b588060acc37182e50f6e1ed43e587d324ea0dd2a65c3b121f553261e094c78d6a1b6aa62d4c5152e0ed45d354c587520eb45f948f793fe27f401448f591ee23d401454c3a9864f4c59854c3874e0ecc580431182460c42809d013046120de2548836a5170564945546d84ce51b2a1ed0c1214d36f635a838686330c641c14745987e07ea141c7450505363e14c87989a7b363c69e82d91b794226212842706aa0c6a538c23d048229c266ac17d084e1cdc8f6838b07760f9466a4def8cb64872333c73f0c620e7c13c8f7d0cce21dc10490889abb0984a1e487590ea35726d0c0af21a121d66d082d91bdd1c2e39e83a710ea1f8438587de9afb1cec6be50638dc60bfc1ca90630d5621dc9b254c184a606c2831c7c90fa2418aa5fc597047249828dbc0e30f151a2e34a868b0bf5074e11c91b6839f074c0e75371807e)))) (q (q (ReplayFast.packedGroup 6 0x20a441187c3100e0c4c97b83d7058e3d32005c0030d860bf44ef85f50bca008c2f884450896015c35085390656002c16b82cb06d602a401a82631fcd02a601185f108923f8c0549287058d0dae224844b1d9e00d4764432b80061b0c2fa85e50d420bf482589df004617c416b82cb1da23fa4131c10f058e4a1c8aa405793be008c2fc816500160b5c13180571da1098e0b280a913be0074225803518de043c76740a993be008c2248ec900af043c8fc4035807a1844195400b807a1844224844b20920dac8204007888a02a2001c4450006001c005803500ae02a67b190150c2200f4399405793be1114225805706b614e202bc44508962a5ca7b85390d2226cc09c81a9137e3e8c473925f21e626dc50889ba806b4f8c005c00704c6277c011843b088a17b42238449089600dc054800b1ef63e347ca8f851f3a048c30687bd0d0e0da443691491e7e187c3c88e1f0c863d32005c03700160b5c01a88730c22221c4ef801d002a2c1402b848b0131015e22580a900ad2c164ef8a2b83524592439c4452061002e22580370152001c13189df004617c421d84450bda111c224800b20b6417c832906d0246183c343886d1f060c44189836907ae45241638fc11fbe187c99f400b8c2200f422580a9000e098c4ef80230be210ec22285ed088e1124515905b20be419483681230d0e21b44398f8306220c4c1b483d722920b1c7e0800b1fbd28ae22580a924a2015e22b87eb0fea3e0c02b40a98cd219848474057800e098c4ef80230be210ec2f684470892112c87f9085211e41f4091831106260da41eb9149058e3f1c7f6800b80ae02a40054887800e000c222844908963d8c80a9023203e40b4308803d0cd21a1c87f88710fe642b492841dd831a4a620a3d29913bd00de0a38533110e047401b4147888a182c2228f80823b111401d80391ef500de0038887023a111422480371ef63e347b68a2b1d1607740a391b894572c144ef403793be11145159031006e2c1605e810f24a233f48a54037889241042229031004617c47588e4125da00da515c2d905ae3b544ef802321a1221e4ef80231dd63c4c16b90d11cfd001e0038271065e09cc19a833707091cce222844908964054811901f0656409a2fcc44528c90e162228449089640c4824905120823c4c299836ba0960cae2618dc9230d001e17e84450892112c7bd8f8d1f2a3db4209841506660cc42ce8f9d0a663e5a001c4450892112c003836b06560ca47758f7b1f1a3e547ce85331f2e28ac8c380031f350dae1b58fc5003a17b4148838d05fa277c00a8dbd22fa0bbc1758785085600742f68291071a277c0118d19110e50f48fd87331f92043c93e8b0521a90dae6a4838d05fa277c00e85ed002a0dac1c28dbb0bf225cc6ded3131b790e161c2897286d7001c1b4836b0bf23f1c4b98699128d36ee2258f3f1f8618441888dbb26f535262228d4906d20dac2fc8fc09a930cb417e89df12e6252c8a99298865b11147bd82a320d1001e222832d000e35242fc836920721ef48345039889642323dec60d0cc21ef26a4cd49065a1984222844b285e183481c836b052a3e543dec7bd062140e6222942f13be007400a8f3f04da43fc24590ca9a9319fc1c686dd12e50e161c682fd04ee0dac4a580a18d6a0e12003c67f071a0cb436e8661088a111c4b982a31f8a3dec8ff85f91a920da40034037814200dc21d84470896412481c8f131f7246e408f8261235d4ee60b0853ca74f07241f45299822a452a937d039091a4132928c48b13be007400a809713be111422381111d7947fe7c2848d1f3101560528054876f107c20d83b6a13f10e44e2428580ae187c142836906d6427c7ff4f2d85ee45f275dc9df003a005404b4e6f848649bc2e54e6b86920d1c7964a17a532285c82f84cd1d75399e222844b0b5a14da50bc4c5142d398e08a89de945711242258f8d0abe3e5250bc4d31d9128264b2846312c5277e22284471d96277a4fdc317070a0e0c39694d093bf505c4ef85f913f62824985895a9413256c502c2a5053e3cfa4fdd4171c7e256a4efd41712b627ec4ef8e71054638aa4efc4471cce505c2259215143e39bc2a389df1ca60ee41dd83bd0e1223cc512823d0e8249424fdd417088e112c90a8a1f13be11144fd8a0507720eec1de870911e6289411e81710e821aa421a87e10ef221ec62393c30d952816a0b89fb12b63d8c152902893f7256c15082a71f31277ea0b89ab0bea009c224844b140a3e347ca89fb138e0c7c7ac82ff13be157c7cb8f6d1eb20ccc19885331f3927eea0b8a05141226ac4fd8a170746256a50bd4170e1243e447983a912b527ee2258f9508923e344d58f6d12b6285c1f989fb0abe277a50bc78522fa3cfc14f8f9893f726ac215840b267627ec51491c5144528462c48da4941338ac502d417135609ac4ad4a039cc639ac2628e7293bb262ca7a8a2a93531a8c35493b91459261ea7a899a8af716142c9858714c615ec52c497f8c3e503248fc72d0e2d23de4ec921514a9230e062922e901f107c210897e8e131c2450b89a90f0a261c4078a03118628444ee891f0472009c00e8023002a162c2e58847102640bc47b480f89fa203a4eec80f13ba13f450149dd8e12285c3c28a0513fe2772502c785130e11243848a17261a28244618a11004e0074011801511ee) (q (ReplayFast.packedGroup 6 0x24b449b890b131624844ef85390a7a01b404885850cfe20e4456811d0286090c859876f0b9a1fc4425845310f60cb4320498b921624dca7d892d131618c412283b12805262e245890b003a00543c2870922fa0f1417c80971c41261e20c800702c202642cb8239004617c42228449089614f433f92610dc21e4c16382c524021e1452c896907624e6204cc00714ba298404c893313be10644c3809112de288c318904c930f24cc011801511a203440628eb091ef0be438440998132001a477c63112dd026604c81e7a8b61c2204cd51711ee295a003c00703ce026449988ef2a2e295a477c007013223bc47bca3911ee13f452284a9147229842248653081e411a47bc8d10bf228e49208a6091df28e448080230be200543c2870905f225bc8a588d101aa0b14064807d1bfd2296223844b0d521aaca8548739f36136c835486d91a6292407189868cab1d8408041e7800e079c04c8a388bf30394071886c813313fc4ef801d002a02620f3c1d9088a11249de8a1681970764224844b0196195443985b281974ef48304007888a112422585c7000e23dc45281d911de032c90085b30a7e04e44e48a4f14b1032e4c588ef11ee22942cb873b04721734424885d221e211c3e881d9000e270c384841127324f7c4f886e303ce40048ba85f91616032c90649c38b2e1cec11c85cd1092443c4e18139139236f44f4841904721cec224844b22ee033436f93c51fe5270e2cb873b04721734424910f10961f2c4e789f106ce253e215878513060ee44e1894f04f24aa24e7c405213a079a4c5c8ef11ee22942cb873b0472173442387d1000e112422589cf13ba1e144c58a3124024ae44f14a4f8b2e1cec11c85cd10961de4223844b1cfe065c6d2816f149d39fe1da89689b7b10148b949dda7320ecc51d49cf83b2171c222844b0aba272409c85b30a7d27262cb873b04721734424910f08321e32477c8f7114a001c013801d0046005447a85970e7608e42e68849221e07642e384450892112c4e488a92a12031c477920111fe16cc0de93cf0a7d27264e484fd11f127262cb873b04721734424885d221e211c41988130892112c2ce88ff240223bc0f392d5099a48ec17b88e2914b001c45289dd11b5229600388a513ba24da452c8a50ef2212c9b148a591ee001c223844b114a48544e489dd125a05c44c992a293930e341d983b50e12209c48548a5914a0ed41d0894a914b08fc39d85b708761114223844b1cfe14fc2c285cd1096211c43d8993106653640cd8917114a05ac107821502e205b42d389cd1392273c2ad86e123b6465c3518855095a36f436586cf0c32144c34192ce9cff04e40b2819702de245a6dec6630d021b2a4eec16522c923de4838a6311ee001c4ee813922c9277611f873f0b0a17344258779101206544c9c06d13bd23de00393e29013111c225817102de23da003c00714c6241c33f88091102098c1da89769013213c9b142638e7e111c22586cb0c821aac47b4007800e098c404844b0272111429c48098b0a202401185f10f0a0b143c9c9df004643847e44263800e19fc01185f10f2616144ef88090f0a0b141314809881e45c23c9c79324be36f23c9c1390e76172492f873b004617c4424885310ba1f9c3c9823f10121e1438482c529da07244ee8fef0e192026207939f064e29623c9d25f11fe1b843868403081e23bc38481c929d9001e41c800702ca39fc92f873b0cfe008c2f88f150b12296447f823f0f260ecc3c28709132653b40e489e905660b1477a4793888e112c4048793149f293c90a89ce9cff497c39d867f004617c4201840f0f0a1c2416294ed039227a447786e10b1208fc77c85cd05a63726a0288489b7b16242c98a309073008c2f885331dd63c4c20782cb0f0a0b1477b45f9a97e498411f88da800f171c224844b000e17e41ac90031ff2165c41c84032402246a6ddc78511c5352617c88d099fb1c241288785133625cc67e950f13a933f61c893da98971044625436b8bea17940fc85b106d531be12381fb186b088c0d84b058a661b72508c73d239d277637186e113d1268e20d84210f0a265a443c463240921ce90089ec90db2914a7a89969047039407189dc900f05841e2835c8f8703bc27a47bd924e16c451e47558122505a399c785131d190e20691708b3b12a48734385871a427a1b5c44508961a8429e432b877e10ac3c2917d22d50ca639e842e864f1b8439e870c86274a248004293818a30d2142c28505ae0b2c74e42859d160b447a642718b0a11142258927146228f429e8237037a225c09c92fc84c743447e440a985ee025a02bc2290e6d002e2228449001500de16d8f6c806b00dc003400ba77a285c4d640078006277c0138445002a112c003800b006a015c29c40358d8600d4a7e405786b64d1a01ac9df088a112c8e28539071a19fc223844b02720d6c0d489bb11ce1cfc11f87931012268c90a89b28017001c33f80030d86277c2fa80270bca111400a844b064a1a843818539027206a40b481d9001609c419782730709002e222844908963dec7c68f950b3a3e5a003c00700160c9c1948f6c8017001c00584450892417c833844b20ca0cb4223905b000600742f69187105214e43aa87c3050a0c447e0836907361e14149400b804617c4224844b00163e347ca8f970986048c334855f0a2a) (ReplayFast.packedGroup 6 0x5c438481d70eea1d840cd838d224624cc4688a390bf2031c07f41d78e12108c3c280910d3a05c42dd854311e2009c00e8023088a112c3e481d7062b24cc4d188d1037a17e43a741d78b7e16ac12c91230a7e1c641dc86f5101e075c4a7901303863142171c00700161a740b88195847e111422589df22ca14dc03681390b0a06548cc93be850b1074210898284bf06e40e1891b22864e4c17e938f122d002e01a800b02db00d400381ad11ce05b400381ad0b62097c8e289ba84bf05c4222844b0e7e08fca0792cb0cfe4e5a0d6c5b1088a112c34e950282db0e344139098806b05b401a801d002a009c01188f5088a112486f84d082db00d40038027003a008c00a85b10b56169446d890111ea23fc39f80cb88264aaa01ac325000e009c00a83ad02e200d42d885ab02d2032c09f84131e25032e4ef806d252e24ca01ac9df00da0eb41928007004e111400a844b0a6e14e433f8035027205a40cc91c50eee1df43e2888106a21904135896e812308cc11d88ac800f001c04889bf14c605b448383ad101217d42f286a1088a112c06587090e820a1411e8407127610c48d587e50272213c29f85850b5a45e453040cb84be008c2f8842b0f0a0b1404885e5000e26fc531816d120e0eb42fa86a112ee0f441358f4d137e25dc13580230be210ac3c282c5133e108c00a8907004e0acc4fa81ad02d2092c0e4928d07d21cbc1bc8231019647cc7cd41ad889611242158785133e0acc4fa920114b6111c90a8a550b7625dc135917d1012111429f831505c604fc49d824b039207ec19681ad05a63ea2196c42306960ce47aa83791a76032c11842e3884211242258ee71dba3ba42b182e30ea50c5611f823314c216b449d425f8122001c4df8a6302da241c1d6897704d63d8a0b6c007012226fc53185f50bca1a840b6825f075625da12fc42b0f0a008c2f884450896277c29e8a2b02b63d8c16290e11fa20b34754416d937e1c241d389df1456101c805411d8cb6042e27e89ae812317d42f280070d42009c00a8091023a1c2484c810b152e239c11e939f0fca213c0b689bb1cce05a48b2416da2f216249cc89b72a2e244a085c00701220474384873d2132042c2f285f50d4205b448192930fca213c142893704be545c52e8a590b1245e2142c027088a005422581d926ee05a49ee425f9cce24da0b6c73d02da06dc6c39364836f17d42f285f10bda111c22586a90d5623ec90a88ea82db1a1439e843b088a112c949823d1b861f843ee870b0e4a1a9435386ab0ef21f1c3e8864f036e517c2c2853f0272311c1a9834f041e05b412f82cf0bba0f743df831484e30ea41da8a96823b047401185f108561e1416280070216005417c826381a239020d6c0230be210ac3c282c51fba3dd41679056823b001c08580230be210ac3c282c50bea179400386a1088a112c29b836b1c81042e2fa8027004617c420787850e120b1420a84030832269c48981c9251a092c1f4872f063e209c1bc928f050a032e011801502160352048c0070122105401185f1081e1e1416287090bea009c2018419134e244c0e483e9063e02661df88268123008c2f880910f0a0b143c980070bea1794350815b22c9024639e80070bea17943508091004e112422580992402545c190811d1ebe0e3421787e50f0e4f8c2c291711472032c499411d9376480c48940998bea179400386a1088a112c04c85851eca056c29f4099a2e229744dd8a57114a0e9c3428327270a4d92048c015004617c42228449089614dc733859f01b2285c3c989ad124e0b1420b82710f09001e01185f1088a0054224844b000e058404885390a7a16142cf85ad0cfe036450b8793147a28ec5188927058a1ce437084190f0a488c44b40918132001ca7d81610046111400a844b023a298c52a89770e7e1aa40d68a2913be14e429e806d0122161433f88d704861734859884b0f7a21ec0ec80c504c61b1c0689450835b0474531800729f6295435480990e7e25dc0b08631065a24ec11c845307621e14384899f04a206b427e8a4d0bb7196c9eb44538472500a196c9770c6253ec52a86a90e7e114c19686cf0e12176c441445388a625da0d6c9770c62122c00e801511ae025c9ff87a5073e276208ec099000e53ec0b0873b023a091ca8b81ad12ca25cc4b48589121620644ad89650d52091c458895f108e17224afc95b003a005440984fd12c6282490280a9127d22c622384490f4a252c2e4884b105a4eec3e189629033256c39d801d002a111c224809711621e9495e894b10a620643f38963291a13d4384822b2065242e0118445002a11244ef8091107303540f3ca1712bd06b6a8b873b000e53ec0b081e714a629642c481ad144a277c03680912a1a234a0d6d45b0e1245e442388132676122c123801d002a0e341cb89d5035a025c27e8a4908c64814054899a83cf001c0f3863108a60764a7d8161031a0c94196870910720eec122935f28061aac4e64839848a112c8128f0b023e050c9af94030ed61a949ae432d891600742228015088e0f1480b901d091e432c72a41e7800e114c196824503cd114e1d881e6865b1cec00394fb02c2008c22280150892114c50f89df065a02444d480d5142d114e003873b02c21aa4196c445089653f429e85850cfe4c1208ec0990e76001ca7d8161031a0c94222844b130e))) (q (q (ReplayFast.packedGroup 6 0x23ac1cb81b683bb075c0d6838d11e6256c4e3824f072e10e438441d783ae000c0d681dd11e63cb49f441dd800606b41c6875511be0e8c40588e683af0e340dbc2550e1106b60ee89de832b53dc001416da852384a085c83b241e2212075c549041e465a065c73f0b910246355839b0d95021e0de858f081a44fa013cb8d208e40dc2619054801739dc7e54007848644440648c4c8007001c0058091001628ec005808711a6032c52480270f0a266c00189030476001c4788a590af640bc93485ca8197002c04388d3004e1e144cd80e30006240c51d84f90af6289403f80c91cdd009e013800b000e032c048c09114b9032e043800b01d621b406540eb8016021c46980e501d62974065c41b0856002c0018903000e23c452c844708961d0c91889c5213248540d68a53226624da043c00b0a0a29740058003120608fc17c87090e86501c0139158806b04fc3c640038016001c4788a5926fa297401a87850e12266c1289181152e000c469816d03ae24dc4f88239037a162c20986ed0566425c2e54003801600d43c2899b01c6001c9be8a5d04861c248c08a9700062894a7d8a5312e633f40408f5b0f9900d6005800726fa29743a1940710a61f9c1228433004f002c0038407081a2a5c0d689368007002c003937d14ba1114225875513be234c03680030e8647a406589368007002c4b98003000e17d401387850e1209448c081d7152e0c841358f588017002c0758035010e53ec085875513be23340368243222225944268853030e1f9c08394cb01c61cca085c08729f603ac01a800b000e06540db88cd04864444426818704be51241d389b3035a042a12fc7850e12263c1df8827118624b20dbc195001603ac01a808729f6001c4b281b7076251220dbc24f0bea009c3c2870923020cac0eb8320832b002c0758035010e53ec50f89cd0d5625943188667073e263c9af8784823b090c8de9110810f021c223844b032a4854075803513be1554036816b04360e1494b4087800e111c2258195242a03ac01a800b11e2009c00e8023002a021c12f88a9109a090c0c381b709f2277c47c88f500da04720dbc00711e2002c0758035088e112c0ca9215010e22a40db88eb11e6237c142c631073e4ffa043c0fd09fa140c14280870c62237a142c73f004e0074011801511fe23ac47c88f50b0e1724425884710f6204c9da902f1b75021e4799363108e204c425887b0e7e23cc4e38a1d02de0e8435593831d564a7c966829b005a1d5c043920484bf4d8c88888a8832b03ac01a800b13be17c42f685e50bea23ec11f801d002a4d8c42681871ade01b428184f9119a28fc516811d819247d2075c007012316ac9be8027088a005422591c529fd00d60058007088e112c528921529f6274c4808035012208f447b409189fa29141d0816f11e2295c2dc89a301220bdc4cb80eb0e9e06f40e1893313fe27b201ad4fb1202111c225921513a60e840b788f114ae234411d803501231dd44c9819a806b23442fc85b913461f243a783151b6e070c17e928713d9002e003800b006a02449be88f114ae3aec4688023002a112427c8a45147212a406480d51d91042e39f92bd10a61f9c34e918102c21c2487e90fb0736470c1c6840d06c2246c18b891681cf0e343204091806a277c0368023088a005422480d5142e2324411824322c2444201ac00b0eaa001c9be80911446024400388f100164df452b80e7031a1c0c22284470892112c085811d13761a740b08035148a28e423184a920ea41dc78f90590a16143401d844f263d04761d386a9126623bc9b4410b81ce0244005824f000e23c42fa8027088a111c3c2870923024df40eb89bb1266295c4cb8413064227b40de86ed05660f743ea887b023a042c4ef81a9203504761d5896e821723bc69840e78016001c222844b0197056c2d885388123002c003873f01ce06540659407109621ec048811d1226042c33f92d10c62251a08ec73f280e214c3f38245074e10d2085c4450896056c2d8853e81231cfca0388530fce23c404893d5136d024639f94070b164e04085897b29ea26bc04884a91359042e122873f0bb6042a065c73f0016093c354800711e21e1438481d7050a05b406589b71226269c4bd811d2275032e142873f0d5216ec065892f1236243c0e186ed07f60acc1ee87d30e56196c01a892a81971cfc065825f03a628c212fc3fd0b1643da065c9e90196278a0ebc5f5004e17c49e88439077e0c7a0cac0e70e7e1d5447889ab144205b449080cb143505b60ad85b10226080a048c8471026212c416809081cf1114225869d277102469c48463042613a201ac44708921f0a005c00711e2009c00e8023002a111c224803502da002c47388ff11b60654409883303ae24042c5823901222124887880d04be23d407387c311f1039e44f843b01cd097e46d88a9018a22a447888ff11b60244426818704724d6c917840d1b75075e005803511ce097c0034195800e23c447f869d088a112c423809103ae2402048c73f11f9002e00388f10122002c34e817104be065452b425f8d3a111422581d78b5614da048c00700161a740b8816d0d5216ec223844905c6264c731809103ae106c3a083b31f16066c23487750ef21f2418a85ab0e321b7c37a885704be1d3c06e84e509ea279c1fb892a84bf06f412f41d78122) (ReplayFast.packedGroup 6 0x1e44c283f5081e26041f8899c83cb13fc04b4199827e01f40cc413d82720ce4223409f8b2a45c203cc93d027a238404f801b002601e417c81e5116501e609e809f00360994133801300f23eac14b8e4705f2024a03cc26d04de228c03c8981013e0d8c4be82bb05720e5414c843106160c2413d443184d23fea1cac13d11c2027c00d826500260be4459809300fa38ea1b1c395077225e449e826b072a0ee44bc809f05f20d8a1cac26904ca0e0c1b9c21b087104f61348265027a537c4be413da27a027c03c898104d20f144bc893d05fe09ac7aa409f80f2260409e80791302027c200890c813f0be4218899d072a0ee44be83c511c205bc1e389990d5624f41c6809f00f226044598373047601f409c90b9132a16bc7618202886301e42018980880b39241ec8e4e872b01e44c08269086225e41af835d0d3a26742028394886301e44c083fd104e243209ec3fb12f1027e04f867f00f22604134813d12f20d94200839582ca24321b9c8e102de24f400d8267002622cc049807d03261dd43e4938f07b2387416c8e4a832708ec03e8192827b027c03c83fb1301027e17c809f121a209c09e897904d2006c1328013127a0d8c19b94091f5e0a5c9a08e4c86c724f44598079130209a400d80131eaa0bfc4be83bf11c20796049807d1c4504f604f890d0cfe09a4052c16506c9027e33f8269013e2384052897906be0d941c683b9027225f40b782f9127a238411988b300fa064c09dc7770ef6443c0c390a2814b027c47081d9004a004c192813f02d23b8c1349408813f027c4cc8079130209a4132918112f202948b5897d072a0bfc7a9826b127902968c0897900f226041df897d127a0bfc13582691ea9027e33f8269014a25e404f834d067204fc1a28f530796238204fc09f133a47444ca813b0b0a162c4c886f321d904ee04f899d23a2265411c867f014a25e403c8981037609a413281e50f061dfc3e587d102760f2c9f492c712fa1acc933898d1322496c2d283431d9904ee3bf87d10f061f2c4bc8079130206ec0ec8025002623840b4813b071a0f044be816f05fe533c1b940a584d20f1c1af409f83b209a4012801b00420994009809f014a238409e8169078e02844be82f9127a22cc0688093073a031403e8e00827b076433f8079130204ec1e38430827709a413280a106c625f44bc839305fe04fc77d40a5a962027e33f826913321a144bc809f11c205841e28362813f027c2cc8988813f24f44cc83b504661ce403c898104d20d7c1b283b9027225f46de81970f0501e6451826904ca099c00e93a7132224342dc81bd08760fc44ce83e907d61644370821904461cb41c5843912fa0e341e383c5083e2664470893d0e721aac119816f013e19fc340868306ca04e409d81e50f061dfc3bc87cb10661d3c42a8193271e4aa48739197014a18fc03c812304f504ee1348267274e24341f884191339027e1348267274e243421d83e904320fac21c83c511c20994111872d071625f41f8899d078e266449e838d003a2644451841902de08cc3558739083e1b842c881bd0b721c349d19255111e2244444813d02761f2c43d8803042e21549c792a90d92439c8cb809f0c7e19a4317827a887709a413393a7121a17dc2f3897922de0fa44ce8219044a08a420b84390862111422386a108760f2c09f88e0888f09a47828f74887709a413393a722de0fa410c822504520fac21c8445133a10c413282230e5a0e2c4be890d12f2105c00e89910b2210ea222c99d086224344bc8417084617dc2f3826500264d440d494b10d4224f47df8f75052e398221dc979114609a401082651e2a3c5c77e8ee31de215c42978303060226247888f0f095a12bc49e803d0c2209ea218c90d12f2105c134802500261a144cc83cb11c205a409f94091dc500760ea801c87e309a4133916e870b1d048e7436b8daa1b7435a83cc86c31c4c38f871086a30ee4413434f8e5a54041f6432d88c6204c41584b50e524d62195c73f1ef9065e355816f0ef21f2c43d8197271e1b2c09c92b0862b1cb436a42e387da0fa414dc6472699097e05891f8849f477ca7091ec83cf30f499d8c2e836f010c04b41ad81a647e401f882e832b102c5c541478c3e3572077c97511aa02045134023847208dc11a8ab0803b09a413386ff07e1005607c80ef05f5000e0f3824f132600740a385ed052206b40db819500061e14384802305f222ec00a88cd116a22a40bb827927b1008e27f8d488007065400e85ed0522008c27e82f70eaa140412f89d3132e09e4001425f835a091487d87e10ef21f2c12f89cd23ce23aa12fc1ad0bea17942f885ed04be23ec9ed88e284bf06b45d84003835a000c223844b148a468c3db87790f964aec52880e90d66156c480816b047a066a0f3c01d028e17b4148824f01fa097c011c9df2296005600181ad0046111400a844909fe514c1e5870901aa079c50b8a3884bf03f475d424f828e264c4a5824f0046111400a84491071093e17b893f0a0614144ad824f11be05bc0d6896f1d4e23da127c4fd12c6196c001844b01d248744b241e7835a47220a3c1470006077635a83c30db506b60d6848b036f007400a90cb13bd06b60d681b683af032408241b780060e3400e8023088a17b400a84490db61ad414880d51f8a079a0d6c1ad071a075c0ee875511be)) (q (ReplayFast.packedGroup 6 0x99c00e916f00f20be448e844923861f743d9923901d90a061348267003a45bc03c80210026034414082b5123a24c445582b7089610c449a800712490ade1338e990192249215ac26708023a6406280cd118d0a06009802101a209a4133801d22de1124720401d803a099c13fce4102263b0a076c4fd12510076076801d04d2099c207841908764e9c48e40ed803a09a41338a1501da0fd420684e513e503b603c826712ea09fc13c89d701da27cc15982b91e9109fe13282671e6e3eac1678fbc84e701e417082fa83cb072c2d391d8827b091ca3140ef80f209941338e411f7a3dcc7ed810f0566397c14b894c803b0be400e40ed84d2099413383eb07d21cb49c840a18496493200ec0ed0bee09a400d85e70042099c00980ef003a143404982512962114c0b684390d4206a4050836d274e098a050c07904d2099c15980a11dea3f3409e89bc82db09a413294de814301e400d826504ce004c15984691f563d24049829504f209ac2298fcf077e268200ec1e5014209a400d8265002622bc4ba82430e7600744a6846902da024ca6f8948803b22bc134802104ce004c00e93a712ce034448491f3018a38420b6c07904d2006c1338013056611a47e6809305fe114c4a140ef81da01e400d801301de0e0c229809302da0d4412e827304f20e544ba427393ae100c4e0425d84ca099c70d82cb1c6905b60108267002603442228dff0806150a077c07904d20084132826700264e9c1f583e901a21cb4111800b071603bc4ba827913ad03be03c8395083209e448a40ed84d2099c07788d502da106420180ec82db111c45740ef83ca028403c816d01de10c44b8800712b903be0b68975072a097446e81e501421cec12180ef091601e4134826504ce250c13f86c3050225341598fab1f9a3d247ec82ff04e61e843cf863685030e54134802104ce004c00e93a707d60fa44b380d112121b7c0dc859123e604fc9d0427f928625d403c85f704d2179c13389710d424f1c34289091fba4e9c159894c84bb25d445080790bee09a42f3825d04ca099c12894b108a610e44b889430d420efc34289491eea3ff47df8fdd04fe0a04017827306020c0c15b82b5222505b6134826700fa111c0b6890508a626f41c1841309cb4e9c49c444780da14321b6c07904ca26944e0826b04f23cda0b6c419082a100c0b6891108a623620b6c26904ce4e9c1c1945b11d90566132826705963d42077cec30026006c04b80ef06da255a077c0ef02da05641338081072a39020acc0130036025c45788c5088e114c0ac850c82db079405080ef0026006c04b802109ca03440b645439232031445e44e584d2099c9d380130036025c23488bd00f2090c85587670e761742234c07904ce100c1598e4681df004c00d809701dd111646a802104ce004c27241e5888a079427f80ef81de11a2272c0d1127203146ff44699d8605b2222c44509c9079600d801303c9111603c802104ca099c0098395088a034420c84150016244413c94b5122911161ca82690036099c00993a71d860e0ca2d80930806101645e88ed00fa05b21cac26904ce1064201894d274e24220acc26904ce22dc1ff841701db22f49d388aa815309a413384048143297c050826904ce106420189eb274e24c2050c96b0042099c009826300f209a41328267274e27ac1598fab1e9209e413589d106a226e203cc0a101da01e42348a0c80f301e417b8ec302b20284076826500f20bdc4678241072a290c072896b0152006c1338013284e01b404b84a321a63a1c3b08a35098a204c222815682b30284076826500f20bdc467824112d602a41ca8a43003600842f9826700263d0c03680970946434c0c384bd146a3b0c3f18e891db60a8c21640a981da028403c80a913d611a41fa8a0c81db01e40ac80ed28d914fe7e294528a1b099472e42d184ca099c168445384d2201a0acc07905ea0562218c269078e114a168c43128760b447a8444b88960fec209891888972694200891087070e0c4d2840313790e0e20a83fb13e50566286807909ca02a4050839504d2006c13282670026141c179844b1d86089410e822b1fea07ec2c2853126760e341c185430a7e0564049887d094a1b9436d454387460fcc4a6453f92860e5c4d0450d89ca099413388bf12a227f476180c923e63a84748450182fe51ca272c2671d86390225ac6910db911a617a807888a71a641af444f81ca473a225c0a90892247420089da88930fd4206891882db099c0b644478102020c453443b942a100c4ed40a984d2099c1f4822528d9028603c839504ca099c05482f705ea0bcc06e8225014210ec45740a18be6008425e80a11d86006c009844712a2032427f80970861111e2f98021097a09a4133824108760324920810512ea1d840c39217291e204c3f18967129a12a4a4484458e4613aa21dcec30036004c27f809706db09941338e96814309a413282671196280412080c903ae106c9208761030e292c3e887e3242e523c52089e50b72070c376948907ea1e2c1ed8741085a0db4523838d0142272a218c2651d1e37f46fd40a980f20bdc03c84ff1d862864463801b04ce004c054895d010205b21f8c3af28f50e5607c946c86c709941b18e9505323ad21b1c26504ce0b3415dcfab05730a647ec407980f2099c7208ec300f2099c0898e4080f3) (ReplayFast.packedGroup 6 0x43ec3f2884f257a0bdc53d40a9845e02a231ac10f0c3f00fc6b48096845f161411491d902b608ba272cc9b0b123282117c585045e16fc2e182210b8217140d781111aee1394283460997ea16245f745fb802e025a2fcc3b1168517ce2c884550b0a1cbc99085f30ba902a62fa84550b0a16442fb8b890e7e16442c2872f015117de39790ec8beb170422a81d90bca161439793210baa104c6cf45b5874a4e2a2b0c1712599063e0c78b2c841b09ac6ab40a98e32170422a8b85088216442da867f0d3a1a442ea8b890d5217cc054940f25421584106883c8be70eac5a145f1847e0eb4a0745ed84d62fc22c8c4550b7e17042f38ce319b616445c345e78bca2e2c2c48b848bcb162c2cb8cde8bbb11542df85c10bb7158c62445d588aa16fc2e0933489ab11542df85c10b8a3344669858b170111562e085c508aa12e46e784c91bd1132e0068d6888ab1cbc22a864b099613542ea8dd5098637022eac4cf099236c226ac0470bc242f428192948997135469284cb1ba9135626a84c91a2911562e085c5223237a426a8d1c8883115422045af87120e2c1dd832087b308ec1ec45ad8b264cea1c3c2a3054239b213fcd7304fd0dce3568e32869f0ee41a78373070d024e0078017016e024c0d5944c8b530584a57459d884619ca2c0ceff1bc103de07980f705750fbe1f783228af7075437f83ef07da02ec2b8c2052401158e6218c450b1a313a2adc2e70e4e487a2a1c0c52459143688a838a89ef091c8ec815b18691396251866e88e3145c2aa446982de05c41ca4453a21e5242225c2b7035d018e03380628893031c8844447818a47da0abc0e5048203240ab84a9020a1c8c91f8760888b4704875443b86423d7a218c8530fce51d2202c3bb18a905160e585a929dd00262d381cb02790006000800902890fae67d847087d31b842c48855108e48aa1ecc0e502e201fc19686548743167c2e9821b24f50e563fe897e870718dc2ea86348007000ca6a4109800604221b6c0030d150d8e00193708653000c2c041cf8006073a18cc0030e890c0e0018c3e8603000ca4242ff8006481a168c0032161052e001814a8577000c94042b98006493a06dc00301b50ade00190ae8307000c0c14029800600a215ac0030bf50a1633b856d0a410216304808485033d44a1b8e1c84ff0c346af829d1a7109ce35986da80af089c02b4263881e0ca212ec58d0b39085e355828484171bcc75c41db81ca47820bdc6210415022e0bd808a832f0914538416d83020c620acc49d1be103d6094908880f3000c170807901e9014e2dc805281db1cec9ca40a98e7e4a9a04fc2a521c500761d0912880371d049da400b84ce09fc00581130036002c04f826904ce00748b780210be6141427e82f9097a4c344a6807907ea27f45068a01102a281a00dc00b022a0b42009c2410ec2061c3d987e3110a1c8c21a400b84e6065c04f8079003609941338013001622bc15983fb116e516c1a88093117209e4799815904b9002e00e809f104e0e341258201032e01e421080e30016259c15983fb0b72070c4a1945b06a223744a4823b02de085c3a787b90eea48e4894896109f2255a005c09f003a092c1008827032e01e4132826701da002c1fd80a928b605b44d040a987f601e4159801b04ca099c009809303b60d44474807d1c6a387414c80a883b701e4071838d084209a413283d1136a23947ab85b9038608ec03e89b102e2495a076c09f032e006c00994b108621bdc04980ed07f62682076c07905660fec07688e4832f09a4133801d22de065c4768273003a09a4133916f00f209940b6894d1382002e13c8ec30015065e1348267003a45bc00d8013031a3b0c4a68093080903be359935681a34d8c1d081971095027e1348267003a45bc068891900f2027c93a809f01a24fec1b18908813f09a4133801d22de112c068809f01de0be448e40ef84d2099c00e916f0891027e1348267003a45bc068809f0892247204fc0d1115609a4133801d22de246404f807904ca108c8918259296a4604131891511b203bc48440d1813e00749fd80d104d2099c8b7807904ca47cc0ed82810896112400589db04f252d44e0428184ce39020edc07904ce0acc2008fda81a303441348267003a45bc03c8951129a112415982b681a30be40ed826904ce00748b780790042004c06888bc84c7007404f85bf00f20b8400d802104ce004c04b8093229e13dc0d185a101f650ac11841db83b603f413380210026098a068c0d105660ad20edc40104d2099c00e916f03b611244ed41db803a09a4133916f0896027c891838d046a01e407180fd04d2099c00e916f0842006c1328013296a10c48c08093080227044a689ef11da1aac13c807d02de0dd467987cd0ed2085c0ed80fe81df09e403e80ed07b238da076c07904ca099c13c807d1c69027e04f826904ce00748b780790042004c15989eb01da0a04167826304d2099c00e916f01dd0a060768079056600840098d3704d2099c00e916f12323a1406689e081db09a4133801d22de01e41598919081a112c4ed843113de0be445e800713c1027e1348267003a45bc076891913d60a044ed8449013e2782140c26904ce00748b7802100260be4068854323e63a8a076c0ed0802099c14082b7a7f625740668e988503099c7a48265057503b6140893104d2))))) (q (q (q (ReplayFast.packedGroup 6 0x14742d948dd816213d246dc5f50bee14f246cc00f08bd235e261908291ab109427186f98b221be2468c72d11a1234e18086d491a3192c35c48cf825a1caa06cc61b01b1233653f839314cd215600b885491970e0427148c9801a0352463c06309111e2609f8788918b30cc3428ca89187325c6178685192922fe37284a4917b019414548bb8d72138a15dc2bb035d22ae4558e0709263b1a450c42909c61afc45048b9979e2fa4a728be4916f1ad41de9418916b350c9e548b3877647ea458cbdd15e6303445785ed26660e645e048af969e2f745798c0f181a4f7c5fa48ad8b6a0a42455ceb71d7e124470246f98df20ad235bc6b70d760ad2452c8a5152522a6780951527623e72453c4770c4d229653c8ac314da4f1c56048a389f245ea450c4290cea446a3e2c7c51ce5131e2638f24913f39ec74084c51cf91ae635e86b90569222e16385ef0645222632284e290eb14bc36e486d9fe24bfa430c6d309c5216e7cc8f7b091a3e1242bce2b1f32124c7bd4855803e062a0d2c0670349214605980fa8d8b402c82686c520a120f612381fa90734de482e8e65091a39a2411c0cd019229e240cc0c516d9203e54f840315691f0e3e1872d2831202605782e30581201e42f8a168ffb188ca8947d3818a2dba3e2c1911e551f0e34987168f7f089410e81fe8efb1ef43be8b6c8f7b103c2068b7e8f4b07dc0f882308f3f48f4206840f169d1e4e02392948f1b062c118478b848e20923c2d011069a3c1a3c1c04701a91df620c8c968eef06ac0d1861a8eaf0d147ba47558c3603523a9c30304610926094802883fb09240e481fc8e2b036c38a4745856e435239bc12d03151cce0c185548e5f0d34828472b8baa0c7a009c01303b50b261f382c88e5341bc8e991208e3f0b64389c2d71da91c2e08a81b685ab3d3c74682d51f4115462e18028839b07440e68028834b15448ae419f808a067c0d2861b0e16034c0f685c080270e5c13c80128e23109c0be8230886310c49b1415d87864e1a0a6c14d02ba01e22c1c4b70df6160c27a470d877650021a7c317069d1c2e005861b008a052c06947098b3e174a381c5a10ba51bfea1981b48d5b05fc0d8467b80f20bca032c06500c208c209ac1350cf64b620c0d2c303021482353c60d23291a960f682308d4302dc118468b8496463a2bfc4bd097619142bf4681a84a38aa2ced0a1173e2a5c1cd8ba280a7014c2ce406380a6018a33bc053244119d6029946e8127014c049467380a6525a335c053275119860298f928cab014c9f2464f80a6534a31fc05319a918de0298c6c8c37014c9f345f780a619ca2fac0530cd517ce02994708be3014c8d445ed80a63b5a2f3c0532189177602990428bab014c33a45c580a64a3a2e1c05325390ae602982b88b83014c88e45bf80a6222a2dac053228d164602990f48abf014c86344e580a62182092c0530249138e02987368463014c11844d580a619cc7c7446b80a607b49a840a980a6018c24240a79726179a029c05309161392029cd6300a6376405485b5014e16446ab40a989aa02a443a8d2d2686347419cc111262d014e27284d51ac612846e38ced0abe01b423580a910ea16fc2e185c10a12149429393291bd634b46c1803b09c20ce433087eb0fea1fc4a108f830ee6216c362805309c6214494f816f0466339c86d819a8b6b157c09c844d22b50ce62af80a910ea14949948deb0672360a2c8c55f08d60a6426d455f9b2613542df85c509464cf2272d31909a9130624984c089ab13546818d571ac611ac30d82a521ba181498444d59a06170c2e2848b262a358a260c2a509b50ce63068338896300bc956911f096111ae23580a910ea14cc6cf8d57068e34a2235c46b1ada36ac16c8df888d711ac6cf44b1805e013c14b808888d70d246ab4459803e0b1a22ac00d24b111068c1829086730ce48c5422f845e0ea41d18b14845f2b941d28bce845301040b44221a4fe331a106c03b2325046613b93e8815302a42df8455023231142c2872f264202a42df8455023231142c2822104524c6c2c841198b82170c08c91210b7e110208cc20d0b7e115405485c119b628dc51985c519a6170c66b8585044208a411784c10a5a4cc467f852903fa046400c8d770bda170c2e28d671a82349c6a5803b08b212c43f585cf08d6351c2818482898316fc2e0844188aa02a466d84e509aa13046ee82db088113962df85c108aa02a466d85c52232377422082d91b32157c6ce44d59a4a343c68b82cf0abe3442117c22f0b2111066a5855f1aa108366ab8d7f1bd502a610685910b82115422080a909ca13542ea85850b6a1cbc2e087150cfe1a442f88cdc8b6b170422a820d0b22110405484e509aa17542da85dd02e21614397858b05f229ec5a1871500fa0ea434892971711135610684d50b21177684d8b6e89cb4c9c56d420d815211542e0820d071a17740c7882709ca0ebc30445dd841a0e340548455104e13542ee94c3193e2c5c1d68c308bbb16142fb44d58b0a4c8a106c20d0b0a4c72106c4d50b0a1cbc10685dd21da2a5a106c22f08aa1704106860889ab170422a80a9045e063c2c28221045213540ff45619592162456244d588aa336439f81390ac108be2c29324815308bc05487230bea11542c285bf0b8213542c88b850bee196c99c8b510be618dc17a8b6e8c6f) (q (ReplayFast.packedGroup 6 0x104462049098ada14f2483c6bf24c51ade35b84e291eb1bd447a490586024d5a47cc0b9097523de1c691c891eb1a7438b48e38e221ae431f48d987460ec454b48cf8d2222ce48f9356865b1bcc271429d9c7e2814985419b82e2066c1968774852b0a547b08f37053a3dc214ac8b305460a547dd48cb9dfe539a45ccf6320520a9472945b584ee0a34186c30d0b6916062c08f5682d305a458a83b1164922ce7d88299201922c60e7857c915f3dbc72d82a520a5229e16b82cb1d3d21564778b55081e2d7241cc5870b2a2d2240ac40116a91f161fa840d16d118263048bf08d27164c349478d87ea10345a942cd9fae3acc1668f6e8e6f42a41b2471f8b821e320c7c18f165d1c4e18b88b28da3163c2c58cb48d7730142c78b4a8d2716645a54681974e2e845d48baf172e20545d6450584e214141d183ab163114162828a968be70ad42e1c6bb114d14161da83b115f9140e212823083fb07f471844fd969a2cec1cd8b3e890718749b587a083fb07f4725435d9f9e3d84167900e824b04942e1853c85f30e24a71838a85ef0bdc70e82d31c450bde16782d91c8d09fe79e8e2884cf3a2c38f8eb083fb0b2c72f4185a8463faa0b4c3b5075e32520a4cfd30596403a0a3c6470585045e47b88f916ca100c5b9410d996e50b45ef409f887e051a045c64709c5021682787131f3501260898fc9022613f4158808b00921ad421385050a060be417b8115021a045c2f6864705860b141f183e70f8a005c1188483010a027c0a488ab06fa1b6a04fc2670da2238c1b686d4810b0ef434c81848093044c7e4809f0116141428184fd01fa045417b82f9022e0124158814904fe0f340c6835d10be05a4430842519ee087c47a88d91e86342469e8cf11c863a2404241698562052436a86b1051a22aa0a4cba5179e2f945f08b99080e0522024c09f022a045c17c810d05ee022c282850309fa17cc2128169079a07f402445f391ea236436841fd90c2191c16282c3001e074411888251b1a1b440f5c61308bd012604f811505f213f4281850501160bdc08b8169079a043436a947d0e6a1ac4240828d0da222ac2f9804903d6233c0d7404984ce06840928049046201ac05b802882d31b6c13f86dd22621ac4359848102d21b4446c85350a5e1a440d981fd0f3e413c32988b08be72eac5cf8b971bde2ea204fc09f1f910d7632388ab058a005c145409f9a32140c282808b013e0bdc08a811705f21a6440583c9071a1b54a3e872d0d620a341ae92eb115620e21aec2c110aa195204fc09f1f9105a65dc8beb173637bc5f6409f8116140c27e82f7022a043417c811710160f2404f88d90d32109436a947d0e5a05a41b283e104621cdc42a800d058a178422f416991b243bc1aa85e11b09027e9f686d11c4e23d44558425013e0d6c349918f0f3d027e36a947d02d1022e08a811301fa13f4281850505ee043417c81170116027c7e441698e5a17ca04fc42702d20e341ae87c5013e1c4405b83e703920b1427185f30bc20dfc45588390da243bc896409f86ba0e3442f826707aa0c9418b868111c6120404f88af11720d94455861306fe235245cc8e321de22ac2f09234915f0f5447f86531172463c1b2869d115d22e61ea939b0a62502c38e88af8f3e22ba3e2c42703121afc11883e709c51a0650b838711da1b442cece270902363496143879eae389c6f0435d884e0b0c32a8647119505a60b4912b0e2105a642f859d11b20d742428f4b070e109c242816912021f1434088b89203240456f46819d820b6c340490195c60e9c57848b99c561bfe16d8e0882d323642988125009244dc0b4435d862e0d721c3c38706bf3e641538e2a86bb0d7429a835e813f39cc8498f9b013e41ea2cec85f142e3d2c242408b82263f2408b82f9022a0bdc089808b079e09fc2ce83cf090b40ac8648f628117045c17c810d022a0bdc08985050a0613f404583d3090a241447188d90dfe1b040bf94348dff109413384e311aa0f9c1f18613046206841b2448587a60e342428227084a33dc47a88ab0da24a2c41c448587a60e3424286ff0bd20b1400b81d1051608c441288ab1b1a3d0436888388dff0f4c242838d051a22ac37f83e70dea02a43688f4111711bfe1c684e325d620e436881a527da1bfc38b879e915739747a182d905ba3a3c6fd4839979e2f7c5f28b410b2a4cea242c2c30bd2191c48084e2811713f4281850502260bdc08a810d05f2045c133808b120a238c46c8425090a20e436088d509c6184c1f1835e9073045c08a910c890b21f4867408b84fe217c41c88f5084a22ac04585e90cea0b141f38017104a120a045c08b090922ae43e8ea511fd09fe710827f115633d41f388bc91b30b0c16085e111b1238e2ef85e911c524162f785e311c5240e65a91711915240616186550bde05fc36048398da220e2455ce2104fe240241ccc611d4a2f7a368c6d110720b6c45549018b6a0a3247fcae717e22fcc2188bd091fb23dc6a948fb850a14f247cc3f5081e2daa47bc40d0832100463f48f585860b042f4919a91e723cc64b840318ed23ce20783f5190923c62fa85d506c923be2038413082a2dca41bc653106d23b664591c9196923ae115821d036123a653a807f1681239e545807f17cd22964528abe91cb04fc54b48e3a7c2117a325c64b0569238605b82c691bf) (ReplayFast.packedGroup 6 0xbac90944d38a9a504a1d6c4e30cea1b021c9c01700323a6c031438385a60b647a3427182261e4a0a4c1491ecd08be096832281db01240768271072622e4282822f07560bd45348b031602001c57a422f845e0e4c07688b90a0a13e41388049166e0e0c539439384e203b41178af115de1cfc0248a67048613e42e88ae707262ba21c1cb31166a032495f87610f66388417a827712c109c602480ed045e433c1388d7909f253141c183ad175e29f45d4936307270324a8243838a0a302c5458bf901924afc0c3884d0b9616541c142a1854239c21c1c827169903b636e86230d8608bc24586db0d6a03b45d38baf15be0e0c398897d0ca6246420c882716710e0e8148e531ec60e0c91990dc81db08bc36d86b50dba19fc31187f309a610ac44f86910092233412184d301da104c20a8827169d03b60768af315ce194c2c98d7c81db0e4c5e08bb90ca603b23f9c48b0dba1b0c8148e531ec60e0c43187f3087a405429a8f08923319fc0768ba6913f2bbc1c98978857b0af417d44d389a6246239acf4d1f360b4c7b6462392f608bc02486db0e5a1cd471082fb05d6253c00b91830f063f222aac0d71c010e7632482f2845f188c2c2822f0aaa0e7454b8baf174a2b7c39f823f0b9a213442981870fce51d45d18049113d17b617a8b96873b17b41ce896a8bdb0e741a44555845e17b454b88b90aaa18c4024949b1ce117b61ce822f12ea22e21cec22f0c4616141ce85ed152e2ebc5d28adf047e433c4a893bf109a01240c3889f94fa0bd403f90ab172d17b6117839d219e25dc282439d845e22e4282889f0aa908be36e822f219e188c2c2913112e60e745d78adf047e012453e85ed00fe1cc42e582f5109a2e5c0c390aa873b433c11789730c4616144b48aef073a2b8ca6486db15c21acc575804914ce090c2e5884b105a47f4230852f1d9525a689880490bda134c413855381ae00da1cec40722e10e462a991de845f433c11794c9073a25bc1c883a9160d21b629285528c4721b44b48623219e141444f804905ea26045cb8a97175e2b7c53e8007298926064b4886d219e1414311889f12ef0bd44bb8af115de01245338add000e2b9a4bbc04912ee260244fce2105ea3bfc7658613217a00da311c86d219e155644f8271164a0eac57f4553a182429c2a985550c464dd2436d0cf12d221b44b9822f12f7388489894c905ea16d24b9ce2122620a0c2f690a7051a3b2c1758613217a3f22436c86d045e2e94572839329922eda436c04912d221b4348897290db01244b4913110da2bbc36d85ed0d662b84575897b14ce090c39d85d1109620b48fe84611d96184c85e845f15ce00342c980c91c4921b6898869110da17b4269486da9921b6c46686b300fe21b41a08e2a930338ac19d8e5892fb1a445d9497992f22f624bdc69115e525e6a648bbc92eb012413883ab12ea2c940408a7292ef0eb447349759cea0d0c715489f913e2f9a4b9cbaf14fa2ecc5d28adf0e7601fc8f28e2b12e30b6c739496f95ca0e4c5db486d872601fc5e08bbd17761cec0b8886c873b308c57f839d174925ae9d68f6d067e3e723c2c7851ec125a64b490ce86933d8c8058349205925a636e803704aa14124b3c12d0641095612a882701ad259629e856b0a8115de2bb853a92bb257464b841716d90bee02482fa92c704544afc93121a200da2fac5f512bd2576205840916fd1c664ae848687ff325c64985891921099e8bf8718810b31ec1ff8caa806f021401b82668cef2f448e48bf089bf1cec91441f58c0a0a6430e84de83df01040fa81ef0ced258659a91a315f500de16e80368c1f183c84a4195832a30c45ac84111891257e3808860832b0654650841716dd0656204819492bb449c33a421b8446086a48ac5df232104b609689148b87170c06d495b976e2f145f349578d6a1b5248ccae1071e2b8a480c94b06d9227e5d283ad15c9134e1d494da898f227c26384cd09a63c6225cc88909711f065d191c9175d140e29e85411e0615ac9974131826204b4281831c845f246411787c1185d1416282890112a325441d993d292a3535c5ed494f8bda22b2114c419081a30da095c12b04512536094941491bf237c29e494b8c8e21824a4c5ed0799251e2ca8b7e928713bc98392649177109c45d493f87c234141914913922651120b4c169287d24f639e844e80674fe40198e8a8437086c0fd4447881a111a2d7c17d0b5d015621f8054927713fca74431980160c623c6c4070f1917962ca85e481231d04048493988324aca386c67126a90c360be870c82f7019c0bd428384ee0c32130c26105050a4e2068292926f4edc6f0493584864caa499c6bf26e50b469e482d0868f0d1c1a48f0c9263003c882492f81f608c2496c7690f59192e005864a812702cc049492b8a7a15042d385208bf7003c2fd4913a1d2244a3c4c2330f1124a60dd92728f830ebc57f43119b2a1f041884927a7ee1cec65649219242249c1d388d917e5249e5e883ab193d24865d388d91861247658a813f16d9246e2f48017051d24661178ba4922f16cc2b7853c918b231465542ffa7920bfa48ac1310461244e58b8397161124465b8839f16bd0fe61fc944308220fdc5e643f9969e0fe459f490f8e7a4892198c3311e263db419a8ff88aaf060c2ab490d982e09e463448fb91f61502485cb57185e))) (q (q (ReplayFast.packedGroup 6 0x52cc08b425b84b6150429e891709a64a6c03188fb0cea12220b6c0d70a9e0c94245800b129a0d5430a83d30daa211419b830105f6110437e82e1022f045c72e873502d925362a784ff04b613e42a0891707a61b5496d8963094a018c3724909a5e20d922a7c95f0a9d237e1608fc88a9f0ee417a8437084613e4252855302ca150429e88db0b4e1cdc1b284cb0cd6153c890472f91b6229a26fc67709be2b1c6708c9d165e334c03e93f7089d0b4e7a1828105a63972325c8df0b662424325433da492091c19e4557898a09fa26fd1c909bd146e00f851b0aad0cbe19790a50e5d243e4a6872a91df103c487422991de08a2395c9a70e55265629c835b0a6d244606b80451221250e548933b1529024e014801f012619ea49fc0ab01f5231e2fb83ac914f134c2a088a70a7921465328ad68ac7158c4ca4693811a112a2f2c23b0201176e31284a48ac7176c2b1858718a515c63498851169d029e2b880a7170e2e542c68b908ac3158456688c7158d15862f28560918f163456948a78b6615b41d647e99e3a30c43f48c4490a3165460645e58b26161c56742f185e221420a6c21d045605340d8446b86021b6a113c22708d50d8e87283628ae317942b84855816e24fa2f9c4a112850afe39e948a81e303c415f424984d2092221fc23523e10fa62dc83e887d710fc1f5446b843211aa28ccc751c190cfe28c85f282db05b475642d5867e0b523c6c4130f1a0fec5b242298452215240ac00f26911e1620383fb082a31fa3abc16302a600a21a5c1ff038a072c290421f843e0d2a0b6c4db1d0a388c79b816d1ee11cde84387368c9f193c271434ba25a129441788c6868f1e3440a8c26867f229c166433d811a0c6219dc34706760cf43ab8ee2867b0cfc19e8eee868f1e141a38f6906963b824d9c08f06870234014433b86820cec1a18f1693630ec41cf8a988e5f1cbc73593b31dd515c66128570935f11243f2472f9e261cbc7b649ad80ba06da4d5c42725c126a693790308aa3002c04988510aa1269e212831a86c7002c6ac836291c70f5447183ce934b2db42c78c908ae3338c2c78ce8863b15c418e49a3a7fa1502035c06b00511ade11c85d0847f303c60585971699034611f80d08b87170c35b432d88460cb42d291668577094c15d41818bd644840c049a1981a2f74607843115e5267e6148c2f07ee2d5a497c06506fa24ba1f2c225043a07ea1bcc37906f60f9402b823090df429c4379302933b0fcc5b3499b853a23fa35dc8390d75143628683ce917722ec85349998cf24a321f2c23107ca259a042c08508160fcc644499781d243041e749958ac6315a2bec1cb0af919ce37a86729327460c14541338266512a4c8c421236d263e0638102931b15d433743378792258a199c53d040a22a2197c337065e0ccc8c2432fa00e0cbc7ce4337a0a23fe419b8f6c826304c418f49898776258a4c1c15b2289137e64c8aa9162e328403e84de92f71914885491183e61d52335c1f703e219aa327c64707c6116432747d38486260a27ec91109f91f163e28c7916dd18764c4933b0fa5013e027861d12f5262e59f80c71501244648883b1072e2d8a4c4cac7018a2e1a2a1c2430a85233640c917111991b1e39f91690e7e1b1a054c063046202a4079802880d70adc0354987a3fa2f52350cba317662ce46258bac816702cc35049858c3647e2094c1290c6d208e4118ed892c301244b0435f8d620d7a3e9c7d31551206640c8aa692bb1cec6e4922a8e030f8c38049198d62246239ac7351686031454241fd85ee07f246ec0ab11b9242e4ae890a81174bbc045885893073134888498180f208c21aec35d17ba101c5d9480f8e2e082ca2e4383901e103c1c1497d8c4e23521c1cab507ea2a921aec415081e2e8a0a4c14907060d72311c6231636100c586497ba28218ca4bccd5927951a36346869b0569134e29e854f09a525de54087e9151125d62d5945492e7186c06940b5816a03ea2b3cba7178e2d0c5fa856717e125be1d88cca917322e45e78ba5074e2f9a4b5c2530a62174a4b4c5170a9a12e24b0d0f301ad254616b8e0e8e03191c38040ed809203b2240ce27090103b607690f30aa5246e2d5871c869325ac1a440ed81da00da0d2c1a509e9141e024850681db03b40d9815b1b5915660bf8de10ab20a42143c28705f5246639686af0c95236610e918c89cf139c54548b991b232541d58c2e857f0afc179487da9e203e4a35486f8a4e38e2240d36d0902363431083888e6b03340648a7482db4d1494887a3019221ba076c0ed101605b2360c487002e1b021afc6b3090d0a86262908084ab22e41af82a3054105b60b680ed1146061639a818505b20b3c7ea416d806e05b4024825505f621f43c98507119303e4179487d84aa0bec0b680ed219e05a443e8ecb26da246c17980af0d8217a44fd88588d830124464848682db00dc36080ed064a2464024804704aa0bec43e816d00f21e4c17946c181da0c9448c8037094a012406b882705f621f49b6891b05e627ec360491ba6da08ac88d86bd07111b060248859252a17a400686c09233122c7298f631f6650c4814860521ba187498448cd957e03145bd44d38a7a134c2a048a385d6141417d834f0586246c160489f914612923f9c2eb1f911cc617982fa8d83129427c84888c47103c1fa8b128a0b) (ReplayFast.packedGroup 6 0x4442f845518fde435a0d2c22b034904c61df82510261153e02081b08a6f08d4062919e8a4f04540764521848642aa1bcc3790261147e01d860d0fb1014e024805286ab17141aa451da1e6141a286c84d042646ea0cdc0e5033512062408de08a0b08ec03f8741076649dc8e744df88c2378226ac06d01d90b161628fc889a70ea495143138626225a268c69d041512ee3b381028973026c07644b18b4609321d0c59f0a2e0e842e9872d2739025e0088019012d099e133836488b30074936938e851b0dfc14640d197ca2b945f38bb70e7e03420f1c235018e078a220c987176910a6451829c8097117402543f9853a0fe2211c64f0dd10f86005875685830b14160864725890eb632382c48727408489b86548703132482f437b8ce61c5a1b5c80903924b920c5c0670315060e10d865504361712092c5410a7a04942d387a5030614821aac96707150d1e2ea870109c5052e0a581b0867f0bec1df828c859b19d424342c99eae4b0c2444231933e02e611884091339015e27a80b9059a015a05bc0b700ae191c164433d80ae0f9c0454337a54a42fa014c26500d200a2180c2dd1c450b362bc84be825b02dc09683e1111508c69fa8b6c832b0b2c16c8fe08303101c2098b6c82c7133c46b41338ae623e2097c8fd1cb904ae396932d248504a67b990371cbe12c47de41178f1a0d1a07acd190461036606c8fa50c0e3e9a06cc6050c0217fc7d440b59f92141445540a184ea507c3074093846204b442a40538126045c02980b5022e04ac0d480a100a6024c27c84a50e2e1c74467872d0a4e4c0c28640b581ea04a4487837b0bb902860298117084649e4050815b0342069c4c2812e80a7045c04984ff09f204ac0ad81a1034e057c0a7805301ea25cc05a80f502521cac180837b0b66029c25c84e309a20f8c0ca82cc816b0efc395405380a6058c29b8117025606a40af81a70342056c27c84ff01260e344d584a512e602d428b8969014e1344a208195115d02d608b812b0342069c0ad815f0126014c4d5897302c614dc2fb81a9094a053c27c84ff0a42227ca5988fd01b20cdc09980b481b3134472e856680a7058c29b8117025606a40a7815f034e06840ad809300160efc06c82f50af6129402989930c2a148419f854d0b21058e08b812b02be056c049852702c502d627280630169058e27f85b3296606840d381a901b223f42c284f9071a265c4d584a5113e25cc0c086d502c61b9210fcba322e22eba0c0c9ab0b0a0e341e792c30912058e0318573142e3974a2040d988460364097c2f50caa3f22095c09306aa02860c089a30a6e045c04980a1043e0f441bd906f0b2204d40978615126d02864d1853709f251f436a83150d5e148409581630142529c8f1412b8256115445f421f87a20bd402985810a42087c176c04505c34a540c2421fa966028440a88de8303024c08b803703f225e20b3c2d30d0104be890830120dd045e049833d022e0dac4d588db025e458ca3e89ab00160f3c35f85bf0c2a0ad2097c11701260cf41b589ab11b6082c29e84f9119e148400f84bb025e00644d5800b22420bec1e7861502ce06ac26a82ed05de06041c541178a7a150419e84f909fe024c00581170b660d544d58247043e023404781a305f61854181823105de51fc17694992242060436a850c8303246446883ce822f14f42a0833d09fe024c24585170b4e035c1b589ab0302227c252838112ae0bec10288a905c2045a0c0c18105f50e062a0853d0ada138c2d3851d12ca16141c688a706020dec47e88a90fd10dae19e809306ab0dac1ea41818852060219ec4f90126002c211853d06aa0cf493c820b086e0bd446d87170de20e0449989930c2a170a1c0c4d5219a14821aac541084613e404980d7099635dc17a88db0cd624ac0bf818928fa0f4219ec53d0a82108c27c84ff012610dc17a83550b661a2c1f284d528fa24cc1e8821f011e0cf21aac09305ea10dc29e8541084613e427f89650a2e169c28f856f0ada138c1aa857b07020f2c4228393094a170449880fb0e3d0e4e1c9848886ab0c041aa43818a8214f42b6851711b60f441d684a5011a023c2a88fc886ab1af41c086550c2a192a180d0f106f652ca0b3c4a502ce1884244421f848e52f48f7821f024a17ac495425b8cf60bea0b6caaf1562162455a415587ea103c5e6409382aa05840b6824707760f1400582fb1a32096c5ad94bd12a60234047809284b734640b088db048e24ac6bb9086830306ac0d1808f030105b60aa81610a7a15041dd84ff02da145c2d988f5121105b60aa81610a82161429e83c509fe0e3417d8d1902da06ac0d1808f0302082c47a84d528fe035c50b861d0f8a3ac20c0c917253626020b6c1610a7a0eec1e491ef094a227c179872f118e23d4378845911f5059e2529121113e06049d7415582ce2624252842702aa059429e84f9001617dc0b686bf09c618542b28647030905b625285410b4e14f444f892b03024fc20b3c15502ca153c27c83d328fa1b5442289630d5e12949f8892a82ab153c27c84ff01ae05540b383bd1312129430a8717101e2e3c50b899a82cf05542a788cf07a5055606b854f09f213fc1c6848b02da109c1de8989094a096c1aa815502ce0bec1808995066e134426f4337894a13e442f8969113e19ea180c2e101ae0c942d9886f022f)) (q (ReplayFast.packedGroup 6 0x18da2f8cd190c3517b668c85f08bcf346441245d59a32179a15ccd190571170668c85c08b7f34642df44e59a321392271cd1909c5047653d8b89170204745c34265971e09922e9c2f51dfd173e02f93528b8708ec90d428985120bea2d6c23d1bc9168e39686f88aef0ecc9f945659a32091c3a9455f9a32010c25192f30bf617c42f08613097e219c2bb4455808611522a3d31109e914f61818d7a8633091c18c410f9a32043a0c0c181185e10345ab453b8c62168a1e6cd19008e25ca1a2c24704960f32119c23314ee21420c8c1910689020ea498081010629ba28fc4ef2215146e0298506824b07dc058856b25f651fc2f78124866f047c19b4515846e028a289c115091651844d4450da92a29e224fcb0f1541115602f849f2195043e08784548a170b64776418387ca060a276d1c70f6d13ae18086ff12a244e2180cdfb060238c226bd4e10715109e21386bf0b7d036e06d871a80ef01dc2668ed300ee131426b8f9905b240d226bcf99059e0b6408987931fb1131e088819f098d06b60bf861b035901de03b8f90898f128c9358d6502ca089a03bc2d9208900860108076844f34641134131878a04c2257cd191221125e008851a833f34640cf449580922232116cd190abd055e08a815680c3018411642f180c20bc2233c1f31a321a92199c32506650ea6213892e84cb099445d41ad809206b20ccc3a90331119668c8984868b0d148a6445184a61c22212c0e5037a12a40f1877f102620cc275872710d5105e28692968807256c5d24233846608d411b8a6a87d7105c5ee8bb308122d3a172c7b305c90fa61f4873f0e82324a1f4cccb0e8632521dbd2df0e1d0ca6880832886f302c4005803f06c60a3415b87a48687471406b42bd807e529a15ac2b50b32164c5bd42b5928e3332146c0951aca016402d87a4842b216447081fa8383091c005883d210e26cc89641b78f0a06dc0e041ff848e002c0ff8203225a02b40e2803f0685070661b83f5185906de201840f184d05d60ad800b025206cc36e9131251a368434586db0d620af41b64157894606da094c15b039220f40948049048e068c33084250af104a60ad94bb02f2091ca7581570e1a4e9c09483cb05f60bac14e4157862a056ca5d81790792091ca7581c90e560fb2094c15b23de0f24123842501d6055c0ad824729d652ec0bc870d0392109409488bd05d64e9a0abc1c902ad04a694381c90252055e18a83ec825343cc02483c907960d740ad838d0392091c0c686d321e207fc6bd858527da25dca209447025213e43298bfb1812055c5ee414380aa2e92080c3d301d903c632f83ea81d717541bc40e786762a5a060c2910bd608ba03bc0f1056901562e98ba7009229f412385c7048618042e5815b109620b402a8077176616c484580c10d5a0e3414687c0818316c40ad824717560dcc5cf84270bee0d2a03bc48b174e091c0248a7d02b6090c30085cb109620b402a8077152e211c4198d1901822eac354854901d605ac5d681af0396169c2b293aa81832e9c123804914fa056c300873b0c3a20ba03bc04929d62e7c1b98bab105e1ab490585ac80ab07640c684c702861dc4438876b174e012453e82430c02056c2458509023e17b402a8a9701d22eac28580771766145433f86870a7a17f485e8d75249101de34885b10a7501565d3804914fa180426385ed023e07640c681430ed6207c12185cb109621ec0ad82470e7e0154289865f0c1d01565d3804914fa180426385ed128a250402a8175041e084c39f811f03b206340a1877110e21dac12185cb109a061c4238833109621ec03b84510b9e0304257810123b6124c28f92d080ef151c0b586a90e7e172c425887b1002125424b862d00da085434480e713050156354873f098e047c28481d9031a050c3b787f10eda1f3c3b58ba7009229f412186010b9621340c38849101a212c43d882d10a616dc4a2894109da119c1db8f31175a070406490b309b2041403b8054876f07640c684c702861dac40f83b7217e181a1dbcbb3174e012453e82430c02172c425882d0d5213b423284670e7e131c08f81d9031a050c3b787f10eda1f3c3b58849101a21ec42985b7128a250428581c10c0e1a0c3c884ad0c9a135a0e0c45109c2173c36780df03820edc3c042158b96212c4168847106603ac28586e11002083c10a85470ad20fa424a84ad0c321e42263cba721e62ebc300815b1e4e131c226852f0a46170a263c15b0c8e122c5d380491e4217eca3085f3007e131a323cf1b1c2a124c794461d80da42ca2e1c15b174e012453e82430c02172c424880d0a7616c45d985c30ca61372307c6630a161b2c5d5838d0d59181e0ec818d02861dac08f8ba7009229f430082431766145433286068a2b207c28a86e10c0f194c4ae46018b0e17b60048bac8b5b2e8c1c685ac8ba743cc5d745c38092032453e428d87962a5c0248a7d174e001c2f642838e5a0a0c14642678b62092c0b2869d06a2054413345a38e820ec49b3458181c61cfc04092108af308ac4888755007e47ba2b9c4cb0cd6035a0efc1df0285115622a90d08adf01749a944558eee24c2113c45500b2003411381f30b81105e2b7841708222e8a2b7cb3908162cfa150c2a1212115b65e191c9179106560ca80268acf01fc54241959ef206547f782cb05b2130c7f24565807e) (ReplayFast.packedGroup 6 0x13e4250800b0bbe17a42ed884508ee11ec235851f0d3204a429c872929e60d2c1648344825317dc2ef8049001617a448286b10b0a169c89381291aee087ca6482f50316195210fc21f068e061210fc29d06ba0cc410f429b80760a7433b42938db65374076428d8c5a147a144c525032909a67078dfb05b2380a12fc0490971095602c84f484934fdc367422d808a0a344bc40db8d3616c4a6680db28aa4ba206dc5b1299a430c3df94f30ce209a492180db045a1a4412a8647048e0f54124425586ae09261448388845b19c41258439299a0d5c9238320844f11fc23c8506833f018c3724005800a4ada0b1c0051321054e002874e80cb01941484023804623343218c97154e49c42a188490422316209ac2b5196a0ad409a8597197104d615a8b74824f333455f8b7b19261cf4091c44704220a4a088c2f505360612013c1b7004e4fb465c8cb3196a162448140958a72012404a838d21e2145c2ba80d7049a0d2c21b81b7004e4fb447640a9809202a408881230f7e035a091d0bd0092048a092c6d30c6e19840938626824714e406b8d7729e61474a39898d09e9044605486910cda1b4c024800b09f213fc06b84cb1aee043c4bd84a5008e1e4c294853d0afa10dc08892d912fa17ca088d3a7036e42dc1988562815301240228535294e02a427a8111021e1292088c51d116902a6024822b095d00ee0b182a0806303ac45440058152001401d8de30062355201dcd55007602a4088806d04aa048c2928dde824704446c48005015200ec6f18493024a342c1a08122824b133c6f34111800a02a46f18d55022200c62498030822300ec091843d09821fac1928335216a3604102813506d21e846b840a99a0204440548686800b00ec6da8613000a1a1c6e281251b6904460028d451b2e0b646e540a9822202a2092c49d217902a601f9476812b128402f809480cf019c00c804503da07cc0544115845a067c93e815324d500c6301803108ae1fb43a587eb103e16e42dd82a5022a143c2ec8632822b366c16c8dda800b0454002803b1bae048e2968d2a822b04546da803b000a14a46eb40058d0e00ec28480050c2614d485e8d2b25e6122c0928d00800b36d400287eb0e8e097a002c5b90b760ae441f81230a22143c00285d708ae122c2478687007634ac6808d81022201141168359033e089c12442b990421fe412fc4c51bc5045608a8de282b301245664125824a1fec3a68dd6824719a40918d4c822b123423684e080770b6c68d803b07020ae42918de31bce377c12f8dcd022a52b46804115807605646e281151a560e042de92dd06721ffa15cc2b91bc604541c08d2b1bae528441483398f3a52946aa42b9807634042518634822b04546f98d6105b2368a146c0d30342069c2f841158076131c08a8d010702197c2dc85bb051a11cc6e2428d80760e040ac85311b9a377c12f8de6824b16f42dd8f76822b04546ed8d4f05b2366a08ac52b007700ec08a812507020a3401883630572119c19c94ab1ba6130c1bc4467824a0a3401d803106c6045415c80451bda12cca538dd086f30e0430690d70fe2210c2dc85b70672166c3838da6857304942a0403b822a049416d83810076344c6df8db919f2097c15e8dae84bf13243fb415380b60164233403b86f20454005812508de37b4683803b1a5e356c01e84b31ba202c412f81ed03e6054c15c403b824a37b408a803b09660af46e8446f88de00f46aa446f87020ce46f34379824a0b6c1b1803d1a1904561bc811305b604521bcc12505b60de423743398c1a0ce21bcc03106f111be0898d1286f3044c1b1c3810c1a0b6c6918d1f0673133c2a89300824b0494146c6831b7d04963438381024a3404018828d1a560d8c19c919d0d4e375c3f5856b0e8e446423784ef1b890a366808031051a0ce62498de2851b0e048ce94a2824b1a1c088812509160a340cf833906c7379c6958dcd007612ca19cc11106c60de487984f10a0d04966f386870222002c01f8381067234ac01d919d0966375c6e6812506c512ce259880526fd1a1e68d82db9bce0b6c6aa46839b2234fa340c0c919c1045608a8cee88db436423644c5891a11b21c0cdf7070235aa237c5bd0b760144247846e89671314259438185b236a2080c72d094a1b94450810082c7058c1c0906a85430a8483344ed89da221233ac38d1e9619cea638912875f2c9c1d78c968c9b003400b86928bdb0904a344319848e0124a5d808d011e193418c4565907a071c0e04547a9e2151a0a5c03f03e217b2079c247001608ac02c80f30295153e0bf82470aca153c886453b848214ea307c0650c1d0ff61fe8928814321a4050466b83760f6a332d0dd005e3172331cbdb2392302a0d6cd190359049668c8124845f346411740c19a3203021bccd1906f10a3668c828c8ae734642b940b39a3202ca2bccd190af10d5668c8354872734641c941839a32060a211cd1908450dee68c837a859b346416640eb9a3203aa096cd1902590d1e68c83468cc3346448040939a32024a32acd190cd5193e68c87a48c9b34643aa40a99a3202a2325cd190e3117d668c85f48c8f34644b341ef9a3207ba31bcd19129518b668c88888c3b34644a7461b9a3223c230ccd1911b5183e68c88ac8c0f346443046019a321e2a032cd1900c9018e68c80628bef346433a45f39a32)))) (q (q (q (ReplayFast.packedGroup 6 0xacc1c48b6902d60d3c2698b588223012453d9487022103ee0858b8907822d841e58adb02de012453d8b4300fa0e3400992a30ef6061c07d8b750b86038c088c2f516a103ee0248a7b02162e245a183cb15b601f41e08b6102de0e3400992a30ef6061c12190d301f5042e0098b6f11ee004c5b791cb1712103c2038b8b0f862d6207dc4f91701004e5c48b87009229ec27f8b7509f62e040098adb00fe08ec86987610f6603940858b8b01f62dbc17a94c916a22d84a438b4281f7004c56d873d239e0e3407d410b80262b6c0248a7b09fe2dd403f823b0b5628bc27d8b8121a61d943bc8b6f15b6012453d8b7500fe16b45b086b5013617743e28e5881f70e64a638b6080272d0c0248a7b09fe13ec5ba8b810102004c5a882f516de076c3b0818710261f8c07d839707462d849738b5881f7012453d824101ca10d407d872323622e0a009c4fb170213fc5ba8b43009229ec0098b6f092a2e0c0ee888716c220743dd94868027196c0248a7b0102004c085811916c104261da8b4281ab090c17a8b430b022d4203cc38d085609cc5c4811507360e9c5c38b6116b21afc38987c52395014e5b780d500f22e24074947d0a5a014a03ccb6f0bf21b0c03c94f900a614ac252408d968602348b1817f04a206b40928b8905ea2d44147810920c606c45b0839f04f23cd41358110824b0f2c139410985ea2d445a183bf02030f145b08b5904f209ac7418f3705ba3d1206acb4301aa0e341d88273171103560248a7b011a01b407d8b8108ea15640248a7b048203ec5c08101086a1f943b4817f021220ec06e8b5109ea23242388ec480a713fc5c3817f036606bc896838d04a22dbc99d8b6f071a13fc8b1817f124a16148f580a700a61a4403c93cd29f101e65c48741009229ec12084350fca206c4278115170e10ac230847908ea2e0407d92051b1624d40368b51094e161403c912d16860354a5c80a681ab01b40d99163009229ec49280530d3a1a3421380d480a7014c22d871480f324940af814f02c201e409281a701d904962c2817f036a179c0e78997014e14b438e4115809229ec27d84ff17022dd408a80fb01022d0a08ac38d073612045b0411182c22d62084c0fb1702473c080c74309f62e1a07dc24101ca113c86983850e461d845c48813248a140206ac3cf0a02429c492806d010247bc5ba82f328fa458c33040d3843230d2058c25102fa37d2056c049001605fc886912f0362017c2fd810881173d0c1678280808b12ec888400392c2000c04580450a0d02a63298f42808b012446e80d5008a011c6bb80d70c3202a4055d47d125502a602484cb26a603b400581250309022e4b0808b0006002c05580a9015e049486880ec81531a5402480a90da6246415e80ec81531a5402480d70db6138c08784a50a6a14bc0ff80a8815713e402486dd0daa146c023879308b6529c48c40958a0e17ec879927c8117202c04580491aee132c1e383c912c6000c25280470f260bec33d861d0d320c52045c04901ae43cc02484cb078e000c28388dd05f60354a7880f9008e1a5c00586990daa234c3fe839c80cf1d042f640618e7e0eda013c04901ae018402484cb093a009c27c84a10a3e02c488b828d0bd205ec24494bb0a9a15fc2b9864f05ea0402030c49d012a009c27f84f90942000c03382f5015611dca5e83d307aa43040c486bf015a022c03088ff0512146a030c04905ea52f41ea83d30d7e062403080d305de193c93d9455258207f403e856081a73d5c1ab805280c352f41e986bf03120f5406980611cba1efc2d8862281a7193c93d9455032a063c96040ad89c6002c17c85a30d3e38e2055c04905ea41c46bb84cb03b2122c005889f0912177c2f486170bee02ac0fb8285015a08ac17988e3042a0c941eb86f507c6034c0c680fb1e86397416c8f3904fe083431d8edf08863ba207dc18d20e2122c07d90691e363ffc3cc8f7a81f7136c1068eea81a7266c06989a10ca621ca069cf431cba0b642ab8f38815b193c8c4818481570e3414d4067812a13e40338049099602ac24485e9269a0612055c2fb086e012426580fb0156171497281848157088c0bd81890846061204ac4a101d9009e25080ed093a009c0f981ed00c60f84033c0af0309009e024822d06b6014a001c0490006011401384f900ce43946ac80d30dca02ac05686d50db60d6c2724067804e13fc27c84a10092000c04a81f303da067c14686d50db607e4022835b03e607b4033852d0afa08ac348819f0092138c94a80eb274e449c0888eff25820b4c0ca8608822308ac9b082f280cf012425740278092000c033828d022a025402286d50db61a441ad8533045a07cc12684e30a0e13cc94a80eb274e0444296857d004d019e00586b100cd0256005849d217a14d42ef86d500cf0d7c03390e4800704a400190bd25a6177ca3e86c08007233c09482930c32012426580d706be138c36a86990006169c0048094800704a402484cb06be138c08881290092132c1af86d50d2a1a6414680d70a3a43cc6bb88cf0b9e002c00180270cde11f446a400382520124265835f0daa1a6406b90f3119e000c2e78585043d000e094800b23be189471385d329021acca3e800309f6138c2df86990b221bec2e7886d004d04a6094849d09fe13e4250800b01da146c3308184825336b424e861909fe) (ReplayFast.packedGroup 6 0x31411c841308022a5c5e59181069e2bc45df816f02c60462095c14702562f6c0a78c0f081e45c42c98bf2830716fc163414f904e149c5459107180e2f6c3a180ed00da053c8598bf2829f161c5f941478b8e0e34331812b80922a2c5f9824304960bd45ce80c901c648bc3b081870f6621340958c0f0402301c2c385cd0e460b9c15882b324962f2a095c73b2821046617a8b9c81c32bc44728b4c811b0464a4e8ba480e701cc07091ce80b344943464013828e0164580814f15ce09ac17a8af9011a0124537801301e22c441598f4904964b941618183025616fa009c18b0025051e046805916020fec2098b11002603c694380db24f1023602c8b01029e01245378b3301e20234573841504d6063c009824b104e0bd403680491cba051c26580310515051e0368e5d0506012427c84e3016a3f240a383e707520df4059418f83b2062e06280d71d09023659980591602053c0248a6f15ce023449882f521a210541358e85018a004c1258e41030607bc1c940f18092020c04d808d95ce2ccc02c9439160101660788b2f029e0124537808d16621cfc02c82670d3a004c17a80c515f20cb40718b2d0b16546a02cc04901e2062c0468b3114de2cbc0a78ae707722c24355838d16661cfc12182f5086e2be413c87b51622154c0b2925d0b0a01620c5c08d166203c4597814f009229bc413801305ea03143e98af8811b03c4597814f009229bca4183c70d32004c04682f51666031457c873b01c60eda078c14f15ce012427f8b1d0136020c0788e710c622cc20a7c675162e053c8e48b2e829f01245378b170482053c5988ae71e96028c3f287690315053e0248a6f162e13fc58e84fb1652063c35986b516562c24231814f15cd063e02484fb165213fc0c78b1714de03940418a11032a2ccc7d68b00832b039412090d31422061c59987e3238a10b42048012831f0e34339418b89fe2c740ed84fb1651016e02484ff02ae026c02d896b298106261348971060105ee00f80af0cf505c630f80ec814b1a74052414f81ca02041cb81db239e1d8439191a082630b943b04109974e2f441c78bb881ef1294765840281770ca433740b78452005a019c03300724fe202cc6ab2456212c3e5887b28360bf495786ca80871cf4449832680630dfc1bb818505d602dc40440178086128c0f58017006206a405d4031809203dc2518507002e128c8d281ab0016010c2fd82b721e60f3448d81570b82016404b89ad08be17842f18451006204241b290f302620bd4162413190821cd435041098262513c12d4017802e039e97a86dc802f128c07385310a6a1c7407b86c50a56010c005870b002e017c02e8733052a2fe46078c0117ce118c81f903d0e0a40ea073c0430946117c30980e681ef128c021800b1aea17842f18613234a05c40a780f70baa05840d486dd0d8a2a5c08481d103aa073425f815482e346946ba861301ce010c0b881ab0092157a073c3670d8a1b7407341779e26142c7974171a196055602f8254825306cc0058c6f007e1d12092c0270949020ea4980830ace2b9a08ec24702b620ba08cd49b293d045618d8999063d00c61928031067504464a483d4821731c495d8ce482130c9421d40d589ce26c406a410181ba17b207ec155250503ee20f841b083a316a078c3c7097103565458ab3072e2a7205dc4a3234902c602390de811b247c36b4079801a005c14382fe80a706ec159855a803b0bd405d40138162004c03c804914f6023456d801d170605c45ba810b239a014c5c340b1811a2b6c009804914f62d0c03e86c309fe0402046c079011a2e1c07d8049011a2d0c00986c3016218c45ba810100262d0c058862f0c5618c417a8b51009202345c38a7b00f200745c186a9124601c414f951116c205dc95d84ed0f9a1f2432d8659106221dc1b991fd01e21902058c04914f602345c38243002601e400e9403170502360248a7b1686004c00e8b830d5213fc5ba8631010214ec5b782f516a213ec5c08463102d01e6046807916c10236009839f168501e603c8b6f0026023456d8b4307562d640b080b0811b042400940798bf2004a029c4fb17010076009801d16de014c1d9807915b5014e0098053170e0074a248b6e80a7004c00e8b6f00a62dd408a8adb0092141453d401d811a014c5ba8013003a03545c3401d81fa014c5ba801d15b601fc0298b75002600745a1809b0c6239c200ec259003a2d8435f818900a60efc931910d05ea232a00ec05316ea004c0248a7b003a2dbc5a182f50c62085c040839f16a22e1c13c84fb055a2e043d387b3290d0076029801d15b6004c08a839b28922e1a00ecb75002605bc20f804914f6007411d84590eea0bf43d981110e461d0439c8b6f17160bd45a880e305ce054c15882b30372523c5b441118026012453d90bb0c622d0a085c0130e7e4864046c04914f5014e00984ff170e02345b7805308622b6a046c4ff009229ec00986c31686023456d807d020313e408e408d9686458c0468251035a0bd487c910d16a20cfc08040fba3922dba009cb890216004ca588ada8027004c5c084f9031a03ec12f401381f613540248a7b0026042c1218b8921a61d843d98b4302222d8408c81dd15b504665c4810b01f6012453d80130486434c3b087b3168604445b086b50eca1de407282f516a2196c174923904ee)) (q (ReplayFast.packedGroup 6 0x1492e8585003600f45408ab115322acc318832b1102213c065403d8036056c123800524ba16148c780bd009207241dd83c9078a0e34879803d00c2319c3558bd9010218c41c681030eca21ec47a824880c31cfc8888061008a212c06e8081105a21ec2f38bb51efa1244220403d80a632a4040818b0976172a00dc04921e60e341e483bb000a07240ad824724ba161499d801b007a014c040848b031e01ce7158e5905b239ca01ec24102b6091c92e85852676463c05e81c921e6028c3f28769007a2ef4040853b01fe1aa406e85e718e500f612080a30fc221ec3e58741012219fc1b282fd1b6e084c2f6401b95a22a2454d87410c62006c43b88830f921f9c131843515a608249c69142800b0eec1c690f3009204c40028741007a01cc3f0887b23922a2454d8631003501ce87d842f07ea2a8a01ec00502620eec1e2838d0482028c3f0887b0f9620b48e4874121e601cc01e86ab003614ec314856d12da05cc03d806d092247f408e8bfe80f71aac12080a30fca1da43f087cb070a20ec081821301be030c1308374807b090405187dd0fa21f943b487e10f52472462f8bbd07ea18c4040853b070a0abc081872523ad001609883bb078a0e340248005007a2ed40408a98807b0124879815b0d5600f45408ab1153e2304318807b0e7e4dbc7be8209040e220443b8879109e1f243e887b10b9205cc1ba8db70b0a09dc14b830b013e0e0c55a816d0dc64eac1ee80bd1b66194416f409f82b653bc92187bf04060cf4398403d8d5601b4879808117b21cfc95e93ff10961244416811d0881001609883bb078a0e340ad90f3048e012401e8bd91562319c31886ab000a0ab43d687a70f561da43e4887f0206506c3668249017a0bf433f868f0e6d001609883c521e60eec01e8c6717b218c463d804915620e340ad824704ee00141848173017e1cc407c9004800b43cc01e83c50776319c5ec8a0b141e01245588005013e09f413b838d026218c407d80b309160c940ad81d9031a051431c878f0ee605040bb414580920b1c2fd829c81f308bc2f78214813f43cc01e83c50776319c5ec8279182a04c43188c7b00922ac41c6815b048e1974185809f045e401204fc0f9013d0016879803d078a0eec6338bd904f2305413b838d00922ac4098863101f602cc63d815b11921cc4002809f813e328a07dc0c304da040c49682ae817f1f343b480be816718c413782af0f5a1eac3ed887f09361834366409f86161b9c04f80b3017f040c05e83e481671d943b087a90fa20abc1ed82cb07bd027e10782071b6e34d48694005a1e600f41e282770776319c5ec8279182a232465181310d5618c45078c7b01f60e3404f81bf038609ec65386eb0cae05149fb8004813f43cc1e2803d17b20eec63d804904ee1cc411281310c622ac41c6815b048e027c366867f03f6186c1b28d770645027e440888310f61f6c3b487af0932040c15780bf05ae027c375819e807b04c41dd83c5071a012439f818315022a7c54c88c10c621aac3338f7d26de2a3c44088771106082442787db0f921ebc6db83750196126c24c8173055e0c2c13b827d0b0a184401e846110fa2aac2318aad02fe02cc398815b0f7d02ce226832502b6091c0ec818d0166387c3b581411e41060e02280c917a2085c631413187760f241e2838d02b643cc0248053035232a45598c6918fa062c0408131035a061c0d5884d04ee4af42e5817b0b0a53bc92187bf038e060c17941ad9566040c0648c9e835743cc654804915661d940c387cb109a4af4390817b06e20bf40524131982e243429080e3056604c20d4c053071a06a404091c915a106a61c691c915a2321c12083f5085a1f943b486810205067e3b287d523aa040a0b9c30902e636da0cac0dd042241cc179418fa4ba052c8c7418b848a090c559407980f20b420bdc743124d05be2d590ec81e703cc46c41638d621b6a08cc0490231053e007817a828f1a44105412d847a15da066c22501990096012849680af089402b412b865e0d2208dc58f0849046610e8578819b0864096405580922e8c53e8ba500aa2ecc5d382410e7a0fac59c84330b3226ba029cbf302c62d34066811900920bd45458b9d046a48bc0718763221e1ec4406885d00a606340a78c0f0ca610642cc893906c207a421f84dd0c1a0d3408d92e280a7058c5a68049151608d45f980cd028e014c605811905ea2e74917876110261ecc06b8af10136239c27d8e0f17f2194c817923b142604ac607416380a643cc605414f80a6302c8e88118828f014c27f8c0a8233014c605811921e62d3208cc11917b504ae60384a7179616848e941198092076406b8bf30232303c54580c500a6302c2d5937d15e213fc04d88e723d2040c70587230ec213ec4098e0f17f213248df411980922a2c5f98241057e1f94062840d0b324422029c12b0b8e014c11f8c0f169a012454580e18a8649c410884531091014e0958b4d0232301c029841309a22a5a029c119180e01245458bf302562d342ca864317b611243dc87d701c2460417a8b9d01c6014c5e595110af5038608c8c0700922a2c5f9812b169a16540628239028e04143b1910f03d21344070414782562d341088750823301245458bf302562d342ca864317b603140de8147087e038c08c414782562d340de804915162fcc2ca864317b6) (ReplayFast.packedGroup 6 0x3cc891806500d6531c34c88070a7e0422035c06b100e2482035c80718d645ac1ac840480cb012427f84fb012a026c36e80e921e6094c2fd805b2246019403590cf00323af403c84fd018a035203cc00b080a010403c86150d7101ae02484ff0136094c27d893b261e18840564065a19e13ec02484ff0136094c8a7912305f6025436e80e9029a01942f4926521e6016c00c885b1d7a1cd4151813700d631aa032c5e9026601941ce40e980b6012427f84fb012a448c07480f312423f243248a1681e713fc27d8049012a1212074d12300b601242fd90f324fa12f450b8921090902de1758cf48103031c608407f95862a841898a7880d705f40354055a726507200cc8b902d20584630817d071a01fc03680b707d2012400c80550362091c8f4808080ff043400c816918c205f41c68983010202dc1f4804900aa048c03f859512dd02de630816902fa22e41c6806a81032d041d88b7c803331840b4817d11720e3400c806b82c2530200cc16918c20e3400c806b049e03b2035c049154e324c12183e9192a00642e8884d030e2124406910f109620b46478c6102d222e45e7806b021a02045b6830d00da032402240818d52090c0638595131e041415380dd0422084c36384f503c61524253811f0322136200ccc6102d222e41f48c9300d604341c689071eba31dc1f482271926002c00c81d316d901ae6468049154e0394121817d071a1744914884d00da061c4c188190209015654183b1158100ce2288c90804308d41208b6c803f038c0728c1a803303cc2a74011806600640bc815721d600cc008852f062a008443a83c90daa1abc00c861d02ae05e400f83c300160aec02a84f900d60dec2d9406b90ea0f24010853123de0f0c1e5831d10be1cc202ac52f062a008443a83c90daa1abc30e81570a6247bc1e1820501d20f2c28382cd08be13d42f084bf028e04ac14e80548067008443a83c307921caa010c52f116621d4297800307860f2c2918531062a1b5407a86b100661274251845d08b644b48f7808100d6008417d40818fe616d2019c875079214bc18a803304a643cc29883c3079622a402a80b7225a0fb4307812e8067012443a83c90a5e000c29880330a460f2c1c68585031a141c454805503ce250c04080ff048e49240ab855f02a903fe2d9855d296623f40a780ff1cc20cdc72b415f8da618b42fa414f91fa3c4a0a4c91d185d051611481c9036d05062528506827748141ca91a2826f01dc7284135815e04d208bc11728ae06da09ac3ad09c504c62948364825b1244332406b801601ac15b81368253002c023853c824f490c2df411982b6159208ac5932165044e39d8593250903fe47e801681f701ec04888b481ef003489140238efa04d4093802326762db2032c2ef0e220192030c2252031003601b800d00920b82006c00d007e00da007cbaf14fa1f4c5cb400d806e011c128815f105e0bd41df800d051600440078061078a0f2c02480d7001203fc38682c1274e03ec32582d301ed03fe024803701ae011c0af82f5077e00341458061078a0ccc14e814280c300dc1e284ff05ea0efc1288049001603fc22e8783021e035c2658d77252a0c0c03084f900120454145853d05c622a40b340ff821e049207dc5b101f343ac0ad94f281c3165c07040f58d5e19f2077c07d0826066409f813a800f001c0248ac2800f33340038431192d001e66682f51842001c65c40cf8b321122061c58d064d02fe89b807b24b9027e0b281fe80ff012403f85710b0a02fc5a7858d169228bc04f40bf80fe15c42c285990b1e2a3460480c7229e02fc579409f967e114456a80cf01860e941cc8b39013e2cea061ca75048215740618a7509fe13ec5a088e903362d12067c55d0186014c27f8e93168102fe2ae80bf151a13ec5fd83d909fe2fa203fc07f0b0a032c35d407f8b0a095c2c28a2f0b0a033c2c784ff00fe03bc5408bcf13164df41d08ae317aa0f6427d8bd281df08dc03f937d074203bc5728a6715d6031c381821909f646cc57484a701ca118c8d384e881df01fc9be86f321da014c1d990cf26420f5203fca87018e13ec5438be326fa2bb403f8bf701ca0f642f28bfd030e47443f18bd7081a04b40778052819f033c5a580f5235a474402984ff168229d49be8ad50a0a2cfa07ac0cf169651e40b740cf8b0a20e4065c6f30e35030e5a383a1169102fe60483a1180502ce44b883523b9027e35a8699077a1b62048c049034e06842324085a1e62f640428049013e05c402490f31562021405e809f1926020408187650f5202446548631071a0014157826b1865027e8798091010a091c17d8027193a027c08c80f50c021c446528c670a3202cc0d18da1029102ce8798085017a056c02484a5089a1e0c0ff814f0b0a16c413b8cab2576194c40887cc813f056c11183188123000c042c15b107a071c09490f3010a30cc0ad883d038e07040028c92810b43cc123815b231e080c2d88085107a072c6538c7b038e161463781c1071a324c5ec809119560c943768ca9118a4fdc83c8631111e224443d88030d924b442a586a3194a1424897409182b620f48968017048e53ac42090a71351023e2cc8e19082230aa03dc1132952018606782ec8097023c025808f008e049201ec00b0c99006e2078836800b0eec1e483c5071a056c87982470092))) (q (q (ReplayFast.packedGroup 6 0xc61b4904f209a17fc02a8031006d01568268e5d09063ee201ac6f7004700d40ee8023006a0f0412f4035806a0124011805516462f9455f807d16f604243b287790136031402b83b90aa9015e0248abf164601f45bd94b7187a064c209820f0a6d00d6011803516fa01540248a790486143456c8045882e4d8a01ac04900ae008c0228a8314da2b049b1884b10921f1c887805b114a2a4c209826b027e00d41a98abd0cfe082a02dc3b9219d011602b80c50472008c022805b164a44444268187245e0bd457b405b80fa014c9b1884d030e48bc17a8b98808b03840628239008a040c6678053164a061c077884d152e172c268822080af008c02ac00d0087017407640238082324c5b680430046061c426805507d21ada02ac04124e2057464b402380822db4024805700da010c6498aa71916031c387821103ba0fa444e88950272008c1dd81808047010c8a88049004601540c040578092015c5534043809201045b68aa7179e2c5403e804300af263c645404380822c545b68c9300922a9c5e78765030e1de4426927126c6325c64a88b7033230ba020c0490856039c02d838d00ae0104119804317ca2afc5918b7b00fa04240c387e3085a10d420483e9077a30f2021c42b0092015c020823300b60e3427d804300d6023c03f81870fc610b4051890b077a03a203fc04900fe14348698b7680ff02044c7406b808613ec215804900ae0104119805b071a01ac35a83bd00fe021c21687e50ed202e404080828173263c08240878bba08c203fc42b009208cc2868b7716ae434c0c387e3085a177405c406b80b60104215897507a9010e215804900ae0104119805b14f22adc021806b15821d0491b8087157901ae536838d08561ad41de8a93081210b43f28787022217743798aa1157a163c1fe4043956e29b453c83691586225c2cc87e500d61e1c55e80430d6a0ef454983fd21e22a82021cabd14f22b0c44b87e1105a29b421583d515820c941d0859f15764ad42848311259201fa020c05700b60e3402483c3018613ec0208a79156e2ae456085150fca200c9be8ac304ba114455e404181864df402b80c30856016c1dd890b071a090421687e5009213ec1e1876901aa1d0402080cb0d0a09048a784510b0a010c5bc80cf1965032e5ab80cf1871030e02d83bb0786015c1c680e700922afc5bd8ccb187a145420487e5018633340678cb48187039c02b8b7b00b60f0c1dd8c3d0812332c1c685150fca030c6628049157e32d4368844881871694065405781e643cc073805b196a0f0c665838d00922afc12080a30fca1da40eb80f321e6039c02d83bb187a03d465a80c3199a03c464083f30786332c1c68049157e090405187dd0fa21f943b4824701ba038c3888c1f0396331437680c9032a040c1bf806d0b7e015c08e91de818743cc1e18ccb071a012455f824101461f7c42e83bb187a10ac1f4824708161a140618cc503ca072c05e81010e2103d602480e701e643cc55f842b00b60f0c1f4817d071a32fc227806d21d503ce07390f3196a039c8798be500922afc591807d032e016c1c6842b01ea0f5461e9459199a03cc96b40f581ce43cc5f28049157e2c8c03e819700b60e341de8ccb014603ce3f287690192040a047c049010632bc49e8cb880b7016c032825e80b710ac02d86c300321d0407a80e70092097c8fd80ff05fa090405187dd0fa203cc5bd8241196a031c2f68211011e33342ee84e319021b7c1fb866a81e713ec079410996f6263c65a4105a1a632ba040c081163e01f45f0405b81ea012402d86db1581016e07a80e700b61b6c665405ba1e6016a074c42b003203a202dc24101ea039c215805b020a00646658b7d09f6035407481870bba1f8c64183f70859041607a86da80b71b6c0be805a81eb039c02486b504be05f407f80f500b7016c66540ff82fa016c55f40f58e82097c032842b0d6a0064073824101ea028c27d87e5196a2dec3b480c7131e17b40368211036604e40b081e1187903d612f80f382fa141c02dc25300b606d2074c04900a62b04667915f127a3302073d1c908560e34a6380188083010456140d596fa32dc0408cc080832fa4120842b00822c9c1d7807d07e210d41099208808303545f480e7071a0e8c02085a91881039e65c80d50006090421a87e50ed203a466680e7267633240f282b481d313ec8798cc301022dfa073ccb91136333206ac0d50856006487991c91999035665c82410856006421a87e50ed22dfc0408cc301aa13ec15a40d5848232e42158019086a1f945bf87bd0891034e00f8104817718142ff8f72816716c438d4007999e001c5934021848600848798c92815b325c64a8049154e00646498243281e323c9d28585033a0ffa04bc3ff22da48aa04acab70ca62b0a03cc0c9022501ae11b8c4b01661044266922680cb091c0ad8c5480bb00dc6d081848083039c02091a500b6000c28386db29ba2c1447584f518de0172020c06500821b6c357805b0006469427b81630dba141c00590cb02aa1a4434a836d22ae12dc05382d480cb016c8d281630dba09cc02485070016034c04b86950175017602e856b02c61b74005805d0b060db202ec4b50b65016e02d84ff009213ec04a8fc9009213fc04d825309f6019402e82f105d6432c14587110082034a032c04909fe026c27d8253012a) (ReplayFast.packedGroup 6 0x3e242ff804f1e7600a430b863310c61dc43ae8001011100a6a1e829121d64d3a011cd330ebe219469085ff1f3500860c68015064a03b472c904d0046122c05d80171e2600b4010804f004e00947db80111e6d00960768017002a00346d68055048e002408e8129113d008e0768005800a36b200dcf2327dd005600180ed001a00546d6401782b6024200ac15b08890046152812c8013001427c815b0096091c02091ef07920eec1c68365023202bc004873102b6012c1238041023202bc05e82fd002207fc2c291ef007a52f4879827701824a3436f80152676005c011802519d6006c67040258146019c3f080e50f96042a011c0230052006e32988ee802f090401181590056006c0144015a1d605ac879808502f600541218035006100562e6884b109a1f2c0c3836f004a30446324011803e0462002c15b000a000c10d90eb02b60014001883d03960f94123908702ea005c008945921e6186428380ab0da6057c2928607225e13d489392f8800b005400290f3071a005c2c2800d288e091c0198057006b10a40c24033802a00140ad883d21e60f94123918f0a0e0eec00b8585001a0e34a238fc9016a44d406680b70a8e115401a80a5006500d61c68f1d10825102019c00511e5005600b815b048e0054019801f03e2018c01a817902fe121c2ef85eb122a42f44954035802a00cc8798507002e13cc3274033802a005c2c2815b001a43cc1239087231e0f9410d924900da017c00c94e1006a00fc83788a900a60fa40198c3d216630e2029c15b11522a5c0a18631022e413201fc247132e0e4424385eb06a900d629285450722135a00ad0f30a0e056c00a8035107a01842f092f3225900d600a90f30a0e23740584015801a0f3c879850702b6091c00a883d210e0f940e3806109ea1914059830f1bc2140a00ac17d21e6141c00b800d002a193a00bc15b0406007c0068053000a091c05f88f307760c940a8904d017604f40e5815b1e2653cc10181d9031a43ac01f8017006a15bc33794f925e208347b58fb51b1e3fda029c00d00a6051409e405382b6080c07c803f002e144c001805a801f003c029405b80260062024c0772125003e024800e80b3012449f40578092052a005c00b1161015602484ca808b012404140418016112a01ac04928c100ce0248a9280630124540402b80922b2a014c049158d00960248a988047012456940219cb241341528f6c803f007c0249336803f010c02480d700f61efca79871d0092036c8e280030e361bcc09391032486132c00f824b02521a7417a810f00320e2c77f84f50281007e38e871b0dea049c42c80db0006002c17d945500b200661e8800d079d004e0248041003213ec011802105ea448c12c838d07720f040098ab917c2330461d8b1f003e08ec03e81070eca1de48f38cbb21e622649298b7719861e2465e401380420064891838d05ea01240208023004a004c0418ab7183208ec86987650ec21de440991e7240a137c65840258042006489183b900920104011802915fe009427d82f500922b94015829f209a10542098b27238a1432015c04914da032457b91a3167a1ee425487691642034c11a84b10a19009657f804914da2b94891838d019209ac08187650f520aa413b80248053008400c9123077201240208023013600a40158a9300622b0c8e280d7104629e42098e028063194c20a8e5e8057448c1dc8a93150609ac01591c51586025420a8f7280572a0c89183b9152609ac06b88231d5e1432014c0210032448c1e0838d05ea13ec1b4801f047600a44ac895500a62e64015806f00ea00cc3b08813240a48ec255803080670324069403188421ecc41591a3072a25fc23492b50f46054c0908748805708ec08387650ec21de43d9881323ce04ea014c23b003213ec01082f5003e448c1dc838d00920104011807d020e1d943b087790f66009413b8e272346479c6f08c1c804b096489182f50092026c7a18049013613ac024809b09f6132c06b893f01d60dac17b40218092010400c8023013613ec6468bcf154e2c5403e80e50042041c3b087b3005200ac4198c8b0062009464b80330ca638c2012d1c516da00940a4811102361bcc648403385323d0c045885f00ed00c66458e450ca606241a18c96805709dc8d18c1305d607f2014c0490082006401184b8804b1a742689279192226948048c76804713ec07b8aa71916323407b802121e62db40638c110ec220cc9be80f721e62db464b825d006500660128023071a077400c825102fa01740da40258092008c1c684b88047008c020804900622f3c5538c930042009458a807d008a3254a2c8c970e7604546454025808200c40248aa70042324c011806503ba0eec64a8025191e503c33f9457118500960208031004601941dd8c2f03ba00d463b83fb192a0fa40248aa70042324c0128601039632443768029012e325a014c0410396324437681c7038a06e435f8065077630bc1fd8bcf04d60124553802113f227dc213863f120e09dc13280290bfa00ac64580c90b0e42cca8d85cd0ad201c406f884b108e12b43d487d105560f6c3158307060a444a012c6bf1926015417d84e305de1bbc01285ae80ab03740108c9700f2322a01acc2f01e2519c46180ac8063008c04c80350046012425c809b06a201cc0468031082a0fec00380f1093d)) (q (ReplayFast.packedGroup 4 0x2c0018005024a000400f83d307aa0da400983251d96215c9f6801109f613cc277803b002a012450190dd09261e548da8fc0802b01a431291df0ffa4d84327941280230f541e98e27001a0c5c28e83f8801b0e1c2ce400b800a0494000804500e5002600281250a3a36b2002c271030900060768005000213fc0768017002a003400f8125225a0022000c4ff01da005c00a83bb003e000404f8125225a4d3c6a180a7008e3c8c880934b00160fbc0984001800200947164009808e005c1dd852f00120d946a185b30036027433c83ee80030084076801507760c9400080111c56009c24580ed002e00a401c802280530b6470b40238c0a07d443487970e9634843198e3d0c2e00a2008c001004239e416c8e2e800313fc013848b004203b400b8015064a00340c6800100223e947c38eed00a200b4044875b0ebe1dbc3fa80230056115c7bf402b802e3bb4192818d071a077ca208f9f00ee14bc0048f22804741c406c852f03be3e7a008c325003e00bc008863d0eb21e5c050827506ae1e7c3058271274e03f2008c2d920fd000601380ed002a122c00b83bb064a0634011802f0c0a004443481f50f361e5c3b8875d0e960224319804d0c2e0a440008ef2804703b400b8023005a3baa011c027091603b400b801507760c940c680231dca) (ReplayFast.packedGroup 2 0x1b8043021e0014092800101da007c001800b00220bd40068019001213ec21b8dad00aa0a2c0c2801d026a0dac0d2809309e63b2c00380a901a1003600882f501da000c0028125017a0ee400980fb1d96174c21b8055001e003402c80ea801f13ec27980eb06620a74007401181da))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26946 : (runProg 6 (evenMask 217) (s26946,get4 s26946 0) p26946).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h44 h82 h84 h86 h88 h94 h102 h104 h106 h108 h120
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u56 := (R u120 Z2859 120)
  have u119 := (R u120 (R u104 (R u88 Z2895 88) 104) 120)
  have u118 := (R u120 (R u104 (R u88 Z2901 88) 104) 120)
  have u116 := (R u120 (R u104 (R u88 Z2904 88) 104) 120)
  have u128 := (R u120 (R u104 (R u88 Z2905 88) 104) 120)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s26946 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3654,Z7604,(R u1 Z3 1)⟩,⟨(R Z721 u94 94),Z4522,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u22 Z1508 22),(R Z5301 u84 84),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u49 Z2543 49),Z6719,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨Z160,Z3863,(R (R Z7808 u44 44) u108 108),Z160⟩,⟨Z935,(R Z4773 u84 84),Z935,Z935⟩,⟨Z1812,Z5668,Z1812,Z1812⟩,⟨Z2966,(R Z6899 u118 118),Z2966,Z2966⟩⟩,⟨⟨(R Z375 u40 40),Z4108,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1238,(R Z4970 u102 102),Z1238,Z1238⟩,⟨(R u104 Z2074 104),(R (R Z6011 u44 44) u108 108),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z3175,(R (R Z7102 u44 44) u108 108),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z550 79),Z4322,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1377,(R Z5157 u102 102),Z1377,Z1377⟩,⟨Z2345,(R (R Z6431 u44 44) u108 108),Z2345,Z2345⟩,⟨Z3452,(R (R Z7255 u82 82) u118 118),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3699,(R Z7665 u118 118),(R u65 Z29 65)⟩,⟨(R u79 Z746 79),Z4572,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5472,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2634 113),(R Z6752 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u1 Z201 1),(R Z3907 u84 84),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z984,Z4839,Z984,Z984⟩,⟨(R u104 Z1851 104),(R Z5724 u102 102),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z3013,(R Z6943 u116 116),Z3013,Z3013⟩⟩,⟨⟨(R u1 Z424 1),Z4152,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1286,Z5016,Z1286,Z1286⟩,⟨Z2135,(R Z6090 u116 116),Z2135,Z2135⟩,⟨(R u63 Z3233 63),(R (R Z7140 u44 44) u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z594,Z4370,Z594,Z594⟩,⟨Z1404,(R Z5223 u84 84),Z1404,Z1404⟩,⟨Z2377,(R Z6520 u94 94),Z2377,Z2377⟩,⟨Z3500,(R (R Z7288 u82 82) u118 118),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3745,(R (R (R Z7707 u44 44) u94 94) u108 108),(R u65 Z63 65)⟩,⟨(R u15 Z766 15),Z4630,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5550,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2717 49),Z6775,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z251,Z4007,Z251,Z251⟩,⟨(R Z1070 u86 86),Z4866,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1923,Z5766,Z1923,Z1923⟩,⟨Z3068,(R Z6999 u118 118),Z3068,Z3068⟩⟩,⟨⟨Z480,(R Z4197 u84 84),Z480,Z480⟩,⟨Z1302,(R Z5063 u84 84),Z1302,Z1302⟩,⟨(R (R u106 Z2188 106) u108 108),(R Z6196 u82 82),(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨(R u63 Z3271 63),(R Z7184 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z633 15),Z4422,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1427,(R Z5246 u84 84),Z1427,Z1427⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6564 u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3560,(R (R Z7357 u44 44) u108 108),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3794,Z7744,(R u65 Z126 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4720,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1765,Z5598,Z1765,Z1765⟩,⟨(R u49 Z2921 49),(R Z6838 u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z305 15),Z4062,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1129,(R Z4924 u84 84),Z1129,Z1129⟩,⟨Z1989,(R Z5812 u102 102),Z1989,Z1989⟩,⟨(R u63 Z3127 63),(R Z7041 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u106 Z501 106),(R Z4222 u84 84),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R Z1337 u94 94),(R Z5118 u102 102),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2301,(R (R Z6223 u82 82) u116 116),Z2301,Z2301⟩,⟨Z3392,(R (R Z7227 u82 82) u94 94),Z3392,Z3392⟩⟩,⟨⟨Z692,(R Z4478 u102 102),Z692,Z692⟩,⟨Z1490,(R Z5269 u84 84),Z1490,Z1490⟩,⟨(R u113 Z2526 113),(R (R Z6676 u44 44) u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3616,(R Z7451 u118 118),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3668,(R Z7631 u116 116),(R u1 Z9 1)⟩,⟨(R u15 Z727 15),Z4536,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1512,(R Z5306 u84 84),Z1512,Z1512⟩,⟨(R u49 Z2547 49),(R (R Z6726 u44 44) u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨Z165,Z3873,(R (R Z7815 u116 116) u118 118),Z165⟩,⟨Z961,(R Z4780 u84 84),Z961,Z961⟩,⟨Z1817,Z5704,Z1817,Z1817⟩,⟨(R Z2990 u42 42),(R Z6909 u82 82),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4122 u84 84),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1247,(R Z4982 u102 102),Z1247,Z1247⟩,⟨Z2083,(R Z6018 u116 116),Z2083,Z2083⟩,⟨Z3198,(R (R Z7113 u44 44) u108 108),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z557 79),(R Z4334 u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1392,(R Z5163 u102 102),Z1392,Z1392⟩,⟨Z2351,(R (R Z6475 u44 44) u108 108),Z2351,Z2351⟩,⟨Z3458,(R (R Z7263 u82 82) u118 118),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3706,(R (R (R Z7679 u44 44) u108 108) u116 116),(R u65 Z34 65)⟩,⟨(R u79 Z750 79),Z4588,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5522,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2655,(R Z6756 u82 82),Z2655,Z2655⟩⟩,⟨⟨(R u1 Z213 1),Z3976,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z991 u24 24),(R Z4850 u102 102),(R Z991 u24 24),(R Z991 u24 24)⟩,⟨Z1873,Z5748,Z1873,Z1873⟩,⟨(R u63 Z3024 63),(R (R Z6977 u44 44) u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4158,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1290,(R Z5021 u102 102),Z1290,Z1290⟩,⟨(R u106 Z2170 106),(R Z6128 u94 94),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u63 Z3241 63),(R (R (R Z7164 u44 44) u108 108) u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z605,Z4380,Z605,Z605⟩,⟨Z1408,(R Z5227 u84 84),Z1408,Z1408⟩,⟨Z2384,(R Z6531 u94 94),Z2384,Z2384⟩,⟨Z3510,(R (R Z7292 u82 82) u118 118),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3759,(R (R (R Z7718 u44 44) u94 94) u108 108),(R u65 Z70 65)⟩,⟨(R u79 Z786 79),Z4644,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5558 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2745 113),(R Z6790 u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u22 Z263 22),(R Z4016 u102 102),(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1075,(R Z4875 u102 102),Z1075,Z1075⟩,⟨Z1932,Z5782,Z1932,Z1932⟩,⟨Z3093,(R (R Z7011 u44 44) u108 108),Z3093,Z3093⟩⟩,⟨⟨(R Z485 u42 42),(R Z4202 u84 84),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1306,(R Z5068 u84 84),Z1306,Z1306⟩,⟨(R Z2212 u44 44),(R Z6202 u82 82),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3319,(R (R Z7191 u82 82) u94 94),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z647 79),(R Z4436 u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1436,(R Z5254 u84 84),Z1436,Z1436⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z6594 u118 118),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3572,(R Z7392 u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3823,(R (R (R Z7760 u44 44) u108 108) u116 116),(R u65 Z130 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4737,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1782,Z5606,Z1782,Z1782⟩,⟨(R u49 Z2932 49),(R Z6854 u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z318 15),Z4070,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1154 u24 24),(R Z4929 u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z1999 u40 40),Z5865,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u63 Z3138 63),(R Z7047 u82 82),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z506,(R Z4236 u84 84),Z506,Z506⟩,⟨Z1341,(R Z5129 u102 102),Z1341,Z1341⟩,⟨Z2319,(R Z6230 u82 82),Z2319,Z2319⟩,⟨Z3397,(R Z7237 u82 82),Z3397,Z3397⟩⟩,⟨⟨Z696,Z4496,Z696,Z696⟩,⟨(R Z1494 u94 94),(R Z5276 u84 84),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2530 113),(R (R (R Z6684 u44 44) u108 108) u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3620,(R (R Z7479 u44 44) u108 108),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3677,(R Z7642 u94 94),(R u65 Z21 65)⟩,⟨(R u15 Z732 15),Z4540,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1516,Z5429,Z1516,Z1516⟩,⟨(R u49 Z2551 49),(R Z6731 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨Z185,Z3878,(R (R (R Z7844 u44 44) u108 108) u118 118),Z185⟩,⟨(R Z967 u84 84),Z4815,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1828,Z5712,Z1828,Z1828⟩,⟨(R u106 Z3003 106),(R (R Z6915 u82 82) u118 118),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u104 Z392 104),Z4134,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1259,(R Z4993 u102 102),Z1259,Z1259⟩,⟨(R Z2105 u42 42),Z6044,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3202,(R Z7120 u94 94),Z3202,Z3202⟩⟩,⟨⟨Z579,Z4350,Z579,Z579⟩,⟨Z1396,Z5183,Z1396,Z1396⟩,⟨Z2358,(R Z6495 u94 94),Z2358,Z2358⟩,⟨Z3465,(R (R Z7269 u82 82) u116 116),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3722,(R (R (R Z7692 u44 44) u94 94) u108 108),(R u1 Z39 1)⟩,⟨(R u79 Z757 79),(R Z4604 u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1629,(R Z5533 u102 102),Z1629,Z1629⟩,⟨Z2667,(R (R Z6762 u82 82) u118 118),Z2667,Z2667⟩⟩,⟨⟨(R u65 Z227 65),(R Z3984 u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1023,Z4855,Z1023,Z1023⟩,⟨Z1886,(R Z5755 u102 102),Z1886,Z1886⟩,⟨(R u127 Z3049 127),(R (R (R Z6987 u44 44) u94 94) u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4174,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1294,(R Z5027 u102 102),Z1294,Z1294⟩,⟨(R u106 Z2180 106),(R Z6164 u118 118),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u127 Z3256 127),(R Z7171 u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z614 u108 108),Z4398,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1412,(R Z5233 u84 84),Z1412,Z1412⟩,⟨(R u106 Z2393 106),Z6540,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3528,(R Z7332 u94 94),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3763,(R (R (R Z7726 u44 44) u94 94) u108 108),(R u1 Z92 1)⟩,⟨(R u79 Z790 79),Z4680,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1725,Z5579,Z1725,Z1725⟩,⟨(R u22 Z2771 22),Z6817,(R u22 Z2771 22),(R u22 Z2771 22)⟩⟩,⟨⟨(R Z294 u86 86),Z4036,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u22 Z1084 22),Z4899,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z1942,(R Z5791 u102 102),Z1942,Z1942⟩,⟨(R Z3097 u44 44),(R (R Z7027 u44 44) u108 108),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z491,(R Z4210 u84 84),Z491,Z491⟩,⟨Z1312,(R Z5093 u102 102),Z1312,Z1312⟩,⟨Z2235,(R Z6212 u82 82),Z2235,Z2235⟩,⟨Z3326,(R (R Z7199 u82 82) u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z658 79),Z4454,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1444 u84 84),(R (R Z5259 u84 84) u102 102),(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R (R Z2479 u40 40) u44 44),Z6615,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3589,(R (R Z7429 u44 44) u108 108),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z147,Z3848,(R (R Z7766 u116 116) u118 118),Z147⟩,⟨(R u22 Z881 22),Z4747,(R u22 Z881 22),(R u22 Z881 22)⟩,⟨Z1788,Z5628,Z1788,Z1788⟩,⟨(R u113 Z2947 113),(R (R (R Z6875 u44 44) u108 108) u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z340 79),Z4080,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1167,(R Z4935 u84 84),Z1167,Z1167⟩,⟨(R u104 Z2007 104),(R Z5962 u82 82),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u127 Z3152 127),(R Z7057 u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4246 u84 84),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1363,Z5146,Z1363,Z1363⟩,⟨Z2329,(R (R Z6275 u44 44) u108 108),Z2329,Z2329⟩,⟨Z3418,(R (R (R Z7245 u82 82) u94 94) u116 116),Z3418,Z3418⟩⟩,⟨⟨Z706,Z4508,Z706,Z706⟩,⟨Z1499,(R (R Z5281 u84 84) u102 102),Z1499,Z1499⟩,⟨(R u113 Z2535 113),(R (R Z6702 u116 116) u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3637,(R (R Z7486 u116 116) u118 118),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3684,(R Z7650 u118 118),(R u65 Z25 65)⟩,⟨(R u79 Z742 79),(R Z4554 u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u22 Z1520 22),(R Z5464 u102 102),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u49 Z2595 49),Z6747,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R Z191 u84 84),Z3882,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z974,Z4827,Z974,Z974⟩,⟨(R (R Z1843 u40 40) u44 44),(R Z5717 u102 102),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u106 Z3007 106),(R Z6935 u94 94),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨Z406,Z4142,Z406,Z406⟩,⟨Z1264,Z5010,Z1264,Z1264⟩,⟨(R u106 Z2112 106),(R (R Z6082 u44 44) u108 108),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R (R Z3226 u94 94) u128 128),Z7129,(R (R Z3226 u94 94) u128 128),(R (R Z3226 u94 94) u128 128)⟩⟩,⟨⟨(R Z589 u44 44),Z4362,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1400,(R Z5212 u84 84),Z1400,Z1400⟩,⟨Z2368,(R Z6504 u94 94),Z2368,Z2368⟩,⟨Z3493,(R (R (R (R Z7284 u44 44) u82 82) u108 108) u116 116),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3738,(R (R (R Z7700 u44 44) u94 94) u108 108),(R u1 Z43 1)⟩,⟨(R u15 Z762 15),(R Z4608 u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5542 u102 102),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2700,Z6767,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z238 65),Z3998,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u22 Z1031 22),Z4860,(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨(R Z1918 u102 102),(R Z5760 u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z3057 127),Z6993,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z459,Z4186,Z459,Z459⟩,⟨Z1298,(R Z5059 u84 84),Z1298,Z1298⟩,⟨(R (R u106 Z2184 106) u108 108),(R Z6186 u82 82),(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨(R u63 Z3265 63),(R Z7178 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z618,Z4406,Z618,Z618⟩,⟨Z1421,(R (R Z5238 u84 84) u102 102),Z1421,Z1421⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6555,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3542,(R (R (R Z7348 u44 44) u94 94) u108 108),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3771,Z7733,(R u65 Z115 65)⟩,⟨(R u79 Z794 79),Z4704,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1737 u42 42),Z5586,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u63 Z2821 63),(R (R (R Z6834 u44 44) u94 94) u108 108),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4050,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u22 Z1094 22),Z4911,(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨(R Z1946 u40 40),(R Z5806 u102 102),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R (R Z3120 u108 108) u128 128),(R Z7032 u118 118),(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨Z497,(R Z4215 u84 84),Z497,Z497⟩,⟨Z1324,(R Z5106 u102 102),Z1324,Z1324⟩,⟨(R Z2240 u108 108),(R Z6218 u82 82),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3352,(R (R (R Z7222 u44 44) u82 82) u108 108),Z3352,Z3352⟩⟩,⟨⟨Z671,Z4468,Z671,Z671⟩,⟨Z1452,(R Z5264 u84 84),Z1452,Z1452⟩,⟨(R u49 Z2515 49),(R (R Z6656 u44 44) u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3596,(R (R Z7441 u94 94) u116 116),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z155,Z3859,(R (R (R Z7788 u44 44) u108 108) u116 116),Z155⟩,⟨Z922,Z4758,Z922,Z922⟩,⟨Z1800,(R Z5654 u102 102),Z1800,Z1800⟩,⟨(R u113 Z2956 113),(R (R Z6881 u116 116) u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z346 79),Z4092,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u120 (R u88 Z1228 88) 120),(R Z4957 u102 102),(R u120 (R u88 Z1228 88) 120),(R u120 (R u88 Z1228 88) 120)⟩,⟨(R u120 (R u104 Z2062 104) 120),Z5991,(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R u127 Z3163 127),Z7078,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z539 79),Z4314,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1370,Z5152,Z1370,Z1370⟩,⟨Z2341,Z6314,Z2341,Z2341⟩,⟨Z3434,(R Z7249 u82 82),Z3434,Z3434⟩⟩,⟨⟨Z715,Z4515,Z715,Z715⟩,⟨Z1504,(R Z5290 u84 84),Z1504,Z1504⟩,⟨(R u113 Z2539 113),(R Z6712 u118 118),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3644,(R (R (R Z7583 u44 44) u94 94) u108 108),Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3658,(R (R Z7623 u44 44) u108 108),(R u1 Z4 1)⟩,⟨(R Z722 u94 94),Z4524,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u22 Z1509 22),(R Z5302 u84 84),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u49 Z2544 49),(R Z6720 u94 94),(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨Z161,Z3864,(R (R (R Z7810 u44 44) u108 108) u118 118),Z161⟩,⟨Z940,(R Z4774 u84 84),Z940,Z940⟩,⟨Z1813,Z5670,Z1813,Z1813⟩,⟨Z2976,(R Z6901 u82 82),Z2976,Z2976⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4116,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1239,Z4975,Z1239,Z1239⟩,⟨(R u120 (R u104 Z2075 104) 120),(R (R Z6012 u44 44) u108 108),(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨Z3177,(R Z7104 u116 116),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z551 79),Z4324,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1388,(R Z5159 u102 102),Z1388,Z1388⟩,⟨Z2347,(R (R Z6432 u44 44) u108 108),Z2347,Z2347⟩,⟨Z3454,(R Z7256 u82 82),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3701,(R (R Z7673 u44 44) u108 108),(R u65 Z30 65)⟩,⟨(R u79 Z747 79),Z4576,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5511,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2635 113),(R (R Z6753 u82 82) u94 94),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3915,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z985,Z4845,Z985,Z985⟩,⟨(R u104 Z1857 104),Z5728,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z3018,(R Z6944 u118 118),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z426 1),(R Z4153 u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1287,Z5017,Z1287,Z1287⟩,⟨(R u106 Z2167 106),(R Z6095 u118 118),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u63 Z3234 63),Z7144,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z599,Z4372,Z599,Z599⟩,⟨Z1405,(R Z5224 u84 84),Z1405,Z1405⟩,⟨Z2378,(R (R Z6523 u94 94) u116 116),Z2378,Z2378⟩,⟨Z3505,(R Z7289 u82 82),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3746,(R Z7708 u94 94),(R u65 Z65 65)⟩,⟨(R u15 Z767 15),Z4634,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5554 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2719 49),(R Z6776 u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u22 Z259 22),Z4008,(R u22 Z259 22),(R u22 Z259 22)⟩,⟨(R Z1071 u86 86),Z4867,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1929,Z5767,Z1929,Z1929⟩,⟨Z3071,(R (R Z7004 u44 44) u108 108),Z3071,Z3071⟩⟩,⟨⟨(R Z482 u42 42),(R Z4198 u84 84),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1303,(R (R Z5064 u84 84) u102 102),Z1303,Z1303⟩,⟨Z2189,(R Z6198 u82 82),Z2189,Z2189⟩,⟨(R u63 Z3274 63),(R (R Z7185 u82 82) u116 116),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4424,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1430,(R Z5247 u84 84),Z1430,Z1430⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6570,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3561,(R (R Z7383 u44 44) u108 108),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3799,(R Z7746 u118 118),(R u65 Z127 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4732,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1770,(R Z5599 u102 102),Z1770,Z1770⟩,⟨(R u49 Z2926 49),(R (R Z6843 u44 44) u108 108),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u15 Z308 15),Z4064,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1141,(R Z4926 u84 84),Z1141,Z1141⟩,⟨Z1990,(R Z5813 u102 102),Z1990,Z1990⟩,⟨(R u63 Z3128 63),(R (R Z7042 u82 82) u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4224 u84 84),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R Z1338 u82 82),Z5125,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2313,(R (R Z6224 u82 82) u116 116),Z2313,Z2313⟩,⟨Z3393,(R (R (R Z7233 u44 44) u82 82) u108 108),Z3393,Z3393⟩⟩,⟨⟨Z693,(R Z4480 u102 102),Z693,Z693⟩,⟨Z1491,(R Z5272 u84 84),Z1491,Z1491⟩,⟨(R u113 Z2527 113),(R (R (R Z6679 u44 44) u108 108) u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3617,(R (R Z7463 u44 44) u108 108),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3670,(R (R (R Z7638 u44 44) u94 94) u108 108),(R u1 Z18 1)⟩,⟨(R u15 Z728 15),Z4537,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1513,(R Z5308 u84 84),Z1513,Z1513⟩,⟨(R u49 Z2548 49),Z6727,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨Z172,Z3874,(R (R Z7833 u44 44) u108 108),Z172⟩,⟨(R Z964 u84 84),(R Z4782 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1818,(R Z5708 u102 102),Z1818,Z1818⟩,⟨(R u106 Z2994 106),(R (R (R Z6912 u44 44) u82 82) u108 108),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4124 u84 84),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1248,Z4989,Z1248,Z1248⟩,⟨Z2095,(R Z6022 u118 118),Z2095,Z2095⟩,⟨Z3199,(R Z7115 u116 116),Z3199,Z3199⟩⟩,⟨⟨Z562,(R Z4336 u102 102),Z562,Z562⟩,⟨Z1393,(R Z5164 u102 102),Z1393,Z1393⟩,⟨Z2352,(R (R Z6476 u44 44) u108 108),Z2352,Z2352⟩,⟨Z3460,(R Z7264 u82 82),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z35,Z3716,(R (R (R Z7680 u44 44) u108 108) u118 118),Z35⟩,⟨(R u79 Z751 79),(R Z4592 u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1606,Z5530,Z1606,Z1606⟩,⟨Z2656,(R (R (R Z6759 u44 44) u82 82) u108 108),Z2656,Z2656⟩⟩,⟨⟨(R u65 Z221 65),Z3978,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z992 u24 24),Z4851,(R Z992 u24 24),(R Z992 u24 24)⟩,⟨Z1875,Z5749,Z1875,Z1875⟩,⟨(R u63 Z3025 63),(R Z6980 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4160,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1291,(R Z5023 u102 102),Z1291,Z1291⟩,⟨(R u106 Z2171 106),(R (R Z6151 u44 44) u108 108),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u63 Z3247 63),(R (R (R Z7165 u44 44) u108 108) u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z608,Z4384,Z608,Z608⟩,⟨Z1409,(R Z5229 u84 84),Z1409,Z1409⟩,⟨(R u106 Z2386 106),(R Z6532 u94 94),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3512,(R Z7296 u94 94),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3760,(R (R (R Z7723 u44 44) u94 94) u108 108),(R Z87 u82 82)⟩,⟨(R u79 Z787 79),Z4646,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5564,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2750 u118 118) u119 119),(R Z6791 u118 118),(R (R Z2750 u118 118) u119 119),(R (R Z2750 u118 118) u119 119)⟩⟩,⟨⟨Z265,Z4018,Z265,Z265⟩,⟨(R u22 Z1081 22),Z4879,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z1933,Z5784,Z1933,Z1933⟩,⟨(R Z3094 u44 44),Z7012,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z486,(R Z4204 u84 84),Z486,Z486⟩,⟨Z1307,(R Z5069 u84 84),Z1307,Z1307⟩,⟨(R Z2214 u44 44),(R Z6204 u82 82),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3320,(R Z7192 u82 82),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z648 79),Z4438,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1439,(R Z5256 u84 84),Z1439,Z1439⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z6595 u118 118),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3575,(R (R Z7395 u116 116) u118 118),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z139,Z3830,(R (R (R Z7761 u44 44) u108 108) u118 118),Z139⟩,⟨(R u22 Z875 22),Z4740,(R u22 Z875 22),(R u22 Z875 22)⟩,⟨Z1783,Z5615,Z1783,Z1783⟩,⟨(R u113 Z2940 113),(R (R Z6858 u44 44) u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z320 15),Z4072,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u88 Z1156 88),(R Z4931 u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2001 u40 40),Z5871,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z3139 63),(R (R (R Z7048 u44 44) u82 82) u108 108),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z512,(R Z4238 u84 84),Z512,Z512⟩,⟨Z1343,Z5137,Z1343,Z1343⟩,⟨Z2326,(R Z6231 u82 82),Z2326,Z2326⟩,⟨Z3412,(R (R Z7238 u82 82) u94 94),Z3412,Z3412⟩⟩,⟨⟨Z697,Z4498,Z697,Z697⟩,⟨(R Z1495 u94 94),(R (R Z5277 u84 84) u102 102),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2531 113),(R (R Z6688 u44 44) u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3632,(R (R (R Z7481 u44 44) u108 108) u118 118),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3680,Z7644,(R u65 Z22 65)⟩,⟨(R u15 Z735 15),Z4548,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u22 Z1517 22),Z5454,(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u113 Z2575 113),Z6735,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3879,(R (R (R (R Z7846 u44 44) u108 108) u116 116) u118 118),(R Z188 u84 84)⟩,⟨Z969,Z4816,Z969,Z969⟩,⟨Z1834,Z5713,Z1834,Z1834⟩,⟨Z3004,Z6917,Z3004,Z3004⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4136,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1260,Z5001,Z1260,Z1260⟩,⟨(R Z2107 u42 42),Z6063,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3203,(R (R (R Z7123 u44 44) u94 94) u108 108),Z3203,Z3203⟩⟩,⟨⟨Z586,Z4352,Z586,Z586⟩,⟨Z1397,Z5186,Z1397,Z1397⟩,⟨Z2362,(R Z6496 u94 94),Z2362,Z2362⟩,⟨Z3467,(R (R Z7270 u82 82) u118 118),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3733,(R Z7693 u94 94),(R u1 Z40 1)⟩,⟨(R u15 Z759 15),(R Z4605 u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1630 u24 24),Z5538,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2670 u56 56),(R Z6763 u82 82),(R Z2670 u56 56),(R Z2670 u56 56)⟩⟩,⟨⟨(R u65 Z232 65),Z3990,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u22 Z1025 22),Z4857,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1892,(R Z5756 u102 102),Z1892,Z1892⟩,⟨(R u127 Z3050 127),(R Z6988 u94 94),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4176,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1295,(R Z5028 u102 102),Z1295,Z1295⟩,⟨(R u106 Z2181 106),(R Z6170 u82 82),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u127 Z3258 127),(R Z7173 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z615 u108 108),Z4400,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1413,(R Z5234 u84 84),Z1413,Z1413⟩,⟨(R Z2398 u102 102),(R (R Z6550 u44 44) u108 108),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3536,(R (R Z7338 u44 44) u108 108),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3764,(R (R Z7727 u94 94) u116 116),(R u1 Z100 1)⟩,⟨(R u79 Z791 79),Z4688,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z1734 u42 42),Z5580,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u22 Z2773 22),(R (R Z6824 u44 44) u108 108),(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨(R Z295 u102 102),Z4044,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u22 Z1085 22),Z4900,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z1943,(R Z5792 u102 102),Z1943,Z1943⟩,⟨Z3101,(R (R (R Z7028 u44 44) u108 108) u116 116),Z3101,Z3101⟩⟩,⟨⟨(R u106 Z492 106),(R Z4212 u84 84),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1314,Z5103,Z1314,Z1314⟩,⟨(R Z2236 u108 108),(R (R (R Z6214 u44 44) u82 82) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3327,(R Z7215 u82 82),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z659 79),Z4456,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1445 u84 84),(R Z5260 u84 84),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R (R Z2503 u108 108) u128 128),(R Z6623 u118 118),(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨Z3591,(R Z7432 u118 118),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z148,Z3849,(R Z7768 u118 118),Z148⟩,⟨(R u22 Z882 22),Z4749,(R u22 Z882 22),(R u22 Z882 22)⟩,⟨Z1789,Z5639,Z1789,Z1789⟩,⟨(R u113 Z2952 113),(R (R (R Z6876 u44 44) u108 108) u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z341 79),Z4084,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1181 u119 119),(R Z4936 u84 84),(R Z1181 u119 119),(R Z1181 u119 119)⟩,⟨(R u104 Z2010 104),Z5967,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z3153 127),Z7059,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4248 u84 84),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1364,Z5147,Z1364,Z1364⟩,⟨Z2330,(R (R Z6276 u44 44) u108 108),Z2330,Z2330⟩,⟨Z3420,(R (R (R Z7246 u82 82) u94 94) u118 118),Z3420,Z3420⟩⟩,⟨⟨Z708,Z4510,Z708,Z708⟩,⟨Z1501,(R (R Z5283 u84 84) u102 102),Z1501,Z1501⟩,⟨(R u113 Z2536 113),(R (R Z6703 u116 116) u118 118),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3639,(R Z7567 u94 94),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3686,(R (R Z7655 u44 44) u108 108),(R u65 Z26 65)⟩,⟨(R u79 Z743 79),(R Z4556 u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5465,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2597 49),(R Z6748 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R Z192 u84 84),Z3883,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z978,Z4834,Z978,Z978⟩,⟨(R (R Z1844 u40 40) u44 44),(R Z5720 u102 102),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u106 Z3008 106),Z6936,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u1 Z411 1),Z4144,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1282,Z5011,Z1282,Z1282⟩,⟨(R u106 Z2113 106),(R (R Z6083 u44 44) u108 108),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R (R (R Z3227 u94 94) u118 118) u128 128),(R (R Z7132 u44 44) u108 108),(R (R (R Z3227 u94 94) u118 118) u128 128),(R (R (R Z3227 u94 94) u118 118) u128 128)⟩⟩,⟨⟨(R Z590 u44 44),Z4364,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1401,(R (R Z5213 u84 84) u102 102),Z1401,Z1401⟩,⟨(R Z2369 u42 42),(R Z6511 u94 94),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨Z3495,(R (R (R (R Z7285 u44 44) u82 82) u108 108) u118 118),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3739,(R Z7701 u94 94),(R u1 Z44 1)⟩,⟨(R u15 Z763 15),(R Z4616 u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1659,Z5543,Z1659,Z1659⟩,⟨(R u49 Z2706 49),(R Z6768 u94 94),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z239 65),Z4000,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u22 Z1032 22),Z4862,(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨(R Z1919 u102 102),Z5762,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z3061 127),(R (R Z6996 u44 44) u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z460,Z4188,Z460,Z460⟩,⟨Z1299,(R Z5060 u84 84),Z1299,Z1299⟩,⟨(R (R u106 Z2185 106) u108 108),(R (R Z6192 u82 82) u94 94),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u63 Z3267 63),(R Z7179 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4408,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1423,(R Z5241 u84 84),Z1423,Z1423⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6558 u116 116),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3543,(R (R Z7350 u94 94) u116 116),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3773,(R (R Z7736 u44 44) u108 108),(R u65 Z116 65)⟩,⟨Z810,Z4708,Z810,Z810⟩,⟨(R u106 Z1752 106),Z5587,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u63 Z2826 63),(R Z6835 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4052,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R u22 Z1095 22),(R Z4912 u102 102),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R Z1948 u40 40),(R Z5807 u102 102),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R (R (R Z3122 u108 108) u116 116) u128 128),(R (R Z7034 u116 116) u118 118),(R (R (R Z3122 u108 108) u116 116) u128 128),(R (R (R Z3122 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R u106 Z498 106),(R Z4216 u84 84),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1330,Z5113,Z1330,Z1330⟩,⟨Z2241,(R Z6219 u82 82),Z2241,Z2241⟩,⟨Z3355,(R Z7223 u82 82),Z3355,Z3355⟩⟩,⟨⟨Z679,Z4470,Z679,Z679⟩,⟨Z1470,(R Z5266 u84 84),Z1470,Z1470⟩,⟨(R u49 Z2518 49),(R Z6667 u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3613,(R (R Z7442 u94 94) u118 118),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z157,Z3860,(R (R (R Z7789 u44 44) u108 108) u118 118),Z157⟩,⟨Z925,(R Z4759 u102 102),Z925,Z925⟩,⟨Z1801,Z5659,Z1801,Z1801⟩,⟨(R u113 Z2958 113),Z6891,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z349,Z4098,Z349,Z349⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),Z4964,(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R u120 (R u104 Z2064 104) 120),Z5994,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u127 Z3164 127),Z7095,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4316,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1371,Z5153,Z1371,Z1371⟩,⟨Z2342,(R (R Z6330 u44 44) u108 108),Z2342,Z2342⟩,⟨Z3436,(R (R (R Z7252 u44 44) u82 82) u108 108),Z3436,Z3436⟩⟩,⟨⟨(R Z718 u94 94),Z4516,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u22 Z1505 22),(R Z5291 u84 84),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u113 Z2540 113),(R Z6714 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3647,(R (R Z7585 u94 94) u116 116),Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3661,(R (R (R Z7624 u44 44) u108 108) u116 116),(R u1 Z5 1)⟩,⟨(R Z723 u94 94),Z4532,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1510,(R Z5303 u84 84),Z1510,Z1510⟩,⟨(R u49 Z2545 49),Z6721,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨Z163,Z3866,(R (R Z7811 u44 44) u108 108),Z163⟩,⟨Z941,(R (R Z4775 u84 84) u102 102),Z941,Z941⟩,⟨Z1814,Z5671,Z1814,Z1814⟩,⟨Z2978,(R (R Z6906 u82 82) u94 94),Z2978,Z2978⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4118,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1241,Z4980,Z1241,Z1241⟩,⟨(R u120 (R u104 Z2076 104) 120),Z6014,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨Z3194,Z7106,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z555 79),Z4326,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1389,(R Z5160 u102 102),Z1389,Z1389⟩,⟨Z2348,(R Z6442 u118 118),Z2348,Z2348⟩,⟨Z3455,(R (R (R Z7260 u44 44) u82 82) u108 108),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3703,(R Z7675 u116 116),(R u65 Z31 65)⟩,⟨(R u79 Z748 79),Z4584,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5519,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2636 113),(R Z6754 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3922,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z986,Z4848,Z986,Z986⟩,⟨(R (R Z1868 u108 108) u116 116),Z5739,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u63 Z3019 63),Z6972,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4154 u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1288,Z5019,Z1288,Z1288⟩,⟨(R u106 Z2168 106),(R Z6096 u118 118),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u63 Z3237 63),(R Z7150 u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z602,Z4374,Z602,Z602⟩,⟨Z1406,(R Z5225 u84 84),Z1406,Z1406⟩,⟨(R u106 Z2380 106),(R (R Z6524 u94 94) u116 116),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3506,(R (R (R Z7290 u82 82) u116 116) u118 118),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3756,(R (R Z7709 u94 94) u116 116),(R u65 Z66 65)⟩,⟨(R u15 Z768 15),Z4636,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5555 u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2743 113),(R Z6777 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u22 Z261 22),Z4010,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R Z1072 u86 86),(R Z4871 u102 102),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1930,Z5779,Z1930,Z1930⟩,⟨Z3086,Z7005,Z3086,Z3086⟩⟩,⟨⟨(R Z483 u42 42),(R Z4199 u84 84),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1304,(R Z5065 u84 84),Z1304,Z1304⟩,⟨Z2203,(R Z6199 u82 82),Z2203,Z2203⟩,⟨Z3317,(R (R Z7186 u82 82) u118 118),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z645 79),Z4428,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1432,(R Z5248 u84 84),Z1432,Z1432⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6583 u44 44) u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3564,(R (R (R Z7389 u44 44) u108 108) u116 116),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3800,(R (R Z7754 u44 44) u108 108),(R u65 Z128 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4733,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1773,Z5600,Z1773,Z1773⟩,⟨(R u49 Z2929 49),(R Z6846 u118 118),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u15 Z309 15),Z4066,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1150 u24 24),(R Z4927 u84 84),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z1996,Z5824,Z1996,Z1996⟩,⟨(R u63 Z3136 63),(R Z7044 u82 82),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u106 Z504 106),(R Z4232 u84 84),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R (R Z1339 u82 82) u94 94),Z5127,(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2317,(R (R Z6226 u82 82) u118 118),Z2317,Z2317⟩,⟨Z3394,(R Z7234 u82 82),Z3394,Z3394⟩⟩,⟨⟨Z694,Z4482,Z694,Z694⟩,⟨Z1492,(R Z5273 u84 84),Z1492,Z1492⟩,⟨(R u113 Z2528 113),(R (R (R Z6682 u44 44) u108 108) u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3618,(R Z7466 u118 118),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3672,(R (R Z7640 u94 94) u116 116),(R u65 Z19 65)⟩,⟨(R u15 Z729 15),Z4538,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u22 Z1514 22),(R Z5309 u84 84),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u49 Z2549 49),(R Z6728 u116 116),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨Z176,Z3875,(R (R (R Z7834 u44 44) u108 108) u116 116),Z176⟩,⟨(R Z965 u84 84),(R Z4783 u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1821,Z5709,Z1821,Z1821⟩,⟨(R u106 Z2997 106),(R Z6913 u82 82),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4130,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1251,Z4991,Z1251,Z1251⟩,⟨Z2096,(R Z6035 u82 82),Z2096,Z2096⟩,⟨Z3200,Z7117,Z3200,Z3200⟩⟩,⟨⟨Z565,Z4346,Z565,Z565⟩,⟨Z1394,Z5178,Z1394,Z1394⟩,⟨Z2356,(R Z6482 u116 116),Z2356,Z2356⟩,⟨Z3463,(R (R (R Z7267 u44 44) u82 82) u108 108),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3719,(R (R Z7681 u44 44) u108 108),(R u1 Z37 1)⟩,⟨(R u79 Z752 79),(R Z4600 u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1627 u24 24),Z5531,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2661,(R Z6760 u82 82),Z2661,Z2661⟩⟩,⟨⟨(R u65 Z225 65),Z3980,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z995 u24 24),Z4853,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z1879,Z5752,Z1879,Z1879⟩,⟨(R u63 Z3037 63),(R Z6982 u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4168,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1292,(R Z5024 u102 102),Z1292,Z1292⟩,⟨(R u106 Z2172 106),(R (R Z6152 u44 44) u108 108),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3253 127),(R (R Z7166 u44 44) u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z612,(R Z4388 u102 102),Z612,Z612⟩,⟨Z1410,(R Z5230 u84 84),Z1410,Z1410⟩,⟨(R u106 Z2387 106),Z6534,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3514,(R Z7304 u116 116),Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z88,Z3761,(R (R (R (R Z7724 u44 44) u94 94) u108 108) u116 116),Z88⟩,⟨(R u79 Z788 79),Z4648,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1712,Z5575,Z1712,Z1712⟩,⟨Z2761,(R Z6807 u94 94),Z2761,Z2761⟩⟩,⟨⟨(R u22 Z267 22),Z4028,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R u22 Z1082 22),Z4894,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z1934,Z5785,Z1934,Z1934⟩,⟨(R Z3095 u44 44),(R Z7014 u118 118),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z488,(R Z4206 u84 84),Z488,Z488⟩,⟨Z1308,(R Z5071 u84 84),Z1308,Z1308⟩,⟨Z2229,(R Z6210 u82 82),Z2229,Z2229⟩,⟨Z3324,(R (R (R Z7197 u44 44) u82 82) u108 108),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z656 79),Z4448,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1441 u84 84),(R Z5257 u84 84),(R Z1441 u84 84),(R Z1441 u84 84)⟩,⟨(R Z2477 u44 44),(R (R Z6611 u44 44) u108 108),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3578,(R Z7412 u94 94),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z141,Z3842,(R (R Z7762 u44 44) u108 108),Z141⟩,⟨(R u22 Z876 22),Z4741,(R u22 Z876 22),(R u22 Z876 22)⟩,⟨Z1786,(R Z5620 u102 102),Z1786,Z1786⟩,⟨(R u113 Z2943 113),(R Z6860 u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z334 79),Z4074,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u88 Z1158 88),(R Z4932 u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2002 u40 40),(R (R Z5934 u44 44) u108 108),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z3140 63),(R (R Z7050 u82 82) u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4239 u84 84),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1344,Z5138,Z1344,Z1344⟩,⟨Z2327,(R Z6232 u82 82),Z2327,Z2327⟩,⟨Z3413,(R (R (R (R Z7243 u44 44) u82 82) u94 94) u108 108),Z3413,Z3413⟩⟩,⟨⟨Z702,Z4500,Z702,Z702⟩,⟨(R Z1496 u94 94),(R (R Z5279 u84 84) u102 102),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2532 113),(R Z6695 u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3633,(R (R Z7482 u44 44) u108 108),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3682,(R (R Z7647 u44 44) u108 108),(R u65 Z23 65)⟩,⟨(R u15 Z736 15),Z4550,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R u22 Z1518 22),Z5460,(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R (R (R Z2593 u82 82) u116 116) u118 118),(R (R Z6743 u44 44) u108 108),(R (R (R Z2593 u82 82) u116 116) u118 118),(R (R (R Z2593 u82 82) u116 116) u118 118)⟩⟩,⟨⟨Z189,Z3880,(R (R Z7852 u116 116) u118 118),Z189⟩,⟨Z972,Z4822,Z972,Z972⟩,⟨(R (R Z1839 u40 40) u44 44),Z5715,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u106 Z3005 106),(R Z6921 u94 94),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4138,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1261,Z5002,Z1261,Z1261⟩,⟨(R Z2108 u42 42),Z6072,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R (R Z3224 u118 118) u128 128),(R Z7124 u94 94),(R (R Z3224 u118 118) u128 128),(R (R Z3224 u118 118) u128 128)⟩⟩,⟨⟨(R Z587 u44 44),Z4354,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1398,Z5189,Z1398,Z1398⟩,⟨Z2363,(R Z6498 u94 94),Z2363,Z2363⟩,⟨Z3488,(R (R (R Z7278 u44 44) u82 82) u108 108),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3735,(R (R Z7694 u94 94) u116 116),(R u1 Z41 1)⟩,⟨(R u15 Z760 15),(R Z4606 u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1631 u24 24),Z5540,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2672 u56 56),Z6764,(R Z2672 u56 56),(R Z2672 u56 56)⟩⟩,⟨⟨(R u65 Z233 65),Z3992,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u22 Z1026 22),Z4858,(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨Z1896,(R Z5757 u102 102),Z1896,Z1896⟩,⟨(R u127 Z3051 127),(R (R Z6989 u94 94) u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4182,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1296,Z5034,Z1296,Z1296⟩,⟨(R u106 Z2182 106),(R Z6174 u82 82),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u127 Z3259 127),(R Z7176 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z616 u108 108),Z4402,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1414,(R Z5236 u84 84),Z1414,Z1414⟩,⟨Z2401,(R (R Z6551 u44 44) u108 108),Z2401,Z2401⟩,⟨Z3538,(R Z7343 u94 94),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3765,(R (R Z7728 u94 94) u118 118),(R u1 Z101 1)⟩,⟨(R u79 Z792 79),Z4692,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1735,Z5582,Z1735,Z1735⟩,⟨(R Z2774 u56 56),(R Z6826 u116 116),(R Z2774 u56 56),(R Z2774 u56 56)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4046,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u22 Z1086 22),(R Z4904 u84 84),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z1944,(R Z5802 u102 102),Z1944,Z1944⟩,⟨(R (R (R Z3118 u108 108) u116 116) u128 128),(R (R (R Z7029 u44 44) u108 108) u118 118),(R (R (R Z3118 u108 108) u116 116) u128 128),(R (R (R Z3118 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R u106 Z495 106),(R Z4213 u84 84),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1317,Z5104,Z1317,Z1317⟩,⟨(R Z2237 u108 108),(R (R (R Z6215 u44 44) u82 82) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3328,(R (R Z7216 u82 82) u94 94),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z660 79),Z4464,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1446 u84 84),(R Z5262 u84 84),(R Z1446 u84 84),(R Z1446 u84 84)⟩,⟨(R u49 Z2509 49),(R Z6624 u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3593,(R (R (R Z7439 u44 44) u94 94) u108 108),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z152,Z3854,Z7770,Z152⟩,⟨Z888,(R Z4751 u84 84),Z888,Z888⟩,⟨Z1796,Z5648,Z1796,Z1796⟩,⟨(R u113 Z2953 113),(R (R Z6877 u44 44) u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4086 u102 102),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u120 (R u88 Z1217 88) 120),Z4952,(R u120 (R u88 Z1217 88) 120),(R u120 (R u88 Z1217 88) 120)⟩,⟨(R Z2029 u119 119),Z5970,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨(R u127 Z3154 127),(R Z7071 u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4250 u84 84),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1366,(R Z5148 u102 102),Z1366,Z1366⟩,⟨Z2338,(R Z6286 u118 118),Z2338,Z2338⟩,⟨Z3432,(R (R Z7247 u82 82) u94 94),Z3432,Z3432⟩⟩,⟨⟨Z710,Z4512,Z710,Z710⟩,⟨(R u22 Z1502 22),(R (R Z5284 u84 84) u102 102),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u113 Z2537 113),(R (R Z6704 u116 116) u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3641,Z7577,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3688,(R Z7657 u116 116),(R u65 Z27 65)⟩,⟨(R u79 Z744 79),Z4560,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5467,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2598 49),(R Z6749 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R Z193 u84 84),Z3885,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z979,Z4836,Z979,Z979⟩,⟨(R u104 Z1845 104),(R Z5721 u102 102),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u106 Z3010 106),(R (R Z6941 u44 44) u108 108),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u1 Z414 1),Z4146,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1283,(R Z5012 u102 102),Z1283,Z1283⟩,⟨(R u106 Z2115 106),(R (R Z6084 u44 44) u108 108),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R (R (R Z3229 u94 94) u118 118) u128 128),(R Z7135 u118 118),(R (R (R Z3229 u94 94) u118 118) u128 128),(R (R (R Z3229 u94 94) u118 118) u128 128)⟩⟩,⟨⟨(R Z591 u44 44),Z4366,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1402,(R Z5220 u84 84),Z1402,Z1402⟩,⟨(R Z2373 u42 42),(R Z6512 u94 94),(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨Z3496,(R (R (R Z7286 u44 44) u82 82) u108 108),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3741,(R (R Z7703 u94 94) u118 118),(R u1 Z45 1)⟩,⟨(R u15 Z764 15),(R Z4620 u102 102),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5547,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2707 49),Z6770,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z247,Z4002,Z247,Z247⟩,⟨Z1064,Z4863,Z1064,Z1064⟩,⟨(R Z1920 u102 102),Z5763,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z3062 127),Z6997,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z470,(R Z4194 u84 84),Z470,Z470⟩,⟨Z1300,(R Z5061 u84 84),Z1300,Z1300⟩,⟨(R (R u106 Z2186 106) u108 108),(R Z6194 u82 82),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u63 Z3268 63),(R Z7180 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4418,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1424,(R Z5243 u84 84),Z1424,Z1424⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6562 u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3553,(R (R Z7351 u94 94) u118 118),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3774,(R Z7739 u118 118),(R u65 Z117 65)⟩,⟨Z811,Z4716,Z811,Z811⟩,⟨(R u106 Z1753 106),(R Z5589 u102 102),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2912,(R (R Z6836 u94 94) u116 116),Z2912,Z2912⟩⟩,⟨⟨Z300,(R Z4054 u84 84),Z300,Z300⟩,⟨(R u22 Z1096 22),(R Z4922 u84 84),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R Z1950 u40 40),(R Z5809 u102 102),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R (R (R Z3123 u108 108) u116 116) u128 128),(R Z7037 u82 82),(R (R (R Z3123 u108 108) u116 116) u128 128),(R (R (R Z3123 u108 108) u116 116) u128 128)⟩⟩,⟨⟨Z499,(R (R Z4218 u84 84) u102 102),Z499,Z499⟩,⟨(R (R Z1335 u82 82) u94 94),Z5114,(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2295,(R Z6220 u82 82),Z2295,Z2295⟩,⟨Z3357,(R (R Z7224 u82 82) u116 116),Z3357,Z3357⟩⟩,⟨⟨Z688,Z4472,Z688,Z688⟩,⟨Z1471,(R Z5267 u84 84),Z1471,Z1471⟩,⟨(R u49 Z2524 49),(R Z6668 u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3614,(R Z7443 u94 94),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z158,Z3861,(R (R Z7790 u44 44) u108 108),Z158⟩,⟨Z926,(R Z4770 u84 84),Z926,Z926⟩,⟨Z1808,Z5661,Z1808,Z1808⟩,⟨Z2961,Z6893,Z2961,Z2961⟩⟩,⟨⟨Z353,Z4100,Z353,Z353⟩,⟨Z1235,Z4968,Z1235,Z1235⟩,⟨(R u120 (R u104 Z2066 104) 120),Z5998,(R u120 (R u104 Z2066 104) 120),(R u120 (R u104 Z2066 104) 120)⟩,⟨(R u127 Z3165 127),(R Z7096 u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4318,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1375,Z5155,Z1375,Z1375⟩,⟨Z2343,(R (R Z6332 u44 44) u108 108),Z2343,Z2343⟩,⟨Z3437,(R Z7253 u82 82),Z3437,Z3437⟩⟩,⟨⟨Z719,(R Z4518 u102 102),Z719,Z719⟩,⟨Z1506,(R Z5298 u84 84),Z1506,Z1506⟩,⟨Z2541,Z6715,Z2541,Z2541⟩,⟨Z3649,(R Z7587 u94 94),Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3665,(R (R Z7626 u44 44) u108 108),(R u1 Z6 1)⟩,⟨(R u15 Z726 15),Z4534,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u22 Z1511 22),(R Z5305 u84 84),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u49 Z2546 49),Z6722,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨Z164,Z3868,(R Z7813 u118 118),Z164⟩,⟨Z960,(R Z4779 u84 84),Z960,Z960⟩,⟨Z1815,Z5703,Z1815,Z1815⟩,⟨(R Z2989 u42 42),(R Z6907 u82 82),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4120,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1242,Z4981,Z1242,Z1242⟩,⟨(R u104 (R Z2078 u102 102) 104),Z6015,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨Z3196,(R Z7107 u94 94),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z556 79),Z4328,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1390,(R Z5161 u102 102),Z1390,Z1390⟩,⟨Z2350,(R (R Z6474 u44 44) u108 108),Z2350,Z2350⟩,⟨Z3456,(R (R Z7262 u82 82) u116 116),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3704,(R (R Z7678 u44 44) u108 108),(R u65 Z32 65)⟩,⟨(R u79 Z749 79),Z4586,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5521,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2645 u116 116) u119 119),(R Z6755 u82 82),(R (R Z2645 u116 116) u119 119),(R (R Z2645 u116 116) u119 119)⟩⟩,⟨⟨(R u1 Z212 1),Z3974,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z990,Z4849,Z990,Z990⟩,⟨Z1871,Z5743,Z1871,Z1871⟩,⟨(R u63 Z3023 63),Z6974,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4156 u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1289,Z5020,Z1289,Z1289⟩,⟨(R u106 Z2169 106),(R Z6104 u82 82),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u63 Z3238 63),(R (R Z7163 u44 44) u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z603,Z4376,Z603,Z603⟩,⟨Z1407,(R (R Z5226 u84 84) u102 102),Z1407,Z1407⟩,⟨(R u106 Z2381 106),(R (R Z6527 u94 94) u118 118),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3508,(R (R Z7291 u82 82) u116 116),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3758,(R (R Z7710 u94 94) u118 118),(R u65 Z68 65)⟩,⟨(R u79 Z785 79),Z4642,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5557 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2744 113),(R Z6782 u94 94),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z262,(R Z4014 u102 102),Z262,Z262⟩,⟨(R Z1074 u86 86),(R Z4872 u102 102),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1931,Z5781,Z1931,Z1931⟩,⟨(R Z3092 u44 44),(R Z7006 u116 116),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R Z484 u42 42),(R Z4200 u84 84),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1305,(R Z5067 u84 84),Z1305,Z1305⟩,⟨Z2204,(R Z6200 u82 82),Z2204,Z2204⟩,⟨Z3318,(R Z7190 u82 82),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z646 79),Z4432,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1433,(R (R Z5249 u84 84) u102 102),Z1433,Z1433⟩,⟨Z2454,(R (R Z6584 u44 44) u108 108),Z2454,Z2454⟩,⟨Z3566,(R (R Z7391 u44 44) u108 108),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3816,(R (R Z7759 u44 44) u108 108),(R u65 Z129 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4734 u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1774,Z5604,Z1774,Z1774⟩,⟨(R u49 Z2930 49),(R (R Z6851 u44 44) u108 108),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u15 Z315 15),Z4068,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1153 u24 24),(R (R Z4928 u84 84) u102 102),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z1998 u40 40),Z5853,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u63 Z3137 63),(R Z7045 u82 82),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u106 Z505 106),(R Z4234 u84 84),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R (R Z1340 u82 82) u94 94),Z5128,(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2318,(R (R Z6228 u82 82) u118 118),Z2318,Z2318⟩,⟨Z3395,(R (R Z7236 u82 82) u118 118),Z3395,Z3395⟩⟩,⟨⟨Z695,Z4484,Z695,Z695⟩,⟨Z1493,(R Z5275 u84 84),Z1493,Z1493⟩,⟨(R u113 Z2529 113),(R (R (R Z6683 u44 44) u108 108) u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3619,(R (R Z7474 u44 44) u108 108),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3675,(R (R Z7641 u94 94) u118 118),(R u65 Z20 65)⟩,⟨(R u15 Z731 15),Z4539,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u22 Z1515 22),(R Z5312 u84 84),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u49 Z2550 49),(R Z6729 u118 118),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨Z182,Z3876,(R (R Z7836 u44 44) u108 108),Z182⟩,⟨(R Z966 u84 84),Z4802,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1822,Z5711,Z1822,Z1822⟩,⟨Z2998,(R (R Z6914 u82 82) u116 116),Z2998,Z2998⟩⟩,⟨⟨(R u88 Z391 88),Z4132,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1254,Z4992,Z1254,Z1254⟩,⟨(R Z2104 u42 42),(R Z6036 u82 82),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3201,(R Z7118 u94 94),Z3201,Z3201⟩⟩,⟨⟨Z576,Z4348,Z576,Z576⟩,⟨Z1395,Z5179,Z1395,Z1395⟩,⟨Z2357,(R Z6494 u94 94),Z2357,Z2357⟩,⟨Z3464,(R Z7268 u82 82),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3721,(R Z7689 u94 94),(R u1 Z38 1)⟩,⟨(R u79 Z753 79),(R Z4601 u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1628 u24 24),Z5532,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2662,(R (R Z6761 u82 82) u116 116),Z2662,Z2662⟩⟩,⟨⟨(R u65 Z226 65),(R Z3982 u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z996 u24 24),Z4854,(R Z996 u24 24),(R Z996 u24 24)⟩,⟨Z1880,(R Z5753 u102 102),Z1880,Z1880⟩,⟨(R u127 Z3045 127),(R Z6984 u94 94),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4172,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1293,(R Z5025 u102 102),Z1293,Z1293⟩,⟨(R u106 Z2179 106),Z6155,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u127 Z3255 127),(R (R Z7170 u116 116) u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z613 u108 108),Z4392,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1411,(R Z5231 u84 84),Z1411,Z1411⟩,⟨Z2390,Z6539,Z2390,Z2390⟩,⟨Z3515,(R Z7321 u94 94),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3762,(R (R (R (R Z7725 u44 44) u94 94) u108 108) u118 118),(R u1 Z91 1)⟩,⟨(R u79 Z789 79),Z4676,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1724,Z5577,Z1724,Z1724⟩,⟨(R u22 Z2762 22),(R Z6815 u116 116),(R u22 Z2762 22),(R u22 Z2762 22)⟩⟩,⟨⟨Z275,Z4034,Z275,Z275⟩,⟨(R u22 Z1083 22),Z4897,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z1941,Z5788,Z1941,Z1941⟩,⟨(R Z3096 u44 44),(R (R Z7022 u44 44) u108 108),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u106 Z489 106),(R Z4208 u84 84),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1311,(R Z5072 u84 84),Z1311,Z1311⟩,⟨Z2230,(R Z6211 u82 82),Z2230,Z2230⟩,⟨Z3325,(R Z7198 u82 82),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z657 79),Z4452,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1442 u84 84),(R Z5258 u84 84),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R Z2478 u40 40),(R (R Z6612 u44 44) u108 108),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3582,(R Z7423 u94 94),Z3582,Z3582⟩⟩⟩,⟨⟨⟨Z146,Z3847,(R Z7764 u118 118),Z146⟩,⟨(R u22 Z877 22),(R Z4742 u102 102),(R u22 Z877 22),(R u22 Z877 22)⟩,⟨Z1787,(R Z5623 u102 102),Z1787,Z1787⟩,⟨(R u113 Z2946 113),(R (R Z6869 u44 44) u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z335 79),Z4076,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u88 Z1161 88),(R Z4933 u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u104 Z2004 104),Z5955,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u127 Z3151 127),(R Z7052 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4240 u84 84),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1362,(R Z5139 u102 102),Z1362,Z1362⟩,⟨Z2328,(R Z6250 u94 94),Z2328,Z2328⟩,⟨Z3417,(R (R Z7244 u82 82) u94 94),Z3417,Z3417⟩⟩,⟨⟨Z704,Z4506,Z704,Z704⟩,⟨(R Z1497 u94 94),(R (R Z5280 u84 84) u102 102),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2534 113),(R Z6696 u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3635,(R Z7484 u118 118),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3683,(R Z7649 u116 116),(R u65 Z24 65)⟩,⟨(R u15 Z741 15),Z4552,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1519,Z5462,Z1519,Z1519⟩,⟨Z2594,(R Z6746 u118 118),Z2594,Z2594⟩⟩,⟨⟨(R Z190 u84 84),Z3881,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z973,Z4824,Z973,Z973⟩,⟨(R (R Z1840 u40 40) u44 44),Z5716,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨Z3006,(R Z6929 u116 116),Z3006,Z3006⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4140,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1262,(R Z5003 u102 102),Z1262,Z1262⟩,⟨(R u106 Z2110 106),Z6080,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R (R (R Z3225 u94 94) u118 118) u128 128),(R Z7127 u94 94),(R (R (R Z3225 u94 94) u118 118) u128 128),(R (R (R Z3225 u94 94) u118 118) u128 128)⟩⟩,⟨⟨(R Z588 u44 44),Z4356,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1399,(R Z5208 u84 84),Z1399,Z1399⟩,⟨Z2364,(R Z6499 u94 94),Z2364,Z2364⟩,⟨Z3489,(R (R (R Z7283 u44 44) u82 82) u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3737,(R (R Z7695 u94 94) u118 118),(R u1 Z42 1)⟩,⟨(R u15 Z761 15),(R Z4607 u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u88 Z1649 88),Z5541,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R Z2673 u56 56),Z6766,(R Z2673 u56 56),(R Z2673 u56 56)⟩⟩,⟨⟨(R u65 Z237 65),Z3994,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u22 Z1027 22),(R Z4859 u102 102),(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨Z1911,(R Z5759 u102 102),Z1911,Z1911⟩,⟨(R u127 Z3056 127),Z6992,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z455,Z4184,Z455,Z455⟩,⟨Z1297,Z5052,Z1297,Z1297⟩,⟨(R (R u106 Z2183 106) u108 108),(R Z6182 u82 82),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R (R u127 (R Z3263 u119 119) 127) u128 128),(R (R Z7177 u82 82) u94 94),(R (R u127 (R Z3263 u119 119) 127) u128 128),(R (R u127 (R Z3263 u119 119) 127) u128 128)⟩⟩,⟨⟨(R Z617 u108 108),Z4404,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1415,(R Z5237 u84 84),Z1415,Z1415⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6552 u44 44) u108 108),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3539,(R Z7344 u94 94),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3767,(R (R Z7732 u94 94) u118 118),(R u1 Z104 1)⟩,⟨(R u79 Z793 79),Z4696,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1736 u42 42),Z5583,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u63 Z2820 63),(R Z6833 u94 94),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z4048,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u22 Z1093 22),Z4910,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨(R Z1945 u40 40),(R Z5803 u102 102),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7031 u116 116),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z496,(R Z4214 u84 84),Z496,Z496⟩,⟨Z1318,Z5105,Z1318,Z1318⟩,⟨(R Z2238 u108 108),(R (R (R Z6216 u44 44) u82 82) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3351,(R Z7218 u82 82),Z3351,Z3351⟩⟩,⟨⟨Z669,Z4466,Z669,Z669⟩,⟨Z1447,(R Z5263 u84 84),Z1447,Z1447⟩,⟨(R u49 Z2511 49),(R (R Z6655 u44 44) u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3595,(R Z7440 u94 94),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z154,Z3858,Z7775,Z154⟩,⟨Z917,Z4757,Z917,Z917⟩,⟨Z1799,Z5653,Z1799,Z1799⟩,⟨(R u113 Z2955 113),(R Z6878 u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4088 u102 102),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u120 (R u88 Z1218 88) 120),Z4956,(R u120 (R u88 Z1218 88) 120),(R u120 (R u88 Z1218 88) 120)⟩,⟨(R u104 Z2061 104),Z5990,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u127 Z3162 127),(R (R Z7077 u44 44) u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4252 u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1369,Z5149,Z1369,Z1369⟩,⟨Z2339,Z6298,Z2339,Z2339⟩,⟨Z3433,(R Z7248 u82 82),Z3433,Z3433⟩⟩,⟨⟨Z712,Z4513,Z712,Z712⟩,⟨Z1503,(R Z5287 u84 84),Z1503,Z1503⟩,⟨(R u113 Z2538 113),(R Z6711 u118 118),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3642,(R Z7578 u94 94),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3697,(R (R Z7662 u44 44) u108 108),(R u65 Z28 65)⟩,⟨(R u79 Z745 79),Z4568,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5469,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2610 49),(R Z6751 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3898,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z980,Z4838,Z980,Z980⟩,⟨Z1848,(R Z5723 u102 102),Z1848,Z1848⟩,⟨(R u106 Z3011 106),Z6942,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u1 Z415 1),Z4148,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1285,Z5013,Z1285,Z1285⟩,⟨(R u106 Z2116 106),Z6087,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u63 Z3232 63),Z7137,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z593,Z4368,Z593,Z593⟩,⟨Z1403,(R Z5222 u84 84),Z1403,Z1403⟩,⟨(R u106 Z2375 106),(R (R (R Z6516 u44 44) u94 94) u108 108),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3498,(R (R Z7287 u82 82) u116 116),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3742,(R Z7704 u94 94),(R u65 Z62 65)⟩,⟨(R u15 Z765 15),Z4628,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5549,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2712 49),(R (R Z6774 u44 44) u108 108),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u22 Z250 22),Z4006,(R u22 Z250 22),(R u22 Z250 22)⟩,⟨Z1065,Z4864,Z1065,Z1065⟩,⟨(R Z1922 u102 102),Z5764,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z3063 127),(R Z6998 u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z471,(R Z4196 u84 84),Z471,Z471⟩,⟨Z1301,(R Z5062 u84 84),Z1301,Z1301⟩,⟨(R u106 Z2187 106),(R Z6195 u82 82),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u63 Z3270 63),(R (R (R Z7183 u44 44) u82 82) u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z632 15),Z4420,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1426,(R Z5245 u84 84),Z1426,Z1426⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6563 u118 118),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3559,(R Z7352 u94 94),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3793,(R (R Z7743 u44 44) u108 108),(R u65 Z118 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4718,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1761 u102 102),Z5594,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2920 49),(R (R Z6837 u94 94) u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4056 u84 84),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R (R u22 Z1102 22) u24 24),(R Z4923 u84 84),(R (R u22 Z1102 22) u24 24),(R (R u22 Z1102 22) u24 24)⟩,⟨Z1977,(R Z5810 u102 102),Z1977,Z1977⟩,⟨Z3124,(R Z7040 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u106 Z500 106),(R (R Z4220 u84 84) u102 102),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R (R Z1336 u82 82) u94 94),Z5116,(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2300,(R (R Z6222 u82 82) u116 116),Z2300,Z2300⟩,⟨Z3359,(R Z7226 u82 82),Z3359,Z3359⟩⟩,⟨⟨Z690,Z4476,Z690,Z690⟩,⟨Z1473,(R (R Z5268 u84 84) u102 102),Z1473,Z1473⟩,⟨(R u113 Z2525 113),(R (R Z6675 u44 44) u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3615,(R (R Z7448 u44 44) u108 108),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z159,Z3862,(R (R Z7794 u116 116) u118 118),Z159⟩,⟨Z934,(R Z4771 u84 84),Z934,Z934⟩,⟨Z1809,Z5662,Z1809,Z1809⟩,⟨Z2965,(R (R Z6896 u44 44) u108 108),Z2965,Z2965⟩⟩,⟨⟨(R Z374 u24 24),Z4104,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1236,Z4969,Z1236,Z1236⟩,⟨(R u120 (R u104 Z2073 104) 120),Z6006,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u127 Z3166 127),Z7098,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z545 79),Z4320,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1376,Z5156,Z1376,Z1376⟩,⟨Z2344,(R Z6408 u94 94),Z2344,Z2344⟩,⟨Z3451,(R (R Z7254 u82 82) u116 116),Z3451,Z3451⟩⟩,⟨⟨(R Z720 u94 94),(R Z4520 u102 102),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1507,(R Z5299 u84 84),Z1507,Z1507⟩,⟨(R u49 Z2542 49),Z6716,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3651,(R (R Z7592 u44 44) u108 108),Z3651,Z3651⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26946 ok26946)
