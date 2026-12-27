import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s29776 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326247) (lf 57349) (lf 57349)) (node (lf 1319067) (lf 131951865233436) (lf 1319067) (lf 1319067)) (node (lf 15772278987) (lf 990868890211549196) (lf 15772278987) (lf 15772278987)) (node (lf 8255283307) (lf 93468420816916) (lf 8255283307) (lf 8255283307))) (node (node (lf 11342520453) (lf 3277145) (lf 11342520453) (lf 11342520453)) (node (lf 128105521160359) (lf 119858445107246) (lf 128105521160359) (lf 128105521160359)) (node (lf 63228026200147) (lf 12819251250) (lf 63228026200147) (lf 63228026200147)) (node (lf 9445818464107210014928) (lf 7969885246033140170794) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 114908697059465) (lf 11677319203) (lf 114908697059465) (lf 114908697059465)) (node (lf 11363716799950764785684) (lf 8265006138411358617658) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1794139) (lf 882808887433527356) (lf 1794139) (lf 1794139)) (node (lf 1153056760108089528) (lf 134154512400466) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 12416458889) (lf 7084387473004291375120) (lf 12416458889) (lf 12416458889)) (node (lf 16980091067) (lf 9298239990318203011150) (lf 16980091067) (lf 16980091067)) (node (lf 942183) (lf 6789032397843495747592) (lf 942183) (lf 942183)) (node (lf 2056439) (lf 9003056064037875679324) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1597575) (lf 3359035) (lf 1597575) (lf 1597575)) (node (lf 4362346525) (lf 95668786282536) (lf 4362346525) (lf 4362346525)) (node (lf 15906611409) (lf 1004411578487455764) (lf 15906611409) (lf 15906611409)) (node (lf 68727060930667) (lf 6936804515414115024916) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 7453250302387237781643) (lf 3195235) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 102816082649227) (lf 12482723892) (lf 102816082649227) (lf 102816082649227)) (node (lf 51133264076883) (lf 13959299135) (lf 51133264076883) (lf 51133264076883)) (node (lf 16577880243) (lf 114361557975096) (lf 16577880243) (lf 16577880243))) (node (node (lf 5570453523) (lf 1135012667535679552) (lf 5570453523) (lf 5570453523)) (node (lf 9076653869361651925142) (lf 12885590080) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956382669815962) (lf 1004423676336767044) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846250171) (lf 7305757431078695960632) (lf 16846250171) (lf 16846250171))) (node (node (lf 6107389979) (lf 9298086833846011674640) (lf 6107389979) (lf 6107389979)) (node (lf 11806492703664705601592) (lf 122607492390962) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7852597349) (lf 114358336749576) (lf 7852597349) (lf 7852597349)) (lf 8657969217))) (node (node (node (lf 1155205) (lf 3260741) (lf 1155205) (lf 1155205)) (node (lf 352291) (lf 117659019165736) (lf 352291) (lf 352291)) (node (lf 100949364644900102929465358) (lf 1004400584578973734) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1957999) (lf 9003001981259928535060) (lf 1957999) (lf 1957999))) (node (node (lf 10537279629) (lf 3457393) (lf 10537279629) (lf 10537279629)) (node (lf 131403384971431) (lf 15033172020) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327672045637) (lf 15571083368) (lf 64327672045637) (lf 64327672045637)) (node (lf 138554908754148) (lf 134153036005436) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 10182981059645553156114) (lf 1008923977362178134) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 1531963) (lf 9298239982621621616704) (lf 1531963) (lf 1531963)) (node (lf 139103322218715) (lf 945866978798223434) (lf 139103322218715) (lf 139103322218715)) (node (lf 139105067245805) (lf 8117450201319434911804) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 33537050976269) (lf 8043537106642709839900) (lf 33537050976269) (lf 33537050976269)) (node (lf 1630403) (lf 882780300131205128) (lf 1630403) (lf 1630403)) (node (lf 7449944167) (lf 9002902895471056437256) (lf 7449944167) (lf 7449944167)) (lf 3293443))) (node (node (node (lf 13355835527) (lf 3457359) (lf 13355835527) (lf 13355835527)) (node (lf 127005875314855) (lf 819750793317351470) (lf 127005875314855) (lf 127005875314855)) (node (lf 1712209) (lf 14966669354) (lf 1712209) (lf 1712209)) (node (lf 8855513644349823500462) (lf 7748515307749944885286) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13892706443) (lf 3359103) (lf 13892706443) (lf 13892706443)) (node (lf 102266796662930) (lf 105565330604086) (lf 102266796662930) (lf 102266796662930)) (node (lf 135804116164807) (lf 1004421476105519154) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577798361) (lf 129755660517446) (lf 16577798361) (lf 16577798361))) (node (node (lf 14429642899) (lf 783705503489703952) (lf 14429642899) (lf 14429642899)) (node (lf 9224227824150619963546) (lf 123159932829786) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1827023) (lf 1004423677276291154) (lf 1827023) (lf 1827023)) (node (lf 9445872513899808129212) (lf 9002983993249698086980) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 121506572181645) (lf 7084387479601361141788) (lf 121506572181645) (lf 121506572181645)) (node (lf 98531217821735768159698950) (lf 860280996711710732) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1908841) (lf 107761535320076) (lf 1908841) (lf 1908841)) (lf 3522833)))) (node (node (node (node (lf 548869) (lf 3309867) (lf 548869) (lf 548869)) (node (lf 1826977) (lf 8043708243428550230044) (lf 1826977) (lf 1826977)) (node (lf 14027415749) (lf 1098983321835044876) (lf 14027415749) (lf 14027415749)) (node (lf 8255266859) (lf 107762072190996) (lf 8255266859) (lf 8255266859))) (node (node (lf 2885787659) (lf 3178845) (lf 2885787659) (lf 2885787659)) (node (lf 15637749897) (lf 927837186387722286) (lf 15637749897) (lf 15637749897)) (node (lf 102158438020456222141603906) (lf 12616982588) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1153054011731804368) (lf 107764085456946) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 720655664502898824) (lf 1597492) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 31339772698647) (lf 123157785346106) (lf 31339772698647) (lf 31339772698647)) (node (lf 104576584825608357357895706) (lf 1062952873400983612) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8389615723) (lf 134154915053656) (lf 8389615723) (lf 8389615723))) (node (node (lf 828750302433935496) (lf 105562780467216) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 16980091037) (lf 1008926169741606996) (lf 16980091037) (lf 16980091037)) (node (lf 1892581) (lf 7748299118475156291592) (lf 1892581) (lf 1892581)) (lf 2023663))) (node (node (node (lf 1089541) (lf 3326269) (lf 1089541) (lf 1089541)) (node (lf 6510092321) (lf 92364614303784) (lf 6510092321) (lf 6510092321)) (node (lf 14832672909) (lf 945837291984273428) (lf 14832672909) (lf 14832672909)) (node (lf 139104396091627) (lf 7231970434992514236436) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9887580933094851559428) (lf 3211625) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1941675) (lf 1135009369000722484) (lf 1941675) (lf 1941675)) (node (lf 51132995625029) (lf 14094426194) (lf 51132995625029) (lf 51132995625029)) (node (lf 9224480056519836713138) (lf 127555697705016) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161191059) (lf 14631329882) (lf 14161191059) (lf 14161191059)) (node (lf 31339772813353) (lf 131954281152576) (lf 31339772813353) (lf 31339772813353)) (node (lf 53332555816989) (lf 1062972120760156228) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727732084845) (lf 9002857885863061717048) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14698127515) (lf 8265105194513416765456) (lf 14698127515) (lf 14698127515)) (node (lf 141300197728441) (lf 1004379691844468744) (lf 141300197728441) (lf 141300197728441)) (node (lf 7852564549) (lf 127552476479496) (lf 7852564549) (lf 7852564549)) (lf 17249050849))) (node (node (node (lf 1105927) (lf 3211591) (lf 1105927) (lf 1105927)) (node (lf 15302197380) (lf 138549740404776) (lf 15302197380) (lf 15302197380)) (node (lf 114912858300559) (lf 1004411579695415334) (lf 114912858300559) (lf 114912858300559)) (node (lf 7584210991) (lf 97867675353126) (lf 7584210991) (lf 7584210991))) (node (node (lf 1286285) (lf 3178869) (lf 1286285) (lf 1286285)) (node (lf 1071961176664227982) (lf 963883575726948404) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 102762974726246480931749908) (lf 15839518828) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2023667) (lf 115461874925636) (lf 2023667) (lf 2023667))) (node (node (lf 10537312403) (lf 6420169578360718196752) (lf 10537312403) (lf 10537312403)) (node (lf 67624059232299) (lf 123159127523406) (lf 67624059232299) (lf 67624059232299)) (node (lf 16980386013) (lf 1004423676739420234) (lf 16980386013) (lf 16980386013)) (node (lf 139105067049149) (lf 8117513251714218213436) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 85835946946058649289785356) (lf 95667980976156) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1459221260487139394) (lf 909801897895477256) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 7986798631) (lf 9002983960264349253640) (lf 7986798631) (lf 7986798631)) (lf 3211529))) (node (node (node (lf 7305658333200028598407) (lf 3211601) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1035927981531660455) (lf 1135002771930906670) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 62128917192721) (lf 882810541734133802) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129722695761) (lf 97867943788586) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7600842263877932630150) (lf 1597475) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1089973376620322962) (lf 123157516910646) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 9076798002144061472918) (lf 1099000916571226162) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17248985273) (lf 129755928952906) (lf 17248985273) (lf 17248985273))) (node (node (lf 10134659209) (lf 8264925050528321617936) (lf 10134659209) (lf 10134659209)) (node (lf 35738222026781) (lf 138553498501216) (lf 35738222026781) (lf 35738222026781)) (node (lf 106390194929471084095537184) (lf 990910671653404760) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1056879) (lf 9003056050843736145988) (lf 1056879) (lf 1056879))) (node (node (lf 8117414157133615939732) (lf 8855274910680699322396) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 963883583311200390) (lf 14966423564) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 13282160193960349040680) (lf 118756651761676) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3375389)))) (node (node (node (node (lf 286739) (lf 3522863) (lf 286739) (lf 286739)) (node (lf 1826971) (lf 1080949679992766492) (lf 1826971) (lf 1826971)) (node (lf 15906463941) (lf 9932890132) (lf 15906463941) (lf 15906463941)) (node (lf 15906726091) (lf 115458653700116) (lf 15906726091) (lf 15906726091))) (node (node (lf 10403029131) (lf 3375457) (lf 10403029131) (lf 10403029131)) (node (lf 10994736874783047434250) (lf 9298140893534214635566) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 133605361377491) (lf 13154115652) (lf 133605361377491) (lf 133605361377491)) (node (lf 7852679219) (lf 120958225186866) (lf 7852679219) (lf 7852679219))) (node (node (lf 936836693155233928) (lf 13087719478) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 93696104730989123407757334) (lf 981886979388637242) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003542139083) (lf 1004413780731969604) (lf 138003542139083) (lf 138003542139083)) (node (lf 8255135803) (lf 129757942218856) (lf 8255135803) (lf 8255135803))) (node (node (lf 972878685320429704) (lf 9298023783451228373008) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 516151) (lf 9298140915524447191126) (lf 516151) (lf 516151)) (node (lf 1925351) (lf 8707610875103090622472) (lf 1925351) (lf 1925351)) (lf 1958079))) (node (node (node (lf 1409392645) (lf 3440961) (lf 1409392645) (lf 1409392645)) (node (lf 15100813469) (lf 8264961092519480180776) (lf 15100813469) (lf 15100813469)) (node (lf 990906280788394124) (lf 1004423673115541524) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 139104396091621) (lf 7969876226739257507860) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1206980094371930116) (lf 3178861) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 1941645) (lf 981890277923356724) (lf 1941645) (lf 1941645)) (node (lf 46734814781461) (lf 14496292952) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727329169461) (lf 108864268189756) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14161240211) (lf 16107724912) (lf 14161240211) (lf 14161240211)) (node (lf 12953526455) (lf 981890277923520576) (lf 12953526455) (lf 12953526455)) (node (lf 68725987057749) (lf 1004417079401119814) (lf 68725987057749) (lf 68725987057749)) (node (lf 68727329235005) (lf 8117459206319666413624) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14698111115) (lf 9298239956233342550032) (lf 14698111115) (lf 14698111115)) (node (lf 1153027620231151776) (lf 12818907144) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1908965) (lf 7748434226463977652232) (lf 1908965) (lf 1908965)) (lf 2105537))) (node (node (node (lf 4764803079) (lf 3342663) (lf 4764803079) (lf 4764803079)) (node (lf 56628540203047) (lf 1008898681950863400) (lf 56628540203047) (lf 56628540203047)) (node (lf 113813078204559) (lf 1004421475300212774) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194343) (lf 108862791794726) (lf 16175194343) (lf 16175194343))) (node (node (lf 5301739535) (lf 3449251) (lf 5301739535) (lf 5301739535)) (node (lf 63225878454323) (lf 131948912214068) (lf 63225878454323) (lf 63225878454323)) (node (lf 65426781003847) (lf 16376389748) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577880279) (lf 129755526299716) (lf 16577880279) (lf 16577880279))) (node (node (lf 3691175955) (lf 85771570872336) (lf 3691175955) (lf 3691175955)) (node (lf 103916399648939) (lf 14630469716) (lf 103916399648939) (lf 103916399648939)) (node (lf 1826911) (lf 1099000918181838922) (lf 1826911) (lf 1826911)) (node (lf 141304224653501) (lf 9003002003250161090620) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 85837127663781805736230924) (lf 864776894657495068) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 11953940565910645915652) (lf 990866691188293640) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15638257863) (lf 81373255860236) (lf 15638257863) (lf 15638257863)) (lf 3178765))) (node (node (node (lf 1188959098322862084) (lf 3227987) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1384489) (lf 102266258800686) (lf 1384489) (lf 1384489)) (node (lf 16174948559) (lf 1004413778987139114) (lf 16174948559) (lf 16174948559)) (node (lf 13577380161132323242064) (lf 114360618450986) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 18143082815497) (lf 927848736091652124) (lf 18143082815497) (lf 18143082815497)) (node (lf 33538661834773) (lf 1008906378532257846) (lf 33538661834773) (lf 33538661834773)) (node (lf 1549291054346977364) (lf 1004411580903374904) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 17248887001) (lf 120960238452816) (lf 17248887001) (lf 17248887001))) (node (node (lf 14563860617) (lf 864770297587728400) (lf 14563860617) (lf 14563860617)) (node (lf 68723570860061) (lf 1008919572671791182) (lf 68723570860061) (lf 68723570860061)) (node (lf 123709622460577) (lf 1062970465587028060) (lf 123709622460577) (lf 123709622460577)) (node (lf 1007711) (lf 9002984000946279481426) (lf 1007711) (lf 1007711))) (node (node (lf 270363) (lf 8043645193033766928412) (lf 270363) (lf 270363)) (node (lf 1663051) (lf 882810539720867852) (lf 1663051) (lf 1663051)) (node (lf 1621357445551783976) (lf 134149814779916) (lf 1621357445551783976) (lf 1621357445551783976)) (lf 3522845)))) (node (node (node (node (lf 1204357) (lf 3424567) (lf 1204357) (lf 1204357)) (node (lf 1564815) (lf 9298140883638609985564) (lf 1564815) (lf 1564815)) (node (lf 15906463885) (lf 1004406080929234964) (lf 15906463885) (lf 15906463885)) (node (lf 16846250155) (lf 129752305074196) (lf 16846250155) (lf 16846250155))) (node (node (lf 13624270987) (lf 3490145) (lf 13624270987) (lf 13624270987)) (node (lf 15772016811) (lf 100061195714612) (lf 15772016811) (lf 15772016811)) (node (lf 981902380672499858) (lf 14966898758) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16846332147) (lf 103366441533496) (lf 16846332147) (lf 16846332147))) (node (node (lf 3422724115) (lf 13087801408) (lf 3422724115) (lf 3422724115)) (node (lf 135802102669479) (lf 8265123232001670463546) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956933029675210) (lf 1004418178778546244) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980598971) (lf 8117396152626348228658) (lf 16980598971) (lf 16980598971))) (node (node (lf 3959660571) (lf 123154966773776) (lf 3959660571) (lf 3959660571)) (node (lf 1564855) (lf 9298167939321234718810) (lf 1564855) (lf 1564855)) (node (lf 1990851) (lf 101164197019656) (lf 1990851) (lf 1990851)) (lf 8658067569))) (node (node (node (lf 10000343173) (lf 3547567) (lf 10000343173) (lf 10000343173)) (node (lf 12953329809) (lf 864783493069537320) (lf 12953329809) (lf 12953329809)) (node (lf 1695823) (lf 1099000914557960212) (lf 1695823) (lf 1695823)) (node (lf 1974509) (lf 7969939277134040809492) (lf 1974509) (lf 1974509))) (node (node (lf 10537246859) (lf 3309933) (lf 10537246859) (lf 10537246859)) (node (lf 61026049810471) (lf 13825065012) (lf 61026049810471) (lf 61026049810471)) (node (lf 51133264076821) (lf 14967079004) (lf 51133264076821) (lf 51133264076821)) (node (lf 112434676543674628493180980) (lf 118759872987196) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 29139004465171) (lf 113262784577614) (lf 29139004465171) (lf 29139004465171)) (node (lf 12953526441) (lf 9298122889031309770816) (lf 12953526441) (lf 12953526441)) (node (lf 12839492374438441861204) (lf 1004423676470984774) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 114852675792889672658288700) (lf 8560280143281303289912) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 33537051025429) (lf 7084306414808068325404) (lf 33537051025429) (lf 33537051025429)) (node (lf 581699) (lf 1004403881100640264) (lf 581699) (lf 581699)) (node (lf 16443547845) (lf 7748515291257270468616) (lf 16443547845) (lf 16443547845)) (lf 3187075))) (node (node (node (lf 10134560903) (lf 3260747) (lf 10134560903) (lf 10134560903)) (node (lf 100617059377319) (lf 8265123222106065813544) (lf 100617059377319) (lf 100617059377319)) (node (lf 8191291231262545068174) (lf 1062972118746890278) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040943791) (lf 120957419880486) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731956871) (lf 3391869) (lf 9731956871) (lf 9731956871)) (node (lf 102816619585683) (lf 1135026961187029044) (lf 102816619585683) (lf 102816619585683)) (node (lf 103367511432038939215151126) (lf 1004410480989077554) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577650871) (lf 115462009143366) (lf 16577650871) (lf 16577650871))) (node (node (lf 1237127) (lf 7600815242275805528080) (lf 1237127) (lf 1237127)) (node (lf 138001260109995) (lf 119861129461846) (lf 138001260109995) (lf 138001260109995)) (node (lf 778319) (lf 1099000918584492112) (lf 778319) (lf 778319)) (node (lf 139104664395965) (lf 8707809066472044118084) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 121508719730843) (lf 1080949679992504348) (lf 121508719730843) (lf 121508719730843)) (node (lf 12027736550504854511682) (lf 1099000913752653832) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16577781959) (lf 93467883945996) (lf 16577781959) (lf 16577781959)) (lf 3375377))) (node (node (node (lf 1188972292932182020) (lf 3424599) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 57728185999369) (lf 9298023799943902789678) (lf 57728185999369) (lf 57728185999369)) (node (lf 16174948497) (lf 1044940128319766570) (lf 16174948497) (lf 16174948497)) (node (lf 132507192107217) (lf 129753781469226) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10035389081661512728584) (lf 1008913529384468508) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 64325524332597) (lf 9298140897932261146678) (lf 64325524332597) (lf 64325524332597)) (node (lf 15101272279) (lf 1044940129259290680) (lf 15101272279) (lf 15101272279)) (node (lf 1153056760913527000) (lf 118761349382226) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 14563942549) (lf 1134986279256490000) (lf 14563942549) (lf 14563942549)) (node (lf 68723570810909) (lf 9298122896727891165262) (lf 68723570810909) (lf 68723570810909)) (node (lf 9445746397716005126304) (lf 1099008064269221996) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 2105591) (lf 9003074072938827055186) (lf 2105591) (lf 2105591))) (node (node (lf 221199) (lf 113260167282716) (lf 221199) (lf 221199)) (node (lf 12175328513094792527882) (lf 909804096918732812) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 15638241449) (lf 91269397528596) (lf 15638241449) (lf 15638241449)) (lf 3162407))))) (node (node (node (node (node (lf 90117) (lf 3162411) (lf 90117) (lf 90117)) (node (lf 1319063) (lf 138548935098396) (lf 1319063) (lf 1319063)) (node (lf 13893197963) (lf 1044940126306500620) (lf 13893197963) (lf 13893197963)) (node (lf 7315742795) (lf 97866467393556) (lf 7315742795) (lf 7315742795))) (node (node (lf 11342585993) (lf 3359067) (lf 11342585993) (lf 11342585993)) (node (lf 128104447402121) (lf 123156980039726) (lf 128104447402121) (lf 128104447402121)) (node (lf 50033483997203) (lf 14966734898) (lf 50033483997203) (lf 50033483997203)) (node (lf 1153054011731837160) (lf 8560262121186212380714) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 88520417976457) (lf 11677491246) (lf 88520417976457) (lf 88520417976457)) (node (lf 11363716799950966136852) (lf 8855301948771138011194) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 51133398278219) (lf 1004410481660166204) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153055660596461752) (lf 120960775323736) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 14563942537) (lf 102264245534736) (lf 14563942537) (lf 14563942537)) (node (lf 139100906021021) (lf 981902372551442516) (lf 139100906021021) (lf 139100906021021)) (node (lf 942187) (lf 8559919828922833928200) (lf 942187) (lf 942187)) (node (lf 2056431) (lf 9003074085033454960744) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1204363) (lf 3440955) (lf 1204363) (lf 1204363)) (node (lf 6509830173) (lf 837761893560385576) (lf 6509830173) (lf 6509830173)) (node (lf 14832771213) (lf 909808494965243924) (lf 14832771213) (lf 14832771213)) (node (lf 68727060930661) (lf 7231952420594004721684) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1155085) (lf 3228003) (lf 1155085) (lf 1155085)) (node (lf 1053944579064422538) (lf 102260219002932) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 48933972369477) (lf 13960208464) (lf 48933972369477) (lf 48933972369477)) (node (lf 16846315731) (lf 115461069619256) (lf 16846315731) (lf 16846315731))) (node (node (lf 10134659219) (lf 13826023502) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651826838) (lf 117660629778496) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810525) (lf 1044942878508122180) (lf 1810525) (lf 1810525)) (node (lf 16846119099) (lf 7748479288848530505784) (lf 16846119099) (lf 16846119099))) (node (node (lf 10537361555) (lf 981863889644453904) (lf 10537361555) (lf 10537361555)) (node (lf 96718788228421268288241696) (lf 105015977697340) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7047258181) (lf 115457848393736) (lf 7047258181) (lf 7047258181)) (lf 8657838145))) (node (node (node (lf 1220741) (lf 3293509) (lf 1220741) (lf 1220741)) (node (lf 417827) (lf 119858042454056) (lf 417827) (lf 417827)) (node (lf 100949364644900102929432590) (lf 1004403883113906214) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584211051) (lf 9003056024455457079316) (lf 7584211051) (lf 7584211051))) (node (node (lf 1187981) (lf 3482023) (lf 1187981) (lf 1187981)) (node (lf 855780147877691534) (lf 16107044916) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 51132995510293) (lf 15838576703) (lf 51132995510293) (lf 51132995510293)) (node (lf 7986896951) (lf 108864805060676) (lf 7986896951) (lf 7986896951))) (node (node (lf 10182981059645083369476) (lf 1008926176385433690) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 33539064487979) (lf 13825114190) (lf 33539064487979) (lf 33539064487979)) (node (lf 16980353243) (lf 1004418179181199434) (lf 16980353243) (lf 16980353243)) (node (lf 139105067245789) (lf 9002893916859104002108) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 51129237020685) (lf 8264898035527627112476) (lf 51129237020685) (lf 51129237020685)) (node (lf 1663171) (lf 1004410478170505224) (lf 1663171) (lf 1663171)) (node (lf 7986815079) (lf 7969939270536971042824) (lf 7986815079) (lf 7986815079)) (lf 3318163))) (node (node (node (lf 11208417415) (lf 3490127) (lf 11208417415) (lf 11208417415)) (node (lf 100617059360903) (lf 864786790262145070) (lf 100617059360903) (lf 100617059360903)) (node (lf 62128917192783) (lf 1004403883382341674) (lf 62128917192783) (lf 62128917192783)) (node (lf 1974385) (lf 9002893904764476096550) (lf 1974385) (lf 1974385))) (node (node (lf 11745222791) (lf 3383707) (lf 11745222791) (lf 11745222791)) (node (lf 133053390700723) (lf 864791189650931766) (lf 133053390700723) (lf 133053390700723)) (node (lf 9076798002144061571270) (lf 1044940128856637490) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577798329) (lf 114362765934666) (lf 16577798329) (lf 16577798329))) (node (node (lf 12282159239) (lf 7084333429808762830864) (lf 12282159239) (lf 12282159239)) (node (lf 9224227823600260169882) (lf 131956025983066) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1843297) (lf 1062964968028889170) (lf 1843297) (lf 1843297)) (node (lf 9335178535360133824700) (lf 8560280149878373056580) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 121508719730837) (lf 102265050841116) (lf 121508719730837) (lf 121508719730837)) (node (lf 127008023109831) (lf 9395757068) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129454243881) (lf 108861046964236) (lf 62129454243881) (lf 62129454243881)) (lf 3277077)))) (node (node (node (node (lf 90119) (lf 3359023) (lf 90119) (lf 90119)) (node (lf 1269911) (lf 8265069172313467502620) (lf 1269911) (lf 1269911)) (node (lf 14832771275) (lf 1099000914021089292) (lf 14832771275) (lf 14832771275)) (node (lf 7181262891) (lf 108861583835156) (lf 7181262891) (lf 7181262891))) (node (node (lf 5033271307) (lf 3244381) (lf 5033271307) (lf 5033271307)) (node (lf 128105521160329) (lf 7896134300734210031662) (lf 128105521160329) (lf 128105521160329)) (node (lf 102158438002440724053245970) (lf 12819333180) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1153054011597586640) (lf 114361155321906) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 7674566190327676371080) (lf 123158389325876) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 65424767508519) (lf 131953878499386) (lf 65424767508519) (lf 65424767508519)) (node (lf 121510733439179) (lf 1099000917242314812) (lf 121510733439179) (lf 121510733439179)) (node (lf 8389615707) (lf 127558113624156) (lf 8389615707) (lf 8389615707))) (node (node (lf 972865490509791368) (lf 864770298930003984) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1135012671898730652) (lf 1135026961187029076) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1925349) (lf 9002677715489687502856) (lf 1925349) (lf 1925349)) (lf 2023647))) (node (node (node (lf 872488965) (lf 3350935) (lf 872488965) (lf 872488965)) (node (lf 1319069) (lf 1008898681950601256) (lf 1319069) (lf 1319069)) (node (lf 15906414733) (lf 1004418175557320724) (lf 15906414733) (lf 15906414733)) (node (lf 16175177963) (lf 7748479269057321205780) (lf 16175177963) (lf 16175177963))) (node (node (lf 1206973497100812292) (lf 3260777) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 15906349227) (lf 12885426228) (lf 15906349227) (lf 15906349227)) (node (lf 64327672045651) (lf 14093639762) (lf 64327672045651) (lf 64327672045651)) (node (lf 2007157) (lf 129754720993336) (lf 2007157) (lf 2007157))) (node (node (lf 12013723795) (lf 15033983072) (lf 12013723795) (lf 12013723795)) (node (lf 35737953558569) (lf 138551351017536) (lf 35737953558569) (lf 35737953558569)) (node (lf 68725718605909) (lf 1098986074036666436) (lf 68725718605909) (lf 68725718605909)) (node (lf 70926889558125) (lf 7748515317645549535288) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 12550627475) (lf 8265123208911926280208) (lf 12550627475) (lf 12550627475)) (node (lf 869299194305118368) (lf 666607518017028104) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15906709733) (lf 129751499767816) (lf 15906709733) (lf 15906709733)) (lf 17249050817))) (node (node (node (lf 1006706695) (lf 3227975) (lf 1006706695) (lf 1006706695)) (node (lf 1368103) (lf 8265069178910537269288) (lf 1368103) (lf 1368103)) (node (lf 131405666967751) (lf 1004413778718703654) (lf 131405666967751) (lf 131405666967751)) (node (lf 7449927727) (lf 101166210285606) (lf 7449927727) (lf 7449927727))) (node (node (lf 1171471) (lf 3277173) (lf 1171471) (lf 1171471)) (node (lf 1466419) (lf 981897974504865844) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400518164) (lf 16375513151) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2023655) (lf 118760409858116) (lf 2023655) (lf 2023655))) (node (node (lf 10537312389) (lf 702640710196887568) (lf 10537312389) (lf 10537312389)) (node (lf 32439015923739) (lf 131955220676686) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101304989) (lf 1044946171204460618) (lf 15101304989) (lf 15101304989)) (node (lf 141304224719085) (lf 9002956967253887303740) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 85837127663781805736280084) (lf 9297942725255005323292) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1459212463387459588) (lf 1004413776705437704) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 6912794663) (lf 9003001974662858768392) (lf 6912794663) (lf 6912794663)) (lf 3260681))) (node (node (node (lf 1122313) (lf 3244369) (lf 1122313) (lf 1122313)) (node (lf 1035923583082487942) (lf 100067235512366) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1513271053890756686) (lf 882798991828877354) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 70926084186193) (lf 101166478721066) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 1187857) (lf 13087408144) (lf 1187857) (lf 1187857)) (node (lf 33538930286643) (lf 131953610063926) (lf 33538930286643) (lf 33538930286643)) (node (lf 9076798001593970114710) (lf 860290895269298232) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443580633) (lf 134153975529546) (lf 16443580633) (lf 16443580633))) (node (node (lf 12416376981) (lf 9297942718657935556624) (lf 12416376981) (lf 12416376981)) (node (lf 68723839311931) (lf 138554572243056) (lf 68723839311931) (lf 68723839311931)) (node (lf 106390194929471084095471648) (lf 1004423677678944344) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 1056863) (lf 9003074065242245660740) (lf 1056863) (lf 1056863))) (node (node (lf 8117414157133615939724) (lf 9297996768450533867548) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1035941177349128326) (lf 860288693293219852) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13282160193960349040680) (lf 120955675049996) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3391773)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162419) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1237135) (lf 1134992876326518812) (lf 1237135) (lf 1237135)) (node (lf 13624713357) (lf 14966489108) (lf 13624713357) (lf 13624713357)) (node (lf 16040943819) (lf 118757188632596) (lf 16040943819) (lf 16040943819))) (node (node (lf 11476770955) (lf 3408225) (lf 11476770955) (lf 11476770955)) (node (lf 10994736881380117200906) (lf 837769590141796404) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 133605092909203) (lf 14966882372) (lf 133605092909203) (lf 133605092909203)) (node (lf 7986896947) (lf 127555295051826) (lf 7986896947) (lf 7986896947))) (node (node (lf 936836693155217544) (lf 13087752250) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 101717107957927) (lf 1008908577555513402) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003407855819) (lf 936856487451033668) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980599027) (lf 134155988795496) (lf 16980599027) (lf 16980599027))) (node (node (lf 972878685320413320) (lf 113259361976336) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 516143) (lf 8855446079352376918102) (lf 516143) (lf 516143)) (node (lf 1990887) (lf 93467615510536) (lf 1990887) (lf 1990887)) (lf 1827007))) (node (node (node (lf 4630618117) (lf 3473729) (lf 4630618117) (lf 4630618117)) (node (lf 1319057) (lf 7084387486198430908456) (lf 1319057) (lf 1319057)) (node (lf 1062963874826322060) (lf 1044916484390510612) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 16175177957) (lf 8117450179329202356244) (lf 16175177957) (lf 16175177957))) (node (node (lf 86321394720907) (lf 3195245) (lf 86321394720907) (lf 86321394720907)) (node (lf 15906349197) (lf 1008911876090232884) (lf 15906349197) (lf 15906349197)) (node (lf 64327135158293) (lf 14967046232) (lf 64327135158293) (lf 64327135158293)) (node (lf 13724936101522781798484) (lf 111063291478076) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 14161436819) (lf 16912449571) (lf 14161436819) (lf 14161436819)) (node (lf 12416639145) (lf 1008911876090396736) (lf 12416639145) (lf 12416639145)) (node (lf 53332555767837) (lf 1004418178912763974) (lf 53332555767837) (lf 53332555767837)) (node (lf 68726792364093) (lf 7748569360841078079544) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14698373275) (lf 756690502795198492) (lf 14698373275) (lf 14698373275)) (node (lf 1153027620231119008) (lf 9127583752) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16443613413) (lf 7969795155348894924808) (lf 16443613413) (lf 16443613413)) (lf 17248952513))) (node (node (node (lf 2617434119) (lf 3162443) (lf 2617434119) (lf 2617434119)) (node (lf 88859811120685952419553314) (lf 1080956277062533160) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 131405532717199) (lf 990883183862710310) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175194319) (lf 114360350015526) (lf 16175194319) (lf 16175194319))) (node (node (lf 3154239495) (lf 3187075) (lf 3154239495) (lf 3154239495)) (node (lf 92484965266054652776169490) (lf 138546787287092) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 47834326425623) (lf 846774592856358962) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577880247) (lf 134153572876356) (lf 16577880247) (lf 16577880247))) (node (node (lf 3691175943) (lf 702640712344371216) (lf 3691175943) (lf 3691175943)) (node (lf 103916399648923) (lf 15033172052) (lf 103916399648923) (lf 103916399648923)) (node (lf 794719) (lf 1004418179583852624) (lf 794719) (lf 794719)) (node (lf 141304224522429) (lf 7969939303522319876164) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 86322065875085) (lf 10469408796) (lf 86322065875085) (lf 86322065875085)) (node (lf 125357547602052) (lf 1004423672310235144) (lf 125357547602052) (lf 125357547602052)) (node (lf 15638257831) (lf 91268860657676) (lf 15638257831) (lf 15638257831)) (lf 3244301))) (node (node (node (lf 9740061023700435124228) (lf 3277139) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 31338833174537) (lf 7600896323561772761134) (lf 31338833174537) (lf 31338833174537)) (node (lf 14027448465) (lf 945860936517435434) (lf 14027448465) (lf 14027448465)) (node (lf 13577380161132323209296) (lf 118758665027626) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 44531361882121) (lf 85767544397852) (lf 44531361882121) (lf 44531361882121)) (node (lf 64325524299827) (lf 1135007169977679926) (lf 64325524299827) (lf 64325524299827)) (node (lf 1549291054346977364) (lf 1004418177973239864) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 17248886969) (lf 127557308317776) (lf 17248886969) (lf 17248886969))) (node (node (lf 14564139159) (lf 9664102416) (lf 14564139159) (lf 14564139159)) (node (lf 35738221977629) (lf 1135020364117213262) (lf 35738221977629) (lf 35738221977629)) (node (lf 9445746397716005191888) (lf 1099000919389798492) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 909407) (lf 8560280157574954451026) (lf 909407) (lf 909407))) (node (node (lf 270351) (lf 8265006121918684200988) (lf 270351) (lf 270351)) (node (lf 50033081278475) (lf 882782499154460684) (lf 50033081278475) (lf 50033081278475)) (node (lf 16175145191) (lf 8560117989505461846028) (lf 16175145191) (lf 16175145191)) (lf 3359007)))) (node (node (node (node (lf 1597573) (lf 3178809) (lf 1597573) (lf 1597573)) (node (lf 1826959) (lf 8855446047466539712540) (lf 1826959) (lf 1826959)) (node (lf 14832771269) (lf 882786897200971796) (lf 14832771269) (lf 14832771269)) (node (lf 15772246187) (lf 134150351650836) (lf 15772246187) (lf 15772246187))) (node (node (lf 11476885643) (lf 3514795) (lf 11476885643) (lf 11476885643)) (node (lf 12550758539) (lf 1080963973643681844) (lf 12550758539) (lf 12550758539)) (node (lf 1089988771729391762) (lf 13557555274) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16443662547) (lf 107764488110136) (lf 16443662547) (lf 16443662547))) (node (node (lf 5570207763) (lf 105558753935395) (lf 5570207763) (lf 5570207763)) (node (lf 135801968418983) (lf 9298167921729048674362) (lf 135801968418983) (lf 135801968418983)) (node (lf 8191345281055680184474) (lf 972885278027612228) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846315739) (lf 9002839868166017318962) (lf 16846315739) (lf 16846315739))) (node (node (lf 6107144219) (lf 131951059927056) (lf 6107144219) (lf 6107144219)) (node (lf 1564847) (lf 9298239996915272777818) (lf 1564847) (lf 1564847)) (node (lf 1089999768121016514) (lf 103363220307976) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 8658067553))) (node (node (node (lf 1122437) (lf 3178821) (lf 1122437) (lf 1122437)) (node (lf 15100813457) (lf 9298023796645367906344) (lf 15100813457) (lf 15100813457)) (node (lf 44535523139655) (lf 1004396186532397094) (lf 44535523139655) (lf 44535523139655)) (node (lf 16980484325) (lf 8117513229723985657876) (lf 16980484325) (lf 16980484325))) (node (node (lf 1155211) (lf 3342701) (lf 1155211) (lf 1155211)) (node (lf 11142328850567594852366) (lf 688180) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 64327403610181) (lf 15570108479) (lf 64327403610181) (lf 64327403610181)) (node (lf 13724936101521842143284) (lf 120958896275516) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 46732801187861) (lf 1080977167783411747) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953526441) (lf 8265123235300205346880) (lf 12953526441) (lf 12953526441)) (node (lf 12839366271999406669852) (lf 1062958370959122502) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 114852675792889672121417788) (lf 9003002001051137835064) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 51129237069845) (lf 92369446043676) (lf 51129237069845) (lf 51129237069845)) (node (lf 614467) (lf 860290892048072712) (lf 614467) (lf 614467)) (node (lf 2007269) (lf 8117450172732132589576) (lf 2007269) (lf 2007269)) (lf 3219847))) (node (node (node (lf 11208302727) (lf 3293515) (lf 11208302727) (lf 11208302727)) (node (lf 96218610196615) (lf 9298140890235679752232) (lf 96218610196615) (lf 96218610196615)) (node (lf 8781650092566125297806) (lf 1099000915765919782) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040911055) (lf 127554489745446) (lf 16040911055) (lf 16040911055))) (node (node (lf 11745239183) (lf 3416479) (lf 11745239183) (lf 11745239183)) (node (lf 133603213631667) (lf 1080987063388209204) (lf 133603213631667) (lf 133603213631667)) (node (lf 119311441748167) (lf 1004413779524010034) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577896681) (lf 118760544075846) (lf 16577896681) (lf 16577896681))) (node (node (lf 1499287) (lf 756683907872915472) (lf 1499287) (lf 1499287)) (node (lf 7010609527555859234970) (lf 123159664394326) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1843423) (lf 972892974609006674) (lf 1843423) (lf 1843423)) (node (lf 9445872513900345131228) (lf 9002956971651933814852) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 88521223348365) (lf 1134992876326256668) (lf 88521223348365) (lf 88521223348365)) (node (lf 12027664488512300269574) (lf 666609717040283660) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16577781927) (lf 97865930522636) (lf 16577781927) (lf 16577781927)) (lf 3408145))) (node (node (node (lf 9731907719) (lf 3178841) (lf 9731907719) (lf 9731907719)) (node (lf 12416524455) (lf 113261375242286) (lf 12416524455) (lf 12416524455)) (node (lf 1080987069898670224) (lf 1062942977796333610) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 132507192074449) (lf 134151828045866) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10035389081661512712200) (lf 1135014318951071772) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 64325255864341) (lf 9298167919530025418806) (lf 64325255864341) (lf 64325255864341)) (node (lf 15101272279) (lf 1062950674377728056) (lf 15101272279) (lf 15101272279)) (node (lf 1153056760913526968) (lf 120960372670546) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 12416360585) (lf 100065222246416) (lf 12416360585) (lf 12416360585)) (node (lf 11658900734477227950108) (lf 8265123242996786741326) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 9445746397715736690848) (lf 1099008066416705644) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 2105583) (lf 9003002018643323879512) (lf 2105583) (lf 2105583))) (node (node (lf 778267) (lf 10469670940) (lf 778267) (lf 778267)) (node (lf 12175328519691862294538) (lf 945832893937762316) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175145129) (lf 7231871355800711905300) (lf 16175145129) (lf 16175145129)) (lf 3211559))))) (node (node (node (node (node (lf 155653) (lf 3195179) (lf 155653) (lf 155653)) (node (lf 1319055) (lf 927827290783072284) (lf 1319055) (lf 1319055)) (node (lf 129207314800843) (lf 1044912086343999500) (lf 129207314800843) (lf 129207314800843)) (node (lf 7315742763) (lf 101165002326036) (lf 7315742763) (lf 7315742763))) (node (node (lf 756683911430455428) (lf 3391835) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 12416524425) (lf 131953073193006) (lf 12416524425) (lf 12416524425)) (node (lf 50033618214931) (lf 12819300408) (lf 50033618214931) (lf 50033618214931)) (node (lf 1085498367919587536) (lf 101167015591986) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 114908697043081) (lf 13087653934) (lf 114908697043081) (lf 114908697043081)) (node (lf 1499191) (lf 113262180548666) (lf 1499191) (lf 1499191)) (node (lf 104575551798932480008470554) (lf 972880879981101116) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2056315) (lf 127557845188696) (lf 2056315) (lf 2056315))) (node (node (lf 14564139169) (lf 8264979093723850162192) (lf 14564139169) (lf 14564139169)) (node (lf 12953559197) (lf 1008923970718318676) (lf 12953559197) (lf 12953559197)) (node (lf 942115) (lf 81372987424776) (lf 942115) (lf 942115)) (lf 2056415))) (node (node (node (lf 1597587) (lf 3506491) (lf 1597587) (lf 1597587)) (node (lf 4362346513) (lf 864783491727261736) (lf 4362346513) (lf 4362346513)) (node (lf 15906513037) (lf 1004413777510744084) (lf 15906513037) (lf 15906513037)) (node (lf 1639371844329750628) (lf 7748461254658811691028) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 15944059559947) (lf 3309923) (lf 15944059559947) (lf 15944059559947)) (node (lf 1548459) (lf 1008908577555300404) (lf 1548459) (lf 1548459)) (node (lf 64327403610195) (lf 13959422032) (lf 64327403610195) (lf 64327403610195)) (node (lf 16846315699) (lf 118759604551736) (lf 16846315699) (lf 16846315699))) (node (node (lf 10403094675) (lf 1597524) (lf 10403094675) (lf 10403094675)) (node (lf 1515577) (lf 119859653066816) (lf 1515577) (lf 1515577)) (node (lf 53332555817045) (lf 1062957277017636932) (lf 53332555817045) (lf 53332555817045)) (node (lf 9298289549712696230074) (lf 8560136028093227171896) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10537361547) (lf 1008885487811330064) (lf 10537361547) (lf 10537361547)) (node (lf 11806492703664705601568) (lf 860264503768612872) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7852630117) (lf 118756383326216) (lf 7852630117) (lf 7852630117)) (lf 2105597))) (node (node (node (lf 13221666949) (lf 3342661) (lf 13221666949) (lf 13221666949)) (node (lf 1384581) (lf 123156577386536) (lf 1384581) (lf 1384581)) (node (lf 114912858300615) (lf 1004406082137194534) (lf 114912858300615) (lf 114912858300615)) (node (lf 7584211047) (lf 93469628776486) (lf 7584211047) (lf 7584211047))) (node (node (lf 10537246853) (lf 3506545) (lf 10537246853) (lf 10537246853)) (node (lf 1071961176664260774) (lf 16912449588) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327672045589) (lf 15839256684) (lf 64327672045589) (lf 64327672045589)) (node (lf 7986798647) (lf 111063828348996) (lf 7986798647) (lf 7986798647))) (node (node (lf 83418980840616371454885892) (lf 1135026965952036954) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 67624059232307) (lf 117661569302606) (lf 67624059232307) (lf 67624059232307)) (node (lf 14832853149) (lf 972888576562495562) (lf 14832853149) (lf 14832853149)) (node (lf 139105067245757) (lf 9002947960054632546364) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 51131384569877) (lf 783712100559470620) (lf 51131384569877) (lf 51131384569877)) (node (lf 1728707) (lf 891787499385962504) (lf 1728707) (lf 1728707)) (node (lf 7047274567) (lf 8117513223126915891208) (lf 7047274567) (lf 7047274567)) (lf 3350935))) (node (node (node (lf 13355901063) (lf 3539279) (lf 13355901063) (lf 13355901063)) (node (lf 127005875364007) (lf 11677368366) (lf 127005875364007) (lf 127005875364007)) (node (lf 53331750412305) (lf 860290894329774122) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129856946281) (lf 9002956955159259398182) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13892706439) (lf 3506559) (lf 13892706439) (lf 13892706439)) (node (lf 133053122240658) (lf 113261912113206) (lf 133053122240658) (lf 133053122240658)) (node (lf 8191327264458147414166) (lf 1044932977064927282) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17248985321) (lf 118760812511306) (lf 17248985321) (lf 17248985321))) (node (node (lf 14429642887) (lf 95667175669776) (lf 14429642887) (lf 14429642887)) (node (lf 1548349) (lf 138553095848026) (lf 1548349) (lf 1548349)) (node (lf 106390194929471084095537232) (lf 1062972121699680338) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 9445872510601273245884) (lf 9003002007648207601732) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 6936696433977169445004) (lf 837755298235498524) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 118211393151111) (lf 12818939916) (lf 118211393151111) (lf 118211393151111)) (node (lf 62129454227497) (lf 114358605185036) (lf 62129454227497) (lf 62129454227497)) (lf 3293461)))) (node (node (node (node (lf 155655) (lf 3457327) (lf 155655) (lf 155655)) (node (lf 1269903) (lf 981870486714220572) (lf 1269903) (lf 1269903)) (node (lf 15906513099) (lf 1004393986301149204) (lf 15906513099) (lf 15906513099)) (node (lf 16040960235) (lf 111060607123476) (lf 16040960235) (lf 16040960235))) (node (node (lf 5033517067) (lf 3277149) (lf 5033517067) (lf 5033517067)) (node (lf 1044936279962468488) (lf 8043708253324154880046) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 102158438020455122562727954) (lf 14966816828) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1990771) (lf 115460666966066) (lf 1990771) (lf 1990771))) (node (node (lf 936828446616682632) (lf 138546787024931) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 65424767508503) (lf 138550948364346) (lf 65424767508503) (lf 65424767508503)) (node (lf 138003542139091) (lf 1004411581708681284) (lf 138003542139091) (lf 138003542139091)) (node (lf 8389615675) (lf 129757136912476) (lf 8389615675) (lf 8389615675))) (node (node (lf 972878685320429716) (lf 8265006115321614434320) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 532543) (lf 1135030259721961556) (lf 532543) (lf 532543)) (node (lf 1990885) (lf 6272640657369000624136) (lf 1990885) (lf 1990885)) (lf 2023615))) (node (node (node (lf 1409359877) (lf 3375425) (lf 1409359877) (lf 1409359877)) (node (lf 10805813393) (lf 100066832859176) (lf 10805813393) (lf 10805813393)) (node (lf 15906611341) (lf 972858889748545556) (lf 15906611341) (lf 15906611341)) (node (lf 16980484331) (lf 9002857866071852417044) (lf 16980484331) (lf 16980484331))) (node (node (lf 1206980094371930122) (lf 3309929) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 1548429) (lf 105558753935412) (lf 1548429) (lf 1548429)) (node (lf 51132995624981) (lf 14966997074) (lf 51132995624981) (lf 51132995624981)) (node (lf 68727329415221) (lf 134152767569976) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 14161207443) (lf 16107044899) (lf 14161207443) (lf 14161207443)) (node (lf 35737953542185) (lf 927847081992372288) (lf 35737953542185) (lf 35737953542185)) (node (lf 51133398294557) (lf 1099000917779185732) (lf 51133398294557) (lf 51133398294557)) (node (lf 68727329366109) (lf 8117450199120411656248) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14698111123) (lf 9298140877041540218896) (lf 14698111123) (lf 14698111123)) (node (lf 1153027620231151800) (lf 1004384089891045384) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443580645) (lf 134149546344456) (lf 16443580645) (lf 16443580645)) (lf 2105585))) (node (node (node (lf 1543577607) (lf 3260743) (lf 1543577607) (lf 1543577607)) (node (lf 30239724216359) (lf 8855364989270316662824) (lf 30239724216359) (lf 30239724216359)) (node (lf 114912858267791) (lf 1004417077253636134) (lf 114912858267791) (lf 114912858267791)) (node (lf 7449731119) (lf 103365233573926) (lf 7449731119) (lf 7449731119))) (node (node (lf 1140973575) (lf 3309941) (lf 1140973575) (lf 1140973575)) (node (lf 32439284441139) (lf 119852807913524) (lf 32439284441139) (lf 32439284441139)) (node (lf 1761367) (lf 16376127604) (lf 1761367) (lf 1761367)) (node (lf 2023639) (lf 120959433146436) (lf 2023639) (lf 2023639))) (node (node (lf 85771907383428) (lf 6862891436130552741904) (lf 85771907383428) (lf 85771907383428)) (node (lf 94905178124558541550665754) (lf 138552290541646) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16980353181) (lf 1062960569982378058) (lf 16980353181) (lf 16980353181)) (node (lf 141304224719069) (lf 9002983988851651575868) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 85837127663781805736280076) (lf 819740897712701468) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1459221259480481796) (lf 1004418174752014344) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040927463) (lf 8707908112678497615880) (lf 16040927463) (lf 16040927463)) (lf 3293449))) (node (node (node (lf 22541129293831) (lf 3162451) (lf 22541129293831) (lf 22541129293831)) (node (lf 1035927981128999046) (lf 7600878309163263246382) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1513262256791076880) (lf 1004410480452206634) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 13577380161132323242088) (lf 103365502009386) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 9346855575561) (lf 85766403686428) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339638579221) (lf 138550679928886) (lf 31339638579221) (lf 31339638579221)) (node (lf 1777753) (lf 1004406083345154104) (lf 1777753) (lf 1777753)) (node (lf 16443580601) (lf 115462680232016) (lf 16443580601) (lf 16443580601))) (node (node (lf 14563860629) (lf 819734300642934800) (lf 14563860629) (lf 14563860629)) (node (lf 33539064504349) (lf 963883575726997582) (lf 33539064504349) (lf 33539064504349)) (node (lf 106390194929471083827036192) (lf 1062968266563772504) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 1007735) (lf 8117540285406610391122) (lf 1007735) (lf 1007735))) (node (node (lf 8117414155484147122316) (lf 105563585773596) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1035945575395639430) (lf 1004403881369075724) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1621353597059760168) (lf 127552744914956) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3473693)))) (node (node (node (node (lf 1106053) (lf 3227955) (lf 1106053) (lf 1106053)) (node (lf 1564823) (lf 8265105201110486532124) (lf 1564823) (lf 1564823)) (node (lf 15906611403) (lf 1004400583371014164) (lf 15906611403) (lf 15906611403)) (node (lf 16040943787) (lf 120956211920916) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624254603) (lf 3440993) (lf 13624254603) (lf 13624254603)) (node (lf 12550791339) (lf 864791188308672564) (lf 12550791339) (lf 12550791339)) (node (lf 133605361344659) (lf 13289119814) (lf 133605361344659) (lf 133605361344659)) (node (lf 7718199347) (lf 129754318340146) (lf 7718199347) (lf 7718199347))) (node (node (lf 1204243) (lf 12885426211) (lf 1204243) (lf 1204243)) (node (lf 135802102669491) (lf 1135009369000935482) (lf 135802102669491) (lf 135802102669491)) (node (lf 120410684874907) (lf 1004417079266902084) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980599019) (lf 134156257230956) (lf 16980599019) (lf 16980599019))) (node (node (lf 1269787) (lf 9664364560) (lf 1269787) (lf 1269787)) (node (lf 1581247) (lf 9298167937122211463254) (lf 1581247) (lf 1581247)) (node (lf 1892547) (lf 8560054936911655288840) (lf 1892547) (lf 1892547)) (lf 9445859000902036996286))) (node (node (node (lf 4630683653) (lf 3506497) (lf 4630683653) (lf 4630683653)) (node (lf 1581217) (lf 8264979106917989695528) (lf 1581217) (lf 1581217)) (node (lf 1062970471896088716) (lf 1062930883168428052) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16980517101) (lf 8560172037099036901396) (lf 16980517101) (lf 16980517101))) (node (node (lf 9731940491) (lf 3244397) (lf 9731940491) (lf 9731940491)) (node (lf 129754989936780) (lf 1080969471201902644) (lf 129754989936780) (lf 129754989936780)) (node (lf 51133264076869) (lf 14765514844) (lf 51133264076869) (lf 51133264076869)) (node (lf 13724936101522781798452) (lf 114361826410556) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 7748434236364146507923) (lf 16912449603) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416639145) (lf 1135012667535818816) (lf 12416639145) (lf 12416639145)) (node (lf 68725987057693) (lf 972886377539240006) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852675792889672658419804) (lf 8117513249515194957880) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1286173) (lf 6715371533333206204444) (lf 1286173) (lf 1286173)) (node (lf 1597507) (lf 14966390792) (lf 1597507) (lf 1597507)) (node (lf 15906676933) (lf 8560090965708674318344) (lf 15906676933) (lf 15906676933)) (lf 17248821441))) (node (node (node (lf 4765048839) (lf 3195211) (lf 4765048839) (lf 4765048839)) (node (lf 88859811084653856798556166) (lf 1134999473396285480) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 131405532684431) (lf 1004423674323501094) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175194287) (lf 115459861659686) (lf 16175194287) (lf 16175194287))) (node (node (lf 5301985295) (lf 3219847) (lf 5301985295) (lf 5301985295)) (node (lf 92487031301390908245950482) (lf 1008923970718318644) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 103367511432038939215151174) (lf 1004406082942500914) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577781975) (lf 111063962566726) (lf 16577781975) (lf 16577781975))) (node (node (lf 5838921751) (lf 9297861653864642740240) (lf 5838921751) (lf 5838921751)) (node (lf 138001394393267) (lf 16107044948) (lf 138001394393267) (lf 138001394393267)) (node (lf 778331) (lf 1004421478118785104) (lf 778331) (lf 778331)) (node (lf 139104664527069) (lf 8117513256112264724548) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 103914386186389) (lf 85767544537116) (lf 103914386186389) (lf 103914386186389)) (node (lf 1630279) (lf 1062924286098661384) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 6789149493632830849036) (lf 16040911047) (lf 16040911047)) (lf 3293453))) (node (node (node (lf 1188972292462395396) (lf 3424597) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 57728185999399) (lf 9297996778346138517550) (lf 57728185999399) (lf 57728185999399)) (node (lf 16175079633) (lf 1004418177033715754) (lf 16175079633) (lf 16175079633)) (node (lf 13577380161132188991568) (lf 120957688315946) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 10035389073414974177288) (lf 85767544659996) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 64324987412501) (lf 8265105215404137693238) (lf 64324987412501) (lf 64324987412501)) (node (lf 189121973370964) (lf 972882535221231672) (lf 189121973370964) (lf 189121973370964)) (node (lf 17248755897) (lf 129756331606096) (lf 17248755897) (lf 17248755897))) (node (node (lf 10805747849) (lf 79170474770448) (lf 10805747849) (lf 10805747849)) (node (lf 68723839311925) (lf 8043744299713359953998) (lf 68723839311925) (lf 68723839311925)) (node (lf 8302034753247350751392) (lf 1062977068226936936) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 115457138689183988937637950) (lf 9003002015344788996178) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 778273) (lf 8855301932278463594524) (lf 778273) (lf 778273)) (node (lf 12175328519692063694914) (lf 1004410478438940684) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 15638257833) (lf 7969939272735994298380) (lf 15638257833) (lf 15638257833)) (lf 3473695)))) (node (node (node (node (lf 1138823) (lf 3277113) (lf 1138823) (lf 1138823)) (node (lf 8191210140627507527822) (lf 9298167905236374257692) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15906513093) (lf 1004410478975811604) (lf 15906513093) (lf 15906513093)) (node (lf 9224444023324234301610) (lf 6789203541226405904404) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13624369291) (lf 3539297) (lf 13624369291) (lf 13624369291)) (node (lf 15772115115) (lf 1135007169977434164) (lf 15772115115) (lf 15772115115)) (node (lf 1089990970752647314) (lf 13556768842) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16443662515) (lf 108863999754296) (lf 16443662515) (lf 16443662515))) (node (node (lf 5570224147) (lf 105558753960000) (lf 5570224147) (lf 5570224147)) (node (lf 7010591510958326464662) (lf 9298239979323086733370) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029675162) (lf 1004421477313478724) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846315707) (lf 9002857882564526833714) (lf 16846315707) (lf 16846315707))) (node (node (lf 6107127827) (lf 138548129792016) (lf 6107127827) (lf 6107127827)) (node (lf 1581121) (lf 9298240000213807661152) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 107761266884616) (lf 1876069) (lf 1876069)) (lf 8658067521))) (node (node (node (lf 13221568645) (lf 3195205) (lf 13221568645) (lf 13221568645)) (node (lf 15101075617) (lf 113260972589096) (lf 15101075617) (lf 15101075617)) (node (lf 61028197556295) (lf 12819152934) (lf 61028197556295) (lf 61028197556295)) (node (lf 1941733) (lf 8560235087493820203028) (lf 1941733) (lf 1941733))) (node (node (lf 9731940485) (lf 3285391) (lf 9731940485) (lf 9731940485)) (node (lf 11142328850567594819598) (lf 14362001460) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 48933972254741) (lf 15570821224) (lf 48933972254741) (lf 48933972254741)) (node (lf 16980549875) (lf 127555966140476) (lf 16980549875) (lf 16980549875))) (node (node (lf 10182836931262867980292) (lf 1135020368882270286) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1581241) (lf 9298140903429819285568) (lf 1581241) (lf 1581241)) (node (lf 12839492372788973043740) (lf 1099000917913403462) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 114852565098911132447113276) (lf 7748515319844572790844) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 18143888187405) (lf 756690504942682140) (lf 18143888187405) (lf 18143888187405)) (node (lf 680003) (lf 846751503112175624) (lf 680003) (lf 680003)) (node (lf 1876165) (lf 8707745983091911983112) (lf 1876165) (lf 1876165)) (lf 3227907))) (node (node (node (lf 13355786375) (lf 3342667) (lf 13355786375) (lf 13355786375)) (node (lf 127005338443943) (lf 8855446054063609479208) (lf 127005338443943) (lf 127005338443943)) (node (lf 8781650092566125265038) (lf 12819185706) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040911023) (lf 129753513033766) (lf 16040911023) (lf 16040911023))) (node (node (lf 13892722831) (lf 3506557) (lf 13892722831) (lf 13892722831)) (node (lf 133602945163411) (lf 1135030259721961524) (lf 133602945163411) (lf 133602945163411)) (node (lf 135804250415303) (lf 1004417078058942514) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577896665) (lf 120959567364166) (lf 16577896665) (lf 16577896665))) (node (node (lf 1761431) (lf 8264898028930557345808) (lf 1761431) (lf 1761431)) (node (lf 9224227824150620029098) (lf 131955757547606) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1827035) (lf 1004421478253002834) (lf 1827035) (lf 1827035)) (node (lf 9445872513900345131196) (lf 8117540277710028996676) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 103914654638229) (lf 6863008536317934354460) (lf 103914654638229) (lf 103914654638229)) (node (lf 12027736546106338197510) (lf 747674510333100044) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15503777959) (lf 101164465455116) (lf 15503777959) (lf 15503777959)) (lf 3457297))) (node (node (node (lf 11342520455) (lf 3211609) (lf 11342520455) (lf 11342520455)) (node (lf 11342766217) (lf 11677630510) (lf 11342766217) (lf 11342766217)) (node (lf 1728595) (lf 1099000916034355242) (lf 1728595) (lf 1728595)) (node (lf 132507057856721) (lf 7453331375972059414570) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 79724190736521) (lf 11274838056) (lf 79724190736521) (lf 79724190736521)) (node (lf 64325524299797) (lf 105565599039546) (lf 64325524299797) (lf 64325524299797)) (node (lf 1777879) (lf 1062972119954849848) (lf 1777879) (lf 1777879)) (node (lf 1153056760913395896) (lf 127557442535506) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 14563844233) (lf 819734302656217104) (lf 14563844233) (lf 14563844233)) (node (lf 12953559227) (lf 9298140911126400680014) (lf 12953559227) (lf 12953559227)) (node (lf 843877) (lf 6124949611188743929864) (lf 843877) (lf 843877)) (node (lf 2105567) (lf 8707908156658962727000) (lf 2105567) (lf 2105567))) (node (node (lf 188431) (lf 119857237147676) (lf 188431) (lf 188431)) (node (lf 99740291233317385788735498) (lf 1004418175020449804) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1080992019110461608) (lf 7748380189865518874644) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3227943))))) (node (node (node (node (node (lf 286725) (lf 3244331) (lf 286725) (lf 286725)) (node (lf 1564833) (lf 7896134290838605381660) (lf 1564833) (lf 1564833)) (node (lf 8634058124478159274122) (lf 1062926485121916940) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8255266891) (lf 103364025614356) (lf 8255266891) (lf 8255266891))) (node (node (lf 1138699) (lf 3490139) (lf 1138699) (lf 1138699)) (node (lf 15637881001) (lf 138550143057966) (lf 15637881001) (lf 15637881001)) (node (lf 63227757748243) (lf 14966784056) (lf 63227757748243) (lf 63227757748243)) (node (lf 1153054011731837136) (lf 103366038880306) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 114909770817673) (lf 426019) (lf 114909770817673) (lf 114909770817673)) (node (lf 31339772796967) (lf 12482936890) (lf 31339772796967) (lf 31339772796967)) (node (lf 104576584825608357357961242) (lf 1044940129527726140) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389615731) (lf 129756868477016) (lf 8389615731) (lf 8389615731))) (node (node (lf 14564139145) (lf 9297996761853464100880) (lf 14564139145) (lf 14564139145)) (node (lf 16980123837) (lf 1135024762163740756) (lf 16980123837) (lf 16980123837)) (node (lf 106994141370981130044981282) (lf 7231790284410349322248) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 2056383))) (node (node (node (lf 873778601320824964) (lf 3522875) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 6509830161) (lf 11274715176) (lf 6509830161) (lf 6509830161)) (node (lf 15906611397) (lf 1004417076045676564) (lf 15906611397) (lf 15906611397)) (node (lf 1639378441399517284) (lf 9002839851673342902292) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 15944059559941) (lf 3178857) (lf 15944059559941) (lf 15944059559941)) (node (lf 1400973) (lf 1080966172666970164) (lf 1400973) (lf 1400973)) (node (lf 48933972369429) (lf 14966980688) (lf 48933972369429) (lf 48933972369429)) (node (lf 16309182643) (lf 120958627840056) (lf 16309182643) (lf 16309182643))) (node (node (lf 12013707411) (lf 14362894422) (lf 12013707411) (lf 12013707411)) (node (lf 35737953558581) (lf 123158187999296) (lf 35737953558581) (lf 35737953558581)) (node (lf 68725987057755) (lf 1062957271447494724) (lf 68725987057755) (lf 68725987057755)) (node (lf 2072701) (lf 8707709980683172020280) (lf 2072701) (lf 2072701))) (node (node (lf 12550643867) (lf 1134986279256752144) (lf 12550643867) (lf 12550643867)) (node (lf 11806492703664705568800) (lf 630578720997998600) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7315693637) (lf 120955406614536) (lf 7315693637) (lf 7315693637)) (lf 17249050865))) (node (node (node (lf 1613957) (lf 3162439) (lf 1613957) (lf 1613957)) (node (lf 1876137) (lf 131952670539816) (lf 1876137) (lf 1876137)) (node (lf 131405666967755) (lf 1004410480183771174) (lf 131405666967755) (lf 131405666967755)) (node (lf 7584211023) (lf 8560054953404329705510) (lf 7584211023) (lf 7584211023))) (node (node (lf 10537246853) (lf 3539313) (lf 10537246853) (lf 10537246853)) (node (lf 1071961176664260750) (lf 113255335444532) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327135043605) (lf 15838576735) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986667575) (lf 114362363281476) (lf 7986667575) (lf 7986667575))) (node (node (lf 10182981059645553156100) (lf 1135030264486920288) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 33539064422427) (lf 119860592590926) (lf 33539064422427) (lf 33539064422427)) (node (lf 139103053766813) (lf 990902975072010314) (lf 139103053766813) (lf 139103053766813)) (node (lf 139105067180221) (lf 7969939299124273365052) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 51131384569869) (lf 6862972507520915324956) (lf 51131384569869) (lf 51131384569869)) (node (lf 1613893) (lf 1004411577682149384) (lf 1613893) (lf 1613893)) (node (lf 7047274535) (lf 9002956938666584981512) (lf 7047274535) (lf 7047274535)) (lf 3178761))) (node (node (node (lf 13356032135) (lf 3178833) (lf 13356032135) (lf 13356032135)) (node (lf 819750800968704134) (lf 1008901980485484590) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 62127843434513) (lf 1004406082405629994) (lf 62127843434513) (lf 62127843434513)) (node (lf 70926084186217) (lf 8707908129171172032550) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 13892968591) (lf 3539327) (lf 13892968591) (lf 13892968591)) (node (lf 133053390676114) (lf 12214501430) (lf 133053390676114) (lf 133053390676114)) (node (lf 9076798002144061571222) (lf 1062947375842844722) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17248985305) (lf 127556905664586) (lf 17248985305) (lf 17248985305))) (node (node (lf 14429905047) (lf 8043564121643404345360) (lf 14429905047) (lf 14429905047)) (node (lf 35738222026805) (lf 131956428636256) (lf 35738222026805) (lf 35738222026805)) (node (lf 106389051217826615441096736) (lf 1099000918718709842) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 1056891) (lf 8707908145663846449220) (lf 1056891) (lf 1056891))) (node (node (lf 8117288054694580748428) (lf 8264979100320919928860) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1035945575865442498) (lf 9396019212) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1621357445551800420) (lf 115458116829196) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3326229)))) (node (node (node (node (lf 155659) (lf 3506479) (lf 155659) (lf 155659)) (node (lf 1564827) (lf 1008892084881096732) (lf 1564827) (lf 1564827)) (node (lf 14027415693) (lf 12819005460) (lf 14027415693) (lf 14027415693)) (node (lf 16846266603) (lf 114359142055956) (lf 16846266603) (lf 16846266603))) (node (node (lf 9597722763) (lf 3318163) (lf 9597722763) (lf 9597722763)) (node (lf 1400875) (lf 8265123225404600696878) (lf 1400875) (lf 1400875)) (node (lf 102158438020456222074355730) (lf 13154902084) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7852679251) (lf 118759201898546) (lf 7852679251) (lf 7852679251))) (node (node (lf 936836693155233932) (lf 138546787147828) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 93696104730989123407855638) (lf 7896134307331279798330) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510733439131) (lf 909834883244310596) (lf 121510733439131) (lf 121510733439131)) (node (lf 8255332443) (lf 134155183489116) (lf 8255332443) (lf 8255332443))) (node (node (lf 972878684649324680) (lf 8855301925681393827856) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 516155) (lf 8265123247394833252438) (lf 516155) (lf 516155)) (node (lf 1876163) (lf 91268592222216) (lf 1876163) (lf 1876163)) (lf 1958111))) (node (node (node (lf 4630585349) (lf 3408193) (lf 4630585349) (lf 4630585349)) (node (lf 12953329821) (lf 819747496795750440) (lf 12953329821) (lf 12953329821)) (node (lf 1062970472298791108) (lf 990873288258060308) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 1941739) (lf 7748515297854340235284) (lf 1941739) (lf 1941739))) (node (node (lf 1206980094170578948) (lf 3342697) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1941693) (lf 963875879145439284) (lf 1941693) (lf 1941693)) (node (lf 64327135158341) (lf 14496235583) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727329300565) (lf 107764756545596) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 12013756563) (lf 16107044931) (lf 12013756563) (lf 12013756563)) (node (lf 1405154423445291048) (lf 9298086860234290741312) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 68725718605853) (lf 909835982755938374) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727329366077) (lf 9002893914660080746552) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12550627467) (lf 9298167898639304491024) (lf 12550627467) (lf 12550627467)) (node (lf 9445602264933595545760) (lf 1004396184519131144) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15638241477) (lf 7305712368694143107080) (lf 15638241477) (lf 15638241477)) (lf 2105569))) (node (node (node (lf 2617319431) (lf 3293511) (lf 2617319431) (lf 2617319431)) (node (lf 56628003282983) (lf 981877083783987240) (lf 56628003282983) (lf 56628003282983)) (node (lf 131405532717255) (lf 1004418176765280294) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194347) (lf 107763280150566) (lf 16175194347) (lf 16175194347))) (node (node (lf 3154255887) (lf 3252619) (lf 3154255887) (lf 3154255887)) (node (lf 32439150206995) (lf 123151745450036) (lf 32439150206995) (lf 32439150206995)) (node (lf 48934106587207) (lf 16375513183) (lf 48934106587207) (lf 48934106587207)) (node (lf 2023607) (lf 127556503011396) (lf 2023607) (lf 2023607))) (node (node (lf 1237015) (lf 7084252365015470014480) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550600218) (lf 14362001492) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1135030266232520860) (lf 1062972121162809418) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 141304224719037) (lf 8707854098070271393852) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 85837127663780156267462668) (lf 837755296490618908) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 11953940565910645915652) (lf 972852292678778888) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16577798375) (lf 9003056017858387312648) (lf 16577798375) (lf 16577798375)) (lf 3326217))) (node (node (node (lf 22541129293829) (lf 3195219) (lf 22541129293829) (lf 22541129293829)) (node (lf 1035927981531652230) (lf 7084387489496965791790) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 15101206735) (lf 1004411579963850794) (lf 15101206735) (lf 15101206735)) (node (lf 13577312605488510992464) (lf 107763548586026) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 44531361898509) (lf 13087506460) (lf 44531361898509) (lf 44531361898509)) (node (lf 64325255864371) (lf 981884780365381686) (lf 64325255864371) (lf 64325255864371)) (node (lf 53332287348821) (lf 1004410481391730744) (lf 53332287348821) (lf 53332287348821)) (node (lf 16443449529) (lf 118761215164496) (lf 16443449529) (lf 16443449529))) (node (node (lf 12416376969) (lf 837748699420852240) (lf 12416376969) (lf 12416376969)) (node (lf 68723570860085) (lf 981897974504915022) (lf 68723570860085) (lf 68723570860085)) (node (lf 123709890961617) (lf 1044956066809110620) (lf 123709890961617) (lf 123709890961617)) (node (lf 1007727) (lf 8707836095766389784658) (lf 1007727) (lf 1007727))) (node (node (lf 8117414157133615890572) (lf 864776895999770652) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 8486466157489704943750) (lf 846753702135431180) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1621357445551800360) (lf 129751768203276) (lf 1621357445551800360) (lf 1621357445551800360)) (lf 3490077)))) (node (node (node (node (lf 1138821) (lf 3424565) (lf 1138821) (lf 1138821)) (node (lf 1826967) (lf 8265123215508996046876) (lf 1826967) (lf 1826967)) (node (lf 14832722061) (lf 846758100181942292) (lf 14832722061) (lf 14832722061)) (node (lf 16846250187) (lf 127553281785876) (lf 16846250187) (lf 16846250187))) (node (node (lf 11476787339) (lf 3473761) (lf 11476787339) (lf 11476787339)) (node (lf 11745452171) (lf 12214255668) (lf 11745452171) (lf 11745452171)) (node (lf 1089990970954113218) (lf 13288333382) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577896691) (lf 134152364916786) (lf 16577896691) (lf 16577896691))) (node (node (lf 1543675923) (lf 12885450816) (lf 1543675923) (lf 1543675923)) (node (lf 101717107859607) (lf 8265105217603160948794) (lf 101717107859607) (lf 101717107859607)) (node (lf 138003407790235) (lf 945863680263340100) (lf 138003407790235) (lf 138003407790235)) (node (lf 16980599003) (lf 6936804531906789441586) (lf 16980599003) (lf 16980599003))) (node (node (lf 1946378259) (lf 119856431841296) (lf 1946378259) (lf 1946378259)) (node (lf 1564859) (lf 8855446081551400173658) (lf 1564859) (lf 1564859)) (node (lf 1990891) (lf 97865662087176) (lf 1990891) (lf 1990891)) (lf 2105473))) (node (node (node (lf 9463472261) (lf 3522881) (lf 9463472261) (lf 9463472261)) (node (lf 1843361) (lf 105564391079976) (lf 1843361) (lf 1843361)) (node (lf 1062970472298741900) (lf 1062972117538930708) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 16980517101) (lf 9002893894868871446548) (lf 16980517101) (lf 16980517101))) (node (node (lf 10537246859) (lf 3260781) (lf 10537246859) (lf 10537246859)) (node (lf 1433647) (lf 1135012667535654964) (lf 1433647) (lf 1433647)) (node (lf 64327672078421) (lf 14764728412) (lf 64327672078421) (lf 64327672078421)) (node (lf 13724904574675183108148) (lf 115461338054716) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1220629) (lf 16913031292) (lf 1220629) (lf 1220629)) (node (lf 1515703) (lf 8265105220901695832128) (lf 1515703) (lf 1515703)) (node (lf 68725718556701) (lf 990900776048754758) (lf 68725718556701) (lf 68725718556701)) (node (lf 114852675792889672658419772) (lf 9002956965054864048184) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 15944730714125) (lf 6862945485923151052828) (lf 15944730714125) (lf 15944730714125)) (node (lf 565315) (lf 1004400582565707784) (lf 565315) (lf 565315)) (node (lf 1941733) (lf 8117396129536604045320) (lf 1941733) (lf 1941733)) (lf 3162371))) (node (node (node (lf 9597689991) (lf 3244363) (lf 9597689991) (lf 9597689991)) (node (lf 88859811120682653817520134) (lf 8265105207707556298792) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8781650092566125297862) (lf 1062940778773078054) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040943823) (lf 118758396592166) (lf 16040943823) (lf 16040943823))) (node (node (lf 9731956875) (lf 3375485) (lf 9731956875) (lf 9731956875)) (node (lf 92487031319405306755432466) (lf 1008926169741606964) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 103366625961301253300994070) (lf 882810542271004722) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577781943) (lf 114362497499206) (lf 16577781943) (lf 16577781943))) (node (node (lf 1237139) (lf 92368640737296) (lf 1237139) (lf 1237139)) (node (lf 102816351084699) (lf 16912449620) (lf 102816351084699) (lf 102816351084699)) (node (lf 778327) (lf 1062972121565462608) (lf 778327) (lf 778327)) (node (lf 139104664527037) (lf 8560235113882099269700) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 121506572230805) (lf 1008892084880834588) (lf 121506572230805) (lf 121506572230805)) (node (lf 47834057990151) (lf 1062972116733624328) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040911015) (lf 8560036924712169029644) (lf 16040911015) (lf 16040911015)) (lf 3326221))) (node (node (node (lf 1188972292932182022) (lf 3408215) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 57727112241161) (lf 105564793733166) (lf 57727112241161) (lf 57727112241161)) (node (lf 15101206673) (lf 1004423674591936554) (lf 15101206673) (lf 15101206673)) (node (lf 132507192107241) (lf 127554758180906) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10035389081661512728588) (lf 981891931620196380) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 33538930286613) (lf 8265123229802647207990) (lf 33538930286613) (lf 33538930286613)) (node (lf 189122443157588) (lf 1004421476508172344) (lf 189122443157588) (lf 189122443157588)) (node (lf 15638143161) (lf 134154378182736) (lf 15638143161) (lf 15638143161))) (node (node (lf 12416458901) (lf 1008885487811067920) (lf 12416458901) (lf 12416458901)) (node (lf 68723839311901) (lf 8265105228598277226574) (lf 68723839311901) (lf 68723839311901)) (node (lf 9445746397716005191840) (lf 1062977062656868447) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 2105595) (lf 9003056058540317540434) (lf 2105595) (lf 2105595))) (node (node (lf 221207) (lf 9298023790048298139676) (lf 221207) (lf 221207)) (node (lf 12175256455500754599946) (lf 891789698409218060) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175145189) (lf 9002956940865608237068) (lf 16175145189) (lf 16175145189)) (lf 3490079)))) (node (node (node (node (lf 1204359) (lf 3309881) (lf 1204359) (lf 1204359)) (node (lf 2214830097) (lf 9298239962830412316700) (lf 2214830097) (lf 2214830097)) (node (lf 14027366541) (lf 891794096455729172) (lf 14027366541) (lf 14027366541)) (node (lf 1941613) (lf 6936777493816350752788) (lf 1941613) (lf 1941613))) (node (node (lf 13624500363) (lf 3162467) (lf 13624500363) (lf 13624500363)) (node (lf 15771984011) (lf 864793387331960884) (lf 15771984011) (lf 15771984011)) (node (lf 8929206034056095482002) (lf 14966931530) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880275) (lf 111063023042616) (lf 16577880275) (lf 16577880275))) (node (node (lf 5570256915) (lf 1135012667535654947) (lf 5570256915) (lf 5570256915)) (node (lf 9076653869361651925158) (lf 113262583201856) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029609626) (lf 990899676537126980) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846250203) (lf 7231970454783723536440) (lf 16846250203) (lf 16846250203))) (node (node (lf 6107127819) (lf 927820693713305616) (lf 6107127819) (lf 6107127819)) (node (lf 11806208975238779568160) (lf 105013293342740) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7315726437) (lf 111059801817096) (lf 7315726437) (lf 7315726437)) (lf 8657969249))) (node (node (node (lf 10000375941) (lf 3227973) (lf 10000375941) (lf 10000375941)) (node (lf 319523) (lf 11274977320) (lf 319523) (lf 319523)) (node (lf 43435743043599) (lf 14966636582) (lf 43435743043599) (lf 43435743043599)) (node (lf 2072813) (lf 9002956945263654748180) (lf 2072813) (lf 2072813))) (node (node (lf 10537279629) (lf 3375473) (lf 10537279629) (lf 10537279629)) (node (lf 96218744414351) (lf 14630469684) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327403610133) (lf 15570108511) (lf 64327403610133) (lf 64327403610133)) (node (lf 16980549861) (lf 129754989428796) (lf 16980549861) (lf 16980549861))) (node (node (lf 10182981046450943836164) (lf 123158389325908) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1515689) (lf 9298167925027583557696) (lf 1515689) (lf 1515689)) (node (lf 15101305051) (lf 1004417079669555274) (lf 15101305051) (lf 15101305051)) (node (lf 114852675792886373586534460) (lf 7969876248729490063420) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 33537319477269) (lf 7895963154052764991516) (lf 33537319477269) (lf 33537319477269)) (node (lf 1614019) (lf 1004406080123928584) (lf 1614019) (lf 1614019)) (node (lf 1892455) (lf 9002893888271801679880) (lf 1892455) (lf 1892455)) (lf 3285391))) (node (node (node (lf 11208351879) (lf 3359055) (lf 11208351879) (lf 11208351879)) (node (lf 100616656707719) (lf 9298167911833444024360) (lf 100616656707719) (lf 100616656707719)) (node (lf 8781650092016033906830) (lf 11409285162) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040714415) (lf 134151559610406) (lf 16040714415) (lf 16040714415))) (node (node (lf 11745222795) (lf 3539325) (lf 11745222795) (lf 11745222795)) (node (lf 133603213598867) (lf 1135039055815114804) (lf 133603213598867) (lf 133603213598867)) (node (lf 119311441649815) (lf 1004418177570586674) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577896633) (lf 127556637229126) (lf 16577896633) (lf 16577896633))) (node (node (lf 12282159251) (lf 8855193839290336739344) (lf 12282159251) (lf 12282159251)) (node (lf 9224227824150620029082) (lf 138552827412566) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1827031) (lf 990907373118521426) (lf 1827031) (lf 1827031)) (node (lf 9445872513900345000124) (lf 8707836088069808390212) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 121506840682645) (lf 819740899725983772) (lf 121506840682645) (lf 121506840682645)) (node (lf 12027736550504384708614) (lf 1004393985764278284) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9076870068535266164902) (lf 103363488743436) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3490065))) (node (node (node (lf 9731907717) (lf 3227993) (lf 9731907717) (lf 9731907717)) (node (lf 15637749927) (lf 117659421818926) (lf 15637749927) (lf 15637749927)) (node (lf 50033618231379) (lf 11945893938) (lf 50033618231379) (lf 50033618231379)) (node (lf 141303419347153) (lf 7453367404769078444074) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 114908697059469) (lf 13087604776) (lf 114908697059469) (lf 114908697059469)) (node (lf 11363716799950966136882) (lf 864793388674187322) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1843417) (lf 1099000916973879352) (lf 1843417) (lf 1843417)) (node (lf 1108019664322756792) (lf 129756465823826) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 14564139157) (lf 8264961079325340647440) (lf 14564139157) (lf 14564139157)) (node (lf 12685107357) (lf 9298167932724164952142) (lf 12685107357) (lf 12685107357)) (node (lf 876647) (lf 76974940848136) (lf 876647) (lf 876647)) (node (lf 2105535) (lf 9003074076237361938520) (lf 2105535) (lf 2105535))) (node (node (lf 86441664369572614215221262) (lf 123155772080156) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 14698537163) (lf 972854491702034444) (lf 14698537163) (lf 14698537163)) (node (lf 1925227) (lf 9002758786880050085908) (lf 1925227) (lf 1925227)) (lf 3309863))))))
set_option maxRecDepth 524288 in
private def p29776 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9aa868c5db0ba61bea867c0670bba0fba866c0e301be009a1e7c3b7079d432e1cc86cf02b60c82730c5530f4615a271cce151d7607046f54dfd9bfa129425f84bb1c5d38c61b490ca9bfb37f425984af1c6137f671c84c71ea5126e1e2849a9bf737ec6fe84c71cc137ee25984af1bf5432e29990aea19306640e550c789663d52862c4c709663d5a861c1b101ae0872860c223113a072c3f8c8390fe142be11490aea17f0684388847f0a0d42f611981888adb154c2b643d3807a0f4a85dc6510c9e166a85cc39902b60c7285bce371ec2129c7ad50b59c823d942588f749ccb0edc01a81431b8a0f3a24dc6a70935398e0d280b703c937fe6ff8e650962398a859cc391ace12c469650b19da6386c2588f00893704cc24d50af8aa61e8c2b49025074914160cd847f0a0942b61e1861b0b350d7e1cb835ea15708041058188a153082410b8188a14f4264852c22b041607a2851c129093942863bd860d0ec1427e02d826ca13b15742af8496a137176c2eb879485ab090c16a50998456062284bc3c50252126a84ac71906bd407e3d3901ea1270f1424d50918b8a01442f68075211f22b43e6c88f0f9942361198190a117056c1915089878217441f550878ba609a2842c0cf0579420e11683830a9a41fa1b0c39706c142061cb871906c141fe0d381ea817f08b405f810e85930e6c164507d872a08bc1d5507b8b4617b283cc2c50cbb197432c859aa0ef133c27a43cb876e0f2a83ac24101120a4a1d9c7b5076541ce2d183cea0e309ec190826e888f101c2238436a0df36640798ddca0db1e043bb8700a0d71e6439c50699c9e09dc767506782ba139a832c3970d321a741b14fbf8776182c7df905ca0c700cc1e850618402082c0c5505f872e1a6434e835ca0bb0904046829287a3169c1e8505b8b4e18141db8241011200cc149880307a1210e4478842a0b3080410581909f3f16f402382488fcb223c3f24dcb876e070c7fa90191b8b21143f3c82b0fcd36ee6e28dcb095e36ea405c5910b261c92403c5dd1f3d1ff609d81ca8fbb1eac3b046c388d2089c3cf85530c920e4c06783411122225c47188c30fe6202c47087dd1182415c15e80f701f219c4339828f0b8e013c044802b0c0a167c1498809100e223c46787c111461ff4009858704ae054436181ff0eea06543828360a0af19241c980cf0575415606d810ea0a71eac1d850518aa61e7c234856aa09f0edc2d383cca09b37841568eaea09702248064fcf8b4a3f3a824d02f0f4a1e52823c3c10ac2157c1f741938f6a064a379c6e30de61e52822c4bf0285204e04682908227234c409410d82260814086457b808609220c9c55b047a15ea0c7c18f0406064a821c133093d0c3e1c8830ea08300bc1e680710f931f2441e5023871a408a81fc02f079940f61e0806101ce0fba81dc3131f3d0b760138fa705ba0c8281cc82d206f238c4055035912640ce46d87eaa06305740c8502f8e2a1c4c2cd502d8c261982815c395076540a6324867288b71584073845aa04f154c11490230ad6409641a889991362262811c229074d408638881a10699407e3278794a03b15741cb87230f29406e353813305c907be34b86cb0b3507b60f6820103dd401e2c390070c4d406617a84c70232051280bc5cb00aa0f7a80ac09b0b2a164415181ab004d1f2646a87c8a0271954343501180a201d2381c7190f291bfe38187790dfd403e3968626a01b00ac07980aaa0171ee441d50098b0e401e45888d3113d401633490038c061892800c6050c491f8e115818c8f7f21043df87e3027d3ffe1e686271ffb20fc45ac8cf11693fe639786b890073fe44014ffb8db2059c190485390a63fe6469883a9fef05d40b4821c9feb16a401a84c707a13fce352872305cd3fc636c816709cd1f6e07c88d911b61f6a7f7c8bd0fc53fb642988d30fa13fae36d86e50f293fa623886530d0d3f9e32a82c89fcb1c5c28e4fe38ab615ea7f0c6e10de21e5218bc5d305020c5c7efc06304d93f760bb868b82d60872342c6850ef61a2a7ecc6030c4d001e00380051fb1048e092812304393f6e40988d31191116e32f845a9f830e6c16347658ac2197c22f47638ec61ddc3b240098012000c7e04fd98d220b52400c56108b51f163e288009faf1ffc427c88f109d3ee67dc88029fab1dd433988e111c622fa423c8d310a51ee63dc88469fa7211c46988a69fa3234c4014849909221527e7c72f0c4d3f360ae821c9cff18143018e7e9f9716f41df802907a521ce3df88729f9300240008fc78b8a0f72454c5ed0f771eec4544fc58bda160435948498f7621227e1c3bf0b7a0f4a7e0c60307f13efe1fc87c310113ef63138fbb90a63ee646988b09f6f1e6433947fb91aa1fea42dcddf055e37ba161c39b05851f0e3e1885a8ff3234c3fc4fb58ff2234c40d4fb3877e0f4a40ac815119e201a7d8c5c70bd93ebe094814c9f5b03ec7d5c8971f53230c3ee4fa782c6057c0134fa582b2055c01343b1872a0ec27d1c717035214727d0c0cf01f13e7e033826c9f3b208447188d6874b0e341d24f9b824e0b927ccc1271f2f1a741724f958456056c0c84f93840a08340f54f91898212a479b4f8f8b260b6c1374f279d7e19a475e4f259e4a19a47934f8d80be018c10e4f8b8666056c0c74f89807e05327c3c3b7097a0f2a7c2c2290745) (ReplayFast.packedGroup 6 0x435a8b5c89711823ea44489037019e1924814d029119e09dc07c514f86ee453a8b4c28f20ad459e386834ea2cb16e47d94fcd8abe3f328b1c79d074a1cec8b0c8bd105d457e0a58149004d45760d4912ca227444c338515b8c3e10d2459c7bb116545661098188a2af08dc2bb5155853218728a9cfa70645454631380750f9e22ea8a7c2210a6a451a8a6c7b311bd3f1e391852091bf08d446f4197832e072a362c6390d09192e3868199071e14d43cd82230aa622444498821206622f41a7834d0396073439d87391f8e02243028691023218944588fd102261fdc14882d50d8a192c450514b810645261198108a28f11a488f514582b60c8288ec6472239450e1d2912501ed450638e81ab05be0d8a89ec649227944fe14a8fc0a27b44a44638670a277101c21948df867240aa3f8c7f111bd43f60e690fd01ed44e61028213031544de02d826aa1eb43d41ef51358ba609aa85bc231216d44ce0d4851ea263191c220512f833614bc3858508a25b0ffc28f47698806028233ac3ff03661c8c28f466f8cea1da4337512b84460f7a894c221224f1e841d251258fbe20d2891c7a30749448601d8248a23f1e8c1d2902507bd44760688440a237230433946bba1b21aea88cc63f018610da463c837118d445e3db883aa22b00ec83c5113a21215b2888c0590109443e0cd870b221b11fc283510b87be442644c88c4a20f19547e051058cbe3f02881c64d057944066fe90b0a1ff36946ce84bb1b5943f67d487eca1f721cc42050f98e16141a87bc213032143d639d90f3917a224a878d05121873eac07c43b3872a0eca85fc0c103cd42de2a58578a117210c3fa5085808641e62d88248a0e73aac7358e9b20b6377202cc05700b20872838c0130fe9411611a902a9f5b11a47d69050914707fc451504181ee19c43f088c6a07f16a486d502781a203e280fc4af1c11406632a82c4904f209c44e500f82661a9c1734fff802a007c0a64fc78e72169439d46c3872e1b0a223c3c3088d3f16838826a85bb0e6416e4fbf876e3ffa7d0c5a11f893e1e1cc908a9f0b0e6c83c4dcb876e4102473cdfd216d14162aa850491cb00b482248e38b4a403a470c38d204d236e2ae90c291b3155485f48d5805e41ca469c715203d23460468fbe919f0e4c84243d1876e0f42465c3b7207d230e01a8dca9027182c409489b87723f1a447c03520310b4e12182d2874f0e341d342bb87260aea149c24105250a46120829087fb0eec1fe456b844a3e821efc5530ad50f661dc83d887230ee41ef431187220c4212bc23f04ad094e11f825284ab08fc12a42bd87260af21fcc3bb07f10b5e12182d6910f0e347c243a3871a0e8a1d0c38d07410e7e1c6839e879b0edc1e64839806a3e1a1e4c3b70791122e1de848a87b70ee41ed43dd87720f721f0c3b907c112261de8488891f0ef424745098aaa1422220c559088120de41c8836904f20e44134811907220423f0c8390fc107fe44d81fe8fdf226c3f748639136218a415c89b110d1f7e44d87de905320ac41447d790561f5a3e7c82b0f9d004e44780128fab223c3ea48c191862302430c8c310c12036461880c90eb234443a481791a2205a43cc8d110f122f646d88d8910b236c44248a191c622823e0c8e30f81220e471888290bf238c42f482191c62082452c8bd1195223645e888c910322f4440481d917a2072445c8cf111521ae467886a90af233c42b47d3919e1f4a43ec8d510f921a646a88688fef234c3fb47b791a61eda436c8d310d91dd64738774914723943ba48a191c21dd22c3c8a30b0d227e45085868fef227c2c347f5914a161a0ffc7f703fd1fce3fa81fe8f831fcc0ff40138f82004a3dec7bd00251ede3db80128fd7088c2a9856b1126236c3f581990396236438687391122238c41082f5069b0e3c1a6434f871e0d3a283c5550a0d13562ab84d489b3155c26c44d78aae135a221c55908850fde1dd83f687f70eec1fd43f587760fd2246c3bd091915a62a985688acb154c2b245678aa6159a730c2291cc10f4e1df83d29fcb15747f243b3847a0eca850c7832141419e2af9066a12b0e5c84a50838182420a851c3c5214540ee2ee903aa0a3089c82850238f46408a82ec60b20b9410e35390429feb0edc7fa5021871e408280bc3b9202d3f9e1cd8fe6a1df16bc7d94fa38a8e3e8a162c39b0589117e2b0845e8a33157428c44078786101a22cc56108b1115e2b0845688bb158422e431f87320c7a191c3990645125e1e2849686c70e5c1b1435d872e0d721adc39706b5127e1e2849e89330f1424c43ed87820fb2275c55f09d513a62af84e889cf157c273431d87320c72190c39906410fbe1e083ee87d70f041f543e787820f9a1f4c3c107d112761e2849c89c7157c27144e58abe13921d6c39507590ebe1ca83ae87570e541d545778ab615da290c55d0a4114762ae851c8a37157428d451f8aba147a2bac55b0ae915ce2ad85728af3156c2bc50cf8782433a865c337219542761e2909ca1db16ec2bd4ff18abe3fc27fdc3991ff543ae088805f04d50b1e133826d0bae0b1a874c1d50439439e01a83cea1cb0514871cdc5079d20664688818a1c3195434150df834e079286ec26704d200542c48248a1b71adc1e790d9908623326ffc1191cc937ee6fd8dfea1af08d41d850d58fca2332869c05f219a)) (q (ReplayFast.packedGroup 6 0x344c607839707320b8417185970736008c151868d022a490c6048fc917e249c464784c7174a0ab45dd8ca8974b0edc004823f17d62f8414282870c0a2e9466b8c029777131c1db861f001208fc3c3877f0eba2adc6758c65050a0a1c3028bbb1a0e335e46a85c721152ade2638035072e0e5417e872f1aea2aa455b88cd06d24a1a604ccc505622f925f8cc090b5216945f882b11a4930261cb839919ae169c9308c09056235e2953c1b5027d4a861e78ffd0c493fe64218ff49f930e5c1cc92609aeb12cc3478ff899af0b2c66b4d13872e0e648ee4ce389620f3a64ac60511c531e6045850307f530f633485ea909301cc84785ea801330f49508c79255231e4004802f19c630f2004d2ab254e187c6ba8c3d25021e4410c877f040e212400484170826103c2bc8d1308ba1a040888992909335d465e4009987a4a0464d8c95254e31e40048ca3083e323a004c43b001221247e452aba54230f2953cc79254e30f495092a9976200ac5f252a7987a4a940178ce2a54b323c2158cc498f331e49348c8ea1bb21241fc480990121f5492e4c79987a4a845d88c3d07320e6c86e8c3d2502325461e83c71aea31e494c50dd84e24372951c69b21254a7610a8207032135d61cc8c3d073609fc8434d2b8b2e0a8a691c7c9079d213e42787f499f309e4017928c9007200c1e64ce3a5422ec263cd2a31a46169c6ba8cf919c60aa463c4cf987320e6c13d90dc99c74a8c69185a71aea33e46958ce3253a0abc68352a38b46323a94ec2eb25394a8613e922aa53f142c24b4dff898e37fa94ec39706862a8294dc69b212d4a660289297a51a0f32695c39707320e6c17182e10b26007c1374cd7872e0e64695926119ad4a5604480aaa52716441375291872e0e6c947c61b013e0a8a946c8450f9e01d2945d1bd0bd94a2630287f6a50f1f940a2528584f615ea86ac11905ea49cc86a88e4a4e7168417a9272a507122c426c873109949ce3489272a5030e641cd927f8bba019c13743d98b8a0f6293ec6690c4949ee26d927980ba0fb293bc08d0c160fea93ac08b015d49ce25f86b6a4e30e5c1cc81330d4e0ba2937c04521dd49b64088774a4d71a242128682a4d3011c7e15267808e3eca932c6910232498e0a190d50d6d498634e82e2a4bf0da4554525d811202ba92dc17d0e0149660229164a4af0854103818a93a327444e7836b13b549562e2925380a20e42928c5c520f5493e26d9096a49b136c925c5d107d9492634a81210915491e3939245836a0e2a921c39707320b8c17092418b1a48fe00c8248a47b01147d9523b8b720f4a91cc6910d6d48de514832b155916be2d783d2a46b1a6c85152338efe1e34918c6fb02fe1be2917c03b245b16ec124522b87320e6c914c05b04cd489e3248670a44b0e3c38688a0a3c7081410691e2a447488c555836b1541488e1b7837515f9450e3d082252285264e91189931692119c4cc499388d2118c4c9522393362d2c2328b6689d7274c56283711541124e2c983eb092613aa910c7ad0bf61a0a350c6a50d411cee386873a852f009c8668296a43f3f04164829904ba166a90ec2051001486e1058520a2ff03548bf521982ba062a90bc7790f121a0a90ac099011e10ca909c23507554846027802f00ea1f241e5520f83661c8c28e520d8f5e1bf2905c0d701b2009a0d1c1a50346464603f9190a24b44941d3520983321c341a652078a921ea431f83810ec1466611384652331481636381550621480e11c9201867647f2411c819104547fe29a8a54a3fb1ec481547ed91821fb2096c131025a08728fdc397034e08728fcc1a706c147de32f80e708b947d62d483cd21b21aca8f9c1a50ed303843b451cf82aa473a8f8d1a90799462e1c1918aa24708a489151ef834e42528f6c19b0a5a1ff28c6c8a1231940a632480cf0fd21fb481b8fa9118240a28f5c0d1043e11948b891e99f5603da8f3c0e304c60b228c7d18f01ed47960278256a3a3197c8e851c5a38a072a879c53121e521864308896a0ff03241bf907ea3c703240f251e1859a40828efc2cd0699477609382e0a3b7059c27450f3a0d643cc82851d982ba13a28ebd0f30e7143d63cd90f4a3ab433416451d3878a0f0c28d51d181ce0b228e7c6c7061d47261ff91c8a39b1ac409d8e40a39706b410e51c98eee1dec28f91c7841a20028e2c7ef1049470e02785c720e11fae29a87ea852f0a5c7e051c18336141a8dfc20d0a3d46f63dd889ea2f3110c22085c522f20fea8ddc40b0a4146e612c82c904260c8a8dbc5dd00ce0fb28dac137031d46ce14a910581ce44128d8c0ab235f1f5c42251ad8526013c8d5c0131011065e09c8196a35317b48d3c7bb1079016601c8059004d46968798568a25b1c5c896511f8452447a16cc29b05b1468e11581eaa3432214449519fa24a408a8cec3a5039a466e3f78834a333034407b51978f66435a8cac5b1050e15ea16cc2d9004d459e0cc9166a327068c0d28026a2cf0dc48b3519180f6009a829c23920a5463e7d487f2a31b22fc338518b834e42028c4c7790f021d828c3c627230b1f5c45d518384fe43b28c0c6d10f2945fe32684408d431a843ca517d8c9a0aea8bdc835113215b28bcc7c30fe945de01980aea2eb18641515041819e1924820517386ee1e741d2464b86e2192a8b8c53522df1e6c1ef516d8f56) (ReplayFast.packedGroup 6 0x171c2e284830b76352436085970d3a101c00e904718923f047e2458780660edc30282410b0e1fdc80387d31076497429b9062815309040218cc10aba15840548d730b763524360868d0b2e161c20387d3004649740da814c9a431814120859f1a420edc6a780a91ac212bc347908b20c5348630282410b3e346429e8d21077a1cb434790069a9f0edc2608c951ffa418a6a4c7850efa1d841c4925a9a4b308415a4d03908a1f5c94a4b9b973614a45ce401180223f2c024c033192500466818cc90022304c213804919264b6466085a11a4934e621d93109a4b327c656808b0d1e12bc15783cf191a20ec42288411fa21f5c45280af0552318482e836d1af1341e1e78bd3a35e02ba024cd0300223304664842719a2324c2d1804917a5340e0088c13193e33042cf8d031a0e01160228fc29a0f33042cf83cd1925340e301808b18f3156c2ae8845107e1f5c63c4cdba63620f263cc8b5015e189c0da8c718e4e153a618c5a3079930860f1855b0aba4bea2f5c8b30bd52f4e2ad855d0eaa153c0da80af24ba022c1548c708e6f1a7468345b584521e8c1d390251cc101268d783cc8023330402487371862309400885b48f87013c13b80748b6b30e46188c1d0f8630e46188c1d098216d23e1c4c10b4200cc1e78841114a21143eb808b0abe15742818c2b078a410c3e18c149743157c2b085c70b8a30345c5d0cf18411f0e34886b30a5e02ba008cc39198216843fa8c2b0a061a3c25587c3171630842e280109717157c2b083e70b7e0046008841d0c0630da3e1c0a3043608242ae8c27171630849828bad02161f0a5c5c55d0ac210ec5a347f58abe1574985473780921cda3e1c0f3132d1cde3be878b24611216431844087af12141eb87b68b6b15745a840118a060eec63c88590f8621cc3fa8011091914f62af85610b8e171462390cf1a19120e2af856118b6433c69e4481808a16d47d940a98abe15842e385c518aa433c69c40498146330496a8c1324b2336c1dd808b0152358469085a3006610d439b8b8b079a20ec423853d07f6120424187f70f6e17140248d389717028c6608c1324b2336c0548d21086a00cc2d1808b079e20ec4238b8b07f614f6305853c97171cdc96a8d6107762e2c2af8b4e971712143db80491a72133c0288d6b02fa2f4a024c0490abe15841f44737848214f61548c76815302a408e811f8952324a08ed2d5195902a666d92d50152140c65640a9a5aa32b40518435041208442ae80a9055e07ac68181c7141902a62b0855d16de156c5c480a3086a16cc30f8cdb01161aac10482110aa2168c01983cf10762114420884710da1f5c4468c79263a160c303848d023a047c5c58a0d0a7a02a40f587270f36034411383650e6e1b0446e869d174207fa5c5c0a3171610d266dd2d51a86352468885a3006612a41e7883b10da456c6a785b3263e349466d869d0c7e1b0298fcd4925aa350c2548d4f263e4c862ad8b52a63f352405182090422149c294863f14260abc0f5515b8146456a5c5c55b0aba4c7c5c485350c7e2e2a98fc55b0aba14cc29b863f17314c1e2dc83d3260d4c762818d24a6371eec2f353198d3a4c5e09382e6a62b0a148905313a4ba46bc1e8531180aa172c1ee530f8932427400f8593208d4c3642983d0a617126484e80190b1a3eca984c3d324b24c1e37790a8a60b157c2b092cca607165c24f4bf197e22112980c55b0aba284c5c585291719496e10d92ff0f1e3f0487680430f26085c3be878b0aba15840a68023003e049c20385911f8a0cfc92d828ca5ff15742b092fd813e186c20352fb8eb2153a269c69d05cd10fe018811b077a12c43df9062887b134c268843f087a228a97cc84110714bde2af855d25a14bd62af855d0ac20f9c1f48591003a101a8bec0d522f94bce11192f1a5d20f7a977c4f310fb21f441e52ed8f42191c112846722360e9a975c79f08d24144974d1090ce54b9e3e987bca5cb030c8a552e38f420e8288dd11b10654b868b08738a5bf013c03a52dd914a22aa96dc5b70af54b662af855d25a54b5e26384b118162ff496ac69b21394b4e09484989ff31a4408c83cf1076211442081130fce3fe2968c3c520854b3e2db9120a59b01741f452cb8a4e2832964c72303660d82950c5a725414b1e11a92c5867a40aa961c7ad0e011c0e3d38702a5830ccc19152bfa34e17aa95ec5a3257709d42f652b9825a424a95bc05504a949f62e992aca013402493e52b58e2e14620c2c18502e60872958c08b25614ace2e2805107b94ac630183f8a55f181483a52ad862609b2955c5c723c94aa62e285eca50f0c4c1724fbd8116180c7de83f8a33b142c851428b83160a2c0c64ff9914a0b5c4478d7986e21ae23e0d1730f8220b26bac2212339349609086950919341e3aa8ceb8b661b0266bc087054531ce08c813c98d3003c16b4c658c0a189a604c8ad10860f22601c38b0e4e189a5f8c7e702852fae0948f8897c30e5c1cc839515262a541b489cc97770e6454c47c58f8a21125d2c5d124f52ade2c082d4953b3fe445c862684a33f2466682510d6b0ab45f242519a263f246048399072e0b8c2cb839b05c2008c1518ba5181e1a3408a861f17e249c43c3877f0eba09446348c73156e3192128c2fb0c0a09443978c8a84a3002411f8399073629a454e890f04a21fdc46486b4974b))) (q (q (ReplayFast.packedGroup 6 0xf3289ec7a12279473629b91cc8fd70dbc3f552898976464269fc2271a7d439e2d190e68e070e5c381525b8b8e4af2920c033079d3f662d38fd8a28f089c8a3510f8a5a443a282c52d0a091ece3d9902a9cc3058c730523784ee4aaa918c15b258148261b89208a40f1c649035173844245ca8b8c22322e144b62a1912ca2bb15148ae5063876e418a46ac3b711a9204e1208812910f1e8c4434d4988de352263ac13718e93e8e2ae8fa2a3b70804106810ea397168c46551a98112181414851a1897a0f3a8c8c5a9079d456e02181e302994456091814ca1b7100c0708458a0a71b648ed5047852a4b225a3cb61132e11945a35043835214722bac2310ae9402603283e8a00b082c10181e68927007c0b084929f97184c2034fc38baa0faa0b2c7910f12157c0b284e91f5b018410e4e6184be0c8a12ac5c704a935e614491149ae71a841734d6b8ac2037410e4d65911621c26b0c36706d2275a6abc38720a5195e32b859a9a9314fc1ff91c90af20804102851f1a871e0c4004d3f819e11a48f4905091c31e8c4704d3381a2119c32384429a4b1dec3c1875a91b708cc46d91910aba472a63cc7b1258d0ebe11783ae98b313bc46c91a10acd315644e883720452f7e34882d4807b1784024803d184a2f7a628c33103192f7e09b8c4917be324c627c5b92611313691e8c1297bf2f7c2d1893b0bc201245c5803523520f3a5efcc4d17be00f2626c6ef190d312e1528fc0987716ec61d4c478b76010461dc27b04912f7e13c8c251769140e13e8084807b17840248d3317be311c2d18b8b187e39942818c5b0bc234941e7883d0f7600f46289251042e1e2c3778c4306460ca45734ba1a46e2a62281cb8b17be311c2f08d250b460f3c42088a51742313c699868f1cca140c39386b28a072e846278bdf188e168c3478b8b0bc234941e7883b10da34cc24688450fce156c2ae82fd188a30ec625850318aa4a9c2a74c3b971630fc5ef8c470bc234942d183cf10760ee449d92ff187602a41578c5897bf04dc01e8c51260e1df43c585e118f21bea5d0cb8b0bc21fd462385a31a4a1fd4623855f0aba0f148218c4125aa427462d868d05ea436a01ecc3f042e08242f084ed1742311c5ef8137007a062a5efc55f0ac200446098bdf25b2104c6278c4b099e2d1421d841f18992e862f080490bc234942d18c3f17160f3c42088a511022e8483b8c4e9743157c2ae83c520864b545d04d338abe157408d8119189e4b446204d25806a01225d0cc4124e6316a01ec03d09da1df43c585e122ca1be25c5d2691a4a2e8409b855f0aba2e2c69f84c7216634cc62d4d3f8abe15746238d191a6709ec24c9241213934c62c68248971704dc10b855f0f1615746988c4717163462698c137042e157c3c5855d098e42cc62d8b8b878a410c84e90a90642164c5c54ba19a4a49a496a8d19189e34c46128ba09a634b5425e86ef1ab9349693484b10966129c6238d2d1a3a30943778ba09a4312e42568d5c99bb00b48084c998abe15749874c79867e3e7a61fc55f0ac232648678c3e9893085c104818a986f049c0a64c2789661ada612c27d245d305600f82e4927717142df893a974304dc8544b8b84fa427a49dcc990abe15841f348518f9e214244fcb6f0a622df22f5c31305c5012666080491892010463a8ba1113e16ec2148c1d0b4610b461b8417084630946138669049209c42f59004913f31d461c8c75182a33042d08ba1189201243c7877d082e10b42118c25186e1a0461383bb0c0619a449d931b113d24ee2af8561047e24ec606843b171530562af855d0d1e1a4461592d1182931d66248049085a01246248cc108461e3c3be8681082e31e40f092d90082156c2af855d0ac20534061854f003e049c39383e918e931e62cf85a3085234a263ac55b0ac231d41de89931aae34fc66e8d310c06090c63bc6950b8a401a63ac5611aca354c6a18d3318df19a421d8b4a989300445f44c31844e3eb2054c2410b3e4a22024c0110f0a1df402480a90ec20ab45f440a9809200440548be9055a3324646873319712e6e00f80c91f1102a6024801119821e3c3be86830ab615745f48cc919720ab4153859f191a31845cd8c9f081e03240548ca6973718147ec808d11623f44423905d07f60d0c2818c83143f4bdc65640a98cd22e6c50f404980220ac45f44011802202a420880490aba15843088407010e104420a8cc1192630c442287d7055e02bc64681c7197102a60548c128bcf14bc29a8b888a7b18842f340a999823324008804501524b6497f853d189231dc6378c7498ef4bfc3478c7718de31f2624d2d90f0a084468c868f0d2a34b466c8c2106c24c6229ed2d90b3e4bfc6248c6d0a7a34641208605077a40242058d1498934bfc6378c4898ef028c6924c6f8066167c1e68605011200cc63c4c498b3e028c6248d2518f9319e8d3907a98934b6463a83b70ab6157425790631082229435987270e5e153c0f18c6681530114660859f25fe02a463b8c6d076e4b6463a84a920c6210441e88a50f76312434787d298934bfc6608c7d21da09c492892f518dd1f4e39686b28f270d0482d40a9808a324c660804525b234843c986050b3e0edc01980a90b0e1a343e98d6709521a5482d8ce906824c5a3e9c5bb1a921b023c9d2ff19821e4c3c7821b042e1e2c2ae85610b7e) (ReplayFast.packedGroup 6 0x270a838c53320e14cb65b48b2706ee27fa8d0c02d23414a262d392a689271b4424951ef805e4a227bfc7172695059e36c8166981317749964383870647ba21ec55908790f5e1dc83d68baf175c60446778cee3dfa9f0c5d50b35340e0198d0307994f2e9e684bb097a386a6fec05d1f85239e4738dfd097a128c71f50b1966627bc2948b309117222c41f4e439eee12c472146bb8b5200d426386baa03f4f2c80f90b0a7bf4f7c70d84c11c114f7e26284c31da5442e06d81089ccf175c1344dcd8f3e442c3384d959b323aa413b8e4a8b9b17342d885fc9b1b28dc4708a449b07365413a8d8c9afb360c13a8d7c9b23399c6e682751b21399e13c82731ccd4f768d48e7aa11b4c8c84653dba646062a463c8c7224d4f0611482231371231e46393c0a7b313042548dc6a0e314944e046bb8d760f32712c05520e1388e7118e27095e38929ebc11b096239929eac4290eb54f4e2eb826a9e6f3c542638e189b17362c26384b11e6d362e79784b31e5536260288dca9b0f4f4c6c38d89095e362a9e9d3d3098e12c46e353d39b7e12cc6dc53d18cd236aa9e7cf09098e384a9e6ced31d9612fc70453cba16212cc2638ec8a7931a3c35c53c796aa2d0c2318b52a5e3369478282771cad3dfe2e68f798b5617f26bac3691ae93dbe3cf92f09ebf3e940c84f599ede3d7c7b584a51eb13dbe7b784a309763de27b7cf7f095e3dba9e2c051009e39429cec6a72739461e3028089230e02aa88dc7a1223644a29e1c86122fd35d60cc8d749c7704b424c4e339c7612bc71943a78f420e9a9e0c7a10ce1407e80f8e10a213442433751138f3e444a9dfc229277b1e8c2b69025224519b63d0866d2777231c89353b9818610ca9dbc70b033614bc283516782521aa2413d171104e459a993c2370ef61e2427d9326a76b1184342537f8416084c0508fa48c2b1e443c7861505464dfc04b821ca76707dc1a653b188ca2c7a9d7c54908ea10da9d6c99106f225c29d5c05504ad4e7e1c487830ef615349cf53a986da0dbc4fb494d86e60d9c4a653a786f22c6a9d2c52713e129be53c8a6306de29ba9d1c2290ad94e863c1877b05620ab43ae47dd870e1f7239ac8bd0e694e7e31f87608fbb18fc3ee539d826612722a0c5410eb50f8602a83e092ab25541ba8377129525564aa837312f14e6e11b8fe2a64f4c9c2258fe2a7330dbc4f1539786da2bf239dc5350e754e563c8878f02564ce29c9c29b01414dfe04d93909607037422c49f5a6fe2ad4581836d13e92afe5628ac10a4e2afa9c8c61505454e3e294853316a14e362968b3aa71717541f3532384064c8a330c5890cc13c6e1788f1aa7133ca471082f51e2d4e1e4fb852916790b7673082dc93d70d9c1b9837513d54e16061810ca7070ad41af82a295bf049c9c146618b1619824eccadf06ee27629c1d3832415466e2d387c88393466c0e449dd86e60d9c4ee53838b320b929c0c9c506ee29a24e3c37306ce271a9bfc9e913b20da455349e986e60d9c4f449cb86e60dd44e553718f221e0c3c7877b26e14df61b1838aa6f72464477837312114de6048808f04394dde00a801701d10d4e097835305c14dd603083eaa6e70b348e741658ef61e2427d93270aee17540b25371a13609ba9b7c5cd0bae0a329b2c20326c94c9631a9324a6db066c0ff536b86e647b29a1c5cd0bf905969a18164a6d3089c232856ca6cf164c2cb866082c70c8418f816304d54d96109810e8fe314dc3f85363a616079a912c19906da1ff246bd2250e1a0dc446b8738a38b48241b881992389195e32d8656a6c315243af535f84b601a299dc32726754d761e283c109c54d6e1e286a70b354d663bd878902ba13f437c869b09cd4c1e38881a10a0d059698383e707d6486400f816503ae05329abc1a909394d560d481e6a6a7049c8ad535181d208729a7c223129d4d16274934509c54696385819b0fe31ce43f881ca8e77469439d50eba26e43aa9a6c1a90a8a147a9a5c54722654b9e97380aea69311d434253478a66159a26cc15509b1430686083de8ae714fc2b9534582c212729a1c01507d54d0628f8519035a424a99fc79f0ad94cf63cf8564a6770dcc8bd5339825e087299bc72911410f862e583e0a66b06cc0d5849c82cf059c191532b89f21c0295bc5cb256d07c6097932a83a3221441741cf839e07c40e847eb8f361faa999d0cf207a0b0a97dc3eb01c60b0a604d32d00ce4bea4afcc0920f525664af895912bb118c4ae53318a861d6a997c1b306c54cb6033826a81bf013c3e4409381be024a26fc06509be0fb2995c35305cd4ca63e38072a64b1e0c3bd93248f8b1f14873517b845245ea993c4fb23b1024e04982c2a64b15243ad5323842604228bdc7a322f6221a98fc23920554c762e391f084b315bc23d40b184b248c2056c0b1000602b23e4c02f0f91422602e90888f9301cc3e488caa637108c084530f81b60b0a985c201041a0422984c22d03c94c1e02e83eaa5f7197c7e152bfa57e0f3297ac44b1f854b1e3e283cc982b08b40844bdf82322f7a189c313182a4ab2960c58d0b120c4c956801f05d147c62d191f0a57b168c73252b9a5aa4ae2932c2fb24c9487e32e921e888f184c22342dd8b320b727dfc5a71f7d4aae2d086b698b3149462c47d38b4a1f4a2c3c5a70b0d338e01a8ce2987b167c61e52a78066)) (q (ReplayFast.packedGroup 6 0x51ac6b685570aa611841e4883b0f7221b41ec84891a76358c26d8b5928e22d12208c3d30822324420c885490af214c1fe43f78ab215541fb441187a610446488855999e51b464e441188220f4c66785a110aa21ac1e4883b0f720f6464b8ccf17ce1684a1b80f3176616841e4883b10da122442b8caa90d70f4c64848578aaa155c26d92cd07fe2e0a42ac4151922168426084c7180230bc01983cd107a21a40be886a88db13046b4441199620f4c66785a128d632421e9c5bd08da331c21584270822215c5ff8d4528b22154434887b07a62f3a42bc5bd199e215c4388867108e21fca2c8c01098a21ba43fcd47098a48f461148718b7a215c1e98ccf10d61314437887b10fd21be91e8bda90d7300443d8bd090af16f466783d310d61224437887110d2215c5f3887b28b22f22435cbe707a6155c5d594591a822f2443d88670f7249544358d2e97570f4c42c8855111a21a443d8bd107a615542a9853b038621fe91e8baa90f715642a9947490d7136c5a7446d998e10ac21384110b7a333c2ac855310d612dc6008d4728b22154434846d01e60f4c5e8486b8b7a15642a990fb10f621fc423886b08da2f9ca2c80f307a62f22a3ac0f308d9518e1f89462a8db0ac42d08be728d300cca2c885307992fee5fd946917ee2e9c2c9946ca8e72f24a398d4487fb15642aa808d0c160ff2955c2fb255551ce0be8c22a8db49ec5ff545587ea5154a30446b8ab2154c1fa846b10d22152a32c5590aae154c5bb8653249f1eb434050fb8aae154c278484b8aaa154c2a2854b16c116f62de8c91199e1674a32884b0b6e43ec01a924f098251ac1e4883b28e621b4244524f8b1a16746b88c2f28de51ac43388691ad21ee441e83d9079234dc257924f1abd43ee2db859d21f651b41e6947388c220ec41e87b910d20f64a378d631a7635b426d8b59168b10bc1ff8b44a8df15642a9866908d551b62ab855309764bbc1e74b598aaa155c5ac4b458ab2155c5a2484ba8ca333c2c6859d0ab2154c425803328d643ec1e6883b107a1ee4423886907b2516423586690b6e358c69d8d4d1ada142c26d84969097333c2ce884b095e1224439919d90820f22425cccf28ca51b4216919c87ef212c3dc885710760fdc00183cca33b333ca32946d0a4616342ce85590aae154ca3783d928d646742638ff5107a21a423586691ac635b469d84db092e51c629f8b84a8d7155c2a984bb25de0f228cec58d0b3a15642a9919d079220f4434946aa8df16742ac85550aa6212c3dc886b10ae20ec23583cd0cd2000c1fb9462a33b16342ac8553233a51ae23586691ac630d46b6924f1a7546762c6859d0ab215544338869108e20f41e6800307ee51ac8ce84171a82493c697546d8b1a16742ac85530b6e301c334846b10ce21a43dc883d07b23fd41e484bb095e51a2a2cc5590aaa5162a35c417184551a65fd8bdb17ee493c5ff5467a8c232daa32c5b1197d467625d84c11ad2356c8ce8d44a8c315542a99460a1f712bc1e790fb0911518e6b88c07082e3532244c5550aae1a3c24454378ab2154c2369437079135960be8c1a8a7315542ab868f095614e46b284888a7315542a9872d095614e2a2ec5550aae12bc347945d07a151863968538a8bf131c0be8c1ea8bb43ec244545b90da21ea1fac5590aaa180c1fa43d98ab2155c1ec545981160fdaa2bc1c30a7551564238888a8a704a401354518d2a0b529d9c54d27651eae3d583aca89f180c1fd4cf9809e33e2a26c4fd0929512e3cf83dea89344842c491368a0700ec02d8502a88f1af435f8656a88b0e643678794a883019ca2054438bee17cc2cd4f8d9f1a09baa20c5dd07d550fe36a84e8a87b1a84171543b8c721a1a34fc6a30d3e1e52a1cc5d304d950de435883ea3af1a6434b8794a20716ec3604cf78f3614c4358870d23ae1592564c0d522052b1e2af855d0ac22b24565847f158d33d667b8cf5043950d636586c90b3550ce32488cea86318dc91046718c8e119c3385125844a4492906c15b046e1b3c8658337031a4c64906542f866e3e1a892d12501f150b636780b0a8531e7ca14542b8f4a1d6aa14c22708d215b224ac6cd09d101e624a852080ef01e400080768463152c11894189e133c2478784b51da5509e3088406a84b17643ca5423850a3e7aa05d2232815508683081e6a83f191c3248a7aa83b3a9c755872d1d59506e1bf8f92a71746dc164865f271550663d784ff0aed3dde25484c11eed505e0a581490736433410e81a522bd505601390cd00b60b22a09cac312e6119c55c535f80fa4d7aa08c3331f29503e1b7837515fd503611283a4a8172cac1b38b0ca4db15641c9864d24da0af2a04c15b03114f3e237845aa79b3b1c77884c31c1d390e7218f68a7974f2c9e793cca80f164c9ba53dfa7be3b3478784c71c2950162618ec8a807021402b805d08b950062339142a7ff017404253fd9dfa3b3c2588e16a7f73b3477d84b11c294ece1c4863f0ec545b6418882d103220849d9830e870f0e1c8b653f98f061ddc34153f7819207b29facf271d694fce2fb85f3205d4fc601e8cc0a7df08dc27f93ed8f5e3f8a9f5c5fb028f1eb43444141828e00140a053e98ba217f2979c79f25e54f9e0e181c71c0d4f861e093e0a7cb26e451d837114654f8e3cf879b168127c6299852513e14d2e52c8a5f0a5e) (ReplayFast.packedGroup 6 0x4bb441a936d08814096367942e888320cc460883510c61f7c3d082250ce2191c068859f088203dc30180a50c4e3eeca274fe38a6623827e3c33924253ee61b491289f13189c7dc905c9f0706641b881cc9c4b1ec486b49e18b16165c36049d193a227ac9d489e09c471c9c1c54dcb860e0bac5f04d8b806a2fc26b1c55f2301350e23388c69a6b1a3c08d92629a5f048c0a6816d21d107ce1c1835f0e3a1b0207dc03928a503d607a81f301f53426068940099cf194c2388688869b1db41a64ce58b12164c3604cd388d244248284cb18d9e1c02655c6490f3e50a423492e8992f143424b4c179b16388a5ffc12128a12fbe2fa85f90b352f6e2189427086d2f3e2d385a30b523e0a2bac54b0ae9057e1cc815f26721b3c1904bc9a32607925e2d0bb0d052ef61758a92974711148444b9f806207040574b93807244540eb8ff6970b0cac1268e4a96b74f9c6e881c51bbd0b562e3830704ea17b445387f90226095c00682d4968b086c2ad82090ac2043c4c94b3781e6372a58bc24101121eda57ac23f1c49151e2af85610a8d28562158686928346c44654885899e495243bc4af248243649e448718f1e1df4341841d0d1121be08d84b30d1e1232435d429204a0e9a38fc52d238119b636684e28aa3221443b41ef88c24fbc0f745478ba20f9a248c54316f506c60d8849088d70574229c22b0315113e11581e683df07bc1e9c559075f154c5a441ef88d611840f7844f075e0f4c8e4874d0d81113e23093ef0b9d0ebe0f787af0aa60ebc2aa8b60875f0f4c34d81ef0ef61ddc23083ff075d10168b083a4875f115c5a2880083df0ebc0f7886e875f07bc2aa8d4916a107be22783d30d561dc42aa855103f607d43b585570aa621a45c78941075e285456a813b08a60d943f88b950e2e511c35e86bf0eb2151c9a0929b080a2e7c0f745478e2e511c35e86bf0eb23f949a0820f080a07be0f7879488a721a42ab844f0aa60ebc50a8ad5027615545c783d30aa2151c5d18c17253619b48658453024e08cc0ba8f8913522ef40798bee8cdb15542a98557171e2bd47cc8cd3059a2c5c2dec1b30e460d7a229c6cf2196056c34e931703662d6480e84530439151e1b990d7166d0ebe434844f0aae154c1e98555171e08ac2a38b9503522b542de871f10d61b043368375166e0cf41d7486b8aae154c34e869921960d7c57a8b1706de0b34669471f889e21a42a9855707a615545c7822b0a8e16f41b2866d0d821a642a9855710d2113c2aa915d171d19b61e985570aa611842dc85b30b5a1c7ca328b930cda358c2588d268b7b15542a98557171e06a41e984610d36126c36090cb0b6616b4a328b930b7a1c8c1bf835e8a8f06a47d1854725361dce0f482ad03cd1c7e1e985570aa611842dc85b30b5a51945c9866d1a4e30d4684929b03c6358c2548d708cdb19a465f45bd8aae154c58b8ad515ea0b8c1668ce50cd2339a2b9c5d124f1113e2b985550aa62d84227820508c213ec7f14573889e08642a883d30b7a475c109846107fe115c1e083e309fa1b343ca84e70e3e14342b9842f0b66166a2dec44f04261e2422a84fd09d1113e27e844e8ae716e42cd444f889e15542a9846127362d82227c461170611ac1e98461089e1a6c3c4935d0cad11ae2dd83d2889f1e2443884e7089e2f3a1e9c3d30f5e118423583d30ae621aa248c1ad004d0f4e2ac8553169221ac23583d30b7a1dcc2a881f50ed6154c2308b85078a2d6c2488657178a13841f188670b36101422d88011506083410c80dd0a3e1e544cc87ad16ce212c89687b1164e4cb4336940d0c3e20b430e903722d12f1632b845708ba1014109943f0b352d6e2ab855316b52e1643583ff0aae154c5e4886b199e2f145c286b115a92f3e10582131a8614825e4c86b08d611844388bc90f121e0c227921b09cd2f26230886b1792084c5c14bc988c211ac438886b09ce1e045a28b8387fe20025a2c20d08a21482438c4e509c6084c3c4845c90d7173c235846127361ebc2e7446b8aaa154c434846b0aae13f45c7446b968a21a423585bd0aae154c4388b83078a2f245e7886b17292f3e5a2846b08c22f3c2a18baa979f21a45c185570aa6136c5ad4bc98aae154c230880108ae083426d912d17292e0e5a2846b10d221c42308b830aa6150c5b44bc588c22e0c2ab85530a862e52438c87110d2333c2ab85530d6213f456a4bb38aae154c56a4bab88ae11643c191be9707146428d8783238d2d660d98fc6968b21a42a985590aae13f45bb487f8a86146243dc5550aa62e22438c86910df154c5a9486b8922195a433c71b0e3e166a235c86708d60ffc2ab85530ab22ddc434c46127dd219e27c85590aa611ac1ff8b4888d711ac5ac485581ba11722e7c5550aa62d82235c5550aa613ec5b0441189f62e221fbc5cf0da2166a1e9c411199e0f4c1fb8c90882316f493343f78cd21684a37846b28d6219c43487b9107a0f647fa83c9209e232c257802900662feca3983c3012a0fdc69a8c2d179e10446ad43f7879212bc26088cb07ee215420b8d5e90ab02541e183c90982232c7fa8417185e2f44208c12900ba009a1fbd45f17890f4e66785a107a61044693946b1ada215426084c7095e35c461a8d6310d6136c69d83d90f720fdc41d8d4d079a00cca31486b8252155c2a984990a7e2d6a42ac5a11a4e)))) (q (q (q (ReplayFast.packedGroup 6 0x1b0400d83b511ce09249008919071627ac8bd8f45127e1ac44a343b187860efc2b58431085e239c21e83c5124e24a4492863f019211fc27f83b11df516561138469208115ae473843d09fe24aca3e84611211008647489450fb200842ca89310bf6248c13784ff067e45344958919051a01ac041856a924724c4a3d894492271eb48704909876a239c482c7a318a91f664988945066e1b3c2cc802500364da43ec814d22064e7ca1847d9866e056ca3e8f8b0fb1136636384d891ff117c23d48ef846e1524a0c48eb8a66489243fc4b11a690ed647f887f2406246413883250b3200942c7801b0466020c1da88eb12610ed647383b509fe24ac1148925078a46fc07583bf07822c0c99f93bd112e23044778da31db23b2403b89050f9e187c45792510cdd24161e083c51db201441df8ec923363bfa477c92711ce0f1423f9487125238c41b588ef1f4624da475c7ad0bf638ac36790cb28121bec173814d21061b0243fd47d0fb323ac3ec84ff1256089c47d8925078a46fc49388e7073a4ef41b28905126e1e9443f863f1252316448987190ec215349bd490586ea24223ecd47d11ce0ed403583c5237e249c47582250ad624ac11b93ef283224143ec8883046214fc2a4892511de24a48878936920b118447383b500d603e406894888ad723ac11288e711f61e8c2b690c3112e248c7d48f6d0ad6241247fc8ff28fa0cb448453698f5a17ec37d50c381a2119486193688f830e340cd87c0a91b1b3c191548b8f3615a294bc02f252d52262378922a90f249c23f947e9e833d042578f4889b311fc26c545b9fa64aa2864c22b03c9315662a93a2a17b168c87385c5211523ee475846508d2248c47d8930a0bb089c8614f8b810642f27a5c37121913b6e0ce90f891d3239c21e47358e6a224a473c4ed11d23b6c27688e71f1624aa76dcf4b124d350e3238d4296070f041e1846108c62c0c49148158d2a2052741c20b031938ae4848327122138a683b84cf02421a54a2d848a91cf3a0c49589251c5606d44738549126e3b6c71448e78b3200941df83c522b64ba44734f7d89763b2276dc36506ee3b6a741ce831e9713bc4924f438f4219ca741ce83124d3c167a584a31e8538ae2a588ee9c5300941df801b1e0a38ac0a68e289c57009400d83c51e0a128c0a68e2a9e0b0efc1e284a7097a3cf276dce2512313a0e27688e89d0340cc417839e9caf08840cd81ca995f1c2c3ce873891d30f041e2866c887b0efc765843d07863b9221eccaf076a10f44748599004a163c00d83c1049235e413882af05523ae4953883b107a3f443dd8e5720ba0d041a182e71d1d395e74092511d0532be1da85a3128a0a24782481582420d0c16b881520b910f61da843d0b4e168c6bc8f7c887b3c1c30188e9011600cc2c7801b079a3efc41d8845107e1ee442387d7116a0fe4a2780ab015e400c385819b043e1e6412483b507820f1413e8edb1df232bc72b843d202d497e0d3835a91d3163c00d8249076a09f4142890924be484c48c88e91d49497e1568de893a3274492f46c38d8611a48b554858a5e49daa08c27f04d93e2e3d7915691d30c9c8128910876b166401283b5077e0f041e183c51b4a3b2c77c8edb1dca014401788e9128a09c47c5891112120b947478121059a50443e39010a8233f443db905d011639cc1538de89f17006c4a280251f1650440a64f8b9f162512a41c5a70c4a3ff446554818f021ddc37e53ab8b964eaaa39c6fb0f021d728f4c5a32121239e27688e691f711c447d4943844e47a41ef48fb87820f0ca3948f788ea4fba1d8c8f7128623ea117c385045d0c6618c826c845f08bc3d883b0a80308d4198815b28020c82a3fc3c3078a244c5ac89289287250c4a3547d98f22462a3dc65528f318e491049458b1e006c12449438a5225123f5c3c3078a4ad2325d1710fd6192a47bc8f70a5e14d44a148f791f2149c47b547782761ac43f84f7b846e506243fc3c3078a1c5c43f4f6d8cbe0f041e180e708bd3d767b68f5d095e3deaa3ac3c5237d51ce3298456a8e306a48e9476581ce1d928d1c0c923453f96269900f025e3f92a37c5890b2617cc5e2546d8d46125a9aac22b23f527461bb89d0a4bf27444f5925ea69708ac9aa5071a0e24d2aa35c4151001437e1bf90de8db3176436c9278a72706bc9c95465844614a4860546389fe1ebc37c92bb0e01517e29a822321e9514e04e8406a8a317643669278a86f13f496653ed8ca637f211dc23b27d91836306860f0f294d469bc9350a85f16cc34d86c0a84f18f4317859a97b7153c5ed54018ef240aa9f3c7a50e012976285854e949b29342328a5ca753058494d539b8d3612729b6c7890ef61c029aec6bd0d7e166a83ec38520f94ce6200861ca5d31d6488152bb850a48ba94dc6cd09cd45862cb9160a4cf00d41e652638b46171c95f521b8f4e1a228e7c7790f121a22634c34318d20a4a8e4c035098643928e3cef71dde12ec76351c181b60b228dfc15d0d9a13f427351b1844614a41ef518182b63f7a16ac69105de0b52871d0e3028145a663391ca90132024957516185323e12411c36f059a478441191cea2bb171c95d5109809e4422243c051077a1ee43db848724a944261398074a1f7111480450e984da421c02f8fc0a1b31ee495950d78d36142c24e444181a208841c68559074e) (ReplayFast.packedGroup 6 0x30e46ac84c3113d296e25584a91ab2227e20e8d2c910f359c6a984c1083a34622f3c0b10ab615742f392cb141d179e2ad855d0bcd1fd6990855d271e02c44fd47738162156c2ae8acf159a14a44ea47118ab615842fd847a89a3157c2ae8115023612646b34483987212ac2608c2b0fea30721d1c68d0d1e1a4484e8cde817f4b64375926f1ace130468c40b18162148c10482110ee502c6912838925b20e8c058852b017e2e5465640b1817e0e8c9128523042e156c2af820904221e2c2ae856116f62e3c064907f070a0e240f38b1915ae2cec5cc92d90e1a1e743588711064a0c9c1968af714b20c8419180b12632092c5478d6709060354268926c8e2315742ad8ad717321ac496c81370e2212846798bfd1ace1bb40084711826e086c10b820904221c445f68cf519fe1bac00847118aba156c56b8b19066e05fc8ee8af7059a338205fc3a3244a157429885250e22221c05f8389070a2cf2443c55f0aba0e245c8471187122b6205fd22507120e8c27785250a6248941b2855d017e45ec4f58325065a224452d90370e220c9c57c47118ac215745be878f042e1e2c19191b904962b2454840bf8436118405f889e874715745a8922506ca148c10d82170efa156c2af820904221e2c93292b925822e1c064907f070a079c58a8ad3166a1c4411487a307462bcc4438325065a0c8452a93190dfa452c276889f277d221e59a855f170e2b4c3d1871104520e8c57982170f16221c416882120420b2c9138320a5830e2491252b987122e32932c5272641489e8ca8c74a44b148c1048211019207aa8b6c52b16d12e562ad855f0aba2e545cc847f1719227e2b0889f0a4a149c5b98465134d227e2ae8561135a119444f49ad934614c44d643a38d8e0c9c166916d0745487e00e8084987f013c0288c3ea41b1ac429b87388c7718b431d8fa498d340947cc43cb806a0f2a464c6910b4a1cbc30286b911923f440898c68a2c3495413c945a8917046c258848a82c345840b084e4a417406c5ac51518e2e4cc2878c6cd0df922fe11380f690cb033c87847e1844e033c3cf864910ca217c40887e1117e415c15e80f901ee489c339804f005618142cf827722a13eee6328fbb24ed480e10b821b00d1475662a818aa17f15140d490bea3a716b43604fad957a2b042778aba80cb01947d6512b8f3e44aa8e6c05903cd469681781e6a17f08b485f41fd83f207f4187519b845642ac0f2519381ca009a878c469044e43c24aec46712b9458627190530da20b928afc6691d69454e000800d0285213e42783dca1a7174c2e88069004d433638b875ca1871a0c860c7890ef61bea66bc27b258209222f7c5f10afa17ba2eac02d00e913662ea942484ab1fe412a87b7056e335a1a6c34d09b1006e00d935ca177006ca135083803651ba824c01b23a9410600d916097df006c5f748678036219a1fbc01b07ed2f1600d8bc48363006c0d84bc980362f2281cc01b282940be00d91929f4f006c9f94fa5803650d27d1c01b282d3e2e00d91529f0b006ca234f6d8036510a7afc01b1ebd3d5600d937e85b3006c16c46578036195a46dc01b11b5068e00d81a2852f006c14b4f458036482a7a1c01b243d3cce00d915e8cbb006c32e40598036016271cc01b21a538ae00d90ba9a87006c7c24d3580364122652c01b205d325e00d8fa698ab006c7d240278036009a2cdc01b0b350c3e418882d103220841874bab8d6214c439c4925924a10ca344c7830d111cee111873a91d7088c47543c3896e0f0a5adc6491e852d3e1ce89d0960700cc1e5486b845221aa57ac0e326bd059611b816493d71e8c9d1498d8d46325a4a3c225074d251613e9448835b13fc9064079835a01e249fc7a327c507be0f78ca4927b006c86649398446430239dc79b0e7524de29791a482cb4c9c0b242dd8da60b72498c69b257124ae31a93ae925308849b54927a20a4cca492c4370a8a101a2cac79f0b29248e891903905791ef645a87bc923318843fb491180664972485c15d2899242674583431ce1236606891248e7f14d488f4551844a350a1a6c55111b10c3e1a6830e8e7b1cfc3b3873c91f716a40178307258e4eaa47cc4db236d23c601a85a924c919fe36e86e70f2919e633c867f23ad23a680583cc91cf2da44ff852f16c1208e36c8f868a7b08fc2e3853d0fed166601a85988fd72b3c23489748fb31e243bd86f88bbf1b2c2ef45998f7e0f3a2c7cb51160e2d5c5a7882315cd15ae3ce92e107410f1623883c4887b006c38e872128850f163d683c4885f172c57a43c58ca650ea1e1c4bb094a3d521e0c4b7096a12847ad43bf8a5a14dc2998b98876b2d6c71c43b18f5a1a0a07dc2230442087c4c640258036084c07080e5032203ec0c6402180420dd41b98a1280432b4c1bb89d480370084474801b09fe242a010d47d00420efc484401ba8ea0ec400d8599004a0f141e18b5905ce14042918021076a239c493947f0a7e24ac1df933d112a20649b990cb1221006e473843d09fe24aca3a856b0042249c494892508fe006c1dfcb0311f5006e1da858f00360f14799833f04910ec6a3a83b10ad60f141e185190eee474c10085790fd651c41e08bab16b200842cc80250b1e006c0a686c1077e10bc231893911e2473449e442f8b32163c360801b004a053449f8947239a23e21dfc5990b1e)) (q (ReplayFast.packedGroup 6 0x12401a83b70422285c2af855d0ac2134497f86ef0216082420380232396126441d8cad094e2fa2104c58b0491042e66085a3006a00f40588cb90f1e086c3be855b0abe08242ae85610032126420586810216264c6a9887f1ab1134650b86ef042e330461f8049006a0edc49d8b8b25ae131c11f8d5109a2472c04591169277085c66080491276157c2ae8ad7022a12646564ad78b4600f4732493b8b46151e01e93d6894f046c58b8c6087df1a3c0544211a44e0abc15880b11972082410881e50aba156c31f854e842f489c1048217023f1bdc0c5403d823e151c1f792271826129c01e855f0aba33446598c83097e4b4465683bd0d1e2b5c5da82851af20a947cf82af198224ec6644ad7823e151c9138217041201ac0c54a17a44e312249dca17127602a46304a198b3e24ec3fb8a179076439c649411f8a8e047c37b8cc0823f0fbc1578a1707de0ab43c7877d0bc21a0410d8209021e047a50bca170bc2151c3c7877d0d06061c4884a178162108465c4911816232e410d855b0412158498d847a909b157c2ae8bb725a22f323e2c7c5275517ae058841b1971129e1f780b1197230842a386ef094d0a06140927c87df00f442683ef25aa4bdc67443ef807a320c4268547244e1e141088c8d142e0d842f58d79050e16c47cf82491432005400c804107de134c69e8c391ace302c63e8bd91a5a0ee4028811b03822c5c3e889108bd71e141088a1706c2323442680b119722b5c0518af7009200c40e08af91982151c91385eb1ace31f45ec8d2d21660ef408d8241011230fc88b88d495f3151c913828525763e7c9678c7d1a5a42cc9898d7a95af21342a38b190f0a084450b8361109a02c465c8ad708522bde21382b495af330449d8547244e17ac6b38c0b18fa2f6469690b3077a010415888d519ae35ec41d8c5b0ff202a413b91e50d1a0c1417145eb8a8e1e2c34e85bb0bd5285e646884d054e285c6688be90a8e4aec56b8bb495e7168c6714ad7a7e2012497f8c3f193e022c1dd8031047e32b408d87b70fa22e7a50bc84d19a21bb42a345eb89a617ac171801924620922426caf305fa32322a3ca17190d00f650b8217041200f417982f1109a151c0248d79032200f41788a1705e621343758048909b30e456b8c748a8f1bb4024403d942e085c1048af3026e0bd401e8ced1a164aec57b44a7a576312201ecaf305ea0b2c50b821b042e0824108878b15f20c8467f92d50b7633cc01e8cc10dd633d42538547188609fc42680150491151e50b92d519e6151c3b98cf0807b285c17a8cff007a285c1568bed006202c465c92d519e61d642ad855d0a9e06d459d923b055e33bc1528cfd09624c4c6314b3b849624ec2f08a17177209dc8b48cef051a3e7a57ccaf305ea2be458cd2bb19a12be65798137042e082457b82f519a12bde377818a95e7304c50b9227190d2b5e8ca8cfe942f02c465c8a1715ae2bcc641869d15ee304c17b92e919192bde8c18c6895e7285c0588cb905da0bac6098c211919285e56b8af30496285c66882ef05f22bdc64180b126a632e257bc32500861e2c10b83231af21e141088cd5024e47741b0829b004e151c9014a17864a085c50b8ad695e72b5c0588cb915e60bec17782f915ee286c620935318892bde2d8878f0436303460c827f0ba60a941248fc1002a09aa579cad70b621e3c10d8c5b143609fc2e98c3904920bdc00a8d0b189609aa56bc04905f62b5c9f88cd095af012417d8cd100920bb4125832519062a460588cb90b761e2c10b83230f1e1e14108869d22060b94171875900320d84124829d00360a3498285de94b70bd46ff4a4f805e4a6250dc5b104fe15ea1e5cbf10795286650c8035005e2eb250ccc1d005a2f0a50bc209142b35e40c443ef8abe15841f7484d8ba650421f7c5d107dd1dce2678773109a4922505c41f1429227e2e985fc910f070c8e44871a606101a3eec03521c51dce26790168d7303cc4a0411f8ab6158408f45e79a224bfc63644838d72160c7e74111841204442ad8561110d0efe438821b0ab608242b083bf083e044444343bf8436156c10485610212047e23d8886817f362c7fa40b18906047c37784830bce4fc4125878b042e0c8c44f8c87017e0efc2ad855d0162148c3c28773064e1f74858489f817e02c42ad855d0feb277c577852915e11c4610b82090321047e24185e70efa1e2c38092bb0bce120c9f88cc1023e09dc5da411f8bce1df43c58701067e047a2f3c4830dd61fd42f3811f0bf6082410b855b0ac206440418711110f264c65347f58bce0a1c08f45e789061bb405f80b10efa156c104855d0ee640ac858832d190d16e602785d4823f02fc058855b0aba26f45288529149d02fe241811f0b7202fc2568c4c823f047c05fc48325aa179c68c84c3096a30ac6ae817f19e605f45e680bf19824fc431accf92395179e24192d50b72179c91e8c2a8bcf120c96a8c4f1a41120e3be87850a460efc241875a877f02c41df85e726010efe2ad855d077e18d4292852b143918d62ae855b077e28642988a16890702c42ad855d0fea120c443889f077e14cc31a8b96913f15744fe48878a4a14ac2968a1d0c6a286a241c7f50ab61574241852d0a662d82241c7f5090602c42ad888708c627fa443c55b0aba158450585251411120e52d888725b2227c2628482913f) (ReplayFast.packedGroup 6 0x336651b8327145929065208a3f09de291266bca5f277e28ea66acebd1b3609dc7264cd18b46167c7684cc99ef610849f74cc1846a1eca65cc6d722890c5e1098317059132ce0cc8938995b297421b4ca78a7e44ea646c4c7017d138627082d698570d8c38e8c2a981b1e243bd86fc8e431c743908bee82071744a1f40fd8f023232059c0fd020600dc0d180b31819327e7d286f8993314d49d24c93a1a21bec367826e991b187436b4c878e464cba641c7a70d0519e62d986790d8131f67fd91b6862b0c545844c758f5a430a637c20704320422344c7770d1131b619d8bf098d300441f64c63804603a218dc06304cd08b611681e6862b0c6c18a828c98c313443404adf80862b7a60cc7491831316e3c083550641313e02f826c97af00745eb4c4d8f4a17aa625c65507361eb47d282d682c3406c0b04c49898621fa622c87f098e42d2307c60f0e3a166a5ebc01517ad310e6b186d50b35310642090e6935b26b42928527134d30fe00d90c0987345041b18c2b8e42166a610c2350bcd30763d2915098331d4c16b4a5d94ba10ca609c4d907d51b5e36b86d30b35303662a821c8ea306c428f46178c2e0b5a374c6df0dd20b5a3a3c7470ea20b5a392c6a50e49302e04b80e897fb1dfc3c8868297eb2d4c9c789fa97e33e9437d4bed82da05e410e42d58b420b525f4d30b26112f7e86092208633176c18c4bd98f4a1d725ebc01f207107a6106820503d12f363c087770df52f2e25e91a10b32211400687cf0ba92f1e3f58ad0978708ac7e64bb98b8a2ee216fc2df0b352efe7d283f89773168c95f4181830205bc10e4bb780322c2211cc239021d212602785c7109121e60c1817104391db6817821c89af049c01344d58e5a1ccc76041f7912a224443c888309aa135c3b681f70a0d1f8e62a87e2976b101c5d7c1b10a392eb61038219021d2ea6433851893b7071439989da97331a745f74b979d4e070c6ee448d8b0617fc2468501080d2e561dc83bd1db12e4e04e80990ac12c262ae82e48a2f145c582c617080d260e4c18b0508ca2c225c8c6051f1128f64ab846514792b964bd846515c92e3e9d88988971726745a6846516d12e1e433851e887b0e5c21e82d6968b2b0c55c846315812cee08791db026a3d1258cc5350a4e27f257cc1af0356009a364c6fd0d920b9257bc65326852bce9e1917095af08148ac4ac78732056c10e4a918f5a17ec8704a5b81c2035c23d4a4b8466036c10e485590aa500a50fc5ab27d10d461a8900e8d4f1384286850f05ae004497a406380c6017c10e413382661a9c94346b9805e1ae250cc05104f2175250bc5a11f6124ee85c81670935223e263888f1b8a4642488c5e703a60872469c6cd09fa1bf243fc87f11a638fc2608e2e91a712a42558e3690ff38cc7204877981249fc19a8ffa909b026c10e4065867e063a008c01100c9136600884d88fff00448e64679802219e233fc0110cfd1e56008943c8f1f00449a8460d802218323c5c01126a91e160088d2e8efb00447f0418580220612388c0111725057e008815e8e07004471d46f3802235ca350c0111f451a7e00893788d17004434f46878022475a340c0111f1917b600891108bd70044a2245e7802244522b0c0111fed157e00887028abb0044350455b802247ea096c0110259016600880588a8f004446944d18022426a253c0110de50fe60088d34879700447f543bf80223f721d1c0110d15048e008812285af00443ca421d8022087208ec22106e63a04494410b845640140c64005801e001405540498b421adc96e85ec807b15fc1fc40118022042c0244011807a004401a811d023612c41e5411d85ae047466842d785ae287c641814500210b5e00885a90a8d086e3349000821735e408540b180b60a0c89a4011816232e46498427192617ac3c7877d0d0e02c465c8c93002210a42f58b448023324c00885eb04363552008cc930022042c3be878b0b5e061c37d421b9926042c10d85af1981086e27680110efa1e2c2f086f8842f11a452540138b2616342fe4011821600f40588cb90ac24b5416b8d1900222fd410b8d110026422468684231a2a10ec563401385ae00445fa82171a22042c0588cb90f1e1df42b08cc1085a4c146948d0d043634543408c6e8023004416b8d1d007a156c2af8fac80230b5c1d186eb002200c400943a3811602242f34013a5aa0b5c68c811b02164c1468686eb27e201540c38cef198209d411f824b077a004c3ff93ab060e2a4466c42d7a476042a10dc0b1084632e210bc0b1082e32e2108c69505ad08260cd9464828b16a452d41118d220c1c5ef8fdb2555042e0a2810b04361e2c1048c75008616c4124936912220442104c10b215105160a28cc10dd6042c38841458216178463a90a88217042c13882870092051466085a3006a2ed461f820919a2131c9469190841300f496a93d719590516649810b050e0efa085c10b1f3e324a085c21102160ab4020922d0efa1e143ae80b11972156c2ae80c90a9d042e1e383b70422285c10b80491982042c5eb8ba9028a2f2c97f86ef175e2f641208605098e08243478a18828b168c01a803d016232e42ad855d0c06082408d84b115e621143f38145036a07042a78bbf0e4e1d6443b8bd884130edc5e6884d25aa4bdc64c824317b20e8c5e384c72179042e10b8cc1187e))) (q (q (ReplayFast.packedGroup 6 0x430c13988f0a5b33b0475f872d1d7523c66d68d9711e2361296bc22729154b566e880f31c1d25564aa93ad129d359e5828d66a5433a6c7558ddd1cd63ff60198f4d8c0a4a825c7cb8f164d33fe7fe83cc863b0c7c18e86d70426184467f4e47842633fa6c1cd8304f209cc7234e1d85e60bf470e4e418416083403443f7a5aa485c96141038206166c1fb8e409e8f1a2c24b4f3f9e9a3cfc2578f46a5ab42140c752d19b3a09cc7274095812a0a7c30e52cb808241e2963c65520914b064ca8b5308ca2d0a95fc3ff0a9d28be433854e864751041914a29945e28e41938a28947b28f452250f7840a43da837c5d118d140263cf82089baf41bc750432382ce0f9c80485d90645360636683ec9afb36046be827904e6375a874c5d321d14ae62d8889e9be7058c8434dd5805e01c26c0cdf31b0209dc6ea52998dca1b6c1fc868723a53f7e27191b68bb711e44b944e39fe2201c27184e50bb63f7a889c6492225274662482e6849b27441264b3f954a0dac56e4b05a5322cac1bc89ec93432cfc5a94511886e10cc2888b0492b326844ac8b3506e22bfa94cc37506e6280a93ecb2b164e149c592526d94920ddc4dd526596a62d54590926516852cfe2da8b2096032c041b78b3ea447488ca058ac4936314942988b648043008459049a192b20ddc1b48b1488c726c423189af08ce2dfa231c46308d22682932c46311c1427e2c4909e9e7b12ec2528f3ca4931e7c3cc8b8c9fc3082c7f0523d885215e261cc1b10a412e760d58c38970319a470c478d8f1a1dfc37c40fd8f1203f24d8c9b1173a11945c052319c0e3b0417a8e86a457383c17e8ef69c6f009c624c12b1c6d223e7038eaf1d82223c7434c458f1a1dfc380487f988a21fc2628c4899631ebc65852278f1a1dfc37d5225944a2414515521f95822414555520d8e861c5c5828434a40738242548e109fef3fdc98741f183e20b9c1ab82b499eb3e5c34e812f025633d417151ff9c0a3ab417a8e84a3f749d470651d79f6239aa8e6c01b0a9d435e01d91cc8a17435c285802313c2101a8e6d079239344842dd86fea3434d9c34346178c26185a508ca1112a611a4507423981ba08e28acc2fd1e25452e2c59120a23b44749ef513b960a3f2c2f5511d8a16407a800d001006a00cc6e8511788b2115c8fb82050426185288ac7a50ebd44468499100a18f431c7678f131c2e23c47494d2b981e051464042e986ae34ac17450e394ba407a863c275218739247278df911e2397a85ac5910b1617f2859c5330a62280a854ce0f098a3bda84ec7810eee1be2844d089251d1aa63c487830d52195a84dcec11c0e131c75750898b7a4bf2653cca7086d3dc62548f70970b2e1451f50839d5a38142638e9aa0834cb448289ec9e133a8c13a93fc9d4737e472784b11ca934be74d8e0509623a8a4aecf0912ba3b2c2608f02949b1e94697495d897612dc766495993ca284c1b589ee842f2564526895912ba085a81cc65708b940be32e82c8a00337840188e088a27379470781c1200110c6289850d086140ae8f38296a0033b1c7458ef7111e383a7fbd22b00b648a406d82c69fd71b5c7c54927981217744934fe18406079221ec7ad08792f7e2fd8bde8437167c10d411185f60442464c2f311913f761bc920c97571e6c5d54025840a00923e0c2210f811a8611586a0911f00d444747e188d21f82478c4c711e13f6e2c590409f6300cc9894e8180863a02719ce331909292e1cd8a4a95eb119c88e471b82b22bd203cc71b00f1134612584d08a7b167c29e444188ce11024a0c02f12811f062aa87c09f5b0de4a3b45858c0a520a0f9c1a703e5121e2c284868be309e42f84cf786de33da7d1c22b28413e367fd826526b50b7e0d582de970b29f45908b8515cd3e2600b921e9eb72d3c7ad4c97992e0c827add22316553b6641d83ce9d0334c498b4c49895a31247ad4e418d16139a71fc2a526f938ee14d83628a8f17ec31b854685bf0b7c1b04e37825e0872719c00904e62ec25dbcbb7049138be4dd8a4906ee28da6ffc7ad0df5371672682751d7935866e28d6115660db45804d619ac20dcc5524dc593e635844f3449385c2124c171401da72200749b842df853a0b7c1af4d8b854e417c881424d946e29dc1268ae09af71e9c84186830c9e006c3ec4d7381360a8a622d0b5188a431c43f44799ae611e49c24d739af211e43624d6793a62aac1bb8ac49abb2d3c9f2458f8b1e2aea39ac79b0e6a0f7a5fec6cd27cd151e3d38bfd242e420c5ef85470035041e08381010439310e62182d69ab33e9c2534d558f5a420a39dc3710e75354e9ca82e09aa346041198063149609aa69ec7a70ec134e620b851c9a6b19547334d2f9f4a327c3a082d69a5b018c135435586aa1bca694c7830ec13486096849c9a2b0e5c68a4d1d849609a4268c00909a102367368eb51c9a3ac40468eb296333aec473c8e71632280c2948b649a33292452285351375345657c88789a2306c428d4d0d93e242c2685d1ff137933fe10580a1192d2c261b081ab16120d7267ec53513f52cee9b28b3a99b7168c66d83c899eb0e5c10e4cf380361d72678c03f0bcd212613b884899df02740d88406811b182c046843b21ba34e2676cc55004e048c0c6442f81160ee42174ce9946e4efc5224ce3946e24145224ce1958242bc5554cdf944e) (ReplayFast.packedGroup 6 0x19161ca8c208c87190c32287f693cf0b7413090ba875b279c2c69096838f3ad46f281c71de10eae1d683ab0ef64872478cc1711e209d46fd4e479f223cba6a9ce9b1bba39ac6cc8ead1aa63a82369ce470641058e2c986d302c542a649e90a38cba3f027c5d1e704c61e247c5490992123ad281dd0d910752f4e0198bd2a027089c4b848fb84e623ea307c227269d0d8630783609b7740ec8094b01960236ea70fce1f271141c617282df05c5410602185e6a07b3a6475682f31d0940ee81d8e1b05ee3b0281dc2f905f6381a809ce991d5a0bf470240a1834a0282721ce4315853f9e13b8df89faf49a41264f81a1523bc2072c45b181203927becda701e637aa5c3cefb1c2a12cc78749e7a5a606a45c349ada2820e2a12dc25b13cd0a5e12d8296935726b44d546d18da2419a772ceb11c9a3adc3b98e86902b3a5c7808e7b102a3baa739ce731d723b9474788151df13dde00c8f75a50e164c956495f8b46257a7b9c9e308b9093612685b726293dc62528f7c8e231c440f24cffa0e233fa546c5b524fd2a2e3d790b68b6b44142da40e3a716038c07383e894e7350c8a08f3c8b6b16d4a20858925f50936664824c94db29b45398a8d069a2a2a2bbc2050aed0936158833d04993d4e90582e2849b093437b8f529ecb4a3c88b4f538c7e093430f86ed1eca0434991930b04664524230842114b6062c52580d91e1225747998f529ecb0abc12686ed0c7e46549e5906121920b1a034c069004d09361578e2504993d8e8f1946b27ed3d862638ec69e7b24f416149e785820a5a4d5c9ab134926be4f3836d274d26ae4d7852b13550936664824c9e0b3cf47824c639ffe179c631814c89c31a2c2704f5da07a0b227abd1af23953d4e4fd8b2114fa44f45aa4f519d923b4c2558ecc9e8f4fec2569404849b0aa41264ea38016250259fcb3f16ad36fe05b80c504563ccc8ea424d85620932529caa115560da44e94459a36e3fc493f424d8c7e0abc22c930b01d6093430f8dbf1ace294a4dbc367136d144e5568aff06da27ba22cc5130dde0932072c45908ae03949e94b87a12e4b4c2c98b868a270abc2894ce989b6126a435c4db219d144e12684ed064a144c4e0817f203e21aa2dad1052882350ca0382c28a270934276861f064a16d47518ce90a2618fc92f922299d305fc12645b5849a108431f817f0b69223e13d903a8b6b07b41da93df0042223a289c2af0c7e187c6748ea31eb64cb47a08513259211a447385b49d474bfc5294ce988c210841da9041111d29569158eb494a7216c75e8d9b1cda3abc04485a3128112862508ec8947345ec590495b9c6633a2126c63f1472418489c9149055e432419f824c858f27ec4ca8b5716a62d548a78b20849b16dc89c92570492005416382c312b64f2ca178ceb066e3a8c82f824d1c0e3ae425e8eae92b7008466a895a858f0cdc1634a5199aa3d1a51cc33f25b526f61628d4305861e243c1893d024e459a4adca5514a2294c4ad8a39229e26f27a3ce4d1b36484475744eb89d63d1c9cc8a029e8f0de41b68b0c9e832ca45b5837714013c26911907f1acd38ce4ab8a4708d229126a9c5a91c65278e07091928f2b017c22e449386ce278a22ac795092611546a945b58b6a2622721c97308d22b026dfc17f2191143603c82e083bf077c0eb821c89c3428c28684e11b7d21ae5a98b2116aa21ac4ca4e3da3ba3e6c35291f89c6b1c5ca364e3381121ae26dfc68b212d0f0e7bb8dbe87830f041e14dbf9eae12ac7b44db99f023d8c2578f729a173d047a84b01a7b236e42558dbe8c4b503c59a836716290f061e08b0109821892580c3c11ee23d824d4c9a916020dd41b38b1a99ff342c5284b3f8a4e2d424d4cb3f15652616964939d13090f0e7ae83c31eca128c7ba498586ba0d6c351933492ff26144bf89ab069a26a247fc40d11fd330638c8794987f29444828a3882af3e6c1728157031527069ce92c9201d26fe113916a936b26d44df89c1069a26da5dbd39d208e403a24bc49726ce3d1a5c2c2e326ce1e5250ecfd72755279e50e836f13cd18962558f5287ef33fc31243b1970a18dc1fb8b850ca20ec2511ca2313660da45124b8587ee2edc8608655051a330461f9025220643b434d8cdf1e122e125dbc639176d360697b919a976f0fdc1d848f19c86431471e84af1c690fde31c8cc10bf630fc8128cdf0bf60fdc37585f7187e1eb48128e331b0219ec2bd8bb711e136062fd83f70dd613f466085f7187e1eb48129013170a15ec861849b1b0130fe31c8c3e9c43219c2904c3f987e17ec84285fb07ee1bac2fb866325422b5c66085fb07ee13f42f986eb0bee1eb4812930120f200647f38b85182e406c24c85bd1c413c7604c8f3280931a3c0244c3f8d0a0a341fb847508c233042768c3e9cfb18143018e7c9c5b0bac17c8e9684131e8c1044e1f9c5a0bec1778e1e9c5b3c747164e21a4463c5c7108f1f028a3ca278ec2ed1e394a869508eaca60332943ae52ff9bbe3ad40798d9a80d3315403446d78dae3e1a97bc0c5016e4bd662a9098a5c314cc2da484d812e213295fc437257e10ca063c0c70172315296ec1270de5361e366932a9b03305c6c382731bf530fe6ca8ce294bf1b2c6c0455f8abe19463278651187d28ee51d890514bd4a8674d82ad0af60a9470284c72541430e2bd88f1a5a2)) (q (ReplayFast.packedGroup 6 0x8cc0619055175a030c06c8d8901b608cc23c810d26ca476c087817d1ad6035c1a684ff18f249a408281090a22202c30986eb278e19843be8431203d202e119810d21d61624890461381860434119810f01ae04140848479278e184c6b38cf28c270abc91790e3086d144630986eb0dc21bc42e6877d203a144421882af203e430a309c9450b5f3a8477982751ca50d3606c80db018604349b2823323b635ac08780d724d213fc0be8105147e48bc967911d086504262a19118820b2f6c31f84332296101a06cc0d91b12036c0828d790211057e6958ccc821348bc913410581b2040403f807b1b12036c11984790212041467f8ade820b08cc06c810102e2042446d807f00f6036c68a84ff1b1249a4082815f219628b4815410588e604147fb92fd0552274421a410982121b8406d8479216a004c06c85af02e20404119821d08e6041403f807b09fe345446d8cef1ae60d3415a84350b9a30642a7434d8c7e19dc85d880b0ef9042606c810100fe01ec06d82331a2a0d3411984fd01b204040b888db0e0601fc03d80db1a2a0424239810502fa31e427f84611b1213b4914926910fe184c2a7922f179a2f641b288f1151121fe31f82af1eb633ca309c23309fa05c446d8703043a05f403f807b18f213fc276843519de145c97e86130cfe0ad443f83651511042606c8101046601fc6c480db08f226d40848bb519ff057c2e6902a976b036403d80db15bf11e4a1c85cd238126d606c810100fe01ec6c480db0466345408489b51fee3f040af90cb145b134c86049b581b204040b888db00fe01ec06d8d1508e6041463c84ff1b124bf493489b5084227462a7922f054a2f345ec49b5886a18fc1558d5d19fe3aea084c23309fa0364080817111b61c0c03f807b01b6345410e819502fa31e427f8109069b432c81291370b262742084c46109da28fc1a693c124d2042429189b50ace224c51390330ffa23ac1b98a32821328fc917887e81b3362411980c32646062406c90cb008630da06cc23301b6030c6378f0901d63624239910b26164c8c0c4810901ae03649348c7909fe2ed42058421145a421402190ed15be15ec6be8d951f5e2f342ce858b25a2364429093830066153c1528727230e360a516c46114592ed6842804321da4b6c2bd8faf179a10d42c58bb4945b13b451389bb145a291499d8a369e13442c985831a9bab010c26b4ba18252456a544ca8914710ca65d0832d06522b8a544cae706562c82536ca6d151136260c3938508c20cf437783370dee13fc0bf8187064a036c276823308f2030c885930b18de0c6c934824d19c6487c6928d8906ca37545828e218e322f626c4d1bb027628e2692ce171fce3612685c08b289d30ae3978a578c0a02f206dd2e501b2035c041821304660cfc0c4804309ae432c93480dd01b6086410684790186295c37386eb23420a348818c610c7e483252bc0830186043423092e5042608cc19f818900863ebc9348137041a480427f847914ae0abc21090b70c7e3c244738d0b1a41295e06192e501b2035c041821304660cfc0c4804309ae432c7d7824724d213fc06e80db041a295c15a9089086a30ac37885f526023882615c28d179a09bc2c8938294af020c972820d0432036406d84ff0466480419f821301ae062402184d701860434230824709da11e41b282a514ae178437085f518560e2c1fc86411a4a148c98991bb25e64a1a690cb5316aa27ec8048b50947328e45a94a57854a2f348a08e3e946308cc46d8d2094573b3c6d48d891dbd268680f89a0944b3c8c79484af1e3d270e51290af14550d3652b89c31462296451a852d069919863309342a6272ca49df8b66a6132da49df8b2aa60b092c004940921561a028a0c7a521822f345f8875b08161872391c7232281483e38b9340a37727fc9df89ec927314cc49c5141a376483a7b5cbf513413da69c689f29ecf45046d54bcf979e3dac7b485a51ecd3dae2cf85a11ed5375690f8d61120a2a769cb89ec817b169454e40b5816a02f462a4d239baa00bc6915303a2960a8a7aac40d1ea94a1e9438b66a0774b3c15a4871a076235228ac131013a145443852fb8b421aca97bc33d213a50ac1c552ad91c22caa953c20b07160d8c950c29b18a94a1e4ff8a83164e192488d52578cca4cda915ced31cde3a244648ed0826b084c09a89e2a43b392472e8e5f11923912905c041049147ce13b8f128f371e6c2b64c9999324e1a8a0cd931b3636b44648d96812b025414f82b4a0a73b1c8a08eee82c3414c0b043c98b460f228f3cdd11be20bd46ed51af898212a47805193a20e313c162517b9b3a03cc6f0516784ee39528a4cd7f04ee374a8a0c4bd1c1d2dde2a985570ab22dda88bc65527a543f631c824ca1b3134413750c59d0a3a641788e04977b0c1c5de47738ee63ac216fc02305be0a8a809d01315653df67be8ef0a187256475a50bd9df612bc7874fd78c723f5a6dcc2bf18152f4e5e992a687870f0c6dc50b78842103428d4f8d882a3d52710ce210a9d0ba613a8a168137026c17443558eee0d526c3c0b923e51de63d78d868a2f027428b4255847e0952361c79f0d850c563bc83149e5f087c87e484f8772213a6c5c2ad1b1531b63d88c6c922300fc4884dfb897a39926e2c3b9217933ce6e28e9898433e340b343558f060d5260bc7a519e5) (ReplayFast.packedGroup 6 0xcfc0bd822b02ae16342bd455b8542052c51542a1872e069c2ad8561054208ac2fd81490296124c047941a8ab7156c2fd8f9506fe2bea2adc22b072e069c2fd814902960a6c249c0591ebd0a860a581490bf6069c1cb822b03c62ac457d849306be406c7cc82e50da21bfc60682a11676278c2ad906f02b22a7c22f42a183c2078c0a58149034e0e5c115893d05421c447af4b3b83c62bec0a5822b16764a842ad4b3b80f643dc04b80e889270e5c3c1906d29021c742494afb834e38f41ad4ab1829605242fd81a7072e08ac03d90251f2a2b1c031893d13c6302c058906d23f11b267cc86c88eef038c8fb45fb845617ec3bb8bb4924b49a476347778bf61cde1bf91e28bf717ec0d38397045605b40a4814b17da278c57d81e10e6e213414e82a924d2249239bcafb03c215342fd814b034e0e5c5f68149127a0dfc0bf822b23f2497c3bb8e3d204a018c5c28f331a5a02643908bcd24b21cdc21945fb834e0e5c2fd8ab116752ed62ad8bad818e437a2fdc4ff034e0e5c115807b08f61eb459d817d02fe05240a58bed127a17ec5d683b100c638e46dc918b17092eb620e925924de31d22fdc47b0bf60a3423d85fb0f5a069c1cb80631b72324c8c5906522052cee57d842316752e1667290d0967708ac86f4afb845641fa56fcafb064e2b72558c149029615d2557c2cb21952a7e948809f1c6d2a7657c908095131a3c6134233a36e47dc1194a53840a084c0c64a4ba4d208ea51ac421056928c613f889e8db30bec646431f8db20c7a141c28300b600dc0424a2d8682491206bc0f301ad28ae1439078945312f43ee43f78b4e0fda4f8c09d10f12746386837128bd21c67858da710e23b724dace1d1e36389a4d0c71522a923c65198905146908e6064823924b24eca46dc7a50bea17e498048c3860e2a4a194c3291451222e5598a9f20262ac462c8aae84730e2411c487f871203249d990ed04712156842823b850e08ea424c6cb20e1202e35e8bc48f2b3e9c9fc478f8eb6145c38a871317dd05ce23c8c610f1e05cc1d8478d88de4bf23aec88b079d19867a891af2179184e7558ddd23ae3a6a2bac9e317d9145e5e6875a839b49748c28c6481df07e407781cc89d33db484e44d58072063224bc0ff167e2d4a189c58d0b120c4a1f7c66907ed0ef61de83ee890b08d48fe447783364432215cea71c0a377474d8e8511863ab21f1c6cf23710ea623793ee874718141494385a7762d6a198c77b1a51021603d8084849b01f482c423b84fe0a241d842398a9a07b2119d27f0f2a09ba116cb4308ce26520d1c019003e02120c9c637049903a602b80e882bf0f8c2744135841a04d206acb4901aa2a0a087cf371da101ce039908f255104363d280eb19822f62083c42b08521d8a06ec42b27a903664f88f6881af19a442440c38e62135478a40c19e1a1cbc78740b5805600c46c240838b8e095a03dc0d7010643b404180b501ae052c83c80d7246601ea041c0b50182020c06140d781ae020c917807b01ae020c934924302be323a06bc0b50182030e637807b816a030403d40b39e66063203dc07b1af2030a03fc1d5074501ee05a80c124d2036403d8233021e037406b8083016a4484967858b124901ee06c807b0106472405a80d90202068c43c407b81b202d40599269016a03640bd810723b608b42918233021e03740c3857500f608cc05a817b00fe2f240c3832508f20e1493292bb2795041e06c816f016a068c08340d9816a0304061c10d018602d406c814902963d1460a40d984664f6c05a8be9016a036427f84fd016a08cc192833d02e61bd4377936309da02d411984790a4607645258d6b217e106c24b89a081d71dec3c1875c81b32b5c60a40c3818202d60618477010601fc06c80b5245a1e3205ac0b5018735e423b40b5816a11dc04180d921ad02d693480c3032602d423b807f00f6036411d8239041a0cc423b808300fe01ec05a80d9257644843ec85890b1a215407583ec866306c423c824d277210dc28b809d1f96153c3748bd88473036405a823b08ee08cc23c819302de05ec6b592bb27962aec9e38a54832708cc05a905508f2093423b817b00fe036424283311aae064c11c83a906fa2e146568b3a890b0d9411980b520aa11e4126847702de05ec192808301b24aec890858b23b6043c6b580cb01ae4f2c5908a7d16aa2d0c97186492772329c41a83f1278e121223bd385016b02d423b808300fe41e205ac0d9016a311423b80d9016a144695d878c88ef02d40618c6e81d70574518929a816b02d406c80eb0106435a05ac0eb01b208cc0c880b508ed136637f93e70d81124e8e98743079511de07580d9211903ae93480ea8863359c84a8108820b13641f640ff964223845a940eb81d604040b788db067e44842c68a31067a48bc06c817b2202118423b832516a62fd408240eb81b208cc07f80ea869b0d0471140eb8466442c23c824d067e118406c834d0af643b48428043208230dc2c4858b041a035c06e8d5126ea10c423b80ea886342749c140eb867a0a941b280d900860534094857b0b3a30dc84290ed026e11e41268325213a0d8c71f92f70e4e1e948a885231a4203ac7ac8a2b1b1a43fc8a482770056461c722434d846603649ed410994a62a741b98492820b238459040ff81fe33c405a818a81b7013c69140d981b2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28749884815803650aa2a0c7170a812016193897a8bb72b0455c8b4508ca176a2ecc33f0dfd139e13b91491c8a3ff472744e5966e002c35c42619f1e166c13082e487d7139c27285d907d51fee6d480f31de51f2611591a48f232c9c2348b288ee72d445ab8b210f8227ea3a8c031079a21143f3875117a51d960188b9f03821d46007813e8cb309dc94b45dd8b6228c22cac5a30b2900f6045802b01e600f499445959d461f222bcc22b260914865eb80848a1b016c13e808489d7102c3b244a1a0363d4c5ac850c8877303c2588ca8885b083410281e6880f16cc03385dd07da13741f592810dce18342cd86990d3a358c32f8876807b211c3dc8051087600f41ee434b84260c8462743318f06410c7e541e1a26a0ec2061c6a908bd030696c80c30181076e0ed8e471e75076e0ed8f35095e3cb20edcf9109563caa0e4ce871d820bbc74c403f811a0ab47e3803e82ef3aec74883431ce9024e19884a11d9500fe0648093011a0a1413d8271054e0ac4156803f186e261c9348109016f39346cd804f02ed024e0648093011a0a9c15882ad007e07843938c37029a04a405b90cb0696072413f927f03b50d2e01f80c9055a0a9c61b898702110cc625484b51df102de064808d007e053409482ad054e30dc4c380b704e205f413e82892476042412eceb71d723abc7268ebd0946171c4af41e1819202dc049808d05620ab4001803f186e05347ff8d8b19ca432c09481251eb609bc8df8eb71d0e39340e4817d02ea48ec75c8c691d5e128c3b941c99c9a09c46cd804f24d205de6cd8ebf1d5e05ce2d39296816f032401f82ad054e02dc2bc89871d823a6474382ef1cda05cc0518137029a04a475b8177095e12ac82684291d7505de5518975155a2b444ea834b0f42503411281c8816f00fc21682a7055a261c156877f056202dc5518aad06d60da456989d503c21d8a05bc2ad0efe024c15382b102ee39e478a8e950f2202dc1a1859515521cc47864177855a1dfc15382b102ee39ec74b834304ba1d8c20b8595102909767ad8aa903c21ccc7874177855a1dfc0498a0b016f023412382a705620ab4001803f0ec64e840f08429082e16541988f711ce6108c0be817918c6115c93f88db0519024e1539105056e02341238271055a00fc05b89bd1fb6350c79e80930d36164c0928177080e09747368eb31c9a204c40287fb256e16d4758425d816e0a9c0468247007e350c2c98a7305620ab42758a0a816f0234153824705620ab413f825d220a09c401f80b7029a30dc0948b9d237e433c5ca84eb1eb63a1c75f8e6d1d7a3adc75882430c0a167c34a85c5237a4aa2275c003194a086460b84170cb226820edcb951d0e3afc7368ebd1d6e3ac412186050b3e31da0bbc8671a72148205bc00303a6076c05b8f3300221c6a046c751066e000c3a8817702d624442bd858902fe465487682a7189e02343ec82c4811b0ab43a8816b007e000c0bb869f05620a9c876919502f63e7c2bd85890b1a3e6c4888c4f1736009c09491bf1e6608341ad8c631192198420b842318d2115c04680eb09d523267b38a51243a48ac90882771d263c4473b88c91e251d4601f842d007e41e43a882ad21da05cc15382b10dfe2f3427684ff06ba2f6490992231b363a6475e827912b5282e0648f5a930f2ac41ad47919dfe12bc2558ed108523c323bfce2d20791d460be90ed007e41e437f417385621d443bf817321da31d20b9c2b10af21d443bf80c90d0a107c23893f9242e4514001803f029a3ffc09287ad25862a440be817902e51dfe01f85b1170a3ecc11d475f8f5a1bf23a8c2ad0af20a9c15891950d0a00fc0648423081e46549fc835d232e34f47ad868508ea3aec4738fff0ea115e601f842d819230da1fccd6716310cc607e91448433462419883f881bb1e043c4867e8007028c06e8219082e0ab41538251191e000c2168c8b199a320462e8cc5193616a41a1872f172108663bf80a301ba0ab40018207043215e41538251191e10946458ccd190232d462e8cc509822322231cccd095e32a210cc2ad04320374647800308c633342578ca90b2b07845f544638432028c06e8251054e118c6408c8b18ba23242168cc488c7000c6664219814603741288c8f1416000c15382ad00f61dfc3c3875f072e0e6c6668c81196a317464584c10e620d0c4648b1b130e2c742ca8a7481bb01ec5d68a0b0006104c66683c70f0e1e4410c877f01ba107c21492a51946200465a872d08c52eb63bf8207083e48f2505c7910efe49ac5058b85807e41e2505c7910efe282c11d4003a1da000c1438d7916771bac94e400380064aec57dc17d1889000e876827105620a9c15683991f32002465e8c811762322c62e8cc50b8e013c1a1859f0c0a000c61e8ca3083e4a5c6474003914e22b47e887cd0526000c03a45bda5260a8a0f6c5bd1eb615140f64ab1872e080410681a720811b5e2cd82610dad2a7e021878ba632055c61b47378066341a388c03521c905860b0849a8da339747228dd31f62393a2fdc5fb098612f478145fb9c2612d470a455b9d12382417a8ed2854302042fe41578456055c2fd82a1031a08ac5d642a182ae0a840b787370f150a862fd815705410e0e4d2911f13150a862298159045636fc86f41578ab617ec15081a706fe055c1c1835f0e3a440c84e4157866e) (ReplayFast.packedGroup 6 0x7042cc443f805e0edc1528e45162e01b494a443b843609c42dd920b22923e7c834839f11aa21143eb87e70b4609dc34d83bd1cb24ba43b28cd4877b070c3a8439f84360e6c6ca839f1a4a131c25e83990dde4bc21cfc21b0736365413890ed073212ec0bf92f0873709e41398e5a84eb459c77e421b84e2363c6d482751b2a3e7c6ce839b1b5a43b4692821b097a1bbc6d2421b9b5209c46c782751b2a3e7c10d90fd1b55086e6d48271073636b49168041229200a48768d251f3e36742d190631076211441f8fd10fae22d41cf8cd5054a364c7d8905b1e9a46a494a8c650436087c0e1870d20d6033c3ed439f84e23e7c6ce839f20c50e6e1388da91f3e3674355839b1a4a131c1de80190082452421f8dab20c610ec41f85830d1a1a4434788b51b2e368c173834120b6364c1a88fcf19a910fe6d482711b1e09d46ca8f9f21f910ee6d486ab073634941de8041229209c46c78f9f1b3a131c1db85c720c620ec420883f0152229445a843a877b09c47cf8d9d049216dc6d583bd1afe0a9c1568d93185633521dec2711b1e36a412485b71b563e7c6ce84c7076e171c831883b108220fc45288b5077a02a421dcd93054a335417e8482877b09c412485b71b563e7c6ce906310762104452883f116a0ef46d185830d223f3c6cb8cd5201e0a941a0905b1b250e6e1388d8f1b5209d46ca8f9f1b3a0e6496d839b1b5602348a490631076210441f88a5116a0ef46d181290876160c7e788e319aa456c6d343bd9b5216846c785c70d1e0ef46c982a519aa1cbc359443b84e2363c6d48f9f1b3a00cc1db85a10b8e08fc5818cdb23ea246441d439b82fe43fa1cccdad23e6397a14dc29b004d0c4e13d831304910b6616c825f04290e5e2d3880310250e562cd82a30e3a0b7a0c4c07d03110ba614a8a7284a301ec4ca4215853a0a6c7f5420f884628d2103c07d01022be20e4c77f0391079677985c51dad02be0458603238500262678b36800749a400483970732085464280af04a22f946408003054e0c1c6078c5d05da0ab46458343152502be0578009042a321464781e50c6a2ec20f2c215015e178457d8009042a32141748ccd1f92320418380a3015e323c2d18207041e303c1768119110e32d41ca843b0d364ba40f28be119150e561748ccd1f92320410a8c8505da00241838bba85d3323c0198215190a02bc2d1800905aa0ba464088ad24e2344c421843b079d085605785e1042a00240578c8f0b462ec40278658842b061c28841bd86da260208fc07b08f502be1ca81bd197a31741cd8397251e326c6458c8f001208540018be50066022c21f81b5015e1f443eb8113108e22ec689811f055232046428cc5060e0bac301944f1f9e2ffc2808ccd246a32a221fc215232a322c10a8009190a344c6e58c80842b047c10a8207031a322c607839b072e4a3c64d82a9054e33145f28a1d0dd633321cac1bd072e081c1078395087e118c6458cc50562079431f8f5a88c706f46898009072e0e6465e8c8b1902047c1a18bbd190910fe14781bd0c3e10fc00182b4887f10fc08f8cbc887f08541038a15197908ee03e8081004d06f611d8c0f197a0d94004824b07321ad403d81bd087e320408f8c851af20bb41838bb107622984079896c887f323c1cb839524e23f246548463199a046c2d48ff51082229421f8711248e4f2221fc2fb023e32120dec6b5181e323c1578cc5037a1ae4938843f19511ae66408c0f0d6a06f400482150732047c64282ed060e27346bc90988477000c65e8be51a26320403d8365191e00241cc83950b620abc8ca857b198a35e464282a50476169c5d8830718ba022435c8b3b152a2a6c4b64b3b997a344c6409195190a35e41778b3b19992d162638110823f085410391951af2047a54dc22514c30e641cd839514c22a541c28a9a966f4a0c929474d8e861d342684b1d8ba637ca58cc4db25452c26177923894eb0a9430e49279bde03cc77a4139809e04e42ea48e580f600fa42dd20b0569023603d808c89c701ec4ab4139a11e28c208bc117050e3e7c7684117822e04e21cfc8450fce1f5c3b2411789c60e7c08b84c70b521d42271c287259637ba08bd195022e38621cfd1951c31045e37b82871f3e35e4783811702720e7c0a28dbc873f0bd408c88e51fde21048f78ed0836f138c4934117822e04e63768f14822f0a1c9658117038237ba08bcebf1d2a3c1c6bc8dab1456005400c82871eea0a9401492cb1f3e216c53a81b7064a087c0768cc71da2330c73c8e5d1fea0edc027883b162e045c09c811b03fe3bfc41a900f073e0df45554a75897e3b4472e85a901b5294626385a91ff128c613b8a16943b180c0458fcf230a2e7a505c437086a11c497e44838e5e1694241407380a201ca4d0c40b27bd261e079802b0f9e1f5c038800b2019257e32482bc9283118403d93ef1c8500f6028803c918b01ec28147a98b36329430687608dab02242d386b9076e18140de81b700563efc1fb88cb12821e6441d80ed1fa246a43248673118a07fc08b804d162d1506017910888ef14b423b42c18f5215020afc6d502bd0076160801c835f06bc71d478780be36e204dc12f01350d563c3835492b709b42c985892146099a307c22900f6183a361c2270d850c563c4831492230e5c58441f1825e07c2464c5ad253102fe17d80be90ef)) (q (ReplayFast.packedGroup 6 0x22c44f8c40b1a1d22c62ac86032562211c458915b1f9e34024e6c8e9139a12fc20d8c1a939b106c68d48e98b4a156426384bb185a04a42058d451f7a1cbc8ad8d04894b106c2528033097651746ad44a59a36129468b4491a4d2324447489cd199e15c42d2803328ba131c4f88491182127c62ac840b1f7a35021f0c5590aae0f82248c8e9139a15bc24881290572010c0a644918ab215542a9849116fd27364ca8cb691d349a44ca8ccf0ae216940518425139a347c3e8803328ba357c68f8435002234dc0be8bd111d20f6a4e6cccf09fa15bc3588bb2932b333c260896da4d232422b8c425198d14564718cce8023136c22283e916ee14542b8801091c712ec47144f18aae154c278887d079111b625d846c91c7155c2a988e2923315542a9945690a751644299240915316a48c8903f107a1604454485782fa2f42212c425199e0aa45f381ef18be107464888570982108465b48578b5207bc42b8918926346441ecd00b07b124662068c9c91c74bbc8c8485790ae4902464c4f90f5e43c23e8c4c1098e30ba212c42503dd0f6e2ac855700a20f6a04cc0990fa11a9e27d906723b208dc3d78f7b0d4e4fba45dc667238a3d2c34887e90fee170c92b46258c4a2ab4551836b15a5221e1158e6323a902ce115821300ae03840594711810201f413a4631889a017413a41bd929e06f44b844d582ba08ac13a84d5206118a631886290e211ea62f0800489572e1c3d48e110956386a43cc60b109d213623a93252435200e4b98aab1586342455c47ff92e62ae455592ed15851f7611b85208f532e1c25684c51e01000e00187a88303000c0c040dd80060372249c0030925086600182188fb7000c5c947d1800627c2086c00302190416001810480ff000c03f479780064102270c00309c11156001845483bf000c0ef47938006318a3c2c00325b9040e00181028eff000c837477d800623223b6c0031891185e00186168ea3000c6ac474780061d1a33cc0030cf11c760018c428e23000c5264703800633b237cc00318311bce0018c68862b000c18a46e980062fb2368c00310f11aee0018c128d73000c374431b80060c6a35ac00317851a9e00186a68d3f000c5df40638006018a008c00300211a2e00187fe8cff000c33f460d80061832343c0030f091a06001877c830b000c0c2465980061c0a2f6c0030de5179e001869e8b5f000c345457580061a1a2b0c0030d01157600185ec8a43000c2f3451180063f32273c0030ac1129e001855c825b000c096405980060162241c0031f8910fe00184a68797000c1e543bf80060efa091c00302450b5e00182d6843b000c10e443b88d24efa0f0d0791f3e00540f0439f8a6a088c8b890351f050e66001884d05450b6e93493de835b432c19b86cf0f5e13fc0d686fd19620b6c8e9435785e20bcc70d42b9800605240a581d70ae90a5e001817500b109d6001822b0ed908b614b904883e3000c26d8930811b4e04531400584e2001404681f12576061c01d87d90a4107c604691d1000a00ec138807b03e2068c963839883e309c4002808d007614843c49462811b09c47cf8003011a0abc1568275045a001401d827100f60d5c15c82490b1a07c437f81830bd90d5e1168275000a026e0be86fe811b08b40468271000a09d404d803b00f643049f79403073102360018271000a08b413a803b00f602341cf843b030605f415c85ed06ae40ea21dc22d04ea1bfa1cfc07b045a33cc13a803f0562484c06484230ec64f7c010408d845a484c6798275011a0e7c06484230ec63d6a1cfc08d056a09c4002807b1f124c0a1cdd28f081e0ad21ccc07b08f6264c2d7409b845a026c1588c7504eb09c49178004813709c4002822d013609d41a9d22f0573431c7568e9b1c0a0514742427582fa43b437f409b800a09c4917822d0dfe000c00282710076021402b822d10f218e490b8f8701360d4c15a422d800a09c40c3817b28464aec9e592cf064a01ac13a8c7900f64aec0c38325007601ac1388b55132a29f459080cf0f424494230822d0fb2500a13ad3cb00f631e490b868508c2265453e8b21019e44943cb86f8849f045436c421b84562f22046c271259e0016138821b1f3e41a4002824f1bda0ac415682a700823c4466a8e77245a18141cc872f011a02f4692424f800a086c138839b1b2a3e7c12790fd1e21093e1278cd5043609c47cf9069073e169c8318845108220fc3f387d7114a22d43b28d2521da120c1cc424f800a396c10d82711f3e41a41cf82af1e22418c41f88b5108a1f5c41d8fd10b4e013c11f8cbb197e00bc1db82a51cee412c82d860523523d346328b1706821c3415c824f0f3204547ea87f70d261a341738e92800b086c1388f9f20d20e7c13b85a311aa20ec4228841107e3f443eb88a5116a09d469292db21da39741cc843b2292120c66a82a5087e391436884e7000a353c825905b2352319433380f120523d2a241c72f1f9e118e2c186b2887709c413a808d1a4909d610d82711f3e41a413b843b073209d46e982b1055a397466a872f05fa1aea13ac43b0732086c1388f9f20d20e7c46a88450fae20ec13b846319aa0abc72e81451c9210fc08d827506a2403c3c98e4488c7168c17e81c10fb910ee10d82711f3e41a41cf88d5108a1f5c41d85a304ee16ec90591490876395408d843f19aa) (ReplayFast.packedGroup 6 0x1e3a15fc04f251907760a5827480ff077403f42138f2a17aa0f9cf4724064fea04bc0dd153e43b4109804302fe0c840be80971ffe053401182b503e61bac14641f3841a0afc13785bd212a339204bc17d00f616ec54f817f21da010c0a481f313c624f41098205056a025c30a878722ea1a0414641638caa058c73383b0879f0ebc5b489ff0a6e2d4a1d7d0b319fa2d5a1b8c3eb07d10b0615887ad0d7e202a0fdc4a31d6d07d6911925f1acd07be9608496802300444b6403798fa2a32008c0370562004201bc01103de331c01b840f1822327401a84a50846130c65b409189da063a047d0590a3d01e604780910da100de472801183ea07bc205801109e607ba008c96d03f600dc26184b11ad2357c0088d3700f20b046b7407992da00dc26181fb075e35a201bc1fb00f225b46178c2d095230a40088c1f058200dc619401183ea00440f742c192da168c5f3803307b20f3201bc03700f207ec3758c2c83f701e41b8896c83eb01e44b681f503f60b041b8c4bd096a30ba160cbe705825164423883b160625b2160c1fb09da07d403c896d17ce15542a98d4718460dc40e1853b111a4be20fdc1f500f22f9c4b680370aaa154c0fd8d47184635140e184c30a76223442090e70dd6352a0fdc1f517ce00dca2c8859111a07ec16086eb12da2f9c42985a300f235bc48c8c3285832f9ca2c8847107601e44b682c1075e30cc2d19468875f1bac01b42c183ea25b401b84c305821bac6b742c192da168c93341f189b64b3422681f083f701e44b68be71ad230b4261891883eb0b0429f81f5058207bc2ac855508de2dba0fac1f503f50dc603c896d06e2308a0fdc2c103de15642aa846f0a9628220fac2c103de00dc3b885590aaa07ec0fa876b075e1d642378b7d1f5a2b2a1d7c1ef058215bc03c896d17ce0ebc6119459108e108441d928918690ebe4b68be7038212f468242c18aaa154c5b0855316a601e460882c1075e155c2a9813b237e2b52160c3cf05810ebe1d780370d36150c8818036875f0f4c2ac81ef08e20eba1e9c07b03de11ec4b683c707fe10d431f803719d650bc34c8518879f07bc5f3896d006606d41e9840d079e32721e9c84b07a625b41e385550aa610d41ff8b6087a70f4c2aa85530ab22dec03c81ef08164d2a1e9c5550aa615645bd81a912da0f1c01b8f7f0a8a0f4c28d4371897a351203cc03700f21a6c1b8910287a750bc21a4371806e01e434d909707c20f6c1e9896d078e15642a987170a8610d42d9874b0c5a1c7432b8b48841f1ad40a589e280f30f4c1f0896d078e00dc03c92b50a3210d434c8cea80f30f841e98b590a8a0b041f085430a460f6c1e9813703de00dc355877103f607d43b5855306e2072c3f487ef1042237439c8b1b069e0a3c2a1820f220601e48ad437187c215142a183db0aa626bc55283db07c215142a98543135e0dc456e43e18b9e0f6e01b85590aaa155c1fe83db246a46fc5ba43db806e0f6c34d83e1212d0f6e1e983fd026e14fc5ac8231256a14641ed878109f6419a1fec46f03dd0f8636686a687b700dc35587710ab207ec0fa876b0aae2db45038b7907b62c3a1e9c3d307c23dea1fac2311ffd0f4e1e983ff0b9d0f8620581ee87b70dc43f843cfa8b23fb493a42c18ab215542a989f913fe35244fe42839f0a19fa127c5a3079d00de93482c1199e124403d8037049e2fcc68f84c5007e306a127c03700f612441608ccf09821f4401f8c00806f12441278037005e1e3403d803f0922093c01b802f0f1a07bc2128ccf05060f842b883db108e21b4244840f10f635341fe82a718f50f861278037005e333c2d48ed8850710946678c2f0eba30d2127c49103de0b042128ccf17e6349c1418d1e806f12440f782c1084a333c01b8bf31a4e347c1278283a8aa103c687424f806e2f042488d1f199e12dc2628d651a3500de2488ccf006e13043e8885708d900de1fa807b092200dc127803f185d093e21284911ae207bc01a84a5116d00de1fa8425199e13c401a875d17aa00dc28a8d6c806f109466780350eba093c6bb828318ae00dc2088d3b11620f82208c1ef092215542a98ba3174a01742b98d110821093e01b8ccf006a1d7421288e3126235b469d805d02e2061c0c185e719f6093c01344f187ea01ec21284f1007e30d2278cccf0b525184446919c87eb333c03d849103de0b042128c0718022e9c260853928c21e3444480350f72211c1fa8bf90a062f741f08bfb17ee13c45d18c04916f103c6a3475d8b521d721edc3db1163402c7fa487b999e16a41e78841111a07bc25294611abe351c69b80111ad11e3666785a9058210946038c010ebb1d74a304571898e155c2a992ef23dd129698683f4892307bc160842317cd0b060f78ccf0ae2169424882c1006651741e7885310822234a3084a51a82102c6af44f38ab2154c5a9846f16851296667857109220b0401985a5079e21044469461110220ec3dc84a50f1a102c2ab855309e635a23c6c011081634dc1ed83e117a2231462944a58b4a214c64e42c1a4d2129468784910ae2109466785591162347c3969461111a22dc64a8c6b10f61e3416083ff16e521ee43d83ff0ab2154c5b848b193e212962488ccf0ae2324420d85592562216444694668923333c4ca8491094a11b49348d1e894b12442b88ccf094a23a44e6841b0252))) (q (q (ReplayFast.packedGroup 6 0x3f4401783b719420bac75a82af054a0ab477a8e711bca16547d8858520b646a405280f101da257c16781990f6e203c02681fe817f04dc24c8ec71b42235442287cf0fce1784017811b1d4218b403a800d22a602fc17b8ef71d6a1a7426b910282373b1c46a88450f9e178408d86ef1dde04cc76b888f1ca600142dc413391aa20ec3dc8133110a3bb208dc13711aa20ec43687b90bc200bc77b845b1dae07940289253113604cc776886f0d1e046c12089071ce20a9452a411b823610e443683d71b8a021c1f9848d1dc504ce2f0901b02660c1472980050f89126624c8e0f1d1604641218ec71b42235441f88b51076168c1db8e650b320bc475a82ad1bca13c41578ef5054a39c42c2905b05a2319433380a90c8612262e18488895b484472944999c1e3a2c0a28ec688b7235442287cf005e17844478e53000a4b7a16ac4db025212642878ce91d163bdc75082d51ca621ac4f186e881a7034c1838e52884b168c4548fa116120be43968e8b1d6a4d4c778431f9d421aac2f084c700621bfc63c807b02e2140ca46832880a7014c72942d38d563b1c8e38c67049d094e2588924837f3bdc37b8ec71dda12c408d80bf1d4106e68088ed6825709c40298e5304fe49a4095412f899a46da095cef31b423a2c1768119026e3b1c3a685a3257a05142588eef279a3bdc776869b01a60c140958a4f1dad04ae43584db24fe4a7c22d40d39d160bb408c8ec7257a04dc9e681451dee12c4776869b25d23ad40168ca101a604f47f788412395034e01682ed037e06e40e080d30f96207419740d380ea01dc025804d08d9014e74582ed023209c418380531b4200b402785af0f8e01d2029c2891de63a2c0298ef7168a2492029c5e1064a092c14680531d160c1c176827124763b1c3e28ed7063e2a62029c12b04fa394c1428ea1051209c491d8ec709623bb434d92e91d6a3b1c01a8ef30b463a2c650830702320bb42e3832f1036207c40e87f902261f94455808304a60b4c09e85e900a6034c3248199068606fc212880d057504ae745827d1ca60a2477982851d4204dc095812f24764f32097c2851d4209f47298e8b060e0bb485c8a98825704dc77b8f81022100c614482851d4204dc13e812b1de201ec0188ef70dfe43045e68f8127de31e417d872d09da4fac5688975155a2b3c569843b06ca4452018c0311d4104ae097812a85cf00d48f8412f8d3a16ec144828504fa40941728023025e0b9c881906d0d3a135c42493e685cf01ec36086d10e8613cc33f412b84fa0a2477982851d423bdc2d082fb02ce3bb408d84b3151223343f292691d8e00d40a140319de204dc34e84ad05ee3ad415682af054a37942788ef51ce200c4404834105ce0b8c095948c895b1a7477891030472135c75a8167038a3bb425689d48e5b1cc43968eb5055e3bd23f9c8ff08b91fc68ae91a7049d1fa619f8f788fa325fc4d2478f8c1e03ec4f9478d85f20bdc70d44f38cba13ca3c3d3ef1325035e015859f01ad1dde74c81c51d4d1dc625a8fb089e313c46f2408d8eea1dc44aa808d265a32ac4ec4771a77e1dc44eb821f12ed1dd64b88ab514c632ac5594771a77e299c1c28ada8ed7292c7cf475d844a0e121b8c44d06e109ae13580048cf304c49ab46538ca6500a315d1f71ec918a639086808b5f1fe40898ab723c90c5e0368b1685331bdc081c6290bee17cc52587ad0caa0a6419283170ea21b8c376843f087a219c31591930c323db408185af1f3e4214319d1010b1d18ae19b82998c5217dc31c87ad0caa0a6436782130bd61d7c34c86c0853318a42fb85f3149619548c9877d29020a6462546298f5a1954870862b0c52051c3d686330cf2327a3a7c4fd21251cfe1bb873e8e9b168c6fd4011843e00423a5c07b134d1ce686e92b28c5318a46bd426984d2001238ed31f076611ea37cc4c71d9d1b5652586848d4f3e9c340420184023a0a0b3c49b02ce406a327c23502b63142004c5c5001104e613b81388c5b3bcc13c8da08bcf1d3467245cf8086440c11c814c8b7b01ec71945b38eee264a2b9c26d000915c66bc9121213e00122acc95b000913ae275847a87a71be41e945578cda1a6c9a2441f883e292c965441f819211d4211841f08c2155c15887ad0d061f6463a817f056231d419287ad0d061f642768d5527f2193c40a8c7927be359c51c455798f20ac46aa87ad0d06193c21193f9102a032423a82ad1b163d6c1e78eba8aab1a7488145538df62f343678d1c897317ec70484b91d95152e13d8c0880af015c22f453b822a08ea074c44901d114e611b8ac68a371afc35e865d18991466511851513720db4519451586e626da279c65701d1135e1c0875709e60ab434e86bf0e9e1d1428a85eb0cae1d6426b84348a2b0e0493044d78eb21d3c34e82e71fca135a279c69d07020b9c00c916489e3070c707426b89a209aa26bc023227513167d59428896f031c0c641e9a14e42940f487108023004445d44b580221b52252c0111145125e008918c892300447ea44898022235a236c011231d109600887f283ff00440ff441180221dd21fec01111410fae3a7874505ad0f8670781e51b423b5c929885119b90e268168434847318fc11582390712153406493f710fe4e7c83f82b5086a05240a5822d251d0f6e26b8c9687b308ac0f39005041a1c4485543d38f4a) (ReplayFast.packedGroup 6 0x1a7465c42d3955625cc560914715850b3e31b8c82857f19749e942998e161cd2049c0931df63c0c2518ecc852f09844b9428195ce2c841938aba84c320144c4425f88f6264c00042538532244a0f2c78118b61e1419041c783463e2414b41b9a23e25dc56d875d14cd016602c8a528327100422f41638f4a18ec16b4139a90204ac83641338b12164c36584d8825717d43be411b844a03b204ed215013a087207ed3df131a407a029c3bb00a503b63ce8405195d036e0cc91de81a73024733845c815f03f43694087a6da177a041c0c115a5018619f81a280af017402b404581723cca018c07b0e06007e23d840308bd0046876922f031d00069348000800f1a7426b86c0800300046bc8010800300440008e0f1d8e00d400f9053000e3bdc77985a30b764c5475087f1184a394a008c001003e414c08d8001003e001c77b86ed031d001e35580011c1e001c0238f9f002236840188a2b04f63bcc09c8e528063007c00086ab000e063c008c01f1af2508c37f40078002383c00f8eef097e3b1c01a8007007635e4779824f028a20f474587bb063e0c4c7298005142d001e76385a90002383c00f8eef097e1aac6508da1002247bc0a28ef3107621147458fd10f9e001c729854101b63a8451580411bca00c452a82a5055e39c43b88ef48063007c77780011c1e28a49eb81c1014a3bb475a900f06a20abc1a08e7107463bd2003c01f0002383c0a28e8b04fe41e400a8281031d000602280071dee00046d0801f1dde3b1c8e391ef0022211477987cf232a3a842a08252800f00046d080071dea43b413880311de6460c729804f24b205cc76340318062097a029c02b0b3e02ba018c001003e3bbc1e38011094602fc77640019af23bcc0bd8ea1006243b4138827d1ca6014c763925b114e1fe4030800101060c141838f991d1501860bd8ea1006243b413e8e531af23bcc0298ec724b622b44218007209e3bd2029d259006305ec750801f1af20c9437f400780a635e400f8053232a3a846d086390bba394c1578eb500623bdc17c85b7000e3a2c15492db0bea409482c836123b9001e1398307065e206c40f81130f9a001c8844053803e00c477986ff0b6e0aa473882b11bca4b6c138801f00623bdc1579285262a394c6d085c7005628c416988ad084e1f540e3925c80630abc00f8eef0552496476380311de6014c95d8193002250bc2518eec80a7007c75a8ea1153e3a2c48482eb154241b41ae403185620aa487682af1d6a16dc021919504fe3a8454f8e53063a3a2c18382eb152d007e02980ed010e05fc05f9269003e00c413081328063136c969850f249a0184374401fa4d23b1c0768053017e3bdc0bf8ea1003e00c46d08ed701a609fc72988fb02ce3a2a069d2691d8e00c46d0801f04e23bcc0f2916880a703b4707801f0062034c750812b0936136c76b84cd1b4200b413880530f8e0f843dc827f202e394a069ce0f003e00c414386ef1de63bdc9348ec7098e0042043d269010e007c13880311b423b1c9e680111de609fc25640879de2021c06940bf825202fa069c0ed025249a476381330982034a043c01f14963bc42ee86eb010e3bda069cef7017f1a6c2e74087a32a49bc76380310982021a00fc0ed01a6007c48580ed02c604a406986eb017d058e076849b01a600c484986a300261a0437b926902c5007e2e884db249a0f9c00f90930b1a1a8c57b868081a703b415f84db09363a2c0dc8e0f1de600c46d080bf24d21bbc75088f90c5a034a15fc1b91de600c46d080bf0dde0afc13c8ea0817f383c05f8ef724d23d8215fc1b9006203b42dd83e1099a48fc95141b982fe43b405f8ea10372098677b80431de603b49348ec709820b5477841b9a1da3bdc77980310b42010c0768da11dae45842668d31212d02fe05f81b9210a383a0dcc2611f3e06e2130c0ed006249a40088ef30b62098477b92691d8e03b40a28e8b1216126a130c8f90dee0ec49f441bf8b76482a076c0ed1dee3bb40188da1037e383c02192691d8e12bc0088ef30b62092450d82710959094e50d8e52837f03b41299269037d094e0768ef71dda12cc05f40ed9dda03b4377826104a6383a130d259006243b4375828d01ba2a7c0218ec709523bc42f3826100ce510426f84830b6a096c07382a5024a077c32284311d6909867798ec70b4600c46d0802f1dae43b4138909084bf496476341b98dd604ce018811b80223bca076c6eb017f00c477992690021014e0dc8da08063061c9348ea102fa383c7638d791de600ec0188e8b00a63bdc5a2850d1ca5014e750817d1c1e00c42dd803b04923094029403182fa383c05f8ef7006248ba05fcec702fa383c6bc831f1de5021e7298ea11d8e36840179191108a1f3c2a040119b423b1c2f088d510763f4405f8e0f00860044745812701da3a843168cf91ca6046c77b90ed0b761a747cc931905b20c54854825f07b60d041308e71010e17fc149411b91aa20f43dd8841114a00bc21240ed80863b1c46a85e1005e0c4c7298005057d004605f8e0f00863b1c6d088d5005e03b47508abb0022046c77b401184863b1c46a8841114a21143eb883b0b4600bc1db8ca10d220bcc75a82af1dea4bec3e982ad054a37947388fb10b0a416c30280112529046e8768c3b04e20afc72940ed9b4217843168abb1d8e235467c82431076)) (q (ReplayFast.packedGroup 6 0x4a8c7cb833517f90aae3e787e7028200d4639813d001a09c414582b3022a12c4188831325462c6426680751b6a0aac6d7431380ea36c2188c55505bb08e44e942b38962131c01a8e97056601d46e342b3806a126c26684db00ea373c6e082ab8b4617141c887b91076499a145c289006a1f9c6398141098e04dc1e3828b04fe0a1c3758e970543059c80f428b850e46d20d7ce8f02ce3be2085c4c30281016e37685ad0c7e1b6c37286eb0c1a2e6402d8bef0d320b740859045055617d41c581af173a08ea085c2b314960aac2fa801d04560a840858f8d05150b86721800085bb18fc37286db0c1a2fbc34c86eb0dda016c5cc82c505560b74822838a85bb41641b142c5803a019202dc63f0dca1b6c3068bef0d361bac5cc8d790552417c02d926904fe35e47e38f5b237e17d40328fff1d7207ec1f68ee485874c3c8e882c5058611ec3bd8576840f060c13e902500fa01ec01d85bb24c233d40038555040e0ba484083590506302a12bc2ed060e095c7da832e85ab1d6467a92a685730074085429386fa389213ad3d11b5109be87a89d10c120a4a131c6e30879096e00e8452845b3c1479f41fb9d7207ec757421d88c238cc3298a3c842f1924463420f934a254c29489a28417049c00e814c83d70c4c00a8f7683bf029c1fb416582ca13820eed0a127c1076e13c82770621075e1a88e1e83ab3e9438041d3827638120e8d05921ee14e20dcd17303a244ba0d2c8cf235a0aea0c8c01d1b0105b66e88df1098e37820b5cf130df2385a0a5c01d045612da0a4c2710ab103161188b26818711f48df409f8562107c342407f85fa380a031c3572461016e00e822b0316221c0628fe0803b055c00e8149029608ac03d9085049200fc96d90ed0b1601fc02d806302da1bfa02dc14b003a09242c6858b25b601ec01f8f9f02ae052402d809f03aa069433c82b5054641248e883310869027e00e908500fe43b403d803f045607ac37f8149003a3e7c84292db21da052c124858d00fe41f40ab8e8100b642e404f8365000a08e4118822b00f613b40be86870762278c10b941d19ad027e19486ff0e9e198202dc07f20fa08e40a5801d049216342c5858921da4b6c03d803f210a3e7c0ab81490456460471c821d04ea07540d2867900b60ad4151835b013e076c58083c304f2337a04fc3290c4a3a6203fc23902960074124858d0b16162487692db00f600fc7cf8157029208ac192817f02d6018c04f8e3900fe0efc13a82b5035219e46b991bf0782098c2c7409f803a42140028a3f0456052c0a4815700f600fc00e92db0492162c0b5806302fe43b47cf895c80c7078c0ef82b5127a0e62022d085000900c61cd8434803b0cfc83e801d0062027c0a5814926da08b2018c157003a08ac03185d902664db498c90cb037200c41469221046201f40b4923b008a3ccc0ee87db14b610ca018c22b003a018c09981570bb24c6486581b900f605240a58231051a18e403e816900620772031c01d00c60abc0be828d01862394240823902ae09c49118ddf1d7a3ac46cd8eaf006647a2031c17d003a06440e98c75051a496403141d3846201ec0a4814b0456083a0c8c1d700f600740a4814b0462074c86092210322082c23d82b90181082e7b9825e832300740be819083af007411c815703ae43041059221244613b4118824d80f62cac4ce8b6908762daa107c0310d0d082e157815700f608e40be922311ca13b4118899d2612118497f41d782ae4c64865801d047233940be822b04160a342b081a903ae05b44f08399046207d475d8b6916ca14945ab420b83aa158414641d382ae08ac0b6807b047227841cc803f0569027e0b684fd013d038e0ab9222813f038c04f41b98ac2093413740638192052c11581e303aa1a1c21a80631e39069e01581cc8323030c1464159888a10d2061d1b702ba05240a580672882278c0ee409f8e361a8200ec09f00f605240a589e30462292c4c9801d0001027e00e80c3149605240a583bf04561ba424985110efe08c403d90db04bd00c64f1825e803b030c0a590ef14960524118822b00f611ec06489e3043a31546c3809f003a078c1558434803b030c115807b0292052c1188a4b08f6278c563821d18aa361c04f80c927260efc107877f0dd20564018801d20fa139c11c90ef04e207ac2109223016d030e11c820d04161c440d2814b0456030c16a8a2b1ebd030e118807b041a082c38881d303aa06a40a590ef03ae3aec4d592ff034e06940a480c3086a0ad4223839b04b64122061c231149601ec106820b0e22074c0ea81a90296075c75d89ab25fe11ec0a48fc7034a434c0d3822b0fd216ac85d840d03221bac27e82dd075a13b417086a9018617740dc42d5829606a40d381d503ae292c877814904621bac0bf84ed0bc201ec9098625135224fc16a8e43157e1594448888306ba0d8427e888a86c30dac553896f19a6187c060435d95b22aa4983847d0cc10b560bf86eb0bba409417081c8837317847ae81c91c862afc0dc87748203163416a40db86da036a074c10101d102ce05990f686b700547c5418982b206221a8c78d13690cce934892a864347e40d386a506b50976002825c83db0d940f6431f897640fa18ec5a307dd06ce0d98722862b0d94218430586661b5a077c21f01dd0be63d2851685b3164c13682d58b2e) (ReplayFast.packedGroup 6 0x11e40d187ad1af2055c0a384d303ad051e0a38d7924d2007451388c506a5051e23c822b1af21eb40ab801d245e068c0a381d7a18217b20a3c1d700761202065c227233e409a039c6c508e223dc96688c50c72485c7c386c508c200149fc8c79030605c427684790cc601ac934809f1bfe19fc0a3922f0ca2185415a836500e60dc438885450196123406287d1044a03e47d48833074a1e7456f448d852e089c2b388971f52409c07c80cf14d9121e31c8c7489074fb431c924f28a211c4a1b92c2890307642ae4473810208dc03e870288df010451541e19496078222dc6ed0dd6040c525922f03c1115e01d93fe83d709ec0f544538a8a0f7221dc39d16ce2b0c21d8a0102ae08e49118b6b223e14c45aa443b96ce0dcc88f853316a910c611083690749109e8e8825e8823292c31c9348880301ec4b94309819e104425288110612233a1eec01d2695051e6ee8e9b0066051a1bdc21f044a27b214cc461239d095e2388000835706ac3684131893e04c4368421d85ae137414c4207816613520a3ce9d1d522ee474d41019fae0a32039c7b30715015e02b843907cd015e138803d00e600d402b88e5007a09c40008073006637b46ee8dd31bde378c334887716520c9c561407380e61ee441d88a7209e3b849288f1080e701cc827883d0f76040472d92511ca10406988931d1dbd01ce77093111cb9015e1bd8e0b084e37e2024c69d0d7a38fa01ecec31d9e01ec63c8001009236740a3824b00ae09c419f83dd1d36382401f8de100e645ec01e859d0b42334414b8ec51da61844080830480af00040a38d9d1d9e242c9f7807b040e09e474d8fd7066e1a142d98056840f4fbc03d800112ae38cc04f917a828f4fbc03d800508620156002828d076238ca024cecf1d86171403d890b27de31e4000803b118a393c0028055043a0cfc74d804926da1bfc0438147132610e422b83ff08ba21dc20080cb01660094184801b0ee647340494049867e3a6c0be8e0904ae3a24103849b1da6407c76482fb009101ce6f08d9d22f601ca1eed3ef00f600047678ec31c9e0f7474d84319fae0cfc3428e3287bb171403d88c51b3a286402887c70f9e1ee445783dd0bde10e433183e085cf05f42188e511cb637e42e282e6886305f42128e0b06f6109e7e99310884b00d436c931d1dbe3c4c2e58055040e095c7494405a62a15ec89c405780f6015c1f043f3897613da1f7c951131226740dc899685c301ec17043e780f60f8400042539fae094a1f0c4610f0d0f6e0d1874e87b30e0471043d7864649fa1e3c2f114a10f0e7eb89e687834eec33740ad9eae02b2039c279005601ca1dfc6cd0aad0846090821087772ac41af43b98c0617141dc859f0fee01441dc88470f6e121c76d944e875b219c5d743a39f6e1fb47a5439b823202248d591a887332bd44309050872347fc17d82ef1c050df62a7840b1871044670a8e591e1e0444748437b9c2e494470540318e861c643a2803086e300741ec436d852a321a1b1d25910a907fe0ff880f12bd0d86211800086bb201c2eb85ea86b71bf41acc6cf210d0d5e2e98a4b23010d467d383ca842719f433d87a714961e5410986a702061d446bc83cb0eb6421c20d83b086733e141f543318596432c5784313a366097a188c01d21310aae3b3876f0ce50a6602e810485172b94574427d8a32270a133c7150e262fbc5e64189803a08ac0c4919b01022f22102c7a511b651ca095c7a5067e13f448591bf0472234c5fe869b0d7e04ac32b8dfd1f863ffc0c741dd87024252070c467204d034e00e8fa280bf08dc27d921880b33ffc290814d02520dc202bc26700be034a013d0fd004e18bc31e805700b200146bc867700f6332413e4059804e18bc31e8057113e3e949b687010f5e01ec23d88ff041a081407090f70346016202bca1f03ba0012013c421004e3dec0d74027a1fa18fc523840d084211840a0861f08de11cc0138057143e19dc13ed0f711fd015e37f906d0d5628dc4ab8a45149208948a789bb2266290c2938298804f11cc87e840d1af2068c7c4936d00ae00ec0134141828243f419c8f9e842b49e482c86f283bb302440391b718423fc20eac65711fe40e20d7c07b04bd05863d881d482830abc909413d80f6390a085c5fb09723b32003c7e7028200d4639800709623a3401a87e718e6050425e813d022a001c2638e9706223a3a003c0350fce04f408a81410962042c4148215000e05842aa872709ae0c447a484d306820dea0b0c007042a06bc01a87e7027a04542dd85551f2e09243a1867f0a3600549e99024800f08540d780350fce04f40078141096212f43eb8007037e45dc6fa4007842a1a740d780350fce04f408a939b04fa16ec2aa800702c23e5c7f981dd189909f634e92e9176e05847cb8c09204908563f38141026e0f1c80f80350fce04f400781410fae085409b83c722ee05b210ac2a7055a27020d7c0350fce05042638c73026e0f1c14581af1d2e0aac80f41af835e0a2c01a87e7027a04540a084b118e60a1413e803b042a3a34188c69b0e9d0ace34d9102842b16ec2aa800701ba3e5c2698e61042a2a720d7c7e7028212f401a8c7309620a2c142827d035d0aae142827d02cd0a2e1458271006a1f9c09e8115001a050425884bd098e31cc3e782ab056601d46e442b384e201d46d98dc30aaa)))) (q (q (q (ReplayFast.packedGroup 6 0x231400d81b908160b0a00dd36d054a16ec157906d003a187490080870036166c4d6814c837305ec0be81750fb603a4381409b836601cc91740859af206e40bd9213003a026c876807d1ace02120dccd7902f6484c00e803b013643b403e808502121c6457c81a506bd026e0bd809a836705ec0be8d790dfd02169348eaf00f600fc6ef8033118a393401d808504e20a2498e8ebc80bb01ec22b828524260a2493488c500ba05f400e86ff1ace02fc12e405d918a01ec22b8289050a017401d921304e249a40d68d670192086a0d6ce071d5e00d475e8e4d263a3aba0d2c0430415065e0459275036a180c41d883f108e22d41fd8fd90a0231c20a1c1431fde31020cac0730049057e1ac8b1c82a30edc8459288823b1a4c1fe40ef8c724fe413540cb800211d408e832501960004331807b010231e448a8917164e27b43c786cf21960544077889109fa220c5908b230936057c595864b221e2bf40d98b2482bf084c32882ce823b047419b8080823b31e408e415181961b3c19b80ef09da4d1c590411d80f6032c3c789ed164e000431c8257163e0cdc3d686cf204a03bc12584ed164214cc2b38891206e2b2453b865504ca244c2f58ea70bee084c51740cb866e020436780cb00020e7403988f7148a2b04077832d023903be3d687011af203ba08ec8f713fe04740e98b52823b13f48a2849b11ee2d4c3d6815b00e6047487686fa823b1eb433d821306c61dac340932d03ca2892077c7ad02bd02060ad80808197047448284ed019603bc000411d81960e7400083250472084c36792c30abe13b408493be8197032c0ad811d064a0206040831081970e742b18073028e01ec065873f023a0cb44e9411d8002107c2b188e1023a05420afc7010ebe0d8c0c7415187822382065c0cb1339047629183dd079d03be31c82131af5032e31c84790f5a032c00093ef1fd22e2a065c46100e62924238847516d2032c077832d158903be5af890509de2d5a065cb4d1216057427e8b5728824094576832b01962384035825b2165035611380c506f502ce768872f1da501ce19f86392442190436a84611aaa292c208811d01de1eb467380b3229a2a440a8936d0d5613b406a8073051a00742bc40d588f2198c1e78d6723764efc670930922e603ec4cc80d516922d4c4188835105a20bc09d88750fbe40dc45e84cb204e0aec2c2873c82a70f045b0916d16a5054631c8bde823b03bc52587ad19ce453423c8b8f163e2c9c000841f023a27b40a8852307ba49f20a8c479229a26241138a4b0f5a339c58f8b2b22de225c7d4902700d602cc448885f22fe0fc481b917d051e033c32682bd0496208408e89ed0002107c555914d149618e49fc828d056a4d3419a836506fe2c9457091e115f9047623c8663229a262411380b30c9a033c5958917122a06d4579917123d614d4325808b1122224c44b80a7206e40cc7d4917d204e182c0d28aab1ace065a077c33f0a8d02ce331914d0c722a443d68a4b08f2259453b80ef150e08e44e48ce714f604745418465016614cc53e411d86660b0442640ef8cc60cfc012863914961b142308a9108f225948a68a77044a1e745328375074a20d444c92170f5a1c04276879b08ea2a0a059c0250c722a44470911f064a0dcc1bb854714d1009601282311ef62d540598b6b075214fc0a840b391de009608e8b5516ce009403d8c79165210ec4c980b316d61e9411c8a0125c213b42778b5d02ba2ff4095815f11a642d400d40b3804a2d9c63c8b29204620bc45e88350fde2264418887500f610ec4c9899b16aa1e8c08e853125ae13b42778b5d121646fc1f2847d040e28040a98ac302761ac47ee81cf0e7a132430081de804b2d9c08e8b5500f600940ab801d04722c2c5b5853118f22ca421d836b132642bc27684ef0166080435a8b5c804b31e45b38b55140214cc03d899b044e047459487a3087611844c98153215e0e9427684ef106a2d743f791bf02ba03bc0128ac3064e0cb48f68aeb148e2d8ca46942d1706092c54286411245054e0a98b28823b2b0c08e8a01064a07ec5b3833d0359047619281fb16ce0cf45949023106a1fbc11481b906ca3f5c5aa81b50a664b847f184ef08c22d7403d91bf13262b0c08e813b11d61ff45b181cf1616065433a912d014649a452e41fb83f60cf459441fb846228041928b551ef62b0c08e853f16c506e671281b9140208c45b38ac3064a06b65949023105e22f40d6823116ce2d541ba8bab0e1a055c58541b9958606e41b9837916520e1c5b541b996aa2b0c09d81b51c0e05fc021814d24d204a40fd41ad84722daa047cfd7081a023a0a9cac306e628020a8cb63140214bc385819b16961c9c496892f00f60f840d6899b15d6087c06884871e5e02940538c79165206e407687c122c61abc0a981510f7a400a243c3651c4a3d0205cc0b900f6010401f92f481b303648584053847e014a241c66924c51206019931c878326c459f43538112169c25a8bd2864708941e041d7800a291a0a3ca45146e3464717911e80e7051c525848300e5020603981470102292c0ad83230c621b12039c14700fa0204525822b003a18e4064821b0f92437c90b852325860a944629019121601ca0a3c14708f218e411c87ad03463e2411580c90d160f746bc8ce703ae48ec4f094530869075e6bc8486828f) (ReplayFast.packedGroup 6 0x102c123825f0872231421384fd003601648008523010a01f4138803b06ca0a9402e861d2106043c0b6901f010e117c2ef89e30b360454346807880af0184011807b007e13fc12f88c50062016493480851af205c40c3801b08c2026415792bf00ae10cc2288710813309c40c48d670359020e84d805c80f30b9c7278ec31d8a39fc217405d80f601ac53e8b5516a621941c1403180c20164011803f000e49a46bc8187118a01ec02e82590842102c12387a500622f341028bf1218229d2018d1d100620a0a02ec061048e008c01f800724d201f46bc8183030e231402e82af07021d643a487530372060c0c38823043a041435d84db08aa1aa202ec061048e016401f800724d201f40b881830076231431f85430866027415a90250476186c97e91d1072a0a8c32d901503ba1c6433f810c80b3001c042806100fa35e401d842300b208e415382b1055a2a740ca810927e9016601f8023000e108c93480611af2060c0c388c5056206e4156805c804701cc030400780c201cc6bc803f030e006c934805900f2020c0118ea71e16385404c8f0d055e001c422813f21cd026600d8061004638544628e591af23c2c01f81871d4e020c01d818300fa49a403c90010f92016404282710906000404c81f302ce07c47488119084902662d18deb1c2a439c422883f116a001c1528e7520b60d3463240079c2a0ed475d82f7000d008e041803f00c249a403c80591af2006c46281110046130c05083b5086a025404c853a8143130c15280dd1cee37640e18095001e028206ec4c3076e090406e8ded1ba637bc2d190e70b8e181441d883f0fee22d434686270e4e440a06ec4c3038602247d880a11e21008e088808300f600ec01f818300c201f49348079003640043e480590b7602146bc88c51ba2385c70c8df90b46171c07482a51c02161c346814303e60374360874f025a0fac01184f2828718141e8905b107e0d0445a8c0281d30184138801b24d201e480088c51bf2020c6bc8e170222386424180010b4637441db803b007e060c02c85bb076a10d470380990e6608ec0e681151c02186c0a183d10e6e20ec005825503560ba4074414380f607cc096869b03e213cc2ef90ac8223020c9348079003601646bc82af076a0aa40888dd11c2e38042d180890e6e04fe31f8131a85e07ca088c061003601e415783b5007601f404187c9098627ea050c5a30e6d020e01d806100fa49a403c801b0f923b3400d8e091bc2070c6bc8ecf2002021404182a5055e39bc7688cd110120d340e64083803638246f081c30036382401f81871d363abc17b89d280f349a4030807d1af200fc0c3801b0076231405182ad00f207a411d82a7022a0ac404180a11d9e38247378e4f1da23b348268cd1048218142e381c505ee1ccc4ed88ed200e462454e868d1f0e0b8c4e783431d11028601f807900c2006c0c38059055a07a4158823b022a0a9c2dd92691af223141db80a11c0e385c7008e191bf238543998cd1048218142e3900718ca1a3445c8843022207cc36087a5025638d43b041118792385a050c2ad010600d40508111026207147368ebd1d7e3d3466890e722be20ec41f840f108e22d4759948518c904c601a8ebb1e160bdc0a141118276130c0f98e59127627044c28e9102ee230a050c095098607cc75d89c1130a0bdc0bb89ce812b00d409f8fef1082439c1e88f10810738147538ea91d361ddc26180350f7e439a02cc03f00b2006c93493df030e0ab41588763055a36ec0414087a4f611342c986d1036204c202cc01b24d201849ef88c5007e35e4042803b00f601f43e48059030e33248608bcd02c60b1a02cd3df0306061c03d8437086a026411d84ff04be11241ff876d0856016417c88e6810b00fc03081832401018663c8d79118a001401f8171030e2314a468a27007609242c6922f00f6068c01f818700360b948ff803b049216347cf922f007e006c03d83db203e0ca201fc03f003601ec6bc806114a602149b686ff0b7651e404a825f02224f9c043805d08b9021e03d801b00c2294c042807d1af24db437f85bb014251e401f809504be05a446282c9010e117c0999278810f41b4207840d0806111415a823b010e0b7a0b4c59107da064a088cfa528a2064a04acd7926da1bfc2dd906d14a600ec11b847327de518c0c68fa5012a0a7c1588f54814335e403086ff17fa0acc8df4085a1ae01866bc8060807f31e400d803b118a01ec6bc80610402294c83682ad21ae4db437f807d054a0abc91080850b261a5c024946304561c4426a87e3014249a401f82150371021601d8d7900c21bfc15782a521ae01f4156906d0036294c1008c79118a409403d811104063154042823105aa3dea042d26902ba31e4042876907d104466bc806121ae006c03e8c79031a08dc9348d790dfe0abc86b82a50b76231403d808514be136204dc0250f2211a41938ae8810b4db491086ff0b7641b404380570b364ce423d4061918a001400d807b050a4aec98a942302de018422b858d092a444451f405982223c2a01fd0fb003d006e00d90ed0365006e93481b300f605a40bd801b010a35e4157817d02ea007401f803b0136016421b409ba2b64ba4900906d024a012200dc09b010a35e4157817b02ea231400d81b9a402015a00dc085007606cc152807d013635e40bd817d02ea)) (q (ReplayFast.packedGroup 6 0x1d1438283250dda0cdc0e88b5516a61e7c1d38835105a226441080db13aa05bc8d88acc81b70e7401e80db038b0d9c1b989e481b71e7c75e80db07be19a47a740db8f3e071423480db00aa2bbc29489de81b727948d88b1080ab036c8f08a0c806f00dc7d3868920da118427681d8806f00dc008856309da01540ec4037873a1c5438b86bd0d7e08e42b1833f060a04e4276803683b327ac44e8837112240dc11c87a3277e24140ea832502c60c9c19689dd0a2a50b43678f870a8e271c125943313d104b602b8e31025907564ea84311545061e1f58186806318e401841d3806a0f1a06ac22501a9074631c8794838f007486441b98c721a0a08bcfd7022d06ce27f833703a235e465841b1803e4afa04bc8e5012d068609386c8830f1d1c1e9418389860ef20c0c58d05b104e63c1813882cf09c42b8414f8a4612e20a1c639141504fe192822b003a096c89c846b01a6056c2a685450cb2055c9348632818b08e400382310b7a0c9406480c509da08c400e8a41003611aa062c157046228ec91288f106de1c3461f86b119ee03142b585230a560f7452c40ff859a07f2003c007030e0764118801f04560cfc07f8d790302059c48983c5028503fe0038545000e49a4291801d18f20c9411881b10dda1bdc09f93cb01fd04fe0d886f704b6053c0c383370472055c1b28c79064a08c41e285db0306077409f81e903a61e7416681a1061e0e820d8c231003e4ed4003818703b208ac19b833f18f208c400f89130636148c19281b2830f001c291801d18f20c941188337067e061c230841f219206c40dc8d35036506e63d6801f0d05061e00080070472148c63c832504620f142ed818303ba15141ba813f0e1615ac3588186836700146c640078cc6065419b8007019206cc37784fd0456007421683dd0cb212ac0dc8a3e800f032400380d2818f031c12d41b3803a08ac06481e7036335e437b9060831305540ed4153803a063a098c39306160c340ff40e588d2131445f408fa3da27b2046ccc9003d01ee234905d2851016e02e846916650156012825108d22d4a01ec0fb0c1e27fa01bc2811ed5009e3c88098803f007c31c8fd70c7e00dc96781af0c7a10e415782a925b609247cf9105002a009c00082e11b761bac02a80e518124f4c20a803d1ec604c41e78870804f00dc7eb82af24264b6c158801f0c7e13b42308421004d00de31c8fd7055e00dc170808d00b601ea046c037000249a47eb82af242618e40d782e1048a006c1588271003e07ec03d840721b600f41e1809b1d5236646eb85951bb901ee6dd81a5039100de31c81af055244147eb82af2426007c276861f08c2108420e807b011e02340fd88f9006e19845aa81a514fa2d4c9fb860f2225023631c81af011e112c03d8461055244147eb82af24260ac4317863f003e13b42f086f117de129c0e481890119023e03d8639083a103421081af05523f5c1579213087218bc31f808f17de1774346801b02a6359c190922282a7366c7268eaf1cda3ac47608eb3278a08fc2e585a910f1023e7eb82af24260ac431c81af0c7e2f3486081d5041a3e4c28f83f880f7103421084611fae0abc909824505620aa431e863f003e13b4013878b285e33940fa8ba902a63aea013c3b527ee359c8dd401f803618e431f81af18f23f5c0c790f724d2007400f86ff20da4db40ea807b0842023c013923503f646fc8db407b8c7201ec0d7401f9fae063c00e863921ee18fc0d78c790366016c606801f00f720045c188e707e2105420c8f7d00f5007e7eb81b300b652042f0818f003a18e4934863f0c3e1084047895d16a62d544738ea719a6007a058c65f26e1007e2d586391fae06cc02d85f5181a06c436783e31cc240948a280b100ca43dc0218dd5024e071c00f8f73035d071e1008458836716ac31c8fd7143e004c0d781b3038d06c663c81b08367083452981b321ed0806317935a83f7006c14641ed83da385a0f8c01b15ad07866bc81e083df0ad40f79174837318e46aa891304d1026e04d81b883df005c51541ed9702000203dc07b07dd07a603d898283cb01eca0941df80f60f820eec07b1715015603d805483ab01ec3f941d380f60a2a0e6c07b0625071e03d81d4838b01ec10741bd80f60b4a0dcc07b04c106ce03d81c6803f01ec00f41b180f60a5a046c07b011906b603d84ea835701ec3ff41a380f6200a0c9c07b0379061e03d81ee830701ec5c7417d80f60e0a0bdc07b0f2505de03d92c082eb01ec4aa417180f628420b7c07b178d03ee03d80fa82db01ec3f5416780f615720b1c07b1299050e03d9376827f01ec5a3413580f625d2096c07b12dd045603d8978822301ec4c0410d80f6259a082c07b129103a603d896081bb01ec4b540a180f6258a04ec07b12d1026603d8988810f01ec4ce408580f625ea041c07b12c901f603d899e80f301ec4a9406180f625f202ec07b1315016603d898e80af01ec4a5403f80f6253a01dc07b132100c63d68bc48047420c309401b8062008c003806100fa00fc0b8801b007601ec27f825f048e015c00080590aaa1b0434c869b026a1c441be405980f60184011803f09fe001c02b8001081623142139025006201649348523010a061c00d805d0312153c25081ed010501766bc803f000e49a401184ff00f6018402b800108422f3c0c390c1179a) (ReplayFast.packedGroup 6 0x37a006c007003636ac755800d04e209e41398f1125723972006c0611e0e386400d8dab1d5600b49348ed100aa20ec422883d10da1f3c3dd901100ea3b84006804f0db2397478a86eb1e2223e48db8eff099a122c2c0907a80c3006c04840559da2386401a8ff51e2a1bac7888cd1079901467888ed100a23c542d48a4e80a3014401786eb1e0e404494b87c70f9e15f43dc884524a620e42678e19017e3bfa003cc790f5a001c0dc80070d8a1184039805500c2001202ac00700aa16ec86083250fb213b403986c508c223dc6714055803601cc7cf80070d8a118432a87ad11ee38ac124801500aa03bc1d88a37148a0c9448293591481001e1e2807311ee001c33d800100ca1bb437b8f9f232a01f2003c007013601e46bc8097076101e622d800700f235e4131843f0ea2094c04080790c7207ba04dc0731f3d020609f838a800f35e437b80070ed60ec2003c76b00e617cc37086f70d4e10f42fb868110ce0204392834b02be01e46bc88f7220e050c2a78357000d02062f985f70d02219c37086f70d4e1eb403c80730c72185c30c843521d223dc040854e812f1eb4039810308b60d6a049c0cd01f101f69e5817680f301e4237809e80f3107c362841f0f5a50ec032c65503c101860658d3480ab01cc88b4007800e0c42023d1ef10fa0fca022cf7b0f5e12540b2929a8073000c37f403782f205ea00bc00318390026004833f0012000c3d2820504ce4d8400f4009801213fc00484ed0472000c3d2801f219a2f643b180eb0e320744291926909fa389400b8fff0f0a05fc8658bcd039250e4022827c802f389401e870501fa2d545a9879f0ad2224444e8821106e005c0ea8aac802f38946dd8055064a0e9a008cdad05fa3612004c003011a2f6438c87132902427438a84e9011a16c423785dd03de101481740038f4a1afc004801100061bac04680170ec2086438b85d1077e38d49348092802f000c06d86db067206bc0088f7a800749a435f80170492006c01b803900ca00dc35f80170492006c00886bd0f4a1b7400180470ec213440804047806e004435f8039002e0924004812b1c6a07ca01cc6bf002e092400882390f4a05340928f7b067e007c3b0906d012e1ba201bc6bf002e092400d86bd04721e9426b8745006e3ffc19f81fb2196436432e8f430cfe43da01bc6bf002e0ab43ab824901b6006c00880090d7a00dc1f583390cba0194377936f071100de36e810a802f006c02180170dba1b7c0c740178086011c0088009021600dc1f583390e8a1d5c0208043008e006400b80db003600443778437086a111c01c92a32156147201cc4f9023d00de0468011008e010c00480190d7a1e943b08717093a07ca018ce250211004635e86bf006200dc3a186bf04721e9401c8f850022006c33f86b905ae1b347d2806521ee3ffc0b440118e8600dc01c8f850cfe1ae40084037806e1d0c3aa87590a461e9403085eb0d720f2c71293ef037a0094000809b1e49018635e86bf0cae0f9a01bc6bd0d7e00dc715865703be000401cc549023d00de3ac87430d721eac3a187a50d7e1d640b782390211002635f82390f4a31e401b8abb00f200243ac803900fa05bc289403980121d6401b87a500f20b5c63c867f0d7217ac35e8239026a1b341408ea50342425c7ff8f171e4638a452f8f20801323bc35f80370f4a01e416b8c790cfe023436686cb07961ae42f58abb0d7a08e43b08365001204d409b90971ffe00e403080d9064e1fd2030cb21064e01845788aef13be451c104829916a9002635f803700f21ae433f87a505ae1b2c11c86cd011a1d8426b8ea502fa1af484b8fff00720f2c0d38f391e323cd40908695003636dc0048a5f1e6100e628e83ad007241620d3c23911de2fd20bec03700f21ae433f81358036063a03ec16f038901e609a85231ef61afc35e8657011a00dc3d281350a461d841b28c790cba38ac5aa8a7d0c821e2455d82390d561c9c01e93c716a61e7c0be807d074a085c1c28079106a20b42cf80cf22861f7c81b80f9034e0aea03ec365277e13b42949129223644f441a882d0bc2167c431903709b2077403e917f1f7645f20eec325225220c440b80cf2286070c181417d8d7a1afc7158b5516a604d42918c790cba29f432b82390e4e01746868b2d0fc22bd469983f107aa242c907413598f21af435f865d1c562d5453e86570c8208e4393813503b623bc01e93c716a6447c0be87e10f3e4bac8958dcd165a2bd4699859f22d6180c95488b30c4d076e11c89fa826b1af435f8e2b16aa197453e8657157631e411c8365026a01e447988f513de281411281c50f42119c0ec9207141d076636183de826b0d9463c86bd0d7e19747158b5514fa195c55d823906e6246c289891d00ba2cb42339207026a2d4a0b7c5eb05ae244414e8fa4826b1b0c89540db8d7a1afc018ce2b06a200c201bc743006e036c7bd8ace81b731e401b8aad0472275438c8aa306d21c5c56681350a52451c0e88b54806f1c6463c8239006e0714289403798f208e406d803d006e2084416882511321c5c0e88b5516a6449c02e8d0d20a1036e3a18f7a806f1c5c38c874318f208e401b8f7b02dd00de38b87190e0a08e402a80db006d01562898aff166201548108aaf15c505be5c48b131ac24784198902081b70e7411c87431ef600f438b87410e32))) (q (q (ReplayFast.packedGroup 6 0xa947038fcf0e5e160c30180711c1a003c96a89a10d65016e944883f116a21143eb883b1fa216946a78d03255e497463280f1238900d66bc85e1001e00dc2ad8391055a0a941db85a9022e40048f392891076211441f8fd10fae22d401a8d851c0638042c282430d22353c68192af24ba3194825864301e20e8a01ac2f51b2e31fc1a98e68801f49a4030805b00c636ec01b8ec11fae07ac72f802100163c4c70d8ed3006a120c00085a31be207045e9800f01163bac4d0809480c7018c03a82cb054a0d949348ed300c23c4c2d18e1b004239ec3028ed3006a37c403280891f7e0fdc5e9870d038648247ce906a80eb0a9473d824124d23b4c0308f130b46386c01a8e9705da3ab47eb800b0c0a00846f8806501123efc1fb82d117a61e64332815103861222032ced3006a37c482d813b1011016e9348ed300c23c4c2d18e1b006a001403280371d2e0ab415782ed023237c40058ead251220ec7e8805b1b5a0a940058df1251220ec1db8e7b062e340a032c061000a3c4c9348ed303d636ec75682ad055e09e46f8800b1b5a4a244a2883b054a0adc7e893dc80c317849348ed31996386c2d88d791b5a01849058df100e64a241a98065108a39ec9e587e70fae0a943b28ec080e7002c08b82af1b75019693485b11af201849058df11b5a17847698ccb1c360d4c73d82a50dee36ea030d26904e20a1c13f8dbb1af236b472f804f00c2018e157800a80c336b40b98ed280b707ac4a282a5056e46a473d8055828a39a2023c007023d010600381ae806f48c4031807f1d2d00861568009008e00dc1538041055a016c01080c90a9e4b2402a8f5a804300dc02d842900c20084158800b054e0ab44728e071d5e39f425e80351d721bac75e831d06c1016e01b802111ca49a402d4061806e00844728413082e016e15981f280a33a2474684b11c0500860288037054e0104156802100ab3f1c9164051a4d2001c158800b055a0a9c736860511ca381c0238eaf0b4e00d41e880c9107620fc42388b50c4e1c9c0288ebb11ce140493b8eb3081e0ffc9e3800080a3153c20b850124ee3aca010cb2100a22c1c004855524be0082028c36b06d2076c5ab4037806e011e7bd842327dd00de15682b1008e01443b180eb000e01044728423082e00049e3803703e22002028c04701920ac41538041055a239405180550182108c20b805080ab001c0238b55249203241538041055a23940518a130e962e3410f846900aa039407b894309da3ea4473883301764b2462a8b151f722cd47e382350c9e34640b3818a80ab1d2c06780d114fa44145b9404791ca0b6c47282ad054e032402a80470562002c02084290a9e108c80f80010a1e001c80f93cb213627047ad8fc72426500483c8249030a05ac2c48669189e075a02ac00705620ab406482a711ca1d8c1c381070846426c9e5901f000213b44c289f51ac211a40c98163025901460038b550016000433585230a9e4f1c9648051075600de0038b55145600dc0b64051800e4f1c21c817116aa016c4ac8d751d6623447364047930a407c21484aa806f002c23086691e4e45640f6400d811a003447282b50dd6001c0219079000228ac0d280370392079409e862b11920fd49254037834a1c841dd400d800e17742d88043011a49bc37582a520f226f437886e10bea239421b843327de2e840f1800d0c2e06940d886a90d3d0036021801d006d002e005801b1b55002e005800d00aa3c5493480511e223b448e5883d0f76011c755827924a23b8400588e51bde00ac8f885810c6a397442088a519a20bbc584831f095e3c1c47c8efe80ab014478892691da2011c75586351cba472c41e87bb04f249447708067001623946f7802b23e217042e1857f0bde20ec0898fd10086330c05f8eff0b2a249c0798055054a3afc0308e95024e0a6c98c406185d60844909834515561e8424b4055801616ec4728def008639e4044829120ea0adc1a0927f07ae4c6422280ae808f49a4768800b11ca37bc015804300a23c440238f1521da30ec138931d1cb9011e93480511e223b448e5883d0f76002c5188e5d03d63a54023817f1e0d011e34880511e2249a476891cb1082229442287d710763f44668800b11ca37bc01584bb0d6e1acc1798ebf054a39e4681808924ba03cc07880470a6a09ba028c00b034a001c02a85e1022e3aac2ee8e5d04e6014477085b10ba217f400588e51bde009474a90b9060e02140798a9705de0bac78a83230dca237c5704055a4de002a006c1a51d29002e006800b022e3c42005d26900361784768800d1b56002c08780551d2a07ac72e8005242101569348ed11c32002c0a28f14801749a4668801b1da23864933883b00aa0edc0068dab005a002c13887a900da06fc0f58def124e3a540c1824302323c343db808b08163ba2005d26919a2006c7688e1924ce21143e78dab005a002c3e18e5c801700349348cd100363b4470c9267108a1f5c3e7883b1fa236ac016827b188e37bc808807503063b840058f0d0a962e7c15b8ebf054a1bbc3ac8e79220a06dc409850b1dd101569348ed1001a386402a81eb04f63a540308def037e0ab478a81d31d7d018600d8dab24d233447688e1924ce21143eb8061011239e415280ad03823afa030ce19003636ac01680aa80ab49a4668801b0bc23b446d58e5d000a) (ReplayFast.packedGroup 6 0x15e0ac804680a73eb4018c03100a602545554053880200940318053044a0e7401888ef00ae01a44838ab90c8e034411889d31ace45cc88d855100ca20d405380a50fbe20ac43180e12262110c80887c7108e0ee42978d0a80d300c4477807680a7014c195803103662a5a029c05300ae009403e840100621e844a388311572206446c806b04ee01140d98abd240a2a5a02bc3a90061014e01883a9073a01a2018cabb158200c463c8aab010e018c470911f064a0d9400d81908063024463c8aab1582021c0128057228e0d9402989c5003e00c2029c053010f2b04298809105ba012a029c0250122018c5608053155608a4470911f0802512c44890370c9237347b7879f1a7e21948b59057119e00ac40483470692021c1978fb5246d014e0488053045e015a029c0250c922b043cf8063044e4144432916b11224bac03590370bc2233c125822f00a626ca048cac10a66024463c8ac104460094031944b036a2aac88f873f06ca00240ba890f121a1b0c5a740919582088c01280630a66512c44e8837012e02ac63c8aab012245cc08a409195562b040128533036a007c8a383650063024401840ab870e00241b28ac10446009403185332896227441b91231555025e5608223004a018c299944b113a20dc04b838700122aac1b29122812f29a40128ac101d2453c04b409380da024a048c2950121027e300870b0e1e401a04dc47f03ed025e63c8aaa812b08f43da92c48123008415a4089827624e2043c649019e0e4c0988308810b00147548e4b0902377203fce3f15f20e2a02fc01d089d014e19d828c804f36740138e4f0816014c762404589fe0574022805e80ef012c5b48077165601fc0d98aed064e2b1203fc04b16d221a403b8b2b010e00944a38833118220d4415804b16d208c4501807f25da2d6c1558b4d150e35249e78b6507e22d5c0cd852d0a1101fe2f0807f00ee2cac0258b690462280c043802503661de41d48aed16be2d340aa844080ff01dc5958087004a0c944a388350fde012c5b4823114063dec562853f16ae24a45b24077867a012c1d98b6880eb4414020404b8ac6012c1e78076809708bc02584fd16be2d5c043802508d2089c0ab8b0d18b22d940d484ed267e227441b8563165601d48118365064a468c0e380b90a46028c0358c308097021c0128469009601fc63c8b2b01c6447a03fc04b00ef31e403b404b8ac60f3c025852302960ae2025c07f00d6012c57680250f3e021c2348325067a0ebc5958ac502ae408c8928b0d244603fa03fc07f010a031c1d7408580fe148c2b180d3079d01fe043802508d201fc192833d255901fe043802508d21e7c0a9818f140604dc03b82931c4a2c341b28cb280ef00943cf808708d2089c2b1893512662cac88f83651eb601e40ec8a868097158c043802508d2056c19b807f00962cac1e78d67223d012e19b8484805f148c0a7804b12b9009e0028027051a01dc0008021005e19a4005801f055e050427192ff146e18fc545926c805f37b43fd84e2804f00047eb800b004e00bc040d2691d9d00be7eb800b000200bc8278845004a19a413a8021130e37b2017c033005e00846bf407f845600740c640278cd20092003c007004d0096003802480fb001c0f24079800e073203bc007148d01d6003824c80e7001c0d64071800e1c72034c0070355019600381a280c7001c4a04061800e177202dc0070b790166003893e80ab001c02c404f800e2d02026c12300d1012e19f90ec806b02fc833402d9bd237b46bf804b005a013c3e7884511aa00d2025c4bd006b49a46f0402d806a379c6bf8ded00aa49a434d85bb1bd235fc5f18de10b4600b46ee8c3b04f607ac00a8319057e376c08c8e6505e2377c1f59102805b00b4127883d0f76210444088450f9e168c13c85f109ee175403b8bcb0f3e088c025804d08d211b40dd894280ab37a46f6802d1be243546ed81eb1bba49a417d82791152378201ad2691bc20edc6f68de9026e4004127883b1082229441e87bb006a37c444088450f9e1ee402a8ddd24b6374c83b84f5025e378a02ac47d1bd237b495d8d7f110a378c027827b1fbd013e00285b91ba500d66f4868f24e64aac97d8ddb1bba0234005853d03d6374a014c669001500460058365001e36ec01b85a50e5e0bf40f58dd1005237e470b80350036004402780b501ae000402a8627117210243ea91fa80ab180c2048e0c806b003c17e83651b7600a470b803703d637e42e38005200200d2027c00b001e00dc1da801105fa07ac6e88df9016a00a470b85c701ae0004002841b006b47c47044029850e3e7c014402380aa3802009c5e11af200d4165804f1b760ab4152801304fe0a840399001001e187c030838f00460bec00cce091b0a374402d8e008027001c01a907900321774009902505c9008e6cc8e051d36377473584b50045018683982fb1c12374482d8e00809f00d42d88fd714560a1c00c804f10b60d5400382870b9a10fa027c007001e00a417e803503d6045c1528eaf1c9a426c1db8ff5107621140278b55001e1ab408b87290e5608fc17e846f1bbe35e46cd8c890b4a178431086430fee17244c38490809f003c7fa8841114a169423180bc8053003c08b85a5145600a401a81eb08de0b2c6bc8e091b0a37446fc9289009e2114420883f0f9e229445a805b1c02)) (q (ReplayFast.packedGroup 6 0x15548818ffb004d002619f8025003600c4046800b001a0084008804d0012000400c82471b762f348608053054a1ec4636933900e1016e87b87dc80b3184c02c840b172d01660058e9b1cd60e5c74f404f9a5e013c8624057803638fc720807e803300841929269001e36ec80082fb05de0a9400c40559b0a38245278e0a80a73a6c702800b1d5a36ec84182a500a639ac3938a56809b008400d8cbb1d7a0a94026404f8042013a029c02124d236ec027c2a50c2628b4839404d9d9e37b470b8da906a639da023c2b7008d005e039801680970adc68e40478f62154a01fc05b19c500ce02d814680271bb49349195002600c2015c8ef1489005e00b8c7914ed005e0158563003e011c1ce8083006627248a7804b00060f6408491470a52005c5404033805608e40ab804e805701341ce8033019200ac02a8053007e288419f815700be0dc453e8a8f006226a429186b1023501361188033939229f454180470056089402980311396449c41988c1105e22f441a88630fde01543d0813b0d623f7429b80330e7a1c2438381cf0396188c05281f910d21dbc155890112062a048bc804c805700c404e8055073a014c01587af008e1e8411884ff22ae29f4082853f02761ac411089370219015603b805391de2a0a027c0770106011c5388a7d0a62013c1b59146809f29f42989051112622f4538870d18f200c45378baa809b352453d4047807e0654510403f84e231e40418025007e001c5108a8311de2a1c023806b046227248b98377106220649f783a9008a06cc230941f14fe29ac88d86c70311011e01f8a8311de2a1c0038225004a011c4e49173106a1f7c07083a914f5011e01f8231150500fe0128007144229f4023803f1fc611a40414047800e29f44e48239008e408c41a8083150e22642989050808f001c510803f865a00c201ecea5001a381201dd269002500ce8b9883510561fbc1bb85370e1603b472b84b30e3d00ae06e83750141009e0588574801b13fc020800d003e23949348437086a112400e81790f2d003600680270ade00cc046800b00560002019c0270ade00ec0004027804e0004019803b80120092019c01f004e0004006800b005702044728ded003636a42d384e4804f106c472801b003e002c00680271d9e37b42d3803d0066102c77340278836239400d801f00163344020840b0872009c1db803d10761ee4015803b008d00ae0208043089a00740bc8520804f010421c801f19a20694472801b001600347628d9d1bc23a2401f92b11f7a00ac42e88590e4e1f5c4399275036a153c28080271d922e8405f80b31d5d009e00d86950242009c097848e808f367c9598ed4807f3b146ce8de11d86180c0458738807b4a244658d7e8077007c0058603034a239400d883b107e1ee445a8fd90e4e00cc6bf8ddb1bc6090c2e292550fee133434686910d2a440c84b8df6806721143eb8033032d0036006803b00821bac37b80430b62069400e8031210a3ebc0e486a918f21b840c3862907150036046926f00360184006804311ca13fc0208057086a11242018179009900ee2b7800c8013023401440079642019404c803b000e0024012852509de41444488883007a01dc4f68b2301864eda01ec065013200ec00480250a4a4144448888309de055c01e930715f900f623e91bf164500260128009007a017c598403d80122c94934801d007613b42a2810a80130194003804b00ca02642348227000e016401d8a3700122254449916b102e40cc5908531044e2c944f68a77007a3d6c57e870d1e9612fc879403da08e0db41b282cb00621ac409d8300801311a482891710a6227ba003c06500a6002411c803d007e0e0401881110332001c02a879f00120d94044805c807b014c023823900ca014c280803d1a1a2c84018800906ca009482888932066023a01dc053000e014c01d8009047200f4032804f13da14a42b38365112640cc01891ed1641013e01d8053008f007c00b8b2480770264037806500b2014c023803d00da32642b4889110be28dc034804f1242247c4fb803b167a2cd40318b39237e242c9ce83d5219634cc40391d1165d018e44b8fa901262304448888308ee141404d82ab0e1e181c2f285e300c6213a034c06d164a011c4f6870b00ca01640298047007a01b464c8569112622f4034406f80a6001a023c053000e06d4036806500b228dc04c8025122a245c06a804b24fa2c94a14870b1122225c8b588211f5229dc0498001008e197c073807900de01d489f828f15fa488c1a7407981320094a1488911106035407281f921f211f40ab91bf15fa2c8462c8b2280df07e40cf819d00f601bc973406d80ca014c51b807d0132017c1138059000e00942b6916b14ee224c81988911042012c48b891500da01bc4f6808700f22bf2043c5350e763d2c413920907360e7a01dc059009e00ec53c942908d226fa03ec07d13da014c003808700ca0164113856d112e3ea407a80a308a5021e03e803f00bf06a4064854500bd01f604c8053000e014c07d806500b215b444b8fa901f207e459081b500b200c46b3808880d32c847ee803080cb014c593406388fe149482888971f52024c460889111061e7c8139199073219c4037808b013e11dc283819d25cd014e0128b211ef623bc03b8799046227b404c80d50a7e2c94385819b00a5) (q (ReplayFast.packedGroup 4 0x3ffc092812927520fb41368315045a001402b84e3228e00aa007c001003a003400490850dfe0cdc2bd8589147e3ffc2b9400180123e7c00093cb147e00240188f9f00024f2c046800b0032004c0108011009a40040078025000a178c0f5855b23ce00dc1db9289006a0a9441d86ad0152008a000c009004a00c4046800b1f3e00640098021002201340148001064a13b437a833d066e13fc27e8027007e03f49ef800506ba012c00b402789da13fc51c401980620024046800b007636ec93486ff0036008415284ed003240046a9803d1d36420c0428053008e0162004c271001249a4018808d004e003401c86ed0006006c13f813923a631e400e9059160a012405b4039804e00340218031001217e42fa801b232a3034a4081a5039231e400e805b20b243dc0a68fff008238fc09493a902d21a7a01acfbf0b0647d2013c0310012009c00d8013031d009e375803a80130cfc12282470062006c00481fb007241b437f936d004e00d405f866d026615544f0910302c215d43d78041219608cc1629059160a3ffc1e7837d00923aea01ac0090269009e37f801b236e1b3401a818e801349a4018808d0016006c006802504e20024377800303f601dc311802718f201542aa910321961a6c02782ed00a20a02013c6e700061bbc8db80672882) (ReplayFast.packedGroup 3 0x4800121da000400186ed0dd604d2001c0250002000c03b87990d56002400d80210b76001463c8031031e44e4003808d00163e7c1248325066e0e341ba86230c42005402692e30cca20c4416881706060bfc0168243001a003c0a485e3054a0544757400f866e31e40008003001223f4062928b006616fc2e285c7008a09b41f68e50801b1c1c08e4005800216ec00180090dde49a463c84ff0aaa007c86580310492440c00a869b0302013c0028cd880030024012800100860034842857b1f3e1bfc84e85890b1a0cf419b801d000e3e6c007802f029a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29776 : (runProg 6 (evenMask 217) (s29776,get4 s29776 0) p29776).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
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
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4331 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 23] [30] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6349 := (m.poolC false [23, 24] [30] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6357 := (m.poolC false [23, 29] [30] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6381 := (m.poolC false [23, 43] [30] 0 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6397 := (m.poolC false [23, 57] [30] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h76 h82 h86 h88 h90 h100 h102 h106 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s29776 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3506,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z742 79),(R (R Z5154 u36 36) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u102 Z1900 102),Z6087,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u49 Z2705 49),(R (R Z7068 u24 24) u88 88),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u76 Z181 76),Z3729,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1005,(R (R Z5468 u36 36) u100 100),Z1005,Z1005⟩,⟨Z2089,(R (R Z6350 u24 24) u88 88),Z2089,Z2089⟩,⟨Z2906,Z7456,Z2906,Z2906⟩⟩,⟨⟨Z386,(R (R Z4329 u36 36) u100 100),Z386,Z386⟩,⟨(R Z1313 u18 18),Z5659,(R Z1313 u18 18),(R Z1313 u18 18)⟩,⟨Z2295,Z6495,Z2295,Z2295⟩,⟨(R u124 Z3122 124),(R (R Z7556 u24 24) u88 88),(R u124 Z3122 124),(R u124 Z3122 124)⟩⟩,⟨⟨(R u76 Z608 76),Z4838,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R u86 Z1535 86),Z5836,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2515 49),Z6719,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3253 127),Z7850,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3589,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u15 Z761 15),(R (R Z5212 u36 36) u100 100),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z1964 102),Z6136,(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨Z2755,Z7107,Z2755,Z2755⟩⟩,⟨⟨Z244,Z3767,Z244,Z244⟩,⟨Z1063,(R (R (R Z5522 u36 36) u90 90) u100 100),Z1063,Z1063⟩,⟨Z2137,(R (R Z6373 u24 24) u88 88),Z2137,Z2137⟩,⟨(R u113 Z2953 113),(R (R Z7505 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z426 1),Z4551,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1390,(R (R (R Z5710 u36 36) u100 100) u106 106),Z1390,Z1390⟩,⟨Z2347,Z6556,Z2347,Z2347⟩,⟨(R u127 Z3165 127),Z7634,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4882,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1628 u24 24),Z5902,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2543 49),(R (R Z6799 u24 24) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,(R u63 Z3273 63)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3637,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5271 u36 36) u100 100),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2001,Z6244,Z2001,Z2001⟩,⟨Z2806,Z7169,Z2806,Z2806⟩⟩,⟨⟨(R u102 Z288 102),Z3829,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1168,(R (R (R Z5547 u36 36) u90 90) u100 100),Z1168,Z1168⟩,⟨Z2153,(R (R Z6392 u24 24) u88 88),Z2153,Z2153⟩,⟨(R (R Z3016 u90 90) u106 106),(R (R Z7521 u24 24) u88 88),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R Z482 u12 12),Z4680,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1447,Z5751,Z1447,Z1447⟩,⟨Z2377,Z6607,Z2377,Z2377⟩,⟨Z3208,Z7693,Z3208,Z3208⟩⟩,⟨⟨Z688,Z5068,Z688,Z688⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5991,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2595 49),Z6855,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3684,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z952,(R Z5418 u90 90),Z952,Z952⟩,⟨Z2030,(R (R Z6296 u24 24) u88 88),Z2030,Z2030⟩,⟨Z2855,Z7356,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z341 79),Z3880,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R Z5598 u36 36) u100 100),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2229,Z6432,Z2229,Z2229⟩,⟨(R u124 Z3105 124),(R (R Z7537 u24 24) u88 88),(R u124 Z3105 124),(R u124 Z3105 124)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4799 u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1497,(R (R Z5779 u36 36) u100 100),Z1497,Z1497⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6660,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3227,Z7762,Z3227,Z3227⟩⟩,⟨⟨Z715,Z5127,Z715,Z715⟩,⟨Z1791,Z6042,Z1791,Z1791⟩,⟨Z2647,(R (R Z6949 u24 24) u88 88),Z2647,Z2647⟩,Z3399⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3524,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u79 Z746 79),Z5167,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 Z1951 102),Z6098,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u49 Z2718 49),(R (R Z7085 u24 24) u88 88),(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3742,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u82 Z1012 82),(R Z5481 u106 106),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z2104,(R (R Z6357 u24 24) u88 88),Z2104,Z2104⟩,⟨(R Z2910 u88 88),(R (R Z7491 u24 24) u88 88),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R Z400 u88 88),(R (R (R Z4384 u36 36) u90 90) u100 100),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1349,(R (R Z5668 u36 36) u100 100),Z1349,Z1349⟩,⟨Z2319,Z6527,Z2319,Z2319⟩,⟨(R u63 Z3126 63),(R (R Z7560 u24 24) u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u76 Z612 76),(R (R Z4849 u36 36) u100 100),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R u86 Z1546 86),(R Z5843 u106 106),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2525 113),Z6742,(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u127 Z3257 127)⟩⟩,⟨⟨⟨Z35,Z3604,Z35,Z35⟩,⟨(R u15 Z768 15),(R (R Z5228 u90 90) u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u102 Z1968 102),Z6147,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2781,Z7118,Z2781,Z2781⟩⟩,⟨⟨(R Z269 u38 38),Z3794,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u86 (R u82 Z1109 82) 86),(R Z5531 u90 90),(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨Z2141,(R (R Z6378 u24 24) u88 88),Z2141,Z2141⟩,⟨Z2961,(R (R Z7509 u24 24) u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4572 u36 36) u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1396,(R (R Z5714 u36 36) u100 100),Z1396,Z1396⟩,⟨Z2352,Z6564,Z2352,Z2352⟩,⟨Z3182,Z7642,Z3182,Z3182⟩⟩,⟨⟨(R u79 Z648 79),Z4890,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1645,Z5956,Z1645,Z1645⟩,⟨(R u49 Z2549 49),(R (R Z6803 u24 24) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,(R u127 Z3293 127)⟩⟩,⟨⟨⟨Z88,Z3644,Z88,Z88⟩,⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R Z5276 u36 36) u100 100),(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨Z2007,Z6260,Z2007,Z2007⟩,⟨(R u63 Z2815 63),(R (R Z7307 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z3842,(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨(R Z1180 u88 88),(R Z5560 u90 90),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2161,(R (R Z6396 u24 24) u88 88),Z2161,Z2161⟩,⟨(R u127 (R u124 Z3045 124) 127),(R (R Z7525 u24 24) u88 88),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R u76 Z486 76),Z4753,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1456,(R (R Z5764 u36 36) u100 100),Z1456,Z1456⟩,⟨(R u102 Z2388 102),Z6616,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3213,Z7719,Z3213,Z3213⟩⟩,⟨⟨Z692,(R (R Z5092 u36 36) u100 100),Z692,Z692⟩,⟨(R (R Z1733 u36 36) u38 38),Z5999,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u49 Z2609 49),Z6877,(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3352⟩⟩,⟨⟨⟨Z139,Z3690,Z139,Z139⟩,⟨(R Z965 u81 81),(R Z5430 u90 90),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2050,Z6310,Z2050,Z2050⟩,⟨Z2871,(R (R Z7398 u24 24) u88 88),Z2871,Z2871⟩⟩,⟨⟨Z349,(R (R Z3934 u36 36) u100 100),Z349,Z349⟩,⟨(R Z1287 u81 81),(R (R Z5613 u36 36) u100 100),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2240,Z6448,Z2240,Z2240⟩,⟨(R u124 Z3110 124),(R (R Z7544 u24 24) u88 88),(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨(R u76 Z593 76),Z4809,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1503,(R (R Z5785 u36 36) u100 100),Z1503,Z1503⟩,⟨Z2477,Z6675,Z2477,Z2477⟩,⟨(R u63 Z3234 63),Z7767,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z720,Z5135,Z720,Z720⟩,⟨(R Z1813 u100 100),(R (R Z6048 u24 24) u88 88),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2669 u60 60),(R (R Z6954 u24 24) u88 88),(R Z2669 u60 60),(R Z2669 u60 60)⟩,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3543,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u79 Z750 79),(R Z5175 u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 Z1956 102),(R (R Z6115 u24 24) u88 88),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u113 Z2732 113),(R (R Z7089 u24 24) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3758,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1046 u22 22),Z5502,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2121,(R (R Z6363 u24 24) u88 88),Z2121,Z2121⟩,⟨(R u49 Z2921 49),(R (R Z7497 u24 24) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z404 u88 88),(R (R Z4432 u36 36) u100 100),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1366,(R Z5688 u106 106),Z1366,Z1366⟩,⟨Z2329,Z6540,Z2329,Z2329⟩,⟨(R u63 Z3140 63),(R (R Z7564 u24 24) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u76 Z616 76),Z4858,(R u76 Z616 76),(R u76 Z616 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5856,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2530 113),Z6777,(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u127 Z3261 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3616,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u79 Z788 79),Z5243,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u102 Z1972 102),Z6156,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨Z2790,Z7132,Z2790,Z2790⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3810,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R u86 (R u82 Z1121 82) 86),(R Z5537 u90 90),(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨Z2145,(R (R Z6383 u24 24) u88 88),Z2145,Z2145⟩,⟨Z2984,(R (R Z7513 u24 24) u88 88),Z2984,Z2984⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4580 u36 36) u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u76 Z1426 76),(R Z5733 u106 106),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2360,Z6576,Z2360,Z2360⟩,⟨Z3196,Z7656,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z659 79),Z4902,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1656 u88 88),(R (R Z5974 u24 24) u88 88),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6812,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3651,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z935,(R Z5294 u106 106),Z935,Z935⟩,⟨Z2016,Z6276,Z2016,Z2016⟩,⟨(R u127 Z2837 127),(R (R Z7311 u24 24) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3861,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1242,(R (R Z5569 u90 90) u106 106),Z1242,Z1242⟩,⟨Z2203,(R (R Z6400 u24 24) u88 88),Z2203,Z2203⟩,⟨(R u127 Z3056 127),(R (R Z7529 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4758 u36 36) u100 100),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1478,(R (R (R Z5769 u36 36) u100 100) u106 106),Z1478,Z1478⟩,⟨Z2401,Z6628,Z2401,Z2401⟩,⟨Z3218,Z7729,Z3218,Z3218⟩⟩,⟨⟨Z697,(R Z5104 u90 90),Z697,Z697⟩,⟨(R Z1737 u38 38),Z6015,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2623 113),(R (R Z6887 u24 24) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3372⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3701,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z970,(R (R Z5444 u36 36) u100 100),Z970,Z970⟩,⟨(R u102 Z2059 102),Z6320,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R Z2883 u24 24),(R (R Z7404 u24 24) u88 88),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨Z364,Z4160,Z364,Z364⟩,⟨Z1294,(R Z5634 u106 106),Z1294,Z1294⟩,⟨(R (R Z2263 u36 36) u60 60),Z6460,(R (R Z2263 u36 36) u60 60),(R (R Z2263 u36 36) u60 60)⟩,⟨(R u124 Z3114 124),(R (R Z7548 u24 24) u88 88),(R u124 Z3114 124),(R u124 Z3114 124)⟩⟩,⟨⟨(R u76 Z600 76),(R Z4815 u90 90),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z1510,(R Z5819 u106 106),Z1510,Z1510⟩,⟨Z2498,Z6695,Z2498,Z2498⟩,⟨(R u63 Z3239 63),Z7836,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z726 15),Z5143,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1871,Z6062,Z1871,Z1871⟩,⟨(R (R Z2673 u36 36) u60 60),(R (R Z6958 u24 24) u88 88),(R (R Z2673 u36 36) u60 60),(R (R Z2673 u36 36) u60 60)⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3575,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z754 79),Z5186,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u102 Z1960 102),Z6128,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u113 Z2744 113),(R (R Z7093 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3762,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u86 Z1053 86),(R (R Z5514 u90 90) u106 106),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R Z2131 u106 106),(R (R Z6368 u24 24) u88 88),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2943 113),(R (R Z7501 u24 24) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4516 u36 36) u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1376,Z5698,Z1376,Z1376⟩,⟨Z2342,Z6548,Z2342,Z2342⟩,⟨(R u127 Z3154 127),Z7574,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4864 u36 36) u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5865,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2537 113),(R (R Z6794 u24 24) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,(R u63 Z3266 63)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3620,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u79 Z792 79),(R Z5261 u106 106),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1977,Z6168,Z1977,Z1977⟩,⟨(R u102 (R u86 Z2795 86) 102),Z7158,(R u102 (R u86 Z2795 86) 102),(R u102 (R u86 Z2795 86) 102)⟩⟩,⟨⟨(R u102 Z282 102),Z3816,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1142,(R (R (R Z5543 u36 36) u90 90) u100 100),Z1142,Z1142⟩,⟨Z2149,(R (R Z6388 u24 24) u88 88),Z2149,Z2149⟩,⟨Z2990,(R (R Z7517 u24 24) u88 88),Z2990,Z2990⟩⟩,⟨⟨Z465,(R Z4624 u106 106),Z465,Z465⟩,⟨(R u76 Z1437 76),Z5742,(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R Z2369 u38 38),Z6588,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3200,Z7682,Z3200,Z3200⟩⟩,⟨⟨Z677,Z5062,Z677,Z677⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5984,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2575 113),Z6842,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3666,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z948,Z5303,Z948,Z948⟩,⟨Z2025,Z6288,Z2025,Z2025⟩,⟨(R u127 Z2847 127),(R (R Z7316 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3874,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1273,(R Z5580 u90 90),Z1273,Z1273⟩,⟨Z2212,Z6412,Z2212,Z2212⟩,⟨(R u127 Z3063 127),(R (R Z7533 u24 24) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4776,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1491,(R (R Z5774 u36 36) u100 100),Z1491,Z1491⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6652,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3222,Z7757,Z3222,Z3222⟩⟩,⟨⟨Z707,(R Z5112 u90 90),Z707,Z707⟩,⟨(R Z1786 u36 36),Z6028,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2634 113),(R (R Z6932 u24 24) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3392⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z3719,(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨Z990,Z5463,Z990,Z990⟩,⟨(R u102 Z2072 102),Z6338,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z2888,(R (R Z7409 u24 24) u88 88),Z2888,Z2888⟩⟩,⟨⟨(R Z378 u24 24),Z4176,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1301,Z5646,Z1301,Z1301⟩,⟨(R u124 Z2274 124),Z6482,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z3118 124),(R (R Z7552 u24 24) u88 88),(R u124 Z3118 124),(R u124 Z3118 124)⟩⟩,⟨⟨(R u76 Z604 76),(R Z4825 u90 90),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1519,Z5827,Z1519,Z1519⟩,⟨Z2504,Z6710,Z2504,Z2504⟩,⟨(R u127 Z3249 127),Z7842,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5149 u36 36) u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1894 u38 38),Z6071,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u124 Z2688 124),(R (R Z7054 u24 24) u88 88),(R u124 Z2688 124),(R u124 Z2688 124)⟩,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3517,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z743 79),(R (R Z5156 u36 36) u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1901 102),Z6090,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u49 Z2706 49),(R (R Z7082 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u76 Z184 76),Z3733,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1006,(R (R Z5469 u36 36) u100 100),Z1006,Z1006⟩,⟨Z2090,(R (R Z6352 u24 24) u88 88),Z2090,Z2090⟩,⟨(R Z2907 u88 88),Z7480,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z390,(R (R Z4331 u36 36) u100 100),Z390,Z390⟩,⟨(R Z1314 u18 18),Z5660,(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2300,Z6496,Z2300,Z2300⟩,⟨(R u124 Z3123 124),(R (R Z7557 u24 24) u88 88),(R u124 Z3123 124),(R u124 Z3123 124)⟩⟩,⟨⟨(R u76 Z609 76),(R (R Z4839 u36 36) u100 100),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1536,(R Z5838 u106 106),Z1536,Z1536⟩,⟨(R u49 Z2518 49),Z6728,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3254 127),Z7852,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3593,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u15 Z762 15),(R Z5223 u90 90),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1965 102),Z6139,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨Z2764,Z7108,Z2764,Z2764⟩⟩,⟨⟨Z247,Z3769,Z247,Z247⟩,⟨(R Z1075 u81 81),(R (R Z5525 u90 90) u106 106),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2138,(R (R Z6374 u24 24) u88 88),Z2138,Z2138⟩,⟨(R u113 Z2955 113),(R (R Z7506 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4560 u36 36) u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1392,(R (R Z5711 u36 36) u100 100),Z1392,Z1392⟩,⟨Z2348,Z6558,Z2348,Z2348⟩,⟨(R u127 Z3166 127),Z7637,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4884 u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1629,Z5911,Z1629,Z1629⟩,⟨(R u49 Z2544 49),(R (R Z6800 u24 24) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,(R u63 Z3274 63)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3639,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5272 u36 36) u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2002,Z6248,Z2002,Z2002⟩,⟨(R u63 Z2808 63),Z7171,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z3830,(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨(R Z1176 u88 88),(R (R (R Z5548 u36 36) u90 90) u100 100),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2154,(R (R Z6393 u24 24) u88 88),Z2154,Z2154⟩,⟨(R u63 Z3031 63),(R (R Z7522 u24 24) u88 88),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R Z483 u12 12),Z4696,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1452,(R (R (R Z5761 u36 36) u100 100) u106 106),Z1452,Z1452⟩,⟨(R u102 Z2382 102),Z6608,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3209,Z7696,Z3209,Z3209⟩⟩,⟨⟨Z689,Z5069,Z689,Z689⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5992,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2596 49),Z6869,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3686,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z960,(R Z5420 u90 90),Z960,Z960⟩,⟨Z2038,Z6304,Z2038,Z2038⟩,⟨Z2859,Z7361,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z343 79),Z3881,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z5601 u106 106),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2236,Z6438,Z2236,Z2236⟩,⟨(R u124 Z3106 124),(R (R Z7539 u24 24) u88 88),(R u124 Z3106 124),(R u124 Z3106 124)⟩⟩,⟨⟨(R u79 Z555 79),Z4802,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1499,(R (R Z5780 u36 36) u100 100),Z1499,Z1499⟩,⟨Z2454,Z6667,Z2454,Z2454⟩,⟨Z3228,Z7763,Z3228,Z3228⟩⟩,⟨⟨Z716,(R (R Z5128 u36 36) u100 100),Z716,Z716⟩,⟨Z1808,(R (R Z6045 u24 24) u88 88),Z1808,Z1808⟩,⟨Z2654,(R (R Z6950 u24 24) u88 88),Z2654,Z2654⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3536,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z747 79),Z5168,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1952 102),Z6100,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u49 Z2719 49),(R (R Z7086 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3745,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1016,Z5482,Z1016,Z1016⟩,⟨Z2107,(R (R Z6358 u24 24) u88 88),Z2107,Z2107⟩,⟨(R Z2911 u88 88),(R (R Z7494 u24 24) u88 88),(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨Z401,(R Z4408 u90 90),Z401,Z401⟩,⟨Z1350,(R (R Z5669 u36 36) u100 100),Z1350,Z1350⟩,⟨Z2326,Z6532,Z2326,Z2326⟩,⟨(R u63 Z3127 63),(R (R Z7561 u24 24) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u76 Z613 76),(R Z4852 u106 106),(R u76 Z613 76),(R u76 Z613 76)⟩,⟨(R Z1549 u90 90),(R Z5846 u106 106),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2526 113),Z6747,(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u127 Z3258 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3613,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u79 (R u76 Z785 76) 79),(R Z5231 u90 90),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u102 Z1969 102),Z6148,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u102 Z2782 102),Z7122,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3797,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u86 Z1111 86),(R (R (R Z5532 u36 36) u90 90) u100 100),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2142,(R (R Z6379 u24 24) u88 88),Z2142,Z2142⟩,⟨Z2965,(R (R Z7510 u24 24) u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4576 u36 36) u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1399,(R (R Z5716 u36 36) u100 100),Z1399,Z1399⟩,⟨Z2354,Z6566,Z2354,Z2354⟩,⟨Z3188,Z7646,Z3188,Z3188⟩⟩,⟨⟨(R u79 Z656 79),Z4894,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1653 u88 88),Z5959,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2568 113),(R (R Z6804 u24 24) u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,(R u127 Z3294 127)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3645,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z917,Z5288,Z917,Z917⟩,⟨Z2009,Z6264,Z2009,Z2009⟩,⟨(R u63 Z2824 63),(R (R Z7308 u24 24) u88 88),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z300,Z3847,Z300,Z300⟩,⟨Z1235,(R Z5561 u90 90),Z1235,Z1235⟩,⟨Z2162,(R (R Z6397 u24 24) u88 88),Z2162,Z2162⟩,⟨(R u127 (R u124 Z3049 124) 127),(R (R Z7526 u24 24) u88 88),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4754 u90 90),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1464,(R (R Z5765 u36 36) u100 100),Z1464,Z1464⟩,⟨(R u102 Z2389 102),Z6619,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3214,Z7722,Z3214,Z3214⟩⟩,⟨⟨Z694,Z5101,Z694,Z694⟩,⟨(R (R Z1734 u36 36) u38 38),Z6000,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u49 Z2610 49),Z6880,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3355⟩⟩,⟨⟨⟨Z141,Z3691,Z141,Z141⟩,⟨(R Z966 u81 81),(R (R Z5433 u36 36) u100 100),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R (R Z2051 u36 36) u38 38),Z6311,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨Z2873,(R (R Z7399 u24 24) u88 88),Z2873,Z2873⟩⟩,⟨⟨Z353,(R (R Z4012 u36 36) u100 100),Z353,Z353⟩,⟨Z1289,(R (R Z5614 u36 36) u100 100),Z1289,Z1289⟩,⟨Z2241,Z6450,Z2241,Z2241⟩,⟨(R u124 Z3111 124),(R (R Z7545 u24 24) u88 88),(R u124 Z3111 124),(R u124 Z3111 124)⟩⟩,⟨⟨(R u76 Z594 76),Z4812,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1504,(R (R Z5787 u36 36) u100 100),Z1504,Z1504⟩,⟨Z2478,Z6676,Z2478,Z2478⟩,⟨(R u63 Z3235 63),Z7768,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z721,Z5137,Z721,Z721⟩,⟨(R Z1814 u100 100),Z6054,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2670 u36 36),(R (R Z6955 u24 24) u88 88),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3553,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u79 Z751 79),(R Z5177 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1957 102),(R (R Z6116 u24 24) u88 88),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u113 Z2738 113),(R (R Z7090 u24 24) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3759,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1048 u22 22),(R Z5509 u90 90),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2125,(R (R Z6364 u24 24) u88 88),Z2125,Z2125⟩,⟨(R u49 Z2927 49),(R (R Z7498 u24 24) u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z405 u88 88),(R (R Z4476 u36 36) u100 100),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1369,(R Z5689 u106 106),Z1369,Z1369⟩,⟨Z2338,Z6542,Z2338,Z2338⟩,⟨(R u127 Z3151 127),(R (R Z7565 u24 24) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u76 Z617 76),(R (R Z4860 u36 36) u100 100),(R u76 Z617 76),(R u76 Z617 76)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5857,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2531 113),(R (R Z6779 u24 24) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u127 Z3262 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3617,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u79 (R u76 Z789 76) 79),Z5247,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u102 Z1973 102),Z6159,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u102 Z2791 102),Z7133,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨Z275,Z3811,Z275,Z275⟩,⟨(R u86 Z1122 86),(R Z5538 u90 90),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2146,(R (R Z6384 u24 24) u88 88),Z2146,Z2146⟩,⟨(R Z2986 u60 60),(R (R Z7514 u24 24) u88 88),(R Z2986 u60 60),(R Z2986 u60 60)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4585 u36 36) u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u76 Z1428 76),(R Z5734 u106 106),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2361,Z6580,Z2361,Z2361⟩,⟨Z3197,Z7667,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z660 79),(R Z5059 u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1657 u88 88),(R (R Z5975 u24 24) u88 88),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2572 113),Z6813,(R u113 Z2572 113),(R u113 Z2572 113)⟩,(R u127 Z3299 127)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3661,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z939,(R Z5295 u106 106),Z939,Z939⟩,⟨Z2019,Z6279,Z2019,Z2019⟩,⟨(R u127 Z2840 127),(R (R Z7313 u24 24) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z317 15),Z3866,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1256,(R (R Z5571 u90 90) u106 106),Z1256,Z1256⟩,⟨Z2204,Z6407,Z2204,Z2204⟩,⟨(R u127 Z3057 127),(R (R Z7530 u24 24) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z529 15),(R Z4761 u106 106),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1479,(R (R (R Z5770 u36 36) u100 100) u106 106),Z1479,Z1479⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6632,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3219,Z7754,Z3219,Z3219⟩⟩,⟨⟨Z702,(R (R (R Z5105 u36 36) u90 90) u100 100),Z702,Z702⟩,⟨(R (R Z1762 u100 100) u106 106),Z6016,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u113 Z2624 113),(R (R Z6918 u24 24) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3375⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3703,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z978,Z5446,Z978,Z978⟩,⟨(R u102 Z2060 102),Z6326,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R Z2884 u24 24),(R (R Z7406 u24 24) u88 88),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z366,(R Z4161 u106 106),Z366,Z366⟩,⟨Z1295,(R Z5637 u106 106),Z1295,Z1295⟩,⟨(R (R Z2264 u12 12) u36 36),Z6472,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨(R u124 Z3115 124),(R (R Z7549 u24 24) u88 88),(R u124 Z3115 124),(R u124 Z3115 124)⟩⟩,⟨⟨(R u76 Z601 76),(R (R (R Z4816 u36 36) u90 90) u100 100),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1512,(R Z5822 u106 106),Z1512,Z1512⟩,⟨Z2501,Z6700,Z2501,Z2501⟩,⟨(R u63 Z3244 63),Z7837,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z728 15),Z5144,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1886,Z6063,Z1886,Z1886⟩,⟨(R u124 Z2678 124),Z6979,(R u124 Z2678 124),(R u124 Z2678 124)⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3581,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u79 Z755 79),Z5187,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 Z1961 102),Z6131,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u113 Z2745 113),(R (R Z7094 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3763,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u86 Z1057 86),(R Z5518 u90 90),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z2133 u106 106),(R (R Z6370 u24 24) u88 88),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2946 113),(R (R Z7502 u24 24) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4525 u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1382,Z5704,Z1382,Z1382⟩,⟨Z2343,Z6551,Z2343,Z2343⟩,⟨(R u127 Z3162 127),Z7577,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4865 u36 36) u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5867,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 (R Z2540 u81 81) 113),(R (R Z6795 u24 24) u88 88),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,(R u63 Z3267 63)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3632,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u79 Z793 79),Z5267,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1978,Z6236,Z1978,Z1978⟩,⟨(R u102 Z2796 102),Z7159,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z3817,(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨(R Z1153 u24 24),(R (R (R (R Z5544 u36 36) u90 90) u100 100) u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2150,(R (R Z6389 u24 24) u88 88),Z2150,Z2150⟩,⟨(R Z2991 u60 60),(R (R Z7518 u24 24) u88 88),(R Z2991 u60 60),(R Z2991 u60 60)⟩⟩,⟨⟨Z478,Z4637,Z478,Z478⟩,⟨(R u124 Z1438 124),Z5743,(R u124 Z1438 124),(R u124 Z1438 124)⟩,⟨(R Z2370 u38 38),Z6595,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3201,Z7684,Z3201,Z3201⟩⟩,⟨⟨Z678,(R (R Z5063 u36 36) u100 100),Z678,Z678⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5986,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6844,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3668,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z949,Z5306,Z949,Z949⟩,⟨Z2027,Z6292,Z2027,Z2027⟩,⟨(R u127 Z2849 127),(R (R Z7317 u24 24) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z334 79),Z3875,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1274,(R Z5581 u90 90),Z1274,Z1274⟩,⟨Z2217,Z6420,Z2217,Z2217⟩,⟨(R u124 Z3099 124),(R (R Z7534 u24 24) u88 88),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4777 u106 106),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1494,(R (R Z5775 u36 36) u100 100),Z1494,Z1494⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6655,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3224,Z7758,Z3224,Z3224⟩⟩,⟨⟨Z708,(R Z5114 u90 90),Z708,Z708⟩,⟨(R Z1787 u36 36),Z6031,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2635 113),(R (R Z6946 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3393⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3725,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u82 Z998 82),(R (R Z5465 u36 36) u100 100),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R Z2081 u100 100),Z6343,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2891,(R (R Z7410 u24 24) u88 88),Z2891,Z2891⟩⟩,⟨⟨(R Z379 u24 24),Z4188,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1304,Z5649,Z1304,Z1304⟩,⟨(R u76 Z2275 76),Z6487,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u124 Z3119 124),(R (R Z7553 u24 24) u88 88),(R u124 Z3119 124),(R u124 Z3119 124)⟩⟩,⟨⟨(R u76 Z605 76),(R (R Z4828 u36 36) u100 100),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R Z1525 u22 22),Z5828,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2505,Z6712,Z2505,Z2505⟩,⟨(R u127 Z3250 127),Z7845,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z734 15),(R (R (R Z5150 u36 36) u100 100) u106 106),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1896 u38 38),Z6079,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u124 Z2691 124),Z7058,(R u124 Z2691 124),(R u124 Z2691 124)⟩,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3519,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z744 79),(R Z5165 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1911,Z6091,Z1911,Z1911⟩,⟨(R u49 Z2707 49),(R (R Z7083 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z190 u100 100),Z3735,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u82 Z1010 82),(R (R Z5470 u36 36) u100 100),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z2096,(R (R Z6354 u24 24) u88 88),Z2096,Z2096⟩,⟨(R Z2908 u88 88),(R (R Z7489 u24 24) u88 88),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨Z392,(R (R Z4332 u36 36) u100 100),Z392,Z392⟩,⟨Z1341,(R (R Z5664 u36 36) u100 100),Z1341,Z1341⟩,⟨Z2317,Z6515,Z2317,Z2317⟩,⟨Z3124,(R (R Z7558 u24 24) u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u76 Z610 76),Z4845,(R u76 Z610 76),(R u76 Z610 76)⟩,⟨(R u86 Z1540 86),(R Z5839 u106 106),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u49 Z2522 49),(R (R Z6734 u24 24) u88 88),(R u49 Z2522 49),(R u49 Z2522 49)⟩,(R u127 Z3255 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3595,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u15 Z766 15),(R Z5224 u90 90),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 Z1966 102),Z6140,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R (R Z2776 u22 22) u38 38),Z7112,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨Z249,Z3773,Z249,Z249⟩,⟨(R u86 (R u82 Z1107 82) 86),(R Z5528 u90 90),(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨Z2139,(R (R Z6375 u24 24) u88 88),Z2139,Z2139⟩,⟨(R u113 Z2956 113),(R (R Z7507 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4564 u36 36) u100 100) u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1394,(R (R Z5712 u36 36) u100 100),Z1394,Z1394⟩,⟨Z2349,Z6562,Z2349,Z2349⟩,⟨Z3175,Z7640,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z646 79),(R Z4885 u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1630 u24 24),Z5954,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2546 49),(R (R Z6801 u24 24) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3641,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u86 (R u82 Z902 82) 86),(R (R Z5273 u36 36) u100 100),(R u86 (R u82 Z902 82) 86),(R u86 (R u82 Z902 82) 86)⟩,⟨Z2004,Z6252,Z2004,Z2004⟩,⟨(R u63 Z2811 63),(R (R Z7293 u24 24) u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u86 Z290 86),Z3831,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R Z1177 u88 88),(R (R (R Z5550 u36 36) u90 90) u100 100),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2155,(R (R Z6394 u24 24) u88 88),Z2155,Z2155⟩,⟨(R u63 Z3036 63),(R (R Z7523 u24 24) u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z484,Z4708,Z484,Z484⟩,⟨Z1454,(R (R Z5762 u36 36) u100 100),Z1454,Z1454⟩,⟨(R u102 Z2383 102),Z6611,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3210,Z7717,Z3210,Z3210⟩⟩,⟨⟨Z690,(R Z5088 u90 90),Z690,Z690⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5995,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2597 49),Z6870,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3688,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z961,(R (R (R Z5421 u36 36) u90 90) u100 100),Z961,Z961⟩,⟨Z2039,Z6306,Z2039,Z2039⟩,⟨Z2860,Z7387,Z2860,Z2860⟩⟩,⟨⟨(R u79 Z344 79),Z3885,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R Z5609 u36 36) u100 100),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2237,Z6439,Z2237,Z2237⟩,⟨(R u124 Z3108 124),(R (R Z7541 u24 24) u88 88),(R u124 Z3108 124),(R u124 Z3108 124)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4803 u36 36) u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1500,(R (R Z5782 u36 36) u100 100),Z1500,Z1500⟩,⟨Z2475,Z6668,Z2475,Z2475⟩,⟨Z3229,Z7765,Z3229,Z3229⟩⟩,⟨⟨Z718,(R Z5131 u106 106),Z718,Z718⟩,⟨Z1809,(R (R Z6046 u24 24) u88 88),Z1809,Z1809⟩,⟨Z2660,(R (R Z6952 u24 24) u88 88),Z2660,Z2660⟩,Z3418⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3540,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 Z748 79),(R Z5173 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1953 102),Z6108,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u113 Z2727 113),(R (R Z7087 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3746,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1021 u88 88),Z5483,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2108,(R (R Z6360 u24 24) u88 88),Z2108,Z2108⟩,⟨Z2912,(R (R Z7495 u24 24) u88 88),Z2912,Z2912⟩⟩,⟨⟨(R Z402 u88 88),(R Z4417 u90 90),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1351,(R (R Z5671 u36 36) u100 100),Z1351,Z1351⟩,⟨Z2327,Z6536,Z2327,Z2327⟩,⟨(R u63 Z3128 63),(R (R Z7562 u24 24) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u76 Z614 76),Z4855,(R u76 Z614 76),(R u76 Z614 76)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5849 u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2527 113),Z6764,(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u127 Z3259 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3614,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u79 Z786 79),(R (R Z5237 u36 36) u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z1970 102),Z6151,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u102 Z2787 102),Z7127,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3799,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u86 (R u82 Z1119 82) 86),(R (R Z5535 u90 90) u106 106),(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨Z2143,(R (R Z6380 u24 24) u88 88),Z2143,Z2143⟩,⟨Z2972,(R (R Z7511 u24 24) u88 88),Z2972,Z2972⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4577 u36 36) u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1405,(R Z5725 u106 106),Z1405,Z1405⟩,⟨Z2355,Z6568,Z2355,Z2355⟩,⟨Z3194,Z7648,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z657 79),Z4897,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1654 u88 88),Z5960,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2569 113),(R (R Z6805 u24 24) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3647,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z922,Z5289,Z922,Z922⟩,⟨Z2010,Z6268,Z2010,Z2010⟩,⟨(R u63 Z2826 63),(R (R Z7309 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z305 15),Z3848,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1236,(R (R Z5567 u90 90) u106 106),Z1236,Z1236⟩,⟨Z2189,(R (R Z6398 u24 24) u88 88),Z2189,Z2189⟩,⟨(R u127 (R u124 Z3050 124) 127),(R (R Z7527 u24 24) u88 88),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4756,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1470,(R (R Z5767 u36 36) u100 100),Z1470,Z1470⟩,⟨(R u102 Z2394 102),Z6623,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3215,Z7726,Z3215,Z3215⟩⟩,⟨⟨Z695,(R Z5102 u90 90),Z695,Z695⟩,⟨(R (R Z1735 u36 36) u38 38),Z6008,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2621 113),Z6881,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3357⟩⟩,⟨⟨⟨Z147,Z3697,Z147,Z147⟩,⟨(R Z967 u81 81),Z5435,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R (R Z2052 u36 36) u38 38),Z6312,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R Z2881 u24 24),(R (R Z7400 u24 24) u88 88),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z354,(R Z4135 u90 90),Z354,Z354⟩,⟨Z1291,(R (R Z5616 u36 36) u100 100),Z1291,Z1291⟩,⟨Z2242,Z6452,Z2242,Z2242⟩,⟨(R u124 Z3112 124),(R (R Z7546 u24 24) u88 88),(R u124 Z3112 124),(R u124 Z3112 124)⟩⟩,⟨⟨(R u76 Z595 76),(R Z4813 u90 90),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1506,(R Z5817 u106 106),Z1506,Z1506⟩,⟨Z2479,Z6683,Z2479,Z2479⟩,⟨(R u63 Z3237 63),Z7833,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z722,(R (R Z5138 u36 36) u100 100),Z722,Z722⟩,⟨(R Z1815 u100 100),Z6056,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2671 u36 36) u60 60),(R (R Z6956 u24 24) u88 88),(R (R Z2671 u36 36) u60 60),(R (R Z2671 u36 36) u60 60)⟩,Z3455⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3557,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z752 79),Z5179,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u102 Z1958 102),Z6120,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u113 Z2739 113),(R (R Z7091 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3760,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u86 Z1051 86),(R Z5510 u90 90),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2128,(R (R Z6366 u24 24) u88 88),Z2128,Z2128⟩,⟨(R u49 Z2932 49),(R (R Z7499 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z406,(R (R Z4513 u36 36) u100 100),Z406,Z406⟩,⟨Z1371,(R Z5692 u106 106),Z1371,Z1371⟩,⟨Z2339,Z6544,Z2339,Z2339⟩,⟨(R u127 Z3152 127),(R (R Z7566 u24 24) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z618,(R (R (R Z4861 u36 36) u100 100) u106 106),Z618,Z618⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5859,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2532 113),Z6790,(R u113 Z2532 113),(R u113 Z2532 113)⟩,(R u127 Z3263 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3618,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u79 (R u76 Z790 76) 79),Z5254,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u102 Z1975 102),Z6163,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u102 Z2793 102),Z7134,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u102 Z277 102),Z3813,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R (R u86 Z1126 86) u88 88),(R Z5539 u90 90),(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2147,(R (R Z6386 u24 24) u88 88),Z2147,Z2147⟩,⟨(R Z2987 u60 60),(R (R Z7515 u24 24) u88 88),(R Z2987 u60 60),(R Z2987 u60 60)⟩⟩,⟨⟨Z455,(R (R Z4587 u36 36) u100 100),Z455,Z455⟩,⟨(R u124 Z1429 124),(R Z5737 u106 106),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2364,Z6583,Z2364,Z2364⟩,⟨Z3198,Z7674,Z3198,Z3198⟩⟩,⟨⟨Z671,Z5060,Z671,Z671⟩,⟨Z1659,(R (R Z5976 u24 24) u88 88),Z1659,Z1659⟩,⟨(R u113 Z2573 113),Z6815,(R u113 Z2573 113),(R u113 Z2573 113)⟩,(R u127 Z3300 127)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3663,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z940,(R Z5297 u106 106),Z940,Z940⟩,⟨Z2022,Z6280,Z2022,Z2022⟩,⟨(R u127 Z2841 127),(R (R Z7314 u24 24) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3868,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1259,(R Z5573 u90 90),Z1259,Z1259⟩,⟨Z2210,Z6408,Z2210,Z2210⟩,⟨(R u127 Z3061 127),(R (R Z7531 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4767,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1480,(R (R (R Z5771 u36 36) u100 100) u106 106),Z1480,Z1480⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6636,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3220,Z7755,Z3220,Z3220⟩⟩,⟨⟨Z703,(R (R Z5108 u90 90) u106 106),Z703,Z703⟩,⟨Z1765,Z6023,Z1765,Z1765⟩,⟨(R u113 Z2632 113),Z6920,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3378⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3710,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z979,Z5453,Z979,Z979⟩,⟨(R u102 Z2070 102),Z6328,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R Z2885 u24 24),(R (R Z7407 u24 24) u88 88),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R Z376 u24 24),(R Z4163 u106 106),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1298,Z5639,Z1298,Z1298⟩,⟨(R (R (R Z2266 u12 12) u36 36) u60 60),Z6474,(R (R (R Z2266 u12 12) u36 36) u60 60),(R (R (R Z2266 u12 12) u36 36) u60 60)⟩,⟨(R u124 Z3116 124),(R (R Z7550 u24 24) u88 88),(R u124 Z3116 124),(R u124 Z3116 124)⟩⟩,⟨⟨(R u76 Z602 76),(R (R Z4819 u90 90) u106 106),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1513,Z5823,Z1513,Z1513⟩,⟨Z2502,Z6702,Z2502,Z2502⟩,⟨(R u63 Z3247 63),Z7839,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z730 15),Z5145,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1892 u38 38),Z6064,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u124 Z2682 124),Z7022,(R u124 Z2682 124),(R u124 Z2682 124)⟩,Z3464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3585,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 Z757 79),Z5189,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 Z1962 102),Z6132,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2750,Z7095,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z238 65),Z3764,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u86 Z1058 86),(R Z5520 u90 90),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z2134 u106 106),(R (R Z6371 u24 24) u88 88),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2947 113),(R (R Z7503 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4527 u106 106),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1388,Z5706,Z1388,Z1388⟩,⟨Z2344,Z6552,Z2344,Z2344⟩,⟨(R u127 Z3163 127),Z7587,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z631 15),(R (R Z4867 u36 36) u100 100),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1606,Z5870,Z1606,Z1606⟩,⟨Z2541,(R (R Z6796 u24 24) u88 88),Z2541,Z2541⟩,(R u63 Z3268 63)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3633,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u79 Z794 79),(R (R Z5269 u36 36) u100 100),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1989,(R (R Z6238 u24 24) u88 88),Z1989,Z1989⟩,⟨(R u102 (R u86 Z2798 86) 102),Z7160,(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩⟩,⟨⟨(R u102 Z286 102),Z3823,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R Z1154 u24 24),(R (R (R Z5545 u36 36) u90 90) u100 100),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2151,(R (R Z6390 u24 24) u88 88),Z2151,Z2151⟩,⟨(R u124 Z2992 124),(R (R Z7519 u24 24) u88 88),(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨(R Z480 u12 12),Z4648,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u124 (R u76 Z1439 76) 124),Z5746,(R u124 (R u76 Z1439 76) 124),(R u124 (R u76 Z1439 76) 124)⟩,⟨(R Z2373 u38 38),Z6600,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3202,Z7691,Z3202,Z3202⟩⟩,⟨⟨Z682,(R Z5066 u106 106),Z682,Z682⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5987,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6846,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3670,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z950,Z5307,Z950,Z950⟩,⟨Z2028,(R (R Z6294 u24 24) u88 88),Z2028,Z2028⟩,⟨(R u127 Z2850 127),(R (R Z7318 u24 24) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z335 79),Z3878,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1277,(R Z5583 u90 90),Z1277,Z1277⟩,⟨Z2223,Z6424,Z2223,Z2223⟩,⟨(R u124 Z3100 124),(R (R Z7535 u24 24) u88 88),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4780,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1495,(R (R Z5776 u36 36) u100 100),Z1495,Z1495⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6656,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3225,Z7759,Z3225,Z3225⟩⟩,⟨⟨Z709,Z5115,Z709,Z709⟩,⟨(R Z1788 u36 36),Z6039,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2636 113),(R (R Z6947 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3395⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3726,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u82 Z999 82),(R (R (R Z5466 u36 36) u100 100) u106 106),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2083,Z6348,Z2083,Z2083⟩,⟨Z2897,Z7436,Z2897,Z2897⟩⟩,⟨⟨Z380,(R (R Z4215 u36 36) u100 100),Z380,Z380⟩,⟨Z1307,(R (R Z5653 u36 36) u100 100),Z1307,Z1307⟩,⟨(R u124 (R u76 Z2278 76) 124),Z6488,(R u124 (R u76 Z2278 76) 124),(R u124 (R u76 Z2278 76) 124)⟩,⟨(R u124 Z3120 124),(R (R Z7554 u24 24) u88 88),(R u124 Z3120 124),(R u124 Z3120 124)⟩⟩,⟨⟨(R u76 Z606 76),(R Z4831 u106 106),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u86 Z1528 86),Z5831,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u49 Z2509 49),Z6715,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3251 127),Z7846,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5152 u36 36) u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1897,Z6080,Z1897,Z1897⟩,⟨(R Z2696 u100 100),Z7062,(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3521,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u79 Z745 79),Z5166,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1923,Z6095,Z1923,Z1923⟩,⟨(R u49 Z2717 49),(R (R Z7084 u24 24) u88 88),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z194,Z3739,Z194,Z194⟩,⟨(R u82 Z1011 82),(R (R Z5472 u36 36) u100 100),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z2099,(R (R Z6356 u24 24) u88 88),Z2099,Z2099⟩,⟨(R Z2909 u88 88),(R (R Z7490 u24 24) u88 88),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨Z397,(R (R (R Z4381 u36 36) u90 90) u100 100),Z397,Z397⟩,⟨Z1343,(R (R (R Z5665 u36 36) u100 100) u106 106),Z1343,Z1343⟩,⟨Z2318,Z6522,Z2318,Z2318⟩,⟨(R u63 Z3125 63),(R (R Z7559 u24 24) u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u76 Z611 76),Z4848,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u86 Z1541 86),(R Z5842 u106 106),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u49 Z2524 49),Z6738,(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u127 Z3256 127)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3596,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u15 Z767 15),(R (R (R Z5225 u36 36) u90 90) u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 Z1967 102),Z6144,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R (R Z2778 u22 22) u38 38),Z7117,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨Z258,Z3793,Z258,Z258⟩,⟨(R u86 (R u82 Z1108 82) 86),(R Z5529 u90 90),(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨Z2140,(R (R Z6376 u24 24) u88 88),Z2140,Z2140⟩,⟨(R u113 Z2958 113),(R (R Z7508 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4568 u36 36) u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1395,(R (R Z5713 u36 36) u100 100),Z1395,Z1395⟩,⟨Z2351,Z6563,Z2351,Z2351⟩,⟨Z3177,Z7641,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z647 79),(R Z4888 u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1631 u24 24),Z5955,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2547 49),(R (R Z6802 u24 24) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,(R u127 Z3292 127)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3642,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u86 (R u82 Z903 82) 86),(R (R Z5274 u36 36) u100 100),(R u86 (R u82 Z903 82) 86),(R u86 (R u82 Z903 82) 86)⟩,⟨Z2006,Z6256,Z2006,Z2006⟩,⟨(R u63 Z2814 63),Z7304,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u102 Z291 102),Z3832,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R Z1179 u88 88),(R (R Z5559 u90 90) u106 106),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2156,(R (R Z6395 u24 24) u88 88),Z2156,Z2156⟩,⟨(R u63 Z3037 63),(R (R Z7524 u24 24) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z485 u12 12),Z4720,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1455,(R (R Z5763 u36 36) u100 100),Z1455,Z1455⟩,⟨Z2384,Z6615,Z2384,Z2384⟩,⟨Z3212,Z7718,Z3212,Z3212⟩⟩,⟨⟨Z691,Z5090,Z691,Z691⟩,⟨Z1712,Z5996,Z1712,Z1712⟩,⟨(R u49 Z2598 49),Z6873,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3689,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z964 u81 81),(R Z5427 u90 90),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2040,Z6308,Z2040,Z2040⟩,⟨Z2870,Z7395,Z2870,Z2870⟩⟩,⟨⟨(R u79 Z346 79),Z3886,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R (R Z5610 u36 36) u100 100) u106 106),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2238,Z6443,Z2238,Z2238⟩,⟨(R u124 Z3109 124),(R (R Z7543 u24 24) u88 88),(R u124 Z3109 124),(R u124 Z3109 124)⟩⟩,⟨⟨(R u79 Z557 79),Z4808,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1501,(R (R Z5783 u36 36) u100 100),Z1501,Z1501⟩,⟨Z2476,Z6672,Z2476,Z2476⟩,⟨(R u63 Z3232 63),Z7766,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z719,Z5134,Z719,Z719⟩,⟨(R Z1812 u100 100),(R (R Z6047 u24 24) u88 88),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R (R Z2668 u36 36) u60 60),(R (R Z6953 u24 24) u88 88),(R (R Z2668 u36 36) u60 60),(R (R Z2668 u36 36) u60 60)⟩,Z3420⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3542,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z749 79),(R Z5174 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 Z1954 102),(R (R Z6114 u24 24) u88 88),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u113 Z2731 113),(R (R Z7088 u24 24) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3756,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1023,Z5499,Z1023,Z1023⟩,⟨Z2109,(R (R Z6362 u24 24) u88 88),Z2109,Z2109⟩,⟨(R u49 Z2920 49),(R (R Z7496 u24 24) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z403 u88 88),(R Z4419 u90 90),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1364,Z5681,Z1364,Z1364⟩,⟨Z2328,Z6539,Z2328,Z2328⟩,⟨(R u63 Z3136 63),(R (R Z7563 u24 24) u88 88),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u76 Z615 76),Z4856,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5853,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2528 113),(R (R Z6765 u24 24) u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,(R u127 Z3260 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3615,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u79 Z787 79),(R Z5240 u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z1971 102),Z6155,(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R u102 (R u86 Z2789 86) 102),Z7131,(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3800,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u86 (R u82 Z1120 82) 86),(R Z5536 u90 90),(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩,⟨Z2144,(R (R Z6381 u24 24) u88 88),Z2144,Z2144⟩,⟨Z2982,(R (R Z7512 u24 24) u88 88),Z2982,Z2982⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4579 u36 36) u100 100),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1418 u12 12) u60 60),Z5731,(R (R Z1418 u12 12) u60 60),(R (R Z1418 u12 12) u60 60)⟩,⟨Z2358,Z6571,Z2358,Z2358⟩,⟨Z3195,Z7651,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z658 79),Z4900,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1655,Z5972,Z1655,Z1655⟩,⟨(R u113 Z2570 113),Z6809,(R u113 Z2570 113),(R u113 Z2570 113)⟩,(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3649,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z924,(R Z5293 u106 106),Z924,Z924⟩,⟨Z2015,Z6272,Z2015,Z2015⟩,⟨(R u127 Z2834 127),(R (R Z7310 u24 24) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3854,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1241,(R (R Z5568 u90 90) u106 106),Z1241,Z1241⟩,⟨Z2191,(R (R Z6399 u24 24) u88 88),Z2191,Z2191⟩,⟨(R u127 (R u124 Z3051 124) 127),(R (R Z7528 u24 24) u88 88),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨Z512,Z4757,Z512,Z512⟩,⟨Z1471,(R (R (R Z5768 u36 36) u100 100) u106 106),Z1471,Z1471⟩,⟨(R Z2397 u106 106),Z6624,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3216,Z7728,Z3216,Z3216⟩⟩,⟨⟨Z696,(R Z5103 u90 90),Z696,Z696⟩,⟨(R Z1736 u36 36),Z6011,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2622 113),Z6882,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3359⟩⟩,⟨⟨⟨Z153,Z3699,Z153,Z153⟩,⟨(R Z969 u81 81),Z5443,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u102 Z2058 102),Z6316,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R Z2882 u24 24),(R (R Z7401 u24 24) u88 88),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨Z357,(R (R Z4152 u36 36) u100 100),Z357,Z357⟩,⟨Z1292,(R Z5633 u106 106),Z1292,Z1292⟩,⟨Z2243,Z6456,Z2243,Z2243⟩,⟨(R u124 Z3113 124),(R (R Z7547 u24 24) u88 88),(R u124 Z3113 124),(R u124 Z3113 124)⟩⟩,⟨⟨(R u76 Z599 76),(R Z4814 u90 90),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1507,(R Z5818 u106 106),Z1507,Z1507⟩,⟨Z2491,Z6691,Z2491,Z2491⟩,⟨(R u63 Z3238 63),Z7835,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z723,(R Z5141 u106 106),Z723,Z723⟩,⟨Z1817,Z6059,Z1817,Z1817⟩,⟨(R (R Z2672 u36 36) u60 60),(R (R Z6957 u24 24) u88 88),(R (R Z2672 u36 36) u60 60),(R (R Z2672 u36 36) u60 60)⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3566,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z753 79),Z5183,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 Z1959 102),Z6127,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u113 Z2743 113),(R (R Z7092 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3761,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u86 Z1052 86),(R (R (R Z5511 u36 36) u90 90) u100 100),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R Z2130 u106 106),(R (R Z6367 u24 24) u88 88),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2940 113),(R (R Z7500 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4515 u36 36) u100 100),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1375,Z5694,Z1375,Z1375⟩,⟨Z2341,Z6547,Z2341,Z2341⟩,⟨(R u127 Z3153 127),Z7567,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4863 u36 36) u100 100),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5863,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2534 113),(R (R Z6793 u24 24) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3264⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3619,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u79 (R u76 Z791 76) 79),(R (R Z5258 u36 36) u100 100),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u102 Z1976 102),Z6164,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u86 Z2794 86),Z7136,(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R u86 Z281 86),Z3814,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1129,(R Z5541 u90 90),Z1129,Z1129⟩,⟨Z2148,(R (R Z6387 u24 24) u88 88),Z2148,Z2148⟩,⟨(R Z2989 u60 60),(R (R Z7516 u24 24) u88 88),(R Z2989 u60 60),(R Z2989 u60 60)⟩⟩,⟨⟨Z459,(R (R Z4588 u36 36) u100 100),Z459,Z459⟩,⟨(R u124 (R u76 Z1430 76) 124),Z5739,(R u124 (R u76 Z1430 76) 124),(R u124 (R u76 Z1430 76) 124)⟩,⟨Z2367,Z6587,Z2367,Z2367⟩,⟨Z3199,Z7677,Z3199,Z3199⟩⟩,⟨⟨Z676,Z5061,Z676,Z676⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5980,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6825,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3665,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z941,Z5299,Z941,Z941⟩,⟨Z2024,Z6287,Z2024,Z2024⟩,⟨(R u127 Z2846 127),(R (R Z7315 u24 24) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3873,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1260,(R Z5577 u90 90),Z1260,Z1260⟩,⟨Z2211,Z6410,Z2211,Z2211⟩,⟨(R u127 Z3062 127),(R (R Z7532 u24 24) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z4774 u36 36) u100 100),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1490,(R (R (R Z5773 u36 36) u100 100) u106 106),Z1490,Z1490⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6648,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3221,Z7756,Z3221,Z3221⟩⟩,⟨⟨Z704,(R Z5111 u90 90),Z704,Z704⟩,⟨Z1783,Z6024,Z1783,Z1783⟩,⟨(R u113 Z2633 113),Z6929,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3380⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3718,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z980,(R (R Z5454 u36 36) u100 100),Z980,Z980⟩,⟨(R u102 Z2071 102),Z6336,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z2886,(R (R Z7408 u24 24) u88 88),Z2886,Z2886⟩⟩,⟨⟨(R Z377 u24 24),Z4172,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1300,Z5643,Z1300,Z1300⟩,⟨(R (R (R Z2268 u12 12) u36 36) u60 60),Z6476,(R (R (R Z2268 u12 12) u36 36) u60 60),(R (R (R Z2268 u12 12) u36 36) u60 60)⟩,⟨(R u124 Z3117 124),(R (R Z7551 u24 24) u88 88),(R u124 Z3117 124),(R u124 Z3117 124)⟩⟩,⟨⟨(R u76 Z603 76),(R Z4822 u90 90),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1516,Z5824,Z1516,Z1516⟩,⟨Z2503,Z6703,Z2503,Z2503⟩,⟨(R u127 Z3248 127),Z7841,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z731 15),Z5147,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1893 u38 38),Z6067,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u124 Z2684 124),Z7026,(R u124 Z2684 124),(R u124 Z2684 124)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3586,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u15 Z760 15),Z5191,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1963 102),Z6135,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2753,Z7096,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z239 65),Z3765,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u86 Z1059 86),(R Z5521 u90 90),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2135,(R (R Z6372 u24 24) u88 88),Z2135,Z2135⟩,⟨(R u113 Z2952 113),(R (R Z7504 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z424 1),Z4549,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1389,(R (R Z5709 u36 36) u100 100),Z1389,Z1389⟩,⟨Z2345,Z6555,Z2345,Z2345⟩,⟨(R u127 Z3164 127),Z7633,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z633 15),(R Z4876 u106 106),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R Z1627 u24 24),Z5883,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2542 49),(R (R Z6798 u24 24) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,(R u63 Z3272 63)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3635,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z5270 u36 36) u100 100) u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1990,(R (R Z6240 u24 24) u88 88),Z1990,Z1990⟩,⟨(R u102 (R u86 Z2799 86) 102),Z7162,(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩⟩,⟨⟨(R u86 Z287 86),Z3826,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1167,(R (R (R Z5546 u36 36) u90 90) u100 100),Z1167,Z1167⟩,⟨Z2152,(R (R Z6391 u24 24) u88 88),Z2152,Z2152⟩,⟨(R u124 Z3002 124),(R (R Z7520 u24 24) u88 88),(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨(R Z481 u12 12),(R Z4660 u106 106),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u124 (R u76 Z1440 76) 124),Z5749,(R u124 (R u76 Z1440 76) 124),(R u124 (R u76 Z1440 76) 124)⟩,⟨(R u102 Z2376 102),Z6604,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3203,Z7692,Z3203,Z3203⟩⟩,⟨⟨Z683,Z5067,Z683,Z683⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5988,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2594,Z6847,Z2594,Z2594⟩,Z3324⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3680,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z951,Z5309,Z951,Z951⟩,⟨Z2029,(R (R Z6295 u24 24) u88 88),Z2029,Z2029⟩,⟨(R u127 Z2852 127),(R (R Z7319 u24 24) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3879,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1280,(R Z5585 u90 90),Z1280,Z1280⟩,⟨Z2224,Z6428,Z2224,Z2224⟩,⟨(R u124 Z3101 124),(R (R Z7536 u24 24) u88 88),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u79 Z550 79),Z4781,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1496,(R (R Z5778 u36 36) u100 100),Z1496,Z1496⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6659,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3226,Z7761,Z3226,Z3226⟩⟩,⟨⟨Z710,(R Z5120 u106 106),Z710,Z710⟩,⟨(R Z1789 u36 36),Z6040,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2645,(R (R Z6948 u24 24) u88 88),Z2645,Z2645⟩,Z3397⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3727,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u82 Z1000 82),(R (R Z5467 u36 36) u100 100),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z2084,(R (R Z6349 u24 24) u88 88),Z2084,Z2084⟩,⟨Z2899,Z7445,Z2899,Z2899⟩⟩,⟨⟨Z383,(R (R Z4216 u36 36) u100 100),Z383,Z383⟩,⟨(R Z1310 u18 18),(R Z5656 u106 106),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨(R u124 (R u76 Z2287 76) 124),Z6492,(R u124 (R u76 Z2287 76) 124),(R u124 (R u76 Z2287 76) 124)⟩,⟨(R u124 Z3121 124),(R (R Z7555 u24 24) u88 88),(R u124 Z3121 124),(R u124 Z3121 124)⟩⟩,⟨⟨(R u76 Z607 76),Z4834,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u86 Z1534 86),Z5834,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2514 49),(R (R Z6717 u24 24) u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3252 127),Z7848,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5153 u36 36) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u102 Z1899 102),Z6083,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2700,Z7067,Z2700,Z2700⟩,Z3505⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29776 ok29776)
