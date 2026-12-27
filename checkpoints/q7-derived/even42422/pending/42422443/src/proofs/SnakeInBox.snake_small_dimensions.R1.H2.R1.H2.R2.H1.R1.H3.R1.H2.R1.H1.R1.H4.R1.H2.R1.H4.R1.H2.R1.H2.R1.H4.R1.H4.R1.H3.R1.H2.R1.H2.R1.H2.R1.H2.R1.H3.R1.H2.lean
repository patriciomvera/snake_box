import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s23947 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878301992559493136) (lf 57349) (lf 57349)) (node (lf 100616656707719) (lf 113260167282716) (lf 100616656707719) (lf 100616656707719)) (node (lf 133605092909203) (lf 76972189450252) (lf 133605092909203) (lf 133605092909203)) (node (lf 1990867) (lf 7969939270536971042824) (lf 1990867) (lf 1990867))) (node (node (lf 2885787659) (lf 1135014320964337722) (lf 2885787659) (lf 2885787659)) (node (lf 7583686673) (lf 954863182198259756) (lf 7583686673) (lf 7583686673)) (node (lf 136903762043033) (lf 127558314950676) (lf 136903762043033) (lf 136903762043033)) (node (lf 16980484317) (lf 972868784883171366) (lf 16980484317) (lf 16980484317))) (node (node (lf 14161207443) (lf 8855220860888101011472) (lf 14161207443) (lf 14161207443)) (node (lf 1581121) (lf 8855446057362144362542) (lf 1581121) (lf 1581121)) (node (lf 1843423) (lf 122609505796152) (lf 1843423) (lf 1843423)) (lf 3408159)) (node (node (lf 85837127663781805736230924) (lf 9298023787849274884120) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 15906513037) (lf 138553498501216) (lf 15906513037) (lf 15906513037)) (node (lf 136355549880488) (lf 945866978798223434) (lf 136355549880488) (lf 136355549880488)) (lf 3277139))) (node (node (node (lf 1204363) (lf 927848735823216664) (lf 1204363) (lf 1204363)) (node (lf 7046766601) (lf 9298140883638609985564) (lf 7046766601) (lf 7046766601)) (node (lf 51132995510293) (lf 909804096918732812) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121147447) (lf 990868890009927692) (lf 8121147447) (lf 8121147447))) (node (node (lf 9887652997285959254020) (lf 16913031292) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11289920815357025861650) (lf 963875879145439276) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 104576584825608357357961242) (lf 1004417077253636134) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1958111) (lf 108856349261880) (lf 1958111) (lf 1958111))) (node (node (lf 10268893319) (lf 131951059927056) (lf 10268893319) (lf 10268893319)) (node (lf 1613893) (lf 9150666024534118629430) (lf 1613893) (lf 1613893)) (node (lf 1013431976714698912) (lf 111057050353724) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3162419)) (node (node (lf 1319055) (lf 9298113859841822457880) (lf 1319055) (lf 1319055)) (node (lf 100949364644900102929465358) (lf 9298140915524447191126) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15772246187) (lf 990906273606893648) (lf 15772246187) (lf 15772246187)) (lf 3277149))) (node (node (node (lf 1105927) (lf 981891931620196380) (lf 1105927) (lf 1105927)) (node (lf 128655344124075) (lf 7084369471799921393704) (lf 128655344124075) (lf 128655344124075)) (node (lf 103366625961301253300994070) (lf 91265840758804) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 113643749955258445145505848) (lf 972870983906312212) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 9731956875) (lf 1117015865977405536) (lf 9731956875) (lf 9731956875)) (node (lf 66524816023593) (lf 963886874261880876) (lf 66524816023593) (lf 66524816023593)) (node (lf 68725718605909) (lf 936853737262678058) (lf 68725718605909) (lf 68725718605909)) (node (lf 3219847) (lf 1062977062656868408) (lf 3219847) (lf 3219847))) (node (node (lf 119307280507017) (lf 6715371531134182948888) (lf 119307280507017) (lf 119307280507017)) (node (lf 1035945575865442498) (lf 9298086860234290741312) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 133056612319426) (lf 909834883244310596) (lf 133056612319426) (lf 133056612319426)) (lf 3375425)) (node (node (lf 4362346525) (lf 783712100156801052) (lf 4362346525) (lf 4362346525)) (node (lf 62128917192721) (lf 747672311309844488) (lf 62128917192721) (lf 62128917192721)) (node (lf 7449731119) (lf 1044957723592818776) (lf 7449731119) (lf 7449731119)) (lf 3309929))) (node (node (node (lf 9740061028098481635332) (lf 878301994572759086) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 3154468903) (lf 8265105207707556298792) (lf 3154468903) (lf 3154468903)) (node (lf 48934106603545) (lf 108864469516308) (lf 48934106603545) (lf 48934106603545)) (node (lf 16846250203) (lf 118753161871380) (lf 16846250203) (lf 16846250203))) (node (node (lf 79724190736521) (lf 7084306408210998558736) (lf 79724190736521) (lf 79724190736521)) (node (lf 33539064438813) (lf 105564793733166) (lf 33539064438813) (lf 33539064438813)) (node (lf 14832853149) (lf 122610042732594) (lf 14832853149) (lf 14832853149)) (node (lf 3293453) (lf 1062977062656868412) (lf 3293453) (lf 3293453))) (node (node (lf 14698127515) (lf 95667712540696) (lf 14698127515) (lf 14698127515)) (node (lf 8634058124478159274122) (lf 136353267253326) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577781927) (lf 909835989198389318) (lf 16577781927) (lf 16577781927)) (lf 3293511)) (node (node (lf 15100813457) (lf 9297942725255005323292) (lf 15100813457) (lf 15100813457)) (node (lf 63228026200147) (lf 936853734980976648) (lf 63228026200147) (lf 63228026200147)) (node (lf 7584194665) (lf 74770817384456) (lf 7584194665) (lf 7584194665)) (lf 3219847)))) (node (node (node (node (lf 548869) (lf 963877532305375248) (lf 548869) (lf 548869)) (node (lf 1035923583082487942) (lf 131951865233436) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8929206032956583854226) (lf 860280996711710732) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16712098005) (lf 76969572204556) (lf 16712098005) (lf 16712098005))) (node (node (lf 5033517067) (lf 1008913531800387648) (lf 5033517067) (lf 5033517067)) (node (lf 4362444817) (lf 1135007169977434156) (lf 4362444817) (lf 4362444817)) (node (lf 136904298930329) (lf 1004396186532397094) (lf 136904298930329) (lf 136904298930329)) (node (lf 1056863) (lf 8560262118987189125158) (lf 1056863) (lf 1056863))) (node (node (lf 10182728842672787832836) (lf 7084387473004291375120) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12953567392) (lf 105565330604086) (lf 12953567392) (lf 12953567392)) (node (lf 1843297) (lf 118753631862840) (lf 1843297) (lf 1843297)) (lf 3162407)) (node (node (lf 990879889489084556) (lf 119856968712216) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 15906611341) (lf 8855392031758801862734) (lf 15906611341) (lf 15906611341)) (node (lf 7315742795) (lf 1004421477716131914) (lf 7315742795) (lf 7315742795)) (lf 3359063))) (node (node (node (lf 872488965) (lf 1008913529116033048) (lf 872488965) (lf 872488965)) (node (lf 128104447402121) (lf 864783491727196200) (lf 128104447402121) (lf 128104447402121)) (node (lf 121510330785989) (lf 1004418175020449804) (lf 121510330785989) (lf 121510330785989)) (node (lf 16712130743) (lf 936825693676208140) (lf 16712130743) (lf 16712130743))) (node (node (lf 10537246859) (lf 963886881576763476) (lf 10537246859) (lf 10537246859)) (node (lf 93696104730989123407757334) (lf 1116998268757737516) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510733439131) (lf 990883183862710310) (lf 121510733439131) (lf 121510733439131)) (node (lf 8658067569) (lf 120952453562424) (lf 8658067569) (lf 8658067569))) (node (node (lf 14429642899) (lf 8855391997673941401616) (lf 14429642899) (lf 14429642899)) (node (lf 11953940565910645915652) (lf 9298023806540972556346) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 942181) (lf 118753631862844) (lf 942181) (lf 942181)) (lf 3326259)) (node (node (lf 1269903) (lf 9298122867041077215256) (lf 1269903) (lf 1269903)) (node (lf 114912858267791) (lf 9298167939321234718810) (lf 114912858267791) (lf 114912858267791)) (node (lf 13429734148749317144620) (lf 1044957723055947856) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3440993))) (node (node (node (lf 9597689991) (lf 1135014318951071772) (lf 9597689991) (lf 9597689991)) (node (lf 4094009387) (lf 7822284270745919422504) (lf 4094009387) (lf 4094009387)) (node (lf 135804250415303) (lf 12818202644) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905775456473) (lf 111055640920084) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 11745222795) (lf 684626311150501904) (lf 11745222795) (lf 11745222795)) (node (lf 11511308769138242289688) (lf 1135023662652096556) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 53332555767837) (lf 1004423674591936554) (lf 53332555767837) (lf 53332555767837)) (node (lf 3326211) (lf 1062958370958917692) (lf 3326211) (lf 3326211))) (node (node (lf 118757524684936) (lf 9150341748868272947224) (lf 118757524684936) (lf 118757524684936)) (node (lf 8486466157489704943750) (lf 8265105220901695832128) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1892455) (lf 1004417079266902084) (lf 1892455) (lf 1892455)) (lf 3522881)) (node (node (lf 6509830169) (lf 10469343260) (lf 6509830169) (lf 6509830169)) (node (lf 15101206735) (lf 74773166489608) (lf 15101206735) (lf 15101206735)) (node (lf 16175194287) (lf 1044956066809110620) (lf 16175194287) (lf 16175194287)) (lf 3244397))) (node (node (node (lf 92918464454791) (lf 927848737299611694) (lf 92918464454791) (lf 92918464454791)) (node (lf 1071961176664260774) (lf 837765192095219756) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 66526963769429) (lf 122609103093780) (lf 66526963769429) (lf 66526963769429)) (node (lf 2072701) (lf 945863679390810132) (lf 2072701) (lf 2072701))) (node (node (lf 114909770817673) (lf 819734300642869264) (lf 114909770817673) (lf 114909770817673)) (node (lf 68723839311917) (lf 8855301942174068244526) (lf 68723839311917) (lf 68723839311917)) (node (lf 15101304989) (lf 129749620613170) (lf 15101304989) (lf 15101304989)) (lf 3227925)) (node (node (lf 14698111115) (lf 8264961083723387158552) (lf 14698111115) (lf 14698111115)) (node (lf 14027415693) (lf 131955623329876) (lf 14027415693) (lf 14027415693)) (node (lf 66528037642281) (lf 1004417079401119814) (lf 66528037642281) (lf 66528037642281)) (lf 3260747)) (node (node (lf 417827) (lf 9297978754052024352796) (lf 417827) (lf 417827)) (node (lf 63228026183699) (lf 972882532000006152) (lf 63228026183699) (lf 63228026183699)) (node (lf 132507192107217) (lf 8560036922513145774088) (lf 132507192107217) (lf 132507192107217)) (lf 3441021)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080971122617221136) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3825541159) (lf 8043735265026314502172) (lf 3825541159) (lf 3825541159)) (node (lf 48933972369477) (lf 122604942196748) (lf 48933972369477) (lf 48933972369477)) (node (lf 1990869) (lf 747674507984289804) (lf 1990869) (lf 1990869))) (node (node (lf 11476787339) (lf 13826023502) (lf 11476787339) (lf 11476787339)) (node (lf 7583834153) (lf 963872580610506796) (lf 7583834153) (lf 7583834153)) (node (lf 1117012018962530456) (lf 122606687027238) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 115457138689183988937637950) (lf 990885382684377130) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10182981046450943836164) (lf 8265006115321614434320) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 565315) (lf 9150449851752004452406) (lf 565315) (lf 565315)) (node (lf 106390194929471084095471648) (lf 127550328922168) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3244331)) (node (node (lf 270359) (lf 138548666662936) (lf 270359) (lf 270359)) (node (lf 1062970472298791052) (lf 8265105231896812109908) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 16040960235) (lf 1044946171204460618) (lf 16040960235) (lf 16040960235)) (lf 3178841))) (node (node (node (lf 4630618117) (lf 1134990677303123992) (lf 4630618117) (lf 4630618117)) (node (lf 32438747504683) (lf 1116985074618040360) (lf 32438747504683) (lf 32438747504683)) (node (lf 14564368581) (lf 990868890211549196) (lf 14564368581) (lf 14564368581)) (node (lf 16577781943) (lf 1044912086343712780) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537246853) (lf 981902379597906006) (lf 10537246853) (lf 10537246853)) (node (lf 1107989974220062870) (lf 14362001452) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8191345281055680184474) (lf 1062954526560845862) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8658034785) (lf 1062957271447273528) (lf 8658034785) (lf 8658034785))) (node (node (lf 31337759301641) (lf 8855446040869469945872) (lf 31337759301641) (lf 31337759301641)) (node (lf 1630279) (lf 9298167921729048674362) (lf 1630279) (lf 1630279)) (node (lf 876579) (lf 127556167467068) (lf 876579) (lf 876579)) (lf 3178809)) (node (node (lf 1564823) (lf 8855446045267516456984) (lf 1564823) (lf 1564823)) (node (lf 8191291231262545068174) (lf 122610042732607) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104396091627) (lf 990907373118521426) (lf 139104396091627) (lf 139104396091627)) (lf 3539297))) (node (node (node (lf 13355835527) (lf 107214597963820) (lf 13355835527) (lf 13355835527)) (node (lf 59927477723179) (lf 9298023796645367906344) (lf 59927477723179) (lf 59927477723179)) (node (lf 9076798002144061571270) (lf 14965735444) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389615707) (lf 120952453529620) (lf 8389615707) (lf 8389615707))) (node (node (lf 13892968591) (lf 8855121781696298680336) (lf 13892968591) (lf 13892968591)) (node (lf 94905178124558541550600218) (lf 1135026961187029036) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12839366271999406669852) (lf 1062942977796333610) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 3227913) (lf 1044949469739221052) (lf 3227913) (lf 3227913))) (node (node (lf 1946378251) (lf 10200907800) (lf 1946378251) (lf 1946378251)) (node (lf 12175256455500754599946) (lf 9150593972437638709312) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 6912794663) (lf 990899676537126980) (lf 6912794663) (lf 6912794663)) (lf 3227973)) (node (node (lf 10805813401) (lf 1008892084880769052) (lf 10805813401) (lf 10805813401)) (node (lf 132505178595473) (lf 882810539452432392) (lf 132505178595473) (lf 132505178595473)) (node (lf 16040911023) (lf 1062977068226936936) (lf 16040911023) (lf 16040911023)) (lf 3482023))) (node (node (node (lf 6198790635083801870468) (lf 1080971124630487086) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 4362461229) (lf 954858784151683116) (lf 4362461229) (lf 4362461229)) (node (lf 12691792317210438565912) (lf 122609640030228) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 68726792364093) (lf 1062963868517138452) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 936836693155233932) (lf 963849490866208784) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 532543) (lf 131953073193006) (lf 532543) (lf 532543)) (node (lf 139103053717661) (lf 107758515421240) (lf 139103053717661) (lf 139103053717661)) (lf 3375385)) (node (node (lf 33537050976269) (lf 7084387477402337886232) (lf 33537050976269) (lf 33537050976269)) (node (lf 15906611403) (lf 131955757547606) (lf 15906611403) (lf 15906611403)) (node (lf 13282196226605860044840) (lf 1004423676470984774) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3457359)) (node (node (lf 30239724199943) (lf 9297996768450533867548) (lf 30239724199943) (lf 30239724199943)) (node (lf 102158438020455122562727954) (lf 990866691188293640) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 132507124990184) (lf 936823494652919816) (lf 132507124990184) (lf 132507124990184)) (lf 3383707)))) (node (node (node (node (lf 1597573) (lf 878297595049787416) (lf 1597573) (lf 1597573)) (node (lf 57728185999399) (lf 8265105201110486532124) (lf 57728185999399) (lf 57728185999399)) (node (lf 46734814781461) (lf 891817738975625228) (lf 46734814781461) (lf 46734814781461)) (node (lf 2072789) (lf 8707628891700623392780) (lf 2072789) (lf 2072789))) (node (node (lf 1155085) (lf 14631329882) (lf 1155085) (lf 1155085)) (node (lf 11216124835161132302352) (lf 1135009369000722476) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 51133398278219) (lf 1004411579695415334) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056383) (lf 7969930282029413957674) (lf 2056383) (lf 2056383))) (node (node (lf 5838675991) (lf 113259361976336) (lf 5838675991) (lf 5838675991)) (node (lf 1614019) (lf 136351656640566) (lf 1614019) (lf 1614019)) (node (lf 123709622460577) (lf 129757338239032) (lf 123709622460577) (lf 123709622460577)) (lf 3522861)) (node (node (lf 778263) (lf 7896161310237346398232) (lf 778263) (lf 778263)) (node (lf 44535523139655) (lf 8855446078252865290324) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040943819) (lf 945870277333106768) (lf 16040943819) (lf 16040943819)) (lf 3391835))) (node (node (node (lf 13221568645) (lf 878307490923020316) (lf 13221568645) (lf 13221568645)) (node (lf 102816082649227) (lf 7822203205952626606120) (lf 102816082649227) (lf 102816082649227)) (node (lf 48934106587159) (lf 1044957718492545036) (lf 48934106587159) (lf 48934106587159)) (node (lf 66527500640313) (lf 91263223513108) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 3154239499) (lf 1008926176385433690) (lf 3154239499) (lf 3154239499)) (node (lf 31339772715033) (lf 16643981356) (lf 31339772715033) (lf 31339772715033)) (node (lf 1810525) (lf 1004410480452206634) (lf 1810525) (lf 1810525)) (node (lf 8657838145) (lf 990907372917112888) (lf 8657838145) (lf 8657838145))) (node (node (lf 48932092846089) (lf 8043483061248158040088) (lf 48932092846089) (lf 48932092846089)) (node (lf 12027736546106338197510) (lf 131954281152576) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1892547) (lf 891820491177246788) (lf 1892547) (lf 1892547)) (lf 3359035)) (node (node (lf 8191210140627507527822) (lf 9298239960631389061144) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1712209) (lf 1004379691844468744) (lf 1712209) (lf 1712209)) (node (lf 138554573168874) (lf 990910678095855704) (lf 138554573168874) (lf 138554573168874)) (lf 3178857))) (node (node (node (lf 1122313) (lf 116561319460908) (lf 1122313) (lf 1122313)) (node (lf 7315234829) (lf 123156577386536) (lf 7315234829) (lf 7315234829)) (node (lf 9076798001593970114710) (lf 14965768212) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599003) (lf 108856349261844) (lf 16980599003) (lf 16980599003))) (node (node (lf 44531361882121) (lf 7084252365015470014480) (lf 44531361882121) (lf 44531361882121)) (node (lf 1126004372998013082) (lf 1117024657037197356) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 123709890977949) (lf 122608834625586) (lf 123709890977949) (lf 123709890977949)) (node (lf 3178765) (lf 990910671452045372) (lf 3178765) (lf 3178765))) (node (node (lf 6107389979) (lf 1080947480969183256) (lf 6107389979) (lf 6107389979)) (node (lf 14698537163) (lf 117661569302606) (lf 14698537163) (lf 14698537163)) (node (lf 15638257831) (lf 1044957722250641476) (lf 15638257831) (lf 15638257831)) (lf 3162439)) (node (node (lf 10805780625) (lf 6862972507520915324956) (lf 10805780625) (lf 10805780625)) (node (lf 132506252353681) (lf 891787499385962504) (lf 132506252353681) (lf 132506252353681)) (node (lf 7584211053) (lf 630578718649188360) (lf 7584211053) (lf 7584211053)) (lf 3449251))) (node (node (node (lf 756688309946753158) (lf 1008913531129298998) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 3154452497) (lf 1135002771930857516) (lf 3154452497) (lf 3154452497)) (node (lf 136903762043093) (lf 120952655151124) (lf 136903762043093) (lf 136903762043093)) (node (lf 114852675792889672121417788) (lf 1062970465587003412) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 3422724115) (lf 1134986279256424464) (lf 3422724115) (lf 3422724115)) (node (lf 1581247) (lf 8265096203806836424750) (lf 1581247) (lf 1581247)) (node (lf 794719) (lf 122608834625592) (lf 794719) (lf 794719)) (lf 3391773)) (node (node (lf 85837127537679366701088780) (lf 8043645190834743672856) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 15906513093) (lf 136354072559706) (lf 15906513093) (lf 15906513093)) (node (lf 136905372803241) (lf 1062958370959122502) (lf 136905372803241) (lf 136905372803241)) (lf 3244369)) (node (node (lf 88859811120682653817520134) (lf 8043645193033766928412) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 133605361361107) (lf 1044957718224109576) (lf 133605361361107) (lf 133605361361107)) (node (lf 8255332435) (lf 990866690986704904) (lf 8255332435) (lf 8255332435)) (lf 3539327))))) (node (node (node (node (node (lf 90117) (lf 878307490117713936) (lf 90117) (lf 90117)) (node (lf 127005875314855) (lf 117658213859356) (lf 127005875314855) (lf 127005875314855)) (node (lf 8929206034056162730178) (lf 122604941901836) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577880275) (lf 8117540244724680163336) (lf 16577880275) (lf 16577880275))) (node (node (lf 5033271307) (lf 13087801408) (lf 5033271307) (lf 5033271307)) (node (lf 4362444841) (lf 1008906378532012076) (lf 4362444841) (lf 4362444841)) (node (lf 136904298930389) (lf 129749620613140) (lf 136904298930389) (lf 136904298930389)) (node (lf 139105000063196) (lf 1044926379994841126) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 14161240211) (lf 7084369458605781860368) (lf 14161240211) (lf 14161240211)) (node (lf 4362575929) (lf 9298167915131978907694) (lf 4362575929) (lf 4362575929)) (node (lf 1827035) (lf 122609640030264) (lf 1827035) (lf 1827035)) (lf 3473695)) (node (node (lf 87971467575436) (lf 113259898847256) (lf 87971467575436) (lf 87971467575436)) (node (lf 15906611397) (lf 136355548954736) (lf 15906611397) (lf 15906611397)) (node (lf 1925227) (lf 1004418179181199434) (lf 1925227) (lf 1925227)) (lf 3342675))) (node (node (node (lf 1597579) (lf 954870333587488792) (lf 1597579) (lf 1597579)) (node (lf 57728185999369) (lf 9298167905236374257692) (lf 57728185999369) (lf 57728185999369)) (node (lf 12544200349672429731860) (lf 936853735249412108) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 16712130803) (lf 1062926485121597452) (lf 16712130803) (lf 16712130803))) (node (node (lf 9887652997286160605188) (lf 954876383787122766) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 31339772796967) (lf 981890277923356716) (lf 31339772796967) (lf 31339772796967)) (node (lf 104576584825608357357895706) (lf 1004418176765280294) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1958079) (lf 111055640952888) (lf 1958079) (lf 1958079))) (node (node (lf 12282175639) (lf 136349106503696) (lf 12282175639) (lf 12282175639)) (node (lf 1459221260487139394) (lf 105565599039546) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1013431976446263456) (lf 114355585286204) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3227955)) (node (node (lf 1564833) (lf 8043744270026546003992) (lf 1564833) (lf 1564833)) (node (lf 100949364644900102929432590) (lf 9150593984532266614870) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1941613) (lf 1004423677142073424) (lf 1941613) (lf 1941613)) (lf 3318163))) (node (node (node (lf 2617319431) (lf 1008913529384468508) (lf 2617319431) (lf 2617319431)) (node (lf 128654538793098) (lf 100066832859176) (lf 128654538793098) (lf 128654538793098)) (node (lf 103367511432038939215151126) (lf 122606686879764) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13872528070709319761976) (lf 4026990612) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 9731956871) (lf 1117024662070427760) (lf 9731956871) (lf 9731956871)) (node (lf 66524816023577) (lf 1008922871206674476) (lf 66524816023577) (lf 66524816023577)) (node (lf 51133398294557) (lf 936842187357421610) (lf 51133398294557) (lf 51133398294557)) (node (lf 3285391) (lf 1044942872669356092) (lf 3285391) (lf 3285391))) (node (node (lf 87971199107208) (lf 7084306412609045069848) (lf 87971199107208) (lf 87971199107208)) (node (lf 963883583311200390) (lf 8043735284817523802176) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7315726437) (lf 1004413780731969604) (lf 7315726437) (lf 7315726437)) (lf 3408193)) (node (node (lf 6509830173) (lf 819740897712635932) (lf 6509830173) (lf 6509830173)) (node (lf 1513262256791076880) (lf 1004393985495842824) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16175194347) (lf 1062968272133914712) (lf 16175194347) (lf 16175194347)) (lf 3342697))) (node (node (node (lf 9740061028098951421958) (lf 878304193596047406) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 91277957943849737030778894) (lf 9150666016837537234984) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 66526963769431) (lf 108858027065364) (lf 66526963769431) (lf 66526963769431)) (node (lf 16846250171) (lf 120952453562388) (lf 16846250171) (lf 16846250171))) (node (node (lf 114908697059469) (lf 92368640737296) (lf 114908697059469) (lf 114908697059469)) (node (lf 68723570860077) (lf 7822284274044454305838) (lf 68723570860077) (lf 68723570860077)) (node (lf 15101305045) (lf 122610311200818) (lf 15101305045) (lf 15101305045)) (node (lf 3326221) (lf 8707773037675025088580) (lf 3326221) (lf 3326221))) (node (node (lf 12550627475) (lf 6863008534118911098904) (lf 12550627475) (lf 12550627475)) (node (lf 14027415749) (lf 117661971955796) (lf 14027415749) (lf 14027415749)) (node (lf 15503777959) (lf 909835982755938374) (lf 15503777959) (lf 15503777959)) (lf 3162443)) (node (node (lf 15101075617) (lf 7084369465202851627036) (lf 15101075617) (lf 15101075617)) (node (lf 50033483997203) (lf 936823495659749384) (lf 50033483997203) (lf 50033483997203)) (node (lf 7584194641) (lf 972852292208459784) (lf 7584194641) (lf 7584194641)) (lf 3375485)))) (node (node (node (node (lf 90119) (lf 981891930814890000) (lf 90119) (lf 90119)) (node (lf 1035927981128999046) (lf 138548935098396) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 8929206034056095482002) (lf 122604942147596) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2040051) (lf 76969840640012) (lf 2040051) (lf 2040051))) (node (node (lf 9597722763) (lf 1080971125838446656) (lf 9597722763) (lf 9597722763)) (node (lf 7583834157) (lf 864793387331960876) (lf 7583834157) (lf 7583834157)) (node (lf 1117015867454570708) (lf 105014500933670) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 1007735) (lf 93462515351594) (lf 1007735) (lf 1007735))) (node (node (lf 83418980732527781374738436) (lf 105562780467216) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1581246) (lf 7822284278442500816950) (lf 1581246) (lf 1581246)) (node (lf 53332555800657) (lf 122610042732600) (lf 53332555800657) (lf 53332555800657)) (lf 3309863)) (node (node (lf 120956816408716) (lf 123155503644696) (lf 120956816408716) (lf 120956816408716)) (node (lf 1062970472298791108) (lf 8265105228598277226574) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 7315742763) (lf 990902975072010314) (lf 7315742763) (lf 7315742763)) (lf 3408215))) (node (node (node (lf 1409359877) (lf 1080971123154092056) (lf 1409359877) (lf 1409359877)) (node (lf 15637749897) (lf 11274649640) (lf 15637749897) (lf 15637749897)) (node (lf 14832804051) (lf 972882532268441612) (lf 14832804051) (lf 14832804051)) (node (lf 16577880279) (lf 945832893065166860) (lf 16577880279) (lf 16577880279))) (node (node (lf 86321394720901) (lf 1008922877850550356) (lf 86321394720901) (lf 86321394720901)) (node (lf 104465886920854) (lf 1135012667535654956) (lf 104465886920854) (lf 104465886920854)) (node (lf 138003407855819) (lf 1004423674323501094) (lf 138003407855819) (lf 138003407855819)) (node (lf 8658067553) (lf 127550328635448) (lf 8658067553) (lf 8658067553))) (node (node (lf 12282159239) (lf 8265105194513416765456) (lf 12282159239) (lf 12282159239)) (node (lf 11953940565910645915652) (lf 123157785346106) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 827427) (lf 122610042732604) (lf 827427) (lf 827427)) (lf 3359031)) (node (node (lf 1564827) (lf 8265123213309972791320) (lf 1564827) (lf 1564827)) (node (lf 131405532717255) (lf 14965792788) (lf 131405532717255) (lf 131405532717255)) (node (lf 13429788193594314407980) (lf 1062963874087403600) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3473761))) (node (node (node (lf 11208302727) (lf 107213658357800) (lf 11208302727) (lf 11208302727)) (node (lf 3020251149) (lf 8265006128515753967656) (lf 3020251149) (lf 3020251149)) (node (lf 119311441649815) (lf 14965686292) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712016089) (lf 114354578456596) (lf 16712016089) (lf 16712016089))) (node (node (lf 13892706443) (lf 6715299469142098378768) (lf 13892706443) (lf 13892706443)) (node (lf 33539064487979) (lf 1008923970718318636) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725987057693) (lf 1044940128319766570) (lf 68725987057693) (lf 68725987057693)) (node (lf 3350935) (lf 972888576092618812) (lf 3350935) (lf 3350935))) (node (node (lf 972865490711134344) (lf 783709901133545496) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1663051) (lf 8265123235300205346880) (lf 1663051) (lf 1663051)) (node (lf 7047274567) (lf 1004418178778546244) (lf 7047274567) (lf 7047274567)) (lf 3547567)) (node (node (lf 4362346513) (lf 927827290380140572) (lf 4362346513) (lf 4362346513)) (node (lf 16174948559) (lf 122604673761288) (lf 16174948559) (lf 16174948559)) (node (lf 16040943823) (lf 1044957723861254236) (lf 16040943823) (lf 16040943823)) (lf 3309933))) (node (node (node (lf 84122371432581) (lf 954870335063883822) (lf 84122371432581) (lf 84122371432581)) (node (lf 1071961176664260750) (lf 864786790262095916) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 53332287332377) (lf 114355585286164) (lf 53332287332377) (lf 53332287332377)) (node (lf 68727732019293) (lf 990899676335603732) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 720655664502898824) (lf 864770297587662864) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 68723839311901) (lf 9298023799943902789678) (lf 68723839311901) (lf 68723839311901)) (node (lf 139103322218653) (lf 129757338239026) (lf 139103322218653) (lf 139103322218653)) (lf 3277077)) (node (node (lf 14698373275) (lf 8855256894083166552088) (lf 14698373275) (lf 14698373275)) (node (lf 14832722117) (lf 136353669906516) (lf 14832722117) (lf 14832722117)) (node (lf 13282196226605860044900) (lf 1004418178912763974) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3293515)) (node (node (lf 1384581) (lf 7084387479601361141788) (lf 1384581) (lf 1384581)) (node (lf 102158438020456222141603906) (lf 972852292678778888) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 132507192074449) (lf 74770817679368) (lf 132507192074449) (lf 132507192074449)) (lf 3506557)))) (node (node (node (node (lf 1106053) (lf 1135014318145765392) (lf 1106053) (lf 1106053)) (node (lf 2751782921) (lf 8265096193911231774748) (lf 2751782921) (lf 2751782921)) (node (lf 48933972369429) (lf 882810539720867852) (lf 48933972369429) (lf 48933972369429)) (node (lf 16980582613) (lf 765688906225369100) (lf 16980582613) (lf 16980582613))) (node (node (lf 11476885643) (lf 14227767331) (lf 11476885643) (lf 11476885643)) (node (lf 7583637521) (lf 1008908577555300396) (lf 7583637521) (lf 7583637521)) (node (lf 1117015867454570648) (lf 105014501015590) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 2056439) (lf 1062942977796046890) (lf 2056439) (lf 2056439))) (node (node (lf 10182981046451145187332) (lf 8855301925681393827856) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 581699) (lf 9298023804341949300790) (lf 581699) (lf 581699)) (node (lf 106390194929471083827036192) (lf 127558314950712) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 3260715)) (node (node (lf 778273) (lf 7822347312344609701912) (lf 778273) (lf 778273)) (node (lf 1062970471896088716) (lf 8265123246295321624660) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16846266603) (lf 1044957722653294666) (lf 16846266603) (lf 16846266603)) (lf 3211609))) (node (node (node (lf 4630683653) (lf 1135014318682636312) (lf 4630683653) (lf 4630683653)) (node (lf 90068884532267570048622626) (lf 1134999473395957800) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 14832804037) (lf 1004423672578670604) (lf 14832804037) (lf 14832804037)) (node (lf 16577650871) (lf 1062926485121630220) (lf 16577650871) (lf 16577650871))) (node (node (lf 702640716170477700) (lf 1008923977362178134) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 35737953558569) (lf 14630469676) (lf 35737953558569) (lf 35737953558569)) (node (lf 9224371956933029675162) (lf 1062940778773078054) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8658034753) (lf 972888576092618808) (lf 8658034753) (lf 8658034753))) (node (node (lf 31337759285257) (lf 702645107706527768) (lf 31337759285257) (lf 31337759285257)) (node (lf 47834057990151) (lf 113262583201856) (lf 47834057990151) (lf 47834057990151)) (node (lf 106994141370981130044981282) (lf 127550328922172) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3277113)) (node (node (lf 1826967) (lf 9150593950447406153752) (lf 1826967) (lf 1826967)) (node (lf 8781650092566125297806) (lf 127558314950719) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175177963) (lf 1004423677276291154) (lf 16175177963) (lf 16175177963)) (lf 3162467))) (node (node (node (lf 13355901063) (lf 107214866432044) (lf 13355901063) (lf 13355901063)) (node (lf 59926403964941) (lf 113260972589096) (lf 59926403964941) (lf 59926403964941)) (node (lf 8191327264458147414166) (lf 4228349972) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8389615675) (lf 127550328602644) (lf 8389615675) (lf 8389615675))) (node (node (lf 1187857) (lf 9150269686876188377104) (lf 1187857) (lf 1187857)) (node (lf 104466155389082) (lf 1080987063388209196) (lf 104466155389082) (lf 104466155389082)) (node (lf 12839492374438441861148) (lf 14965768242) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 3260681) (lf 1062963868517138492) (lf 3260681) (lf 3260681))) (node (node (lf 3959660571) (lf 954846689523761176) (lf 3959660571) (lf 3959660571)) (node (lf 12175328513094792527882) (lf 9298167925027583557696) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040927463) (lf 1004423676336767044) (lf 16040927463) (lf 16040927463)) (lf 3260741)) (node (node (lf 10805813393) (lf 1080949679992438812) (lf 10805813393) (lf 10805813393)) (node (lf 16175079633) (lf 882780300131205128) (lf 16175079633) (lf 16175079633)) (node (lf 16040714415) (lf 1062977062656868447) (lf 16040714415) (lf 16040714415)) (lf 3252619))) (node (node (node (lf 684626317392527492) (lf 1135014320159031342) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 3154485265) (lf 1008901980485435436) (lf 3154485265) (lf 3154485265)) (node (lf 103972048137830297584173080) (lf 118760074313748) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 14020102025499227553884) (lf 990907372917112852) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 936836693155233928) (lf 1008885487811002384) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 516155) (lf 136351119769646) (lf 516155) (lf 516155)) (node (lf 16980353181) (lf 122608700391480) (lf 16980353181) (lf 16980353181)) (lf 3408153)) (node (node (lf 51129237020685) (lf 8043618169236979400728) (lf 51129237020685) (lf 51129237020685)) (node (lf 14832722061) (lf 136353804124246) (lf 14832722061) (lf 14832722061)) (node (lf 13282196226605860028456) (lf 1044943978019749958) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3490127)) (node (node (lf 88858040197222780681601030) (lf 105563585773596) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 120410953392339) (lf 1004423672310235144) (lf 120410953392339) (lf 120410953392339)) (node (lf 132507124990160) (lf 972852292208754696) (lf 132507124990160) (lf 132507124990160)) (lf 3408255)))) (node (node (node (node (lf 1138823) (lf 878304192119652376) (lf 1138823) (lf 1138823)) (node (lf 57727112241161) (lf 9298122869240100470812) (lf 57727112241161) (lf 57727112241161)) (node (lf 51133264076869) (lf 891789698409218060) (lf 51133264076869) (lf 51133264076869)) (node (lf 138555110080724) (lf 76969840934924) (lf 138555110080724) (lf 138555110080724))) (node (node (lf 9887580933094851559428) (lf 15033983072) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11216124835160998084624) (lf 12885426220) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 51133398278171) (lf 909818390569893926) (lf 51133398278171) (lf 51133398278171)) (node (lf 2023663) (lf 118753161838642) (lf 2023663) (lf 2023663))) (node (node (lf 3691175955) (lf 117657408552976) (lf 3691175955) (lf 3691175955)) (node (lf 1630403) (lf 8855392018564662329398) (lf 1630403) (lf 1630403)) (node (lf 1013431976714764496) (lf 107764957872188) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3359023)) (node (node (lf 86441664369572614215221262) (lf 8043735262827291246616) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 61028331806795) (lf 9150593983432754987092) (lf 61028331806795) (lf 61028331806795)) (node (lf 16040943787) (lf 1004418179583852624) (lf 16040943787) (lf 16040943787)) (lf 3539291))) (node (node (node (lf 1155205) (lf 13087506460) (lf 1155205) (lf 1155205)) (node (lf 129205167055019) (lf 8264925063722461151272) (lf 129205167055019) (lf 129205167055019)) (node (lf 48934106488855) (lf 1062954524816015372) (lf 48934106488855) (lf 48934106488855)) (node (lf 13872528070710259417176) (lf 91263491948564) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 5301723147) (lf 1117012567442522202) (lf 5301723147) (lf 5301723147)) (node (lf 66524279136297) (lf 16912449580) (lf 66524279136297) (lf 66524279136297)) (node (lf 53332555817045) (lf 891817740988891178) (lf 53332555817045) (lf 53332555817045)) (node (lf 3162371) (lf 990910671452045368) (lf 3162371) (lf 3162371))) (node (node (lf 84628054144109948558278664) (lf 8264843990133075312664) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 12027736550504384708614) (lf 136352327729216) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1990891) (lf 891820484734795844) (lf 1990891) (lf 1990891)) (lf 3506491)) (node (node (lf 1318945) (lf 9298275989428408090648) (lf 1318945) (lf 1318945)) (node (lf 62128917192783) (lf 105012487421960) (lf 62128917192783) (lf 62128917192783)) (node (lf 1957999) (lf 990910671653404760) (lf 1957999) (lf 1957999)) (lf 3211625))) (node (node (node (lf 22541666230281) (lf 119859854393388) (lf 22541666230281) (lf 22541666230281)) (node (lf 59927477723149) (lf 131952670539816) (lf 59927477723149) (lf 59927477723149)) (node (lf 1777753) (lf 107764957872148) (lf 1777753) (lf 1777753)) (node (lf 16980598971) (lf 111055640952852) (lf 16980598971) (lf 16980598971))) (node (node (lf 5435957261) (lf 7822122127965194256400) (lf 5435957261) (lf 5435957261)) (node (lf 35738222026797) (lf 1135039055815114796) (lf 35738222026797) (lf 35738222026797)) (node (lf 14832853205) (lf 111057050353714) (lf 14832853205) (lf 14832853205)) (node (lf 3195149) (lf 1062968266563715132) (lf 3195149) (lf 3195149))) (node (node (lf 10537361555) (lf 1116976278525018136) (lf 10537361555) (lf 10537361555)) (node (lf 15772278987) (lf 119860592590926) (lf 15772278987) (lf 15772278987)) (node (lf 16040911047) (lf 1062957277017636932) (lf 16040911047) (lf 16040911047)) (lf 3211591)) (node (node (lf 12953329817) (lf 7084333436405832597532) (lf 12953329817) (lf 12953329817)) (node (lf 1080987069898670224) (lf 1004411577682149384) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 7584211049) (lf 7969624018563054534664) (lf 7584211049) (lf 7584211049)) (lf 3506553))) (node (node (node (lf 756688309946753156) (lf 1080971125167358006) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 7583686697) (lf 837769590141796396) (lf 7583686697) (lf 7583686697)) (node (lf 119311441764505) (lf 122610311200788) (lf 119311441764505) (lf 119311441764505)) (node (lf 14020102025498287898684) (lf 1062977062656868372) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 5570207763) (lf 7084333429808762830864) (lf 5570207763) (lf 5570207763)) (node (lf 1564859) (lf 9298113871936450363438) (lf 1564859) (lf 1564859)) (node (lf 778331) (lf 111057050353720) (lf 778331) (lf 778331)) (lf 3490077)) (node (node (lf 85837127663781805736280084) (lf 8265006119719660945432) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 14027366541) (lf 138553095848026) (lf 14027366541) (lf 14027366541)) (node (lf 136355549880550) (lf 936859785985917002) (lf 136355549880550) (lf 136355549880550)) (lf 3162451)) (node (node (lf 100617059377319) (lf 8265006121918684200988) (lf 100617059377319) (lf 100617059377319)) (node (lf 120410819158163) (lf 1062954524547579912) (lf 120410819158163) (lf 120410819158163)) (node (lf 7718199347) (lf 1062924286098374664) (lf 7718199347) (lf 7718199347)) (lf 878285499884830736))))) (node (node (node (node (node (lf 155653) (lf 13087408144) (lf 155653) (lf 155653)) (node (lf 819750800968704134) (lf 119857237147676) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 8043744303020015894674) (lf 860278797688422412) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16846315731) (lf 8560262102494514708488) (lf 16846315731) (lf 16846315731))) (node (node (lf 2885902347) (lf 954870336271843392) (lf 2885902347) (lf 2885902347)) (node (lf 3020234769) (lf 1080963973643681836) (lf 3020234769) (lf 3020234769)) (node (lf 123709622493337) (lf 129757338238996) (lf 123709622493337) (lf 123709622493337)) (node (lf 1056887) (lf 1062940778772758566) (lf 1056887) (lf 1056887))) (node (node (lf 115459056910483) (lf 8855256889685120040976) (lf 115459056910483) (lf 115459056910483)) (node (lf 8657575993) (lf 7084387493895012302902) (lf 8657575993) (lf 8657575993)) (node (lf 1827031) (lf 118753161895992) (lf 1827031) (lf 1827031)) (lf 3490079)) (node (node (lf 990879889489084556) (lf 116558433779736) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 14832672909) (lf 138554572243056) (lf 14832672909) (lf 14832672909)) (node (lf 7449976939) (lf 972888583004946506) (lf 7449976939) (lf 7449976939)) (lf 3391829))) (node (node (node (lf 1597587) (lf 963877532842246168) (lf 1597587) (lf 1597587)) (node (lf 11342766217) (lf 783718697226567720) (lf 11342766217) (lf 11342766217)) (node (lf 119311307530437) (lf 936825694683004940) (lf 119311307530437) (lf 119311307530437)) (node (lf 16712130791) (lf 882782497342455820) (lf 16712130791) (lf 16712130791))) (node (node (lf 86321394720907) (lf 963883583041880142) (lf 86321394720907) (lf 86321394720907)) (node (lf 31339772698647) (lf 1008911876090232876) (lf 31339772698647) (lf 31339772698647)) (node (lf 121510733439179) (lf 972868785353195558) (lf 121510733439179) (lf 121510733439179)) (node (lf 1126035162746568894) (lf 114354578489400) (lf 1126035162746568894) (lf 1126035162746568894))) (node (node (lf 14429659287) (lf 138548129792016) (lf 14429659287) (lf 14429659287)) (node (lf 1459212463387459588) (lf 7822284280641524072506) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 843877) (lf 122609640030268) (lf 843877) (lf 843877)) (lf 3277107)) (node (node (lf 1826977) (lf 8265105198911463276568) (lf 1826977) (lf 1826977)) (node (lf 114912858300615) (lf 9298167937122211463254) (lf 114912858300615) (lf 114912858300615)) (node (lf 68727060930605) (lf 1044949475577888848) (lf 68727060930605) (lf 68727060930605)) (lf 3375457))) (node (node (node (lf 4764803079) (lf 1080971123422527516) (lf 4764803079) (lf 4764803079)) (node (lf 128655344099466) (lf 9150404808059149271080) (lf 128655344099466) (lf 128655344099466)) (node (lf 119311441748167) (lf 105014769303572) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712130793) (lf 107756703383572) (lf 16712130793) (lf 16712130793))) (node (node (lf 11745239183) (lf 1135039060579942512) (lf 11745239183) (lf 11745239183)) (node (lf 66524279021593) (lf 1080980466318344236) (lf 66524279021593) (lf 66524279021593)) (node (lf 68725718605853) (lf 972882534281707562) (lf 68725718605853) (lf 68725718605853)) (node (lf 3293443) (lf 1062957271447273532) (lf 3293443) (lf 3293443))) (node (node (lf 972865490711134344) (lf 92369177608216) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1035941177349128326) (lf 8265096213702441074752) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7047258181) (lf 936856487451033668) (lf 7047258181) (lf 7047258181)) (lf 3440961)) (node (node (lf 2214797329) (lf 837755296490553372) (lf 2214797329) (lf 2214797329)) (node (lf 1513271052884099088) (lf 860280996443275272) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16175194343) (lf 1062968266563772504) (lf 16175194343) (lf 16175194343)) (lf 3178861))) (node (node (node (lf 9740061028098951421956) (lf 878307492130979886) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 96218744414351) (lf 9298239969427482083368) (lf 96218744414351) (lf 96218744414351)) (node (lf 53332287348761) (lf 122608834625556) (lf 53332287348761) (lf 53332287348761)) (node (lf 16846119099) (lf 127550328635412) (lf 16846119099) (lf 16846119099))) (node (node (lf 114908697043081) (lf 8855193839290336739344) (lf 114908697043081) (lf 114908697043081)) (node (lf 68723570860061) (lf 8043645202929371578414) (lf 68723570860061) (lf 68723570860061)) (node (lf 123709890928797) (lf 127556167467058) (lf 123709890928797) (lf 123709890928797)) (lf 3178773)) (node (node (lf 14698111123) (lf 7084369463003828371480) (lf 14698111123) (lf 14698111123)) (node (lf 14832771275) (lf 119860995244116) (lf 14832771275) (lf 14832771275)) (node (lf 9076870068535266164902) (lf 936857586962661446) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3195211)) (node (node (lf 319523) (lf 7822239228152575868956) (lf 319523) (lf 319523)) (node (lf 63228026216531) (lf 945830694914506760) (lf 63228026216531) (lf 63228026216531)) (node (lf 7584161873) (lf 747672308692598792) (lf 7584161873) (lf 7584161873)) (lf 3391869)))) (node (node (node (node (lf 155655) (lf 1080943082922598416) (lf 155655) (lf 155655)) (node (lf 1035927981531652230) (lf 8043708243428550230044) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1744981) (lf 105012756152332) (lf 1744981) (lf 1744981)) (node (lf 16980533461) (lf 936825693675880460) (lf 16980533461) (lf 16980533461))) (node (node (lf 10403029131) (lf 1116999922857476160) (lf 10403029131) (lf 10403029131)) (node (lf 7583670289) (lf 12482723884) (lf 7583670289) (lf 7583670289)) (node (lf 1008925627905638552) (lf 122606686978086) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 1007711) (lf 972870983906426922) (lf 1007711) (lf 1007711))) (node (node (lf 10182981046451145187346) (lf 7822284257551779889168) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 12953567392) (lf 8265006136212335362102) (lf 12953567392) (lf 12953567392)) (node (lf 106390194929471084095537232) (lf 122610311200824) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3162411)) (node (node (lf 120957017759884) (lf 131951596797976) (lf 120957017759884) (lf 120957017759884)) (node (lf 990906280788394124) (lf 8855401038958056620110) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 8255266891) (lf 1004423676739420234) (lf 8255266891) (lf 8255266891)) (lf 3424599))) (node (node (node (lf 4630585349) (lf 1116999920173121560) (lf 4630585349) (lf 4630585349)) (node (lf 127554691580040) (lf 1008898681950535720) (lf 127554691580040) (lf 127554691580040)) (node (lf 14295916741) (lf 972854491702034444) (lf 14295916741) (lf 14295916741)) (node (lf 16577880247) (lf 972854491232043020) (lf 16577880247) (lf 16577880247))) (node (node (lf 9731940485) (lf 1080980471888609364) (lf 9731940485) (lf 9731940485)) (node (lf 135252682399910) (lf 13825065004) (lf 135252682399910) (lf 135252682399910)) (node (lf 120410684874907) (lf 1044926379995160614) (lf 120410684874907) (lf 120410684874907)) (node (lf 8658067521) (lf 129749620326456) (lf 8658067521) (lf 8658067521))) (node (node (lf 14429905047) (lf 8855401004873196158992) (lf 14429905047) (lf 14429905047)) (node (lf 14295801989) (lf 8265105217603160948794) (lf 14295801989) (lf 14295801989)) (node (lf 876647) (lf 120952655151164) (lf 876647) (lf 876647)) (lf 3506487)) (node (node (lf 1826971) (lf 9150566928849641881624) (lf 1826971) (lf 1826971)) (node (lf 131405532684431) (lf 122606687084582) (lf 131405532684431) (lf 131405532684431)) (node (lf 13429788191944845590572) (lf 1062963868517261392) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3490145))) (node (node (node (lf 13355786375) (lf 13087604776) (lf 13355786375) (lf 13355786375)) (node (lf 7315234859) (lf 8855301938875533361192) (lf 7315234859) (lf 7315234859)) (node (lf 135804116164807) (lf 4228317204) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905708339416) (lf 115454224302100) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 11745222791) (lf 7084234350616960499728) (lf 11745222791) (lf 11745222791)) (node (lf 67623924949035) (lf 1135024762163740716) (lf 67623924949035) (lf 67623924949035)) (node (lf 68725718556701) (lf 1044957720505810986) (lf 68725718556701) (lf 68725718556701)) (node (lf 3178761) (lf 972891874627551292) (lf 3178761) (lf 3178761))) (node (node (lf 118757994471560) (lf 819738698689380376) (lf 118757994471560) (lf 118757994471560)) (node (lf 50033081278475) (lf 9298140903429819285568) (lf 50033081278475) (lf 50033081278475)) (node (lf 7047274535) (lf 972885278027612228) (lf 7047274535) (lf 7047274535)) (lf 3178821)) (node (node (lf 6509830161) (lf 954848888547016732) (lf 6509830161) (lf 6509830161)) (node (lf 14027448465) (lf 74773166522376) (lf 14027448465) (lf 14027448465)) (node (lf 16040943791) (lf 1062970465587028060) (lf 16040943791) (lf 16040943791)) (lf 3342701))) (node (node (node (lf 92918464454789) (lf 963877534318641198) (lf 92918464454789) (lf 92918464454789)) (node (lf 1071961176664227982) (lf 11677319212) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 66526426865689) (lf 122609505796116) (lf 66526426865689) (lf 66526426865689)) (node (lf 68727731888189) (lf 990906273405468692) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 7674566190327676371080) (lf 9664036880) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 68723570745373) (lf 116559910174766) (lf 68723570745373) (lf 68723570745373)) (node (lf 16980353237) (lf 14965768248) (lf 16980353237) (lf 16980353237)) (lf 3293461)) (node (node (lf 1286173) (lf 9150404799263056248856) (lf 1286173) (lf 1286173)) (node (lf 15906463941) (lf 119861129461846) (lf 15906463941) (lf 15906463941)) (node (lf 13282160193960349040680) (lf 1004421477447696454) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3342667)) (node (node (lf 1376388) (lf 102265050841116) (lf 1376388) (lf 1376388)) (node (lf 102157552558725185994768402) (lf 1004421473286946824) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 132507057856721) (lf 882780298319167496) (lf 132507057856721) (lf 132507057856721)) (lf 3539325)))) (node (node (node (node (lf 1138821) (lf 878287699444989976) (lf 1138821) (lf 1138821)) (node (lf 7046766631) (lf 9298113862040845713436) (lf 7046766631) (lf 7046766631)) (node (lf 51132995625029) (lf 882782499154460684) (lf 51132995625029) (lf 51132995625029)) (node (lf 2072825) (lf 765688906493804556) (lf 2072825) (lf 2072825))) (node (node (lf 13624369291) (lf 14228676692) (lf 13624369291) (lf 13624369291)) (node (lf 7583834129) (lf 1080966172666970156) (lf 7583834129) (lf 7583834129)) (node (lf 1117015867454554264) (lf 882796792805621798) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 2056431) (lf 7969885246033140170794) (lf 2056431) (lf 2056431))) (node (node (lf 1237015) (lf 9150449830861283524624) (lf 1237015) (lf 1237015)) (node (lf 614467) (lf 119858981978166) (lf 614467) (lf 614467)) (node (lf 123709890961617) (lf 129755190755384) (lf 123709890961617) (lf 123709890961617)) (lf 3309867)) (node (node (lf 221207) (lf 8855364980474223640600) (lf 221207) (lf 221207)) (node (lf 1062970472298741900) (lf 8855419056655101018196) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 15906726091) (lf 1062960575552520266) (lf 15906726091) (lf 15906726091)) (lf 3277145))) (node (node (node (lf 9463472261) (lf 107212853051420) (lf 9463472261) (lf 9463472261)) (node (lf 90068884478223274941366282) (lf 7084333443002902364200) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 990910679573217476) (lf 1044940126306500620) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 2039929) (lf 8117504218126684389388) (lf 2039929) (lf 2039929))) (node (node (lf 3154255887) (lf 1117010368419266646) (lf 3154255887) (lf 3154255887)) (node (lf 35737953558553) (lf 15033172012) (lf 35737953558553) (lf 35737953558553)) (node (lf 9224371956933029609626) (lf 1062972118746890278) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8657969249) (lf 1044949469739221048) (lf 8657969249) (lf 8657969249))) (node (node (lf 48929945329673) (lf 85772107743256) (lf 48929945329673) (lf 48929945329673)) (node (lf 12027736550504854511682) (lf 116561118134336) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1925351) (lf 127558314950716) (lf 1925351) (lf 1925351)) (lf 3309881)) (node (node (lf 1564815) (lf 9298167903037351002136) (lf 1564815) (lf 1564815)) (node (lf 8781650092566125265038) (lf 860264503768612872) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16980484331) (lf 1044957723190165586) (lf 16980484331) (lf 16980484331)) (lf 3309923))) (node (node (node (lf 13356032135) (lf 107215269134380) (lf 13356032135) (lf 13356032135)) (node (lf 4094009357) (lf 117659019165736) (lf 4094009357) (lf 4094009357)) (node (lf 9076798002144061571222) (lf 12818284564) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8255135803) (lf 129749620293652) (lf 8255135803) (lf 8255135803))) (node (node (lf 1140973577) (lf 9297843639466133225488) (lf 1140973577) (lf 1140973577)) (node (lf 137451705688234) (lf 1117015860944044076) (lf 137451705688234) (lf 137451705688234)) (node (lf 123709890978005) (lf 107764957872178) (lf 123709890978005) (lf 123709890978005)) (node (lf 3293449) (lf 1044950569250865212) (lf 3293449) (lf 3293449))) (node (node (lf 6107144219) (lf 963853888912719896) (lf 6107144219) (lf 6107144219)) (node (lf 12175328519691862294538) (lf 9150666030031676768320) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16577798375) (lf 1044942878508122180) (lf 16577798375) (lf 16577798375)) (lf 3293509)) (node (node (lf 12953329821) (lf 1116978477548273692) (lf 12953329821) (lf 12953329821)) (node (lf 15101206673) (lf 1004410478170505224) (lf 15101206673) (lf 15101206673)) (node (lf 8855513644349823500462) (lf 1062977070374420584) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3375481))) (node (node (node (lf 756683911430455428) (lf 13087719478) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 7583686701) (lf 1080959575597105196) (lf 7583686701) (lf 7583686701)) (node (lf 12691900407449987481624) (lf 118753631862804) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 14020102025499227553852) (lf 990910671452045332) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 936836693155217544) (lf 1080943082922672144) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 516151) (lf 138550143057966) (lf 516151) (lf 516151)) (node (lf 9298167940976811344028) (lf 108864469516344) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 3424537)) (node (node (lf 51131384569877) (lf 105563317338136) (lf 51131384569877) (lf 51131384569877)) (node (lf 15906463885) (lf 123159932829786) (lf 15906463885) (lf 15906463885)) (node (lf 136905372803303) (lf 1044957722384859206) (lf 136905372803303) (lf 136905372803303)) (lf 3539279)) (node (node (lf 88859811120685952419553314) (lf 7600923335263932383260) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 133605092925651) (lf 1044940126038065160) (lf 133605092925651) (lf 133605092925651)) (node (lf 132507124957392) (lf 1044909887320424456) (lf 132507124957392) (lf 132507124957392)) (lf 3441023)))) (node (node (node (node (lf 1204359) (lf 10200834072) (lf 1204359) (lf 1204359)) (node (lf 3825541129) (lf 8265123215508996046876) (lf 3825541129) (lf 3825541129)) (node (lf 51133264076821) (lf 1004411577950584844) (lf 51133264076821) (lf 51133264076821)) (node (lf 2023543) (lf 936825693676175372) (lf 2023543) (lf 2023543))) (node (node (lf 9887652990688889487364) (lf 16107724912) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11289668611578869858322) (lf 927847081589604396) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 50033349713947) (lf 1004413778718703654) (lf 50033349713947) (lf 50033349713947)) (node (lf 2023647) (lf 129749620326450) (lf 2023647) (lf 2023647))) (node (node (lf 5838921751) (lf 119856431841296) (lf 5838921751) (lf 5838921751)) (node (lf 1663171) (lf 8265105215404137693238) (lf 1663171) (lf 1663171)) (node (lf 8302034753247350751392) (lf 107758515421244) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3211569)) (node (node (lf 1319067) (lf 8265096191712208519192) (lf 1319067) (lf 1319067)) (node (lf 61028197556295) (lf 9298167936022699835476) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846250187) (lf 972891875097378896) (lf 16846250187) (lf 16846250187)) (lf 3178845))) (node (node (node (lf 13221601413) (lf 927848736091652124) (lf 13221601413) (lf 13221601413)) (node (lf 129204361715851) (lf 8855220874082240544808) (lf 129204361715851) (lf 129204361715851)) (node (lf 65426781003847) (lf 1062926485121916940) (lf 65426781003847) (lf 65426781003847)) (node (lf 13872528070710259286072) (lf 93462246801428) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 5301723143) (lf 1135026965952036954) (lf 5301723143) (lf 5301723143)) (node (lf 66524279136281) (lf 954876376337989676) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725987057755) (lf 909832139498405930) (lf 68725987057755) (lf 68725987057755)) (node (lf 3187075) (lf 1044953867785797688) (lf 3187075) (lf 3187075))) (node (node (lf 84628054252200188107210772) (lf 9297861658262689251352) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 98531217821735768159698950) (lf 138551351017536) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1925315) (lf 1004411581708681284) (lf 1925315) (lf 1925315)) (lf 3326269)) (node (node (lf 2214830105) (lf 7084306414808068325404) (lf 2214830105) (lf 2214830105)) (node (lf 53331750412305) (lf 74773166194696) (lf 53331750412305) (lf 53331750412305)) (node (lf 7584211023) (lf 1004423677678944344) (lf 7584211023) (lf 7584211023)) (lf 3228009))) (node (node (node (lf 9739988966106397196292) (lf 123158389325868) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11068532865973856059404) (lf 136350717116456) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 53332287348821) (lf 107758515421204) (lf 53332287348821) (lf 53332287348821)) (node (lf 16846315739) (lf 114354578489364) (lf 16846315739) (lf 16846315739))) (node (node (lf 2214731785) (lf 756683905188560912) (lf 2214731785) (lf 2214731785)) (node (lf 35738222026781) (lf 1135043453861691436) (lf 35738222026781) (lf 35738222026781)) (node (lf 121510733455517) (lf 122609640030258) (lf 121510733455517) (lf 121510733455517)) (node (lf 3244301) (lf 1044956066809086012) (lf 3244301) (lf 3244301))) (node (node (lf 10537361547) (lf 1134990677302935576) (lf 10537361547) (lf 10537361547)) (node (lf 14698504331) (lf 123159127523406) (lf 14698504331) (lf 14698504331)) (node (lf 16040911015) (lf 1062957271447494724) (lf 16040911015) (lf 16040911015)) (lf 3227975)) (node (node (lf 15100813465) (lf 95667980976156) (lf 15100813465) (lf 15100813465)) (node (lf 1728595) (lf 909832137216704520) (lf 1728595) (lf 1728595)) (node (lf 70926084186217) (lf 747672307484491784) (lf 70926084186217) (lf 70926084186217)) (lf 3539321))) (node (node (node (lf 1006739467) (lf 1135014320695902262) (lf 1006739467) (lf 1006739467)) (node (lf 4362461201) (lf 864791188308672556) (lf 4362461201) (lf 4362461201)) (node (lf 136904298930391) (lf 127556167467028) (lf 136904298930391) (lf 136904298930391)) (node (lf 16980599021) (lf 91263492096038) (lf 16980599021) (lf 16980599021))) (node (node (lf 5570256915) (lf 95667175669776) (lf 5570256915) (lf 5570256915)) (node (lf 1564855) (lf 8265105211006091182126) (lf 1564855) (lf 1564855)) (node (lf 778327) (lf 114362027737144) (lf 778327) (lf 778327)) (lf 3522845)) (node (node (lf 85837127663781805736280076) (lf 8855301930079440338968) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15906611409) (lf 131956428636256) (lf 15906611409) (lf 15906611409)) (node (lf 131957033582760) (lf 936859779543466058) (lf 131957033582760) (lf 131957033582760)) (lf 3195219)) (node (node (lf 96218610196615) (lf 9150449837458353291292) (lf 96218610196615) (lf 96218610196615)) (node (lf 133605361377491) (lf 1062924286098661384) (lf 133605361377491) (lf 133605361377491)) (node (lf 2023667) (lf 7969876220142187741192) (lf 2023667) (lf 2023667)) (lf 107212047745040))))) (node (node (node (node (node (lf 286725) (lf 927848735286345744) (lf 286725) (lf 286725)) (node (lf 1035927981531660455) (lf 123155772080156) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 8929188018558074372242) (lf 1004393985764278284) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16980582643) (lf 8707836055084459556872) (lf 16980582643) (lf 16980582643))) (node (node (lf 5033385995) (lf 981891934036115520) (lf 5033385995) (lf 5033385995)) (node (lf 7583670313) (lf 1116992771199516716) (lf 7583670313) (lf 7583670313)) (node (lf 136903762026649) (lf 860280998456541222) (lf 136903762026649) (lf 136903762026649)) (node (lf 1056879) (lf 1062940778772791334) (lf 1056879) (lf 1056879))) (node (node (lf 46731190542357) (lf 9150404794865009737744) (lf 46731190542357) (lf 46731190542357)) (node (lf 96718788228421268288241696) (lf 8855274924974350483510) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1827023) (lf 118760074313784) (lf 1827023) (lf 1827023)) (lf 3522847)) (node (node (lf 120957017759898) (lf 117657945423896) (lf 120957017759898) (lf 120957017759898)) (node (lf 15906414733) (lf 8043735292514105196622) (lf 15906414733) (lf 15906414733)) (node (lf 8255283307) (lf 972888576562495562) (lf 8255283307) (lf 8255283307)) (lf 3424597))) (node (node (node (lf 873778601320824964) (lf 981891931351760920) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 15637749927) (lf 819747494782402600) (lf 15637749927) (lf 15637749927)) (node (lf 14564368595) (lf 945832893937762316) (lf 14564368595) (lf 14564368595)) (node (lf 16712130775) (lf 891789696731414540) (lf 16712130775) (lf 16712130775))) (node (node (lf 9731940491) (lf 1135020368882270286) (lf 9731940491) (lf 9731940491)) (node (lf 93696104730989123407855638) (lf 1080969471201902636) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003542139091) (lf 1004421475300212774) (lf 138003542139091) (lf 138003542139091)) (node (lf 8658067577) (lf 118753161871416) (lf 8658067577) (lf 8658067577))) (node (node (lf 12282159251) (lf 8855364976076177129488) (lf 12282159251) (lf 12282159251)) (node (lf 1459221259480481796) (lf 9150449853951027707962) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 876645) (lf 118760074313788) (lf 876645) (lf 876645)) (lf 3309875)) (node (node (lf 1269911) (lf 9150548914451132366872) (lf 1269911) (lf 1269911)) (node (lf 131405666967751) (lf 8855446081551400173658) (lf 131405666967751) (lf 131405666967751)) (node (lf 13429788193594314408036) (lf 1044949469739343952) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3408225))) (node (node (node (lf 4765048839) (lf 1116999920441557020) (lf 4765048839) (lf 4765048839)) (node (lf 1053944579064422538) (lf 105564391079976) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 135804250415315) (lf 122606955347988) (lf 135804250415315) (lf 135804250415315)) (node (lf 16712130777) (lf 108856349229076) (lf 16712130777) (lf 16712130777))) (node (node (lf 13892722831) (lf 1135043458626453624) (lf 13892722831) (lf 13892722831)) (node (lf 11511056563710617518104) (lf 1117009263874179116) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 68725987057749) (lf 1004421475568648234) (lf 68725987057749) (lf 68725987057749)) (node (lf 3318163) (lf 972886377069330492) (lf 3318163) (lf 3318163))) (node (node (lf 118757994471574) (lf 8855193843688383250456) (lf 118757994471574) (lf 118757994471574)) (node (lf 1035945575395639430) (lf 9298113881832055013440) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315693637) (lf 936856481008582724) (lf 7315693637) (lf 7315693637)) (lf 3506497)) (node (node (lf 4362346521) (lf 864776894657429532) (lf 4362346521) (lf 4362346521)) (node (lf 1513271053890756624) (lf 105012487716872) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 16175194319) (lf 1062972122102333528) (lf 16175194319) (lf 16175194319)) (lf 3195245))) (node (node (node (lf 84122371432583) (lf 13087653934) (lf 84122371432583) (lf 84122371432583)) (node (lf 855780147877691534) (lf 819750793317302316) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 66526426882073) (lf 111057050353684) (lf 66526426882073) (lf 66526426882073)) (node (lf 9298289549712696230074) (lf 129749620326420) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 114909770817677) (lf 783705503087034384) (lf 114909770817677) (lf 114909770817677)) (node (lf 35738221912093) (lf 8265006131814288850990) (lf 35738221912093) (lf 35738221912093)) (node (lf 16980386013) (lf 127558314950706) (lf 16980386013) (lf 16980386013)) (lf 3195157)) (node (node (lf 12550627467) (lf 100065759117336) (lf 12550627467) (lf 12550627467)) (node (lf 15906513099) (lf 123159530176596) (lf 15906513099) (lf 15906513099)) (node (lf 1908841) (lf 936857580520210502) (lf 1908841) (lf 1908841)) (lf 3244363)) (node (node (lf 352291) (lf 8855256896282189807644) (lf 352291) (lf 352291)) (node (lf 50033618214931) (lf 1004418174752014344) (lf 50033618214931) (lf 50033618214931)) (node (lf 132507192107241) (lf 7969741112153366380552) (lf 132507192107241) (lf 132507192107241)) (lf 3416479)))) (node (node (node (node (lf 155659) (lf 1080943082922860560) (lf 155659) (lf 155659)) (node (lf 1384489) (lf 8265069172313467502620) (lf 1384489) (lf 1384489)) (node (lf 51133264076883) (lf 76972189745164) (lf 51133264076883) (lf 51133264076883)) (node (lf 2072819) (lf 972854491231715340) (lf 2072819) (lf 2072819))) (node (node (lf 11476770955) (lf 1135014321366990912) (lf 11476770955) (lf 11476770955)) (node (lf 4362412049) (lf 954865381221548076) (lf 4362412049) (lf 4362412049)) (node (lf 9150593986187843240088) (lf 105014500982822) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 974943) (lf 972870983906459690) (lf 974943) (lf 974943))) (node (node (lf 10182981044251920580612) (lf 8043645186436697161744) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12953567392) (lf 8855301946572114755638) (lf 12953567392) (lf 12953567392)) (node (lf 106390194929471084095537184) (lf 127556167467064) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3195179)) (node (node (lf 270363) (lf 136349643374616) (lf 270363) (lf 270363)) (node (lf 1062963874826322060) (lf 8265123242996786741326) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 7181262891) (lf 1044946177043005514) (lf 7181262891) (lf 7181262891)) (lf 3490135))) (node (node (node (lf 1409392645) (lf 1134990677302861848) (lf 1409392645) (lf 1409392645)) (node (lf 1400875) (lf 1080956277062205480) (lf 1400875) (lf 1400875)) (node (lf 14832836821) (lf 1004421473555382284) (lf 14832836821) (lf 14832836821)) (node (lf 16577781975) (lf 990868890009960460) (lf 16577781975) (lf 16577781975))) (node (node (lf 10537279629) (lf 1117009268907638868) (lf 10537279629) (lf 10537279629)) (node (lf 135252682399894) (lf 14227767340) (lf 135252682399894) (lf 135252682399894)) (node (lf 9224371956933029675210) (lf 1044957720237375526) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8658034801) (lf 972885277557686328) (lf 8658034801) (lf 8658034801))) (node (node (lf 1253401) (lf 8855419019271705673744) (lf 1253401) (lf 1253401)) (node (lf 116561454579844) (lf 9298140900131284402234) (lf 116561454579844) (lf 116561454579844)) (node (lf 942187) (lf 122610311200828) (lf 942187) (lf 942187)) (lf 3522871)) (node (node (lf 1237135) (lf 9298140881439586730008) (lf 1237135) (lf 1237135)) (node (lf 8781650092566125297862) (lf 122609640030271) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13429788193594314358828) (lf 1004421478253002834) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3514795))) (node (node (node (lf 11208351879) (lf 107214061027372) (lf 11208351879) (lf 11208351879)) (node (lf 33538124898317) (lf 9150449844055423057960) (lf 33538124898317) (lf 33538124898317)) (node (lf 118211661586583) (lf 6375800852) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056315) (lf 118753161838612) (lf 2056315) (lf 2056315))) (node (node (lf 13892706439) (lf 83572547584016) (lf 13892706439) (lf 13892706439)) (node (lf 94905178124558541550665754) (lf 1008926169741606956) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12839492374438441861204) (lf 1062954526829281322) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 3211529) (lf 990906273405468732) (lf 3211529) (lf 3211529))) (node (node (lf 1269787) (lf 864774695634173976) (lf 1269787) (lf 1269787)) (node (lf 12175328519692063694914) (lf 8855446067257749012544) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7986798631) (lf 1004421477313478724) (lf 7986798631) (lf 7986798631)) (lf 3195205)) (node (node (lf 6510092321) (lf 981870486713892892) (lf 6510092321) (lf 6510092321)) (node (lf 123709085573265) (lf 122604673794056) (lf 123709085573265) (lf 123709085573265)) (node (lf 16040911055) (lf 1062972122370768988) (lf 16040911055) (lf 16040911055)) (lf 3285391))) (node (node (node (lf 92919001391241) (lf 1008913530592428078) (lf 92919001391241) (lf 92919001391241)) (node (lf 3154485289) (lf 927837185984806956) (lf 3154485289) (lf 3154485289)) (node (lf 66526963769369) (lf 115455096930324) (lf 66526963769369) (lf 66526963769369)) (node (lf 70926889492573) (lf 1044949469739221012) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 936828446616682632) (lf 954842291477250064) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 11658900736126696652828) (lf 123156980039726) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 14832803997) (lf 107764957872184) (lf 14832803997) (lf 14832803997)) (lf 3326229)) (node (node (lf 51129505521685) (lf 9297978751853001097240) (lf 51129505521685) (lf 51129505521685)) (node (lf 13624713357) (lf 123159664394326) (lf 13624713357) (lf 13624713357)) (node (lf 13282196222757368004648) (lf 990900776048754758) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3359055)) (node (node (lf 1368103) (lf 9150422815860589019164) (lf 1368103) (lf 1368103)) (node (lf 102158438002440724053245970) (lf 990896930509520904) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1085498367919587536) (lf 909801896486043656) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 3359103)))) (node (node (node (node (lf 1204357) (lf 107212584615960) (lf 1204357) (lf 1204357)) (node (lf 31338833174537) (lf 8043744272225569259548) (lf 31338833174537) (lf 31338833174537)) (node (lf 51132995624981) (lf 1004410478438940684) (lf 51132995624981) (lf 51132995624981)) (node (lf 2040021) (lf 7969759128750899150860) (lf 2040021) (lf 2040021))) (node (node (lf 13624500363) (lf 14362894422) (lf 13624500363) (lf 13624500363)) (node (lf 11216124825265393434640) (lf 1116994970222805036) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 1794139) (lf 1004410480183771174) (lf 1794139) (lf 1794139)) (node (lf 2056415) (lf 7969903260431649685546) (lf 2056415) (lf 2056415))) (node (node (lf 3691192343) (lf 9298023783451228373008) (lf 3691192343) (lf 3691192343)) (node (lf 680003) (lf 131953610063926) (lf 680003) (lf 680003)) (node (lf 123709890896033) (lf 129749620613176) (lf 123709890896033) (lf 123709890896033)) (lf 3326251)) (node (node (lf 778267) (lf 9298086838244058185752) (lf 778267) (lf 778267)) (node (lf 1695823) (lf 9298140914424935563348) (lf 1695823) (lf 1695823)) (node (lf 15906726059) (lf 1062960569982378058) (lf 15906726059) (lf 15906726059)) (lf 3359067))) (node (node (node (lf 1122437) (lf 878297595318222876) (lf 1122437) (lf 1122437)) (node (lf 90068884532266470469812234) (lf 95668786282536) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 48934106587207) (lf 1044912086343999500) (lf 48934106587207) (lf 48934106587207)) (node (lf 70926621024313) (lf 8117540246923703418892) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 5301739535) (lf 1135024766928781398) (lf 5301739535) (lf 5301739535)) (node (lf 66524816023607) (lf 16107044908) (lf 66524816023607) (lf 66524816023607)) (node (lf 9224371956382669815962) (lf 882810541734133802) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8657969217) (lf 1062963868517138488) (lf 8657969217) (lf 8657969217))) (node (node (lf 48932092846101) (lf 7822122132363240767512) (lf 48932092846101) (lf 48932092846101)) (node (lf 12027664488512300269574) (lf 123158187999296) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1990887) (lf 129749620613180) (lf 1990887) (lf 1990887)) (lf 3326265)) (node (node (lf 1826959) (lf 9150666008041444212760) (lf 1826959) (lf 1826959)) (node (lf 8781650092016033906830) (lf 630578720997998600) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980517101) (lf 1062972121699680338) (lf 16980517101) (lf 16980517101)) (lf 3342691))) (node (node (node (lf 7305658333200028598407) (lf 1597484) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7315365933) (lf 119858042454056) (lf 7315365933) (lf 7315365933)) (node (lf 9076798002144061472918) (lf 6375833620) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980599019) (lf 107756703416340) (lf 16980599019) (lf 16980599019))) (node (node (lf 1140957193) (lf 702640709660016656) (lf 1140957193) (lf 1140957193)) (node (lf 137451705688218) (lf 1135030259721961516) (lf 137451705688218) (lf 137451705688218)) (node (lf 15101305051) (lf 122608700391474) (lf 15101305051) (lf 15101305051)) (node (lf 3326217) (lf 1062964968028782652) (lf 3326217) (lf 3326217))) (node (node (lf 3959644179) (lf 1008889885857513496) (lf 3959644179) (lf 3959644179)) (node (lf 99740291233317385788735498) (lf 116562057658446) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15638257863) (lf 1044942872669577284) (lf 15638257863) (lf 15638257863)) (lf 3342661)) (node (node (lf 15100813469) (lf 1134992876326191132) (lf 15100813469) (lf 15100813469)) (node (lf 16174948497) (lf 891817738707189768) (lf 16174948497) (lf 16174948497)) (node (lf 1974385) (lf 630578718380752904) (lf 1974385) (lf 1974385)) (lf 3424633))) (node (node (node (lf 756688309476966532) (lf 927848737836482614) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 4362461225) (lf 1116988373152940076) (lf 4362461225) (lf 4362461225)) (node (lf 123709622509781) (lf 122610042732564) (lf 123709622509781) (lf 123709622509781)) (node (lf 14020102025499227422780) (lf 1062968266563715092) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 1204243) (lf 1116971880478507024) (lf 1204243) (lf 1204243)) (node (lf 516143) (lf 8043735274921919152174) (lf 516143) (lf 516143)) (node (lf 1826911) (lf 108858027065400) (lf 1826911) (lf 1826911)) (lf 3490073)) (node (node (lf 51131384569869) (lf 7896071238244798824472) (lf 51131384569869) (lf 51131384569869)) (node (lf 14832771269) (lf 131956025983066) (lf 14832771269) (lf 14832771269)) (node (lf 132506789404841) (lf 1062958376529264710) (lf 132506789404841) (lf 132506789404841)) (lf 3211601)) (node (node (lf 88859811084653856798556166) (lf 7822284264148849655836) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 118211795902611) (lf 1044909887320743944) (lf 118211795902611) (lf 118211795902611)) (node (lf 132506990739664) (lf 1062924286098341896) (lf 132506990739664) (lf 132506990739664)) (lf 3506559)))) (node (node (node (node (lf 1597575) (lf 13087473688) (lf 1597575) (lf 1597575)) (node (lf 7046897705) (lf 9150566931048665137180) (lf 7046897705) (lf 7046897705)) (node (lf 48933972254741) (lf 909832137485139980) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121147479) (lf 972854491232010252) (lf 8121147479) (lf 8121147479))) (node (node (lf 9887652997286160605194) (lf 16644595832) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 11289920813158002606098) (lf 954868679756480556) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 104575551798932480008470554) (lf 936839988334166054) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2023615) (lf 107756703416376) (lf 2023615) (lf 2023615))) (node (node (lf 10268893331) (lf 123154966773776) (lf 10268893331) (lf 10268893331)) (node (lf 1728707) (lf 8855446061760190873654) (lf 1728707) (lf 1728707)) (node (lf 1013431976714764448) (lf 108858027065404) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3326257)) (node (node (lf 1319063) (lf 8855392002071987912728) (lf 1319063) (lf 1319063)) (node (lf 43435743043599) (lf 8265123247394833252438) (lf 43435743043599) (lf 43435743043599)) (node (lf 16846250155) (lf 1004421478118785104) (lf 16846250155) (lf 16846250155)) (lf 3244381))) (node (node (node (lf 1613957) (lf 963877533110681628) (lf 1613957) (lf 1613957)) (node (lf 102266259726474) (lf 9297942731852075089960) (lf 102266259726474) (lf 102266259726474)) (node (lf 47834326425623) (lf 105014500835348) (lf 47834326425623) (lf 47834326425623)) (node (lf 13872496543862660726840) (lf 93462515236884) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 5301985295) (lf 1080987068958376032) (lf 5301985295) (lf 5301985295)) (node (lf 35737953443865) (lf 1008919572671741996) (lf 35737953443865) (lf 35737953443865)) (node (lf 53332555816989) (lf 909820589593149482) (lf 53332555816989) (lf 53332555816989)) (node (lf 3195139) (lf 1062968266563715128) (lf 3195139) (lf 3195139))) (node (node (lf 84628054252200188107210760) (lf 756688303235072024) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 127008023109831) (lf 7822347334334842257472) (lf 127008023109831) (lf 127008023109831)) (node (lf 1990851) (lf 909834889686761540) (lf 1990851) (lf 1990851)) (lf 3350935)) (node (node (lf 2214830097) (lf 8855193845887406506012) (lf 2214830097) (lf 2214830097)) (node (lf 62127843434513) (lf 122604673466376) (lf 62127843434513) (lf 62127843434513)) (node (lf 7449960495) (lf 1044953867785855064) (lf 7449960495) (lf 7449960495)) (lf 3260777))) (node (node (node (lf 9740061023700435124228) (lf 131954482479148) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1433647) (lf 8855392010868080934952) (lf 1433647) (lf 1433647)) (node (lf 66526426882133) (lf 122608700391444) (lf 66526426882133) (lf 66526426882133)) (node (lf 16846315707) (lf 115454224334868) (lf 16846315707) (lf 16846315707))) (node (node (lf 5435957257) (lf 6420223621556246741008) (lf 5435957257) (lf 5435957257)) (node (lf 68723839311931) (lf 7084387489496965791790) (lf 68723839311931) (lf 68723839311931)) (node (lf 16980353243) (lf 118760074313778) (lf 16980353243) (lf 16980353243)) (node (lf 3260685) (lf 1062970465587003452) (lf 3260685) (lf 3260685))) (node (node (lf 12550643867) (lf 7084333434206809341976) (lf 12550643867) (lf 12550643867)) (node (lf 129207314800843) (lf 131955220676686) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577781959) (lf 1062972120760156228) (lf 16577781959) (lf 16577781959)) (lf 3260743)) (node (node (lf 12953329809) (lf 8043564128240474112028) (lf 12953329809) (lf 12953329809)) (node (lf 50033618231379) (lf 909801897895477256) (lf 50033618231379) (lf 50033618231379)) (node (lf 62129722695761) (lf 74770548949000) (lf 62129722695761) (lf 62129722695761)) (lf 3187075))) (node (node (node (lf 1812045835) (lf 13087752250) (lf 1812045835) (lf 1812045835)) (node (lf 7583834159) (lf 12214255660) (lf 7583834159) (lf 7583834159)) (node (lf 123709622509721) (lf 127550328922132) (lf 123709622509721) (lf 123709622509721)) (node (lf 16980599005) (lf 909818389160460326) (lf 16980599005) (lf 16980599005))) (node (node (lf 5570453523) (lf 8264925050528321617936) (lf 5570453523) (lf 5570453523)) (node (lf 1564847) (lf 9298140893534214635566) (lf 1564847) (lf 1564847)) (node (lf 778319) (lf 114355585286200) (lf 778319) (lf 778319)) (lf 3359007)) (node (node (lf 85837127663780156267462668) (lf 9150449835259330035736) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 14832771213) (lf 136354475212896) (lf 14832771213) (lf 14832771213)) (node (lf 136355080093864) (lf 1004417079669555274) (lf 136355080093864) (lf 136355080093864)) (lf 3227987)) (node (node (lf 127005338443943) (lf 9298023790048298139676) (lf 127005338443943) (lf 127005338443943)) (node (lf 120410953375891) (lf 105012755857420) (lf 120410953375891) (lf 120410953375891)) (node (lf 2056435) (lf 7969930263337716285448) (lf 2056435) (lf 2056435)) (lf 878297594512916496))))))
set_option maxRecDepth 524288 in
private def p23947 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x66a37fc70703351b2637f819a80231b2400846c58d8a004235fc6bf00211aee35d801085a30bcc16844a189f61282221c4fd0885110627e8440874713fc1d14351862a0d421aac31506a90d3e18a834e87e30c5c1f8450f89f2143a286c4f90a1939ce20f8e729f33073c7cc4f93844e3e4a32dc2fb0cb50cbe18c832e948b08945224f638a0a3d8a7bfc2fb1efd0b3e17982ce9e6f0c4c79b4f3f8a063cfa782c2ff1e0909a617f8268876f141c1db44af8a0612ba1b0c31d06c10ec628383b0875f141c1d743b58a0e0ed2156c2fd05590ac617e82b088070c7c20142d585f60b52169c2fb05a5102e18f840a880b0c7c202434786360d1a22cc50508b1115e282845688ab141422a42ab85fa0aaa157c2fd055d0d1618d834486830c6c1a0434386360d0a204c31f08111146282845088a71414229430b85f20c2a28fc5010a3d3bc62e38ef0896f140c25b44b38a0612ca258c503096112d628184b48a3b140428e451b8a02146a290c5010a410d2618d83489f0b0c7c7c24f138a0a3c4a78ec2fd1e393ebe2e485f49f5b04f47d5c7a90deb1f6437a426b840a082c2ae826a9f5300cc1944fa79ebe0ca27d2c0fb12fd1e3e3d7878e9f4717242f84fa183b203ca1a4c0550ac60d227cfc0cd0192009a194c31106513e7600c81ec9f370bf43148123055d3e6627c86b90a1d3e5e142828712253df635c846b0992041c4a18f431f2125167cb8f7d128a0ad45214f7d857e3df27cbc97516120ae45234f9585fe03147824f938ab207b4009820a9f23070416e815302f5064635884fd1f1a0f7c3cb87990fe21f9c3d2878b1eb606442214f8f8d6211a4264894303861ec40bd86fd8e961bf27c6c1590caa0f7c2504e2b83b2050a32dc65b05a9144e27c8512865f00e41974b278a0a14042454a978ab215fa520c46d08d2117c4d249fd8b8a170c2a049658f521f5e3ec87d6928713e40e184c90a1d25064b289fd12860adc4a049fd85860af45204965858a0aec160896492ff0c44019810f1ebe0ca24a4c97f129127be54b89fd13de0b6c4ea4b119c56382c20c8e24952f2c9c55482dd152d0b5e17d82d6948b00dc02580708e2f1cfc38b497f92fe0afc15a8a4492ff293c15c8b1092db06940d98142929325b44a482b312fd3e2e7c081d1034e061a7c4c5050a02123a7c3c04b04153e162818505080515862b0855d0d490a7e0f4829e9f07104c20c8dfc9f0307440a14b2785c20b9c5934f7f8cb60b5a203c31f080d3df64b382b312e93dee2a580450ade01847bcc7c10dab1e8c36a4f778636155c1a2430d8ab2081a0edc2f903b60c3216cc2fb05b13dd617d865b05b138662d08097048909b617f826c86130be40ea83089c2b386470a824d1c65386612b82491c313a4e12a8e929ee715142b74ee38b16163c7714f7184d23dbe2e885cd0a810c9618883248e1b094c3864f6d88ce11945bf4f6b8a8a0ca27b4c2af04193d9e06d80df1bad3d96349864c9ec7049422a4f6180620cae2a3832a8e1b151c2c5831103ce020401882370e1a0caa3aac7a30ea91bb63d186ec9ebf1d5c377c73f0ddd3d7601f81ec9eb711a42874f5987aa14827abc1e3061d3d5606280f09ea71ab418341df83be0c3a7a8c3110a8e0c9a7a7c31b0a0e14141a4472183c23d020a6c089046903d63ef872081df03d40d080ee829305240cf814c854f0bd41534f4d805a0c9c02e8f4b8d9e1d3a7a4c02d064d3d1e01d81ec87ff0fdc1ff8b868e371fc438d4f45834606d40764f438f4e1be63f386f89e0711bc7814f41818a03ca1d9c50701a20eca79fc65d07f212ca79ec7470f5b1ebc3d642cf8caa05641674f3b85f6198c0c6c5c30d49062e0c5819d03193cae2998f2b0b593ce607c81109e6f1544023833a8d9f1f843674f358b123aca799c2810ad93cc62f085a69e5f00a406c809c9e5b1af43a64f2b8f8a1f7c3d94f298bbe3c9e2c485a89e4b162c12985a89e470c9c2d68f218ea21f263e987c89e3f152c78dc5e10ad91c3678d870c9e3b18cc09682ae8ec71d8c78dc7df0e993c662f085a89e2f05cc0504f158bce1a92789c633025a1152788c1c30336143c37f87f10f491bae3e786ea8e03066c3cc87e70e013c3e3b187df0db13c3632286a49e1704fc3208f098dee1ebc3ed4f078796171c2f94f058b9209b2781c2f5022e188415486410e561fc43ea407b811e02ca03cc07b002601e2291c5010a4516be32486a48b5716bc29385aa9e0316242d643b38ba60eca77fc2ff04d53bd60298026801300240018ef49dfb048c0a14efb8a0e0eca3b0c7a30ec11d663ef87628d7b1af43ac4007800e00042a681f69df31f7c38647818eb61d9239bc0070006162c11a46cb8d961cda361c6c30f013bde00480010f77152c19c46c18d821eea392c6c30e491d6e360875a9deb16241a947158ece1f4c3bf46c78d8e1c523b5c7630fbe1f12133c2ff04cd1b1e363876a8e131f7c384472386320cba388c7230fa61c42779c6ab0d6a169a08fc121023e009a187c2f9061d3bc628183cb06b20eca3f1c7390fe21f8a777c06900da009a749c25904963a4a776c46b08d211744d34ec18bca178c7604ee9803e14e4106487190e2222c401828110c921c6774887104fa2042775c5e30bca3b82774c27f052a1ffa739c411083639ca773c311083e0c92772c1cf060d) (q (ReplayFast.packedGroup 6 0x1794493508d85fa0bfc2b180550419422e29a801b0419422609c8060a103152c19a507d8bbe16a2658c04d068d324e044858f06a9323e300861a99172d5415e8b0e990f0b2c1248a8a849f323c12783031925093e658824f187e321c17d82f9151642046454cb1849e30fc6438249192530fe17d82ff20f9301601f8722849f301464782fb034606ac17e82f91926093c61f818302e2270c4e289c7056e0b7c4f7861513ad093e12d824f19612a1e55482b5150d32c66588c87210f0bec17f8fe2a10b09241658a98a1070f5c07850818596324a78cc5431e3141fe04080a0a0fb023c11f507b82e6044283cc54b20ef011419d50758a963dca839c5fb01fe0fba838c431065d41be17e82ff20db012c102505188ce4142835c2f30ca61eca834c72b0e811a463a48690a0cf419c8348b5d077e247a834c3c107762462833c92116be0ef45be44018a6e0d142008458a0cb15e42f846798ca619e2831c1e107b21482830c1e107b2148a3d5c1cd016e1eac2894189815e074c0c4505f808600b4030905d9e960c9277ac1b920723bd282dc16b0cca12ca397c6ab0e5d41660358067004d415e0f18520a0ab075c28f4fe785da08c47f3505385da0b9454a50518232187c221504f87762822826c1c302aa12fc7a1cf430a1d40ce15e903285530af408b862105512e46233846d1721412e4c590359eda2dba707d035131d2b460ba81771c1d273e4e78ad1097e275a4e7c4bd0996273a824c5a50cf5411e09684589f5707247d55045897a24f2821c6511e4541060e4813ea07f40f45b9846f130d40f62318465131d40ee30f863ca067045c8195039820604040dc503788d62daa81ac4691309005600a801b00ed40ce35881c908de3eaa4ddc15f05b126b64dd84bd135940c60479030a00b401419350318b2e090a817c2430122023c0784fdd89be3f72816c3f308a940ae02181f8a03f174c80f50298ca219e23d5c3a10ee21eaa7e5c4c703923f2a813c12d08ad409609284569f9711ac397cfcb0a1d0a9e153872f0d213c8e3558f22a0473e7c1365021863e0c74258501f81a209b280ec15f030d406e1d98e191ea50d761ae816909691dd637f8774a03306a477d50178dfa05f280ac4e30a41404e2a28326a0231bf433b500f835212d2806c1fb04d2099c34d81af0561402e2b18055068d3d4e0688f52a01300c41939007813a1b8c3ab50058ade400e360874ea00301640f78fff8ace08b27fec1d70a413f06788850e9f7719647dd478d848608fc2d08fc08883119408c851308821e343d447898f121e942894fe582a63f927fdc15b02ba009a7f2c2e51fc93fe634986829fef1b8c3e6462b8c561a927fac65f05ad3fce3a38ff18f5a144a7f7c03101413fb60a982dd02f93fae26586ab0a213fa634a82d89fcf054c7f2c65305a13f8e2cb82409fc31f3c3a14fdf83f60ac40d78f049de33bc41ac80cf019612c41fd80269fbb19647edc1611f753eae2898fab027d3f6605881849faf139c3e84fd584ce09b42e682449fa701bc0ec8fc91fa306bc0a14fcf83ba147a7b5c3071ed604fa7e6c665096d3f2e3d387cf0ced3f260378fc783b203aa7e2c123055d3f0e32f816305b13f060b584b48dfb1bf43f644a382b2128a7dfc12305613c8e79185109f7b156410444eb83ae13ac2904ee783ae3b9a7ddc35909693ee60e881849f6f0d641d94fb5820e05ea7d9c0c51dfd3d0e7a1817c9f6303147ac4f979e7a14427c6c15302f93dc637d817c8fa307843e846f38df21bca7b5c6f70e8d3d6e0aa865107be12827acc5c91dfd3d4e2e98efe9e9b121428f4f498d861d4a791c6791e231f3c3d34f03802e101a773c4e90a413b963d987a49293066c3db494180f602cc06482668ff3172413447f7813203ba3fac4f91e211fce1888f228323187c0c847f185fe3dc23f3c3111e991f963588f5a8fc30af478147df85063e5a3ecc4fb1f19195e0168f6a831b195c0c647d3928225223e8c5011eb11eee1788f5286570c4419547af86223d220a6c58f02991e8e18987ba853b07a414e423383ce08ca11bc1e7046d08d60f3823486af0c541ab451189f2144219ac31306690cee189833a85530bd415441f983ca07e20fac1e503e907de0f281f683e707940f94353862a0d4a131c2f704c50a860f482a08ee70bc4772430785e20c1a193c311064d1d2e0198ee686470c4419143ef862e0fba19bc313066d0ce61898338867b0c4c19e43eb862e0faa1f6c31707d9127e27d849e894713ec25143a189fe0e8237fc74b0dfd1d263a587488e5f1d2c39747198e961c620cdc7af03351bee3d786fa8e7f1ebc3b946f78f5e1bda008c73f00211cf639f873c8e3f1cfc38f46e38e7e1b8a36bc73f0dad1ca639f87288d8b1e8c36246e18f461b823b8c7d10ee11e1e3ec87868f1b1f643c647cf8fce1f923ccc7e70f311e163f387848f671fc43d946c98fe21b223cbc7f10f2d1e263f887888edf1fc43b747398fe21ce2395c7f10e551e863e787a08f2b1f3c3ca47338f9e1cca3cfc7d30f3d1de63e987788ecf1f4c3b346dd8fa61b723c9c7e10f251dde3f087768e3b1f8438e45338fbe14ca35dc7df0d751dee3ef877a8d231fe434847ef8fe61a423dbc7f70d211ed63fa86908f671fbc34845338f6614ca383c7b70a651c163da853283371c140cd47038e06) (ReplayFast.packedGroup 6 0xd52370c5df0ad91b762a586d18bca15b2186c137021d093e06b809c840b093c8528205061a1b44015802917fd1b46102830d176a00bc5dd430d840a1b44370830d0da2081436e837b17a200ac62d46dd836a068c07986dd1e8d00261cc80090f023bda368d0a5049d0c36102824f214a1b44393830d12c600b40148c1292c72f440188bb4861b093c852830d211a1a8c1bc836d1e8a17d44b18bf512e22ed24b1c30d049e42340148c0c8e4f30ec0148bfa8da3000c186824f211a1b441bd836f070e36ac6ca8dd11aee0e6477b875d0ece0d4c2c78963199d1b4612790a50da21b86016803317751b46127830d211a1a8c0da8d391aaa356c1ba8381076e34fc6a283990bea17945af4205861a093c8468727040a083c3688bc5214a1b845e88d391aaa31246ad8cef0f82421c36a8c448dc3093c852830d0d4606d40d1837b070e17bc6d580f31ba22fec2f280df0dc12f162d186d1040a1c9c186824f0d4606d40d185f1214a1b74079896306f6355465b85e1049a2ada36ec6a3061a168c2f8824f214a1b742f08bc50dc2162c2c490a306f60dbc6bd80df17b91b761868d550dba0dbc6c74bc5849e4294351830d0b4617c4107908d0a8617843708bc50b521f1c3608c4906f62fbc6b280df17ad2f1617f82f9120b09cc1448ae88dc30bfc17c8913120209c447a46dd8d46093c84681b506960edc18685a30be235546b98bf506f636942f1839901be249a368c205041e1c9c186824f211a1a8c0da81a3178a429407585f10da235546b98bf51ba230d402280d704b223d42f18da506c6363c041809d0db61b3c02f46d18d460c3412785f1036a068c85280eb041e1b44370858b0b1224142f086dc920b302484a8c1e8dbb093c852825911ea035c06d8bd117c20d8c5ee46d18d460c342f881b5034603ac127908d05fe356c6bb8bfb1a2a30ec2a5804501ae017c36886d70dba1f0c48285e51b560d8c6ca8083013a09d447e490585fa0be42b88913056e2412370c6e10a86093c2f085a9049a09644b18c089833178412c85a897df152c2a18f1a8dc3093c852820f211a1f2c3e386e10d8230645f785430bc20964611824f211a2f5c65d80d7212a02740418d609833150c78f8c189847152c2b64bef8f961b843e28ef90102094c11a809d05f2178413e8aa6978f308c3e54bc58e4e2f1c186824f211a1a8c0da81a3214a421c0758cb719962f1465d8c0901ae0de41b683b5198217d48478cbc978f0814393830d049e42348528bc71aaa35cc5fa8c3506f20db406b824b010236946c790970732163c36c875906a52f1e630836d06f2093c852820f178e2fba630c24f214a0c345e88c491826035c12587c118471b8484b4bef836a068c075830d049e42345f78bb5181b308c06f909097df1a8c18685f5049e42344b880d700be1b4436e824b212d2f1e12790a5036a068c075908d17de0db46068379178d30365da804518312fbe5e880451a712f1e351830d049e17d4852908d12e2011469c824f211a35940da86a3076a068c1c1852120cd25c60da86a3076a2f5c5f08bdd0bca036c1cc892692bf17d407885e501b6249a102c205049d1c9e12790a512be2eec4af89710442257c4b8824f06420c3439387af0e9e1b043ab86e30dae42345e38c0d17de32ea606c963049d2fbe127908d05fa0bfc5f7856d0a9208340208cf5181a01825f7c24f211a17842f28d771aca0d9c1c08d611832022406b824b01392f1e4af8971049e0c8418687270f5e1d3c36087570dae0bfc17c80450a96017c2b68281052a2b824b8c30d18f9257e186895f12e2088410e8d0e92e30c345fa821f178d257e1278321061a1c9c846895f17ea2f5c2a583270eae1d3c37186c10ada17842f28bfb17c2421c1b3837d07022f145ee8bef176a02241258f1692bf093c190830d0e4e42340d881a305fa0bfc17c87af0eae1d3c36b86c112e20104022820d1ae615240a18cf50ada04cc6308281052a257a4b8c24f06420c3439387af00c2017c3a781330d8225c46728cfca15f291c13e8a3692e3093c846897099cb093c190830d0e4e0e04687908d19c90c3612782fd05fe089c18650ad8c02101a855c4310e4533f606f8cfca1532c2415e8b3a85df19c417750a79e960ca2851ccb7212a34fa84dc02d06523d2c02f508b8bda15ea643c12f12fd3156111802d0eae1d3c36b86c100c20af47b94c49a11a34e42a5820f0e4e15b42f090a2988b0bec17c909d026631246228c8718a934c615e82c314f9318602f8065008a30360998c6092e333d460680452135081617e82ff12e20812643c303190d339668a8f1f19e925c600981ec92c70bec17e82ff0482422c11f4727a14e35542a38dd10e4e421c6654727a14e35548468d73214a2fd401685291a1e2fd40d882fb03460bf417c8ce51a6231f40a182cb026603e44b8896305420acc39386d52139429e2a185452147356c8528bd10362068c17c8cef210e428c65b50a5844a41ba851cd1b18b6050c18182490266253a850c11920763c26784813ca13f1a0430d4403894a100a84ec04500c1426e06b805ea13301140998060a12f020404e509585f60bfc123c5a1012e091a849c58b0a653fc62c783528e5b3fc439648cd89fe02fc0cd46bf8eb61afa465c8cb056e2332848c6a3077217d40da83b5186a306460f908f8732))) (q (ReplayFast.packedGroup 6 0x121c213842f1b6a32046e580fb006612641928b7916ea2d6c3a683810c3e1ac43bd8da90c760fc41cd87d50bf21eca4c9c93d081a32040198ce701f2286a4bcc0f9021d24f649e8d6492e70eec5ca493d8a2230e46ea83891b9637542888c39073e364c24c893d082a1a1e1c38d588a2337541cf8d930a22372c4b98d590d0e33f46da8499082a24f2343c9731ab200c42888dcb081a339c64080f90d0d25ce05e891b036614140d2850712e610b42188db51b82051421b8cf51ae925ce2888dcb073e364c67e8db5190202640d281ad0a0605cc0c28499082e2842288c973190200bc3408511081a10ac2178db518123702288c02f0a02140c27a8d7302da144408949738706356249ec50316c90e7e1cf8c8091ab14ec205439f8a0a140c1cf8db50a0e23546ea859506c2008446dc6010815235646a8c39005e20bc6668081073e36d467380f904a6236c6ac836b1b9605cc05086df0dd6042c2068cfc91b7235461c802f0a0a140c1cf8db519ce03e42838311127a0d8401088db080924f618888d5187200bc1cf8db519ce03e429d8f8511b7103450b8f6091ab339c07c83751baa0dcc1b78dcb1ab210842a3897e873f0e7c61c83751baa0dcc1b78dcb1ab2151c20a8fa5190120c62808503142a2e5c25f8b9c873f0e7c640482f8a06141c3b8c0970b420d821cfc0fb005e0e7c6ea836d06e235646e584190d0f05cc08585118dd613b63a98324873f13b41cf85110d0e3562381c5ef12751a1e04c81b7034a06b4218832f17f20dac1b18dcb030a36a4076841701b2236a288c02f01f60c5c20c8d951ec10e7e1cf891a89db05c469a439f92f2370205ec973017a370421784ec873b10fc21e839f073a2522276c0bd1b8210e62808505091902f62768d65017a246c27685110a02140c4b9866909ea06940d683df030625cc350837f071236a42f784388a23140428189ab08ba266a276c973086635644b9840d1a8902f646a8dd50d42141c05e83b90bde13b42f1899489db14044c583bb131910e62808507133a264c1dd899e817b25cc05e8c8111aa37546d4836506fe0ddc6c98c391ab2162401785471ae60ca43ab87510dc61f2478085a7051a36aa05ecc8111aa37544b984b912362ecc28084f70a06141c20684ed09de26bc4178831132e26d449e8155038610cc215842f1ab236d46e08033065603ec21b84390e9a02ec36487030f4a1dc405e83a30d0e144205ec501136a141c4cb86a107720eec2f789b8817702ec05e86ba93031f5c32048d5990225cc1c183891ab230e446a84ed09e635cc69a8171126d23564b9837d1b520e240db8501034a141c4cb89b5077a03c446a4979886e35d428285030a0e0d041a1853500360d824b9cdcb0a02140c4b78973127324e44bc89ab099626ba4bcc4bf098a26d24b9c5010a0a140c30c86150c1e3e142478db51b82103c4cd899d097e24da4b7c1a5035a061a4b4c50312d225e44b982df135d25a6280850312de26d44bd896909820adc4ce8617136525be25e84bb130225bc4d082b70c2e26b248dc5010a0a140c6d2891b134626946aa8dcb097a18644d44d559b4a10bc6d28d611ab210346e08d45885632046da8033181303ec50dc74b142f30243ab491b942e286c6a2837d06e236a46c9891b1b5206dc28281a50a0e03b403383431aea0e645ac4d45942e35846ac8a1b187236942068dd51aaa0d946c98d7706223d843ab86e3006214042838d451b5535563508d549437285c350837f0712355250bc5010a0a140c6e58a17173e3c5c50c84c514362e9278bcda5190210340d6816d1f7202bc48d8da907020dec6ea8d590066151c19487570dde042c07c8ce6942f32046e581ad142e3ee40b68da5081a140428380af123636a41ed838106f60da42eb8dd51ab2364c0198547065216243a687570ea21d6437787c90216169c00784bd06a9285e6e58a17143718646d24a17942e14142818a1a9b4b369478b8dcb1e3e32044b68421065e356278fc5010a0a140c4d184bb13493c5e6d28d611def35646e8cd73190135863508377070635566d485ef1aaa35826d5c259188936962828b62974316dc2f84a1b974212fc50d4a178a0a140c25e84cb142d36567af810a9b1f11c46bdc7930e9d246e28085070a0a246c5b783bd16b135de35085f09ae710646b2ccfd1b693586280850516dd355628285071aaa14145b84d5587762d626a2c0d307b534fe7f086769a7318d4280850508de40d268ac04b00ed343e13081f699fb18047c24cf5809a0d0a33dc6ab0cf5339650a8ccf897a28425dac5890a8e2ed2665c3d31dcd330627c84c70fca259431e493ba09e280249cc939208a24ea65ec42d065d32ee801856c98fb1514630c639043215ba2dfc2211e350a9e0fb81f90b7e18841534c5b8ef61b92624c0d901453116041809c81fb0c5c07e807f0d7530ee0b084b6983f020c60f4c358a96011419c4c1f8b120d4a606c54d20553026377810e97ff18cc8234bfb965e18f25e8cbd1196d2fd6364874097df03fc2fd83f097c330fc65b423384c208ca5eec13500c12cc62c585ac965f1d243ee49f1965e2cc425f89f097af14a419442a185421ca438349d984c227625e8c26104092f16099897e92c7081417f82f90492258a5ddc58b0b512ed619489719e4216a24b1c261060629aa393c0830932) (q (ReplayFast.packedGroup 6 0x1a0c628830f03d219c429989f118e20b2c18b85fb188e20bc634858904ae3caa150c11b18060dd46348405188e163c0f38315017a284434b81a5035a312c16c818718b2314418782cb0a6631c41c382a10a8a317a299ccfd084e185c63b863913dd0a8607f85fb0541101634b81ad0b2e023c16b8244823702f408d882f080a0d9c1b685328b1b05dc0504533988e31b462f854500620c9c3ab86e30496036c84b4405823602f4642840518ee14cc217882f188e150c1b58c5f00621632299c0bd190a046c4178c47080a31dc2998c7b01321a840db81a519fa31c43708c5f06c60cbc2f78c6d177e03b41efc5df01b20f7a370c58b04a6150c48e45338b16094c2a1840d084e10c4638853318bd101608d882f188e02f464285430dc21c34638892906d6317c0188411080a0ca2494c70d18e20c5c4178c470b16094c2a1840d0866317c7b087510f9241f41b28c6c8e1b10ac67e46e1990a046c4178c470dc231c467e8c4b081a10b462f870d05963162370cc8518f6116c08d80bd0d4214041ee86e1086a0d8c2f78c6d0bbe142c5be46e1881e321408d882f188e162c12980bd0a861b841b18c5f123b00c43f9867118b11b8605e86a10a0217bc63685df0a162e622c6c327080b162c1298081006210121efc5050a060f7a202c5010a061d5c3a886e3080914ce18b85e112e23d82202c7c9014216b40b6866909e90fa62a68043043607da1efc929125e0f7c49642a78b2e091208dc99518d2046c1538c6d073231b404c80bd0d4206dc0d2850712bd0a9e1538c5f006202f42a283270ea21f241be8c850b123062153c377017a1a842838c6d07320e0c64285ef0bbe2d7a08dcc69132a02f4632811b054e317c1f4838319090fa628385050692310c2438bbf0086086c014840518e2079404183151422150c2c483e90f721b841bb8c6c87d31aec1f48532854f26546348c65010602f404c8501034a06b428185450062163419382a7190a247433489b9830613d2153c0310a8a0c9c3ab86e30a02140c34084f502da0df404d82a718d924763a887c90a8a1624798458d98d200c405e8545081a0ca43ab86e318ca0c844ca85070a0a0d2462180830132140462c858d190a0e3c12d809d176a034c2eb83da8b1b1d3c3608a1106fa31b410a86d0854f0364153411b923a13bc63289b918be02f408d82a7890e2efa08dc0310a8a141c2828c650692310c0f28083062a28445d584f70436010c193874d0e9e33f438487590d761b0463881f906aa046c07f856f0ada31542c686af054d2476632891d18be26e62438bbf013202f435081b7034a140c1bb838318da03b464285ef01b2177c497491d817a247463b85070a0a31941a48c431422151401883270e9e1b0463e8c50923b319404185010a06121c5df8029123a317c2a283270e9a10bc3ac84f506aa1a044dc491d86ee2472508c5050a0e15342a58c43069231924dcc5891909247604c81b7034a140c63689b518ca121c48e8bbe936b140c283839916b5247607680d912391dd63ba83a0935f1414283854d0a9626b664b83491a7926ae2828507194e0d246b649a199560d246b84995932a26824d4c0410a0a141c1a149a38b2e16e24d0ccfd013206940d6850318f631a40c28c710932268c4d08a10934731ec0bb8c58934310542078c5f18ee267e197843992da10e24cac099017a06940d68c7b18d206144cf89a10ef6185c2068c59189631440bb899518e2109c63b863913a9268630b80830a061b6462c8c5102ee02840188c5f085a10c46388c77093218e450f499f84aa31624cac49917dd25e6338825b1e0102f64bc89951b8202f42808505025e185c249499b8ea21f243a987a11336134426781bd0cde0e724cdc1c91de60e724cbc5010a0a2dbc1dd8b70932b02f464081371a25264e2378b9092f332044bc8d59017a0cbc5fc81331a2525e66e880bd025e1404282848d16c62d9c2328dc092e71264502493d8a06141c1cc8499141910162828503085210147c2801d0a6e3d3a48dc1c90d62143c4b2864087cf04640e484650d563eb4287439f8c6a124a1cdc763065502f61cf8dcb073602f46ac8ce7190200cc21080f9142e0caa1cfcc81017a356401983e70eae1bbc1cf840d12f2339a1f3c39f081a0e6c05e8d590a8e0c8a1cfc39b017a35642a385a30a0a140c4b98da9132624f44ca839f1b6a101464083e581ee25fa1cfc39b017a35642a3891b07ce0f944cb8bf9073e1d34191439f873602f46ac8547073e364c2c483150a0a141c3ac8353073235d41a4804d195e3d3c0f285490a65265e1cd80bd1ab2151c1cf8d930b120c542828507005a1ebc3a6875906a60e646ba8349195e079402186ba932b264c1cf8d930a0e0d345ab4993817a3bda4b9c0bd1ab23744280850312e613d40b680bd1ab20dfc61c8031073e364c041839b06561d5c37180a104b634d24b9c37f187219a405e8d5900620e7c6c980830736151c2c4891b1a6a096c67e85ad1b6a1f143e587590eaa0d541ef832a927b141c2818b870a022e4c3508da90bde25ca343c58909320d3a05ec0bd1b6a14462168cfc817b02f42888dc108620cbc4b64511817a246c0d981a508b610dc6ba8145090f14142838cf4873737542888c390d0e24f42068511187237541cf8d93017a246c5d9850109ee140c28389931b82) (ReplayFast.packedGroup 6 0x340a1f2c4390a0214145b783e50a0a11bc30b8b7287cb14042828404821703d41f2810a880b2d8c2328b6687cb0ccc5f681331a150cce09b81351795042e07a81a503660514382839f0872151401983290eae1b5c377874d0a0214142818507130e26144c489831316207420283e5021603ec6d786172079042e1998313021602ec35d81c302aa0d3421d8bed0442427221dc4f7087610dc5d78701093d0f9628185050c020f9420544058a0a140c25c84bf086a042c30080f708150e7e07a87050366140428281a50a06353c4af8439073e2f540a28135130e26144c4898b086e40f46a586130e1a264425e8d52873f284404340f5873e159c07f8439080a03d450b80870e0a352c07d8a1117aa00ac679813321321b4c375810e880b03d4043856701fe10e42028a1104422f52202c56701fe1a5c0d985010a0a06940d6869d20e210c4187896d055e0b5c24786151372061c2028223179e2fcc4b4817505722792202c5010a0633b4686817519ca284a1cfc431133d03d61cf84050bba19bc2a2856701fe10e401980fb06521d343ab80f50dde17e466985a7181519be2ee8405073e1514043856701fe10e401980fb0cde0ca43ab86ef14222f3c2d38bb88cdf00b438285450872429c84c45f981f617ec4bf82b9053d17761cf8c11080a15142b3811b005e10e407d83290eae1bbc67685a782e20442202c39f142e30a42b3811b005e151421c83290eae1bbc0178d2519ba05c479c439f8e0a285c1cf895f087200cc202854506521d3c3608549043e15b436e85e11b360e046db4405873e285c681439f8a8a159c07f8439006603ec19487570dde043c0978f470ace03fc019854508720ca43a786c10a921404282820f073d0e76358904c82df089403a40878ace03fc0b78439172a325c2b38a150a8a0ca43ab86ef170e24a465385010a0625fc088812f02da021c7c489af195505be4948ca7010e10bc655408788721c145ca8c970ace28542a283290ea21f243ab86ef0e9a1dec3ac8a1f19462e1c5d684f7172e101464e849907da0fc429785f906aa0d3c043839919420e0465a899b021605bc1ce85dd0cde169a202c439143e328c5ca8567192e2854382854506521d343ab86ef172e0c4c2a4882f06ea322465a8b9108092e5e5c3907b180d2e564948ca708622e52381c6a10a02141c1b68703140d2e56494899f194d287e4948a17194d24a638281b30a0a06942b3845b143e325c07f843912522f0c0a28135130a261c21b842d1945287e2b380ff0ace28542a2870508720ca43a6877b143e32ac5c3870d194610dc1f78b918bf632325c3c0f91919287e2b38a150e0a151421c83290eae1bbc3a686bd0a92140428281a5035a140c25c8a1f16da2dbc19d84bf001a01040228a0302162f0c0c280b1015e04bc0394a1f8e0a151421c8501086e328c67e8c8d01f225fc30b8f6c942b00cc07f49ef80020ca2494c039125210cc39149298e0a14140d281ad195624a465e8c07030a328c0b98437140524a61b78c9d0a0a140c1c28cab197a328c21b849916d910e621c8929081a1c1467e8d4b19461514019841f1b5e28446818be712da27ba21cc929081a10642098c971a9e284421c49ef9f12088c09986351ef526e628081a5035a140c1c289b8932b00ac84c4929881a3012382c7050a8a26b401f87230e0a15144d6856701fe285449481b30a0a06942838431086605144d08431135604d421989948e0b1c144f78a151252159c07f81b30a0a06942838431086626ac0a28135143e0d246b889958a0206940d685031329287e50a89290ace03fc4f78705086226ac09a81a5036605142198501035a140c65589958c32061c49c470593de103450a89290ace03fc4d6870512e2109c5c84705935a27bc2068a151252159c07f89950e0a10bc5c34705935a0c444f7840d142a24a432b83dd0a0a1d3c360856701fe140421a8705143e26544bf4b91932a2e1e4d5813512fd27be2b380ff170e30144f789ac970f30142b380ff142a24a40d981a5135a2e1c1888a151252195c3a786c10a9214042828b91091e18d41108f729723159c07f8995190d1c1650a89290a9218d47b982230e092e1e4d58145026a261250fc12f092526b628285071359285e2138cfc932b03e44ca439f873e15ba50ac4871932284611289f1806e07b2186c0fb08260c324cac5050a0e26524f7c41919fa25c24dac6cf0dcd26be30a84f48a93159c2a480fe932b33641a48c8c8a9306cc0d28549028e152c2a689ab0e0a04dc34e85670c9a18e44c749718a0a141c65183491ad5257e2b380fe925b140428284930e53185c24645498a9a152c3948c9903661a741578549125a257c508854b0a9a1c143948cd901f214042828929091a14942068bc5086226ba394c5490e51257e0d9869d055e152c2a6854912da121c64c892d844a3e1a494c5050a0e2f6c1a48bc28e53141428383408e0b14142838cf906923242299c7090d990a86047824283d3367c4da8d6c81ff02f4150853314221c341c28c7118be15141c48c8506e631a42c48317189631440f485fb01fe1c1c38287290eaa0a7c3d78f4705462efc1128c42923b141c6db8d9b1b0635ac370c5df07322d7a299c11b180510160f3854321250a8605e82a1190a150c63d8a110d2e14040d281ad0a06312c16b818718b2)))) (q (q (ReplayFast.packedGroup 6 0xa3413a88fa99a73b0475b85e11d692d565aa8df5042a37925aac22104263a0a527ca4f05060a1c5aa4a03838e3daa472ccd314051f7e47287df05160a344704c49989233d6145827515c128f65c1898d16fa11bc5c28b3916fa28242658c98946b28f41458275050e28d2676c1df14b7296c673c28b050e291a624caf104e22ce2526c16b05b128f66248a4d04e228f2672c0550411296e52d8283167133867a5806499b30a344714ca78d66071c6534641860e2cbc3204cd3851a0a2c4854ccd80a6112c1a34cc794b60a144904a0392420a2459c49139406383a482c65117192406482891304e22402624c28304de2ba2472cc490fbe23925e2c02b17892e6e6668cc68bf317e45cd4ccd8bca178c73d4cc79ce217847374cc18c42045c4a44cbb8d62072423785128fe700b43f94c97839e325a1d3c3a700aa0d12381c70311d90a4e515829311d932d602a8f76995f2ae41618a9a994f0aa4834830699470adc4a64ca187aa1c823b0c70b0ec23cda64ec1c71939321664288ec944b3eb4289427b84f609fc1488a2484f728a413d8a6a993b11bc64b4c999f323cf43b94c978d723fcc3b94c919ef2017a646ca9b04fe29b2644c0451819321e32a8ee4990b0a045364021804202ca640cc81050209fc4754c8194d60a544734c7d83f60ac262cc1fb1f7d26063108640814718844c0409f8146000c04f4c0d805a3032625c04d1eed312614482851499311e79687ae98333064475829111b930e654d82911455306614982951451303602f8f4b0f5d302e0628c0783a602bc0754bf982be0b5a5f7c0c504cd2f6e47a8a6384fa29d2527ca630516293a5e7c19d035203aa5e2c04307d214cc02f4bc38bca2ada2b6c04d0689001e2a6856d0f721f043848755000e0c9a5dcc031176732ec1934bb1874e1e225d7c54d0ad92eb60e980ea97570a3c5534ba395b62a545d182df06122a9a5d3c27b156d2e8e4e9905315b52e7623390a08fe7151c3f949798a8e25e25ccc031064d257e353895e972f00a462445bf8a8616fa5cac4bd20851eae1de87aa97231aa48244b8d8d563f2a0c8c463032119be0e1866e8ad729042b540bb88c602ea5c4c5451f512e1e2a68c7c943f00c41944a178a8e3c0250ac5431e51233617b88cc940711bc81b49e589de3f624dcc4c31eb51f9627c87e48fc31ac43f0497384a625ca4b4c22912d108060958200873f10341cf49b3843630320f1c1e3202926be0e18fea933f137c7dd499b89c23f6a4cbc3111ec1195e1888656829b079c0a647738d721dca48ec0371239126e1e4849a932306740d480f0930f15143d749738102162c11a423f9faa08fa4b6c633204d25a63258a968aab154c2aa86a492bf11a4660492989ba24a249ec4d91ff924d6047808b1dfd24a61f988da923b08ac0f648db82c212ca449c1a7033e0612200c01d02521002412c59906c1207627784e108111e262ad83448eeb01440dc420184020ac2381c28d052a2a6a380c54d03ed1b760e3813c8cdf12fc2874613904a15022fcc635209503de23180f68bbb1e7c3bf45a789f213f45d1456b9dda26cc77684611745127e2e585408937135c1ac8521033a068425a843b8d2a3bea21cc08f048902ae0f083d901e102960e88fd300de02ac05283e5823e050a1cfc413083e33f46a541e987ae17ca085c1c11fd903de358903a81eb14042818b75140a132c5bd40bb8d6207243c49050810f1c140d281ad0ace03d40438511017603dc6178daf023610e408581850ace046c6de81730a0607a41b189731b1107a62b38d9f127a1c0c6c4410b8d42141c2b3843306d60e0c1bb8d891b8e17bc0f48d9e81ef02ec04385110e0a1a84283856701ee042c6148db3023610cc1b5838306ee10e46c18db70bde366c0f4c3990bbe2e22085c5670e0a021c21b850501fe10e4085843316c5042e2b380ff017603dc28281a5035a30cc0c28a0302e234ba07bc705017603dc21b84b90a0a06940d6810b030a280a085c4370a0214142818b6d097e2dba07bc0bb010e14442b38c29023603dc09b8d0281ef02ec0d284b9035a159c04385111852046c0c2817301ea06cc0a389348177021c2888705070a02ec1b786a10a0a141c2b3838706f617bc07b8da31b6636346e785df073210dc5c640f781ee1a842b385ef06621414283891d086e12645ac89971afd03de282850301ee10dc5b640f78d42159c2f785010a0636dc6cd85df0a162e9a05dc0f5010e0e146de836f1b1214446d784990e0a0cc41b78d8906f607a2043c567010e03fa04dc43720e5021e043839f087215144bf80f7013603ec07c8cdc8137141428188da810f021c085804b073e10e407a87050a8a00cc194874f0d82141428180bb0e1a18042058017013604bc69c8077041e41d2189c12f009601ca04dc12f0a8a00cc194874f0d821d5c3718dbd0626179404d8d9f148a039461780810106331c4178d88813700cc2f28d9f148a034c0728c2f02e6026a05dc39f087203d42a2803306521d3c360874d0ef60f946d780fb062602ec1f785fb19c10c4e2a4856b0ada0b1468540bb823203d41f28daf01f62ec41cf84390e0a151401983290e9a0c4c28084f70a06141c21d8dbd086a2d9c4498b6516ae072424c849b0b7a02ec1dd8774887703d42f285e11b3e10161be8dc687cb1c1409b83e5086e) (q (ReplayFast.packedGroup 6 0x1e9c3eb87cf0c7e19cc2b385a30bee0ee47ad84950f120b7c4b68a9087472a7c16f8a8e859b11bc35884f91e3a123c6828e8d1d361a445558a99159a1dcc16683a28d231ac427c8bc5153e2a3c3488ac08f5732145318a790b8e11bc35881c909f2173434a85bb0d361eac1618a6b153e2a744e382f7017e250c15787a5055a04540d3871b03de1b241318153045e28d23d5cc8514c629e423781c90176173478b87ab1556275c54c8f7d15911eae3588f4d098e257c3f2868b0f521e9c3eb87cf0c7e1eac3394f4d953e36d44e64f178b861a5456a82d51adb059c1214ba3a05e0b6253cc46f0d2a2a9c56d8ac5058636d45e289d317f22e8a537c3d7132129a67a689d690a321444fe4a6383be02ea4c8c0af09de25964c8818491f706bc07847ab8b460f5c2b385f68edf0f5c07740bb817623b23b0c1c911be25946b646918ca61dcc1d1c61f0d2102ee2e6830b14c623ec47381c904f2083c64285bb145e171c53780b7077a237c3d487a50fae1dbc1d180bb144a1d846b6827d14f902ee2e688fb11ce07246428a2f0b8e29bc1de88df0f4a1ac42dd846f0f560d2c05b84f90d2a1a6c53482c314d60bdc1578115034e04b43648aa101760f7424e8f1694d3173447d88e7190a28bc2e38a6f077a1a547ad827d109e29a453c8f5f8c1e27f27adc69b0392237c3d487d7055e04b407b8aa091f723ec4644a6394ee2aa23b0c1c911be1ea423786b114ce298c79487609e9f2154772c61113f93b064e3827d138135b623786b11dc92b5634a82d68d0b1a144ad8d6d15a91a163428ec115853d2e5628f4b15093d365448ac91e97045c61c4f4582923e04092848a8243076435186950d42158410681210285336630f906a8bab14f42ea49bb8d2a26ec66c8182991b2a0c5408bc51511321664681df19093cf62c885b899b3166c150478b99b204f23c2c46d20a2108c3c2878a8fdf13f44dc86510f331e643f74f398aa615ea646c5cd191932162e68c84893f173c24f4f13892a3c4a798c3d51f412a1e0e786b9056e118c2898f290f510fd623d83f48fa31a9c31e464385863d5c55345cd8b9a172455b45cd8b9a190a381c4e90fa1190e5438703102e190a42cc3f911b5205e27187d08c87190c543870310b2078406283d51a6a148c39080a700de205c200c4010921216609785c90ba2190c54387030af6078406287d107aa36ac69a84e90a461c840538491080220d442c8107173510062e9869b1ede10047774f2b88da2aba381ca871eae1c0a794c7d720752a1e55a830b0c862a1c38180c512a207647e4806f10ae3c7e05380ad07c93c5e25b8aa2950f17345434f0b95360ad453f45cd8b9a1744784c8570c161502780c31f063611426f2c69b1b5307ec1564a879bca0c2c35a86430b92174453f8da90af62ae4531903303de01641164a259a622a1a37bc1170dee298c4c0ca2513013bde1c480ee9bcb072435a830b0c861a6c0fd8caf1b522ae46b08de515613bce2328ab09ddb2ad41dd8aac9dcb298c819900113013b063428d6d12a53ad642e85409d0721642a04e7b856e2602738c03500ed379646f87a90fae11bc81d4c3988d607240838fad1285190e2e48ab71872077c321468588da11a44ab46438b9237921fac3f51ec518fe32186850c7d37961498ab695c31ff42a04a4995c209c447e4a39947209bc1388a48945b37945164a7791ee09f453b48e791ce23ca51fca3f14d939be2e488fc95c323f4139890a94a305840c24a3f84fa23b247ecae1051223f2519ca33147e09c41378a50947f2bac1418a3e946729e4519827715551bf632881550cee1bf40bd4a3995c60a0c51c4df585d2325a51dca3b04de37d251dcae7050628ea707c2e905861eea64ec2c3193937d61388a4a946f28dc141826f15c128de51b8271148d37965398277154930665158a9b04ee29b25e2c1c912be1a2c5c64a6994d60b0c64e82df05d629a45fc89c094df2a7413e8a6e929729e413e8aaa91f7252c13e894e91cf2a9413e8a7291c33c2431e48df88de1ac4289427984f2237c470828304de23ea470c8eb04ee239a46fc27911ba237c13888e084f342bc142828f04f229aa33dc1bd0d4e132c2378fc10cf528965e28a2485270a4c1438c189bab01341d84c85990a374613a828d11f91bde08b86af206641042f286f70fb62602491c923051a2ae26e5c19d096537062368b6896430b0c15a8b209b6f2b6c4e98db589960bac64c4dab9a6a0e243e84da9877632342e98aac9b4b045c7d54d9583860b847c64407896a12bc0b284069b271ae47cb87728e571ac453142a9931a2e0c58b8b7d14120aa4173872b1b071d043b94a6383921cb251ac2d915151cb6154846f0e5924064808c8111ea28be5318aa684f728bc51a827b154e09dc53a4d7f9892323455b4d77929e252c13f89589aeb0a2c4ba4c919922308a6b9c28b077633d42e98b329adb11ac2378ac69ad7188408b8f0a9acb154419e4d61825a0ac26acc01d00e535562718f4c9a8b23943818ab69a7330e455b4a2f946a09ec5174d3583c20f540784d2f82aa405c814418f9fae2b6a0bfc17f031e060266cc19502f526be26589af1e222e4260cccd914552eae3ef8c19145e2eac47a4d2580020c9a3b0c551008e1d840fb490d85160a344864d1385160a3448a4a038d66280a480c9010516) (ReplayFast.packedGroup 6 0x172412f872c90970af41618b0e8e5b034c58b82bd0e5920463c586f70b921ed440882bd0586379458748118f6a083c1dc86f70f0a034c2e4825f10061cb63968b16900737943dac78b0b92296c05246f7814a1e2c673828b0dee0af46f28b088def02943c58d7305160a1c3c280d304be1ed437b8b088f6b02943c58de519cd1e2e0ef87858b92029418588e48ee700ec03d472d8392237c3d487d708de1ac408b872d130240ca3b0ce931c291d0617689ae8def072446f87a90fae11bc35a86f68dbb30e40ca847a8cdb137442c45cd818a03cc0cf8c7c88f7041c7c743f9857a1d821fac88d0516230a0c7c18f11160a24408418f85160a344014189911e0a2c462412188d62542052c0a5024217142e18f088177120c83040a59572029405d818903ba35520c4c0bb014a04841fa869b0b8617140c485cd0f0a063c0ec806f07f21a6c7e28ab515622a6c178861f0d6213e42dd8a7f056e2a1c79483b90e8a1ea43da85f70b6e1dcc7cc866d1575063e3c2818e87eb1a6c1fa847b1e0227f22e6c7850b99062655a885708c615041fa8ab0814b048405d80a503ba06242e686dd07b201bc16646dd8312063a321ca3f153517362e68c1884133bdc2fb41899eae0292090cc85156d029655c8aaf0dba02ec10487850b9a048442e88e7154a28b40c480a513a1062634d85c30b8a3ad47e28a83056e1884096860f15ad048605d82090f0a2a6c0c482b70b9a1a6c7e287ef0e8207640378121045a0fe62f582cd9fa23e820c4c5cd017608243c28aaf1536073c0c48855059a14fc1fc80a50fde18844af860f0c850fe62e681cf04f21d04310895f0f150b3605d82090b8a170c2e683f9109601bc7a241898b9a2a6c0e78855059a217c30781888e83299c13b8a26831317142e185cd07f2212c03788510d621d044fe87a91dd21f5c0c4484b8a82213c13b884a90bf275c2648c9905ba3c5c54c48558d363f123f7ca6704fa23a23e8c1cd077a144a3c5c68514651e160ed80ba8dbb11a455a4209817632142e6885f15b22b4c56281db04f628bc47a8209014a274a104c06f03b62a9c23486b10d36250c3d487d71f8a2a1409081899ffe39ea05dc0bb12a104b60e082eb0f762cbc3e840bb957202ec0968ccb190a17347ab8a2f0e0623d2096c0bb031204b440b818f9536173451f412d825a02ec0c48fd70412063a339c1bd0ce60c1a104c2090c1e0fe62e285c30b9a2b844fe83a384fa213a096c0bb0312173434a85bb0d360e8c1618d3114d6271c54f8aab05ee041c26686a7055e069c0968aa10c3e1fbc3c28aa307ba135c25943a38d2a17340c480bb031e170c2e385bb0d360e8c76089c71382272c4eb89cd11ae0bc435981c7017e13fc23681e120c20f6481786f31386045c31086dd0fa10e8e2e681890176063c1fc878b1e56418c25c83a28f17190c3c5846d020e21521fcc0bb0d360fe483086f3855e04b424843f98d3617340de86430f161a9c23681070f122e741fc8aa08dbb1f6c3ea819b20d6053c16c89c48747171c1d18107153e2b241758f1711990e8e1d18aab15123c5c08b8a990dba1bcc7c843a38b8e3c5c42a83a31199215635381bd10a923360de8a9f14e22af45408a8f05e21eec05f84ff022e054c5fa48558f12080453e478b953e29c413e88ee8c87252c47c418f990a17345538a2f13a6190c56288f508da063c3c4c107038e0bac26687bb0ce71d143a386f50df61e2a100c1170c4223820c4cf570177254455c8c85040202ec569885d1ebd02ee10086190176298c10086730d0a32142e6885f04f6057605784f3031205740ad8eef179d13c627881d307ae02bc4b2468587ae02bc27985b7072a0cbc07746738402298c3398a250d0a1864358860f0b8a170c7418851022e30e441a89fc8d0b1ac464289d30c323d2a339cc850b9a19cc34286190f111f967a381ed006e03ba3c4cf170c1e17142e18e8313fa20d47be88528e8317142e18e8313fa250c41a468585861a6c3588c8513a61a1430c8ac48d0b30e408a82ae8ce72a9c104c8551ebd08065318c850b9a16ec34d820115a62a9442e8ad70b86171c35982c3038e27f455f84ff04121a4454982df060e1d0483586210c3e2a0c56583f9825a0aba104c4ff154a071c16186b315ae29cc34a85bb13a20bac18387450e8e1d043eb871b04122a0c08b8621119a41ac0a7815515262b3c16c8243012e12dc31e83f90d09082605f86950b761a6c15782ad022a069c0f788cd04c6054c11782d9152508065318c850402082416187888413080453180bb190a173433981d30fca29bc10447e582be26ea3c4cf4f154d19ce100846f14c632143398789157508260e98aa715b62a5416f87e482570abc156812b04111f9664e83b913211eae157819f035e049c07980f1014e3bba3c4c46f1e9e36d44e446739b6e2a9a100ca630b76080451286730d222aec0e487890746257c3108a7d05be29ea3c4c6b109f232345e28621153e2a3c8358d828d23057c56a467388de1ac40e48a69059b3d344af862114fa36d44e1420194c61ac40e484f90d2a16ec3d58bf904020b0c5558a9f1516131c3f28f1d0f4a336455042018b9a32145318a790b861a543d58bf9048211bc2dd869b1832080416686731e3a123c74690851d3519ce2e3846f0d6207241d184c712be1f94345861f0f52))) (q (ReplayFast.packedGroup 6 0x30606080a502f609c409d830b09de27ca060c6dd03be02940bd8271167a04ec052817b04e21b740ae80c103c2170c1ec902f20c20bdc773845b0d4e171c34a85bb0d3627d427f86f313c60af4310863d0faa1ecc835865113d629344fc40c1814a03041718255049205ec138817f0276170c36e815d027a074c1eb80af205e125470b413d9e2e27aa060c13d0276171c052817b04e21b741eb813f0302074c05780f101de03041978825071906064fb89fb120a27e209fc13d014a05ec138817f02ba1a541ae878d027e08c424a8e8e82ff11bc2368b44827f02941388695149a2c8a09ec6dd07ae04ec2e185c50b8e02940bd827102ba1a6c09e84f503a61a44057902f01e203bc0d780c1104a12542b6845713262c8c1188e991d2a3a5c1cc8b32827b0f5c2e186950d3613844fb89fb178a0af415489e313d60abc526819f205d04ee36e813b102e1b740ef86dd0276418422d9063037a171c052817b04e20bdc34d813f16822d1c27f80bf020e1bcc58982bd022e04f437886c902aa135c5a6413f814a05ec138815d027e06f436e813b20c612e4353818103c2170c1ec902f09ae05fc4fe86a7037a221c44281070df905fe830869b0ce62c940bf8195857a08020c0cfe702a61cb439d82591ee105fe3798b04827702940ae817b04e20c2c09f813b02fe2224772417f88de06f4052817b04e205fc4478ee482ff029413886b102ba04fc34a84cb0a1e1e9c3e7839d1dca0c7c18e888709b612ba09fc2e105da3c5c594413b8dba0f5c18581bd014a05ec138815d0d3604ec5a9888914762d1435384cd13fa041c37e8b4b027e08045ce8b0d16920ff4789413f91120af43d58b0c827706f42e185c7014a09c434a85bb0d361ac4237813b167e2d1c05f878509962c9428787a90f4a1e9c0bf86f50e361f3c1ce8b4302d60b6411782a1027e098c077819f03de01641589041022e2c2a0bfc6950d360af458582af034e067c5d1413b88de1ac40de81071286132423d87a90f4e065437a86f90276108c0c0417b82fe05740bd8af0884701643fb417f8dba077c0ae8af302fe1b740ae84230c2213c4306883713f9184634289dc884705fc2db86dd07ae17dc2b38fd702ba2bbc0de80a50d6211bc30882c305ce0c1c3a287d70c7d05fe0ae817f15e50fd60cf88fa82ff05fc36e815d014a0fd48318ccb0972135c4f089db13be1a9c0e382e91c1e194469f43f582ba108c1fa8af48847057457743f582fe1b740ae83f513ba074c53743f582fe057405283f505860ba45e28aec87eb1a5457189db05522fe456f42a98ca60b8c5c6417f8dba0574052817f0552418c830845b0972205c26b842315d62bec57f86b305860fd2211c1bd0d4e0bb433d8ae315ee383c0aa87470e861bec3e7842302f919ee35381bd020e063c37e8ae48ce714fc1ec81e10b8a1a547e182d90352059c0798dab1dde15fc2fb42a995ce2c0c0c78af910de3b920c7c2c30ce505fe0ae8af508de1ac40de80a505da132c28787a70f621be43e78749073a383c572886513fa05fc15484db031e2b7c7488d9504a619e20bfc1bd0d6211bc265850f0f621d2470787a70df20bb4571867b020e09640bf478589963f9c396873b04b21bec6ca472d85da3f9c390c7e30cf11b760ae830b014a1b7437bc27304e2242a36ec8fd014919ce23687888c2321947af45cd89f2321c33742a982d60aa22d2c4bf02aa1fd209fc6a30d42090c04780c1037203ac08a8059027d12ce26d905a873b132c358839d084709648144401863e416c45e41798d6205e2143ccf50149063e2cd824082f7175c0ae80a51892077c6e880a482f311bc0e484c90dba041c4a18c3904aa1e9c0ca86f902f1057605285c902ba0c2c0bd818f12fa26c4144828311a2251c40b85c910560a1a0c7c17b06161bda0bdc17b0f0a3f5c0c743f585ce041c261867282f70c2c2e480a5031e1e140bd83f5149e205c143417b831e1e1440b85c9014a0c2c0bd818f0f0a100414182c31b82108c2e48703050e211445687891189108e1618a6514be1e2438189be8803172459c428783c203141ea8d35014e1c842008522831f05ec0ae85c916f905ee0bd87851fae0294145830b02ba2cda0bdc0a505160c2c0ae817b0f0a1c0c59b417b814a0a2c185815d031e05ec40b88890c223dba0bdc0a505160c2c59d80a502ba0c2c143828b031e05ec2e48f3d084627fc5a381071e721cb2211c0a502ba0c2c143828b031e05ec2e48f3d0b4a3ce459a846d13e6041c2668b9b1cee145473c417b8d2a1a6c5a889fb14962d4c5a281bd05da11b408384cd17221fa43f586f50f0e1bec211817b07ba06540a78155027a04ec5a582bd00b212dc2598b0d06ca17320c7c5c9014a0a34145830b02ba344c0c78911122e23647b7878b0c2224323c5c1bd05da11b408384cd17221fa43f587870df6108c0bd83dd02a60554484890f09ae416a396c3d51735080635381bd08da041c10042a989b63cfa0aec15d0b922634154815d0def35d405242a983be17240ae898d02ba029414688ce82bb17240ae8b8302ba02941458b3b03be248c0aec0a50f0a1bdc3c588110f6a083c401872d0b92212c23785d3162e2ce444e81170552016450182e905ce2e140ae893a85532ce4062850901e603bc603819d014e24ec15482e703de28f47bf8fd48e5b) (q (ReplayFast.packedGroup 6 0x23840838ee714090af615e8f1d1629114638a88fe887735748388bfc876b13ec27c83b908760ed434d84510c0211540cf852316e90ed627b83b91df60ed44c0833f063a25aa48ac31d122910ee1dc843b12d9260644686010bfa06c422a443b877210ec30084518d363c0424f443b8d36114422a83ab087525f60b280268877069c0d7843b096d25b61ac8efa88a3114c22881af0d360ed24b5c35b0a81259627e84f916dd25861d783b10d2a403a4afc4af09621a5480c495582d63f324a9c4df095d252e0d08520928f13ec5ad465d8cba19842a04943818e0ed249dc4fb16e924c627d84f916e9248e01d80b2800713fc27d8002922f1e8426849158b2a1502489c03111fe1d8c193435789fe13ec044858f06ad24463bb8764921f13ec27c84e109d22dd2486c4fb09fa2db2484c4ff09fa2d62001c75d0d7a1d9c3a6835100060c9a47fc4ff09f623fa483c4ff09f616241a7490589fe13f484049038f2a11c247fc08306a123f67a488f88bbb05cc47c85dd09a123ee0b984d091f313ec27e80fb07d923be1a887590f3908de27c84ff16b9055e0228336810b3be4042823702ae1aea46fc02900bd23662a680430e9a3154384902a91af073c6c9416f806e012c0b748d385fa18a435248cd8b92044a28ec055119907760ee851c91a315d42a048cd8ac60d1245ec5c91e0a22f413448cb8a6a15fa00dc01b0192082c78248c58c0a180c35248bd819209123f1c6a70ca63f943f18676915b0f1c3bcc7790ea1223e1e985f4911b17fc2fe86a48c4b342c68381b88c4718943118540911731147878c1e911316ac7fb809e80cb189c22b406380ca0004031403d807a1c8a42ac4e910aa062a443c59506c122162af86a490f715542bd4201a01609b42e9820090df009c7cf804b04d9219642b827510cd217e0578d4490bb0c7418c853d0b720e2a028c051068d216629b857a90ab332c05781db1a89214642b802682f314dc0bc484f8a6a16e2149c29302f62ada425c04d00e9211634a85f09073021c05e482b83ba122429141138af217d2086c113000a0432412c0450bc2150c1108c90902315145cc419189760642401c62d1b5119b632e866c8fef197c5fc47e98c6635823f0c56319c91ed618d8ef48e83408477846f58f6a1bd45bf845d16e50aee3a087e105760b0458447e196320acc59d45538bce154a3efcb7d16ee12fc50447d5802e007403b46f58f6a11a437a47b596ce2dac2318b628f57254c561846515811e3622e846b12a91e2e5a289f7097e2d0a267c329099e1e1e3cf87508f0b031407547479636279c7be8b068e83291c52e82b714851cee7768ab68e5b28a449f82c314611c8622281048e3702247f846fd823e38aa37bc0fb083225fa2a9c5530af91bd622f8b6e8de71254245812508b11bc67408ebd043637ca36ec87f103e226c44a88831efa20ea364c61501811afe3d7802d19c11a4635f8f3685b70b6c4f98a9b05c22c8a342ca25129d0b6e16d82e705ba2a3216dc9c905b627b233dc1eb004d19ce5128ca312b5196e65789508c832c7c15a89b08c7f0d641d8413b9326290409d899c8c23196c6b68f7e8c1b2ad423789508bf3387406b8df083f3011c0fc45d5899a3ed22e2c7211fc9170e37787c283c70f240f1456b84c238f217bc621056e0bda2aec0471ac913c601a807288f711ec46582c3057a240a23dc91511a60ad44834423884613c414a847a8847108c49844f1969e09f4580447b85022b9a211c8ff04fe24421fec5e50fc10fde1eb838e874f089415840c38636030a1ceced30bc23b42061c31d01860d7606383b085ef1acc32042cd92d60adc4be42a99642322a143c547191109be1fb84548403156c1a04181a07e412a0bfc56b122617e20aec89f1136118c44b413f8a8e3032061c5390ba9022e046808b0371030609f80c3018202940ae85c903b61f7a0bdc293198d05e6028834482bb030c060813f03b609e209fc0c3027e33b4052413f8186077c2e48a370149030e060813f014a076c47280c102f201bc650869b018201bc09f81791e723f140ae822d041a030c7984179818205e4052813f02f60a2c0bf88bf040105fe03780c51f4217447e48f39045a0e9c1dc83810d3631640bf820103022314461887b04c70adc6fa417f88b640945c1846316e105e6052813f02f203020bdc17b0182076c0bf8ae71112080603780c51f92076478f41898832195a0bfc201018201bc0bd817f018a3e841dc8fc903b204fc0ed80a5180e02b405383e5111606243a08838840305ec0bf80c1018a3f240378fa10702060634a837f0d0505fe060813f03b62ba406081db050d05ee060813f014a097c0bcc1db189105762a9855d045904fe060813f014a076c73781db0dee029209fc0c107ae04f603781d9059904ee23189988183029409d80c102ba258413889748277077c36e40c18182029436e81df02ba3122060c0c1014a05ec13886dd03be2cea060c0c102761b7427886dd01821a1409dc0c10c320c2c06085c5014a05ec138826f0dba057434d813b147226f47eb8a3b02f204ac3e9413b8dba0f5c18580c1014a05ec138813b02fe05ec36e815d092a16dc2e180a504e217dc11580ef054227cc59a81071cee0934720413b81823f5c36e40c18dba0f5c06080a50dba05ec138813b061627cc05781d312c9) (ReplayFast.packedGroup 6 0xfbc5334455850233bc21183ab036a0bf45e8827f187e2a147e482b512b10eae35182ff05f232041d5906517b5108e10282fd05f229f41f7c2a319a90eae17e82ff14ee0adc3f743418d460bfc17c827b03d209e2140cd1b210e32dc4b18cee84a70c0433940f18c9615fa008c28117e6094c05e801107721a840db81a50bea17941a08f4701e10d06112826d061e312455b40f18022094c35083b90bea06dc28081a50a0e03c4833428184a603fc015842300b20eac05e854900220ee435081b7034a140c28385f501e6179411080df124e2034407805f125e1b3436b86bb0eae1f0c1a689870b7e11546c64253868200441408c3301b6108c12987570dae237c10e8d0c84a7094c6a98281186600c426f83248503094c6a98011123a2fcc211802d01be3d1c10784df20ba017a129c01107721a840db8501034a141c140836f06da03c412942819b1a0a046e783b51ae200441cc83b90d42141c2f985e316bd0a061c383b51ae200441cc81a5036e00441dc80f11866141c06d891884a717cc83340119b4600446a983ef017a151407f8033064e1d443e487570dc61d342708bf304a6363427b8c3301ca144466480890501144601b81a5035a061c03d44f78022354c1f780bd0a8a03fc01983270e9a1d5c37187510f92094c6c68037010613dc655822503d913de0088d5307de03fc01983ab0622079435d89a9008e35c2140c0111aa60fbc07f803307560c440f386bb135235c4023883884a73be40088d5307de03fc01980bd0a8a20bc1b4836704a633246198dcf12e6425c1408bba89c3108c6d180111aa60fbc05e854501fe00cc193874f0d821d3438485491072086c0fb8f331819094e417836906ce332461982531b9d137e2068cfd18f610646d943ef8022354c63d83ef081a106467e8db287df343463d83ab07de24745f98423043a04cc25bc10f081726d403043ef8022354c0168341923a2fca008c37b06c630cc6c6831501060d0405e8011005e31ea008c03f0e4610341da8d710a2242ac6d98dbd18f60eac0088cab044e185c54b4011886e079402380110f06137c1f7434186c636341bd8c3301060c542b380ff005e0d045f984871ae2159c07f83ab0a2241c441c8db31b7a079402384370d210d061bd8c330ace03fc01783ab06f2373c2a1854906c636342c48083062a14142818507084612dc6b8870503ca0d041a180110a6e0074383840b1b66137e2fd8ce2896f0dec619856701fe00bc1bc8dcf01ae20921dac5050a0e0ed2240c64b0de511f680387ae88ab354c1b68dce884714142838043008a2682203c43720f10eae07c8ce28723132c0e1872e8333067c18741978c1215020c9c1c31e8505f627f819302fa251a0c9c4ff02fa0ee40cb84d720ae2ccc0cb83b9127a065c1d5842308fe101c0be84ff03320e440c98a00872305f427f8b56833305f427f89828327065c1d5842308fa05f434784ff03260664344839116c1108e0be8908880f0eac0cb817d09fe13f423b8b58876b155c1a0439185860e421d5c17d09fe13ec5ad83b9032e146c26b819682d305a44be4391820e11b4470435f8f0e134215ecd2d1a3a108462b42378cba245425a42038d7a0cd20cbc23702fb0af4101819702fa13e426d8b66857b065c498420389f2080c0cb893a8407080c0cb817d09f20ee41ac895f04630fcc5b34203832e25920cec65d0a820d7c25a4197832e138c0ce41978772065c28d8477033b05f427d849b16c9065e24d890c825b0adc096417d857a05f431a819d0772065c101823085cb17fc30088da8463103427e84f909f62e7c1ac8c8f12bd080e25c817d0c6a10340cb819d09fa13e45d284fb173e0ee430d860106b23edc270895515fa286459682e50fc608c4565419789f613e427e819d173e0ee426f84fb09f213f45cf8659081a0d64203860112bd05ae0b5866505ad05f615e84fd033a13e41c88a19040626942d38615174a05f417581db169105f60ce82bd0b4e13e427e8391143218545d284cd1166182c24f84fb173e1a340cb81930d120ee433b87eb0df60d640be8efb018e036c4954391857a13e40ce84fd040626940e884fb09f213f45cf816109c2061a101c19d057a169c1dc84fd09f20eac50c88b309f62e7c34684f703261a2430a860b06122e9424f8b49076a108c1c887ed0e921eec15f82b514c22c7446982ad040619721c8c40d0cee19d425c85a306b20e2c01e839088471a4c4cd43b589fa13e45d282e915950eae27e84f90d1a065c0c986890c2a2e942ea82ed15950af624d890d033b13ec1dc819d03420eac15e89310a4611f45bc42bd875613ec27c8b75033a06841dc852308b611fc31a83ab05790eb63e28bba87570eac0ce81a9133e06d427b888d081a186c1d583b906b20ebc0ce81b509ee223431386a50cc20cfc18d8540875706740d7869b0b9e172c1d68459063e18042a0419d88aa0ee44b683b508aa260431f844b088a12042e3840d092a1a541d584b702ca05a40ce85d3063613e40a19059061e108a240c4550d2a0ed44c0863f088a0eac4aa83b912be30ec26f84f90d12064c0cb868d09022e044c58a0712d62caa31fc3b90c7d260624d84548bab13342ea496b899a0b942ead0110ba911561da84fb126211f45bc847d08fe116c15ec4fb13120af427d8b790d1e064c0cc86890772))))) (q (q (q (ReplayFast.packedGroup 6 0xb8c3f5845f106a047418e831f05d636d426583910586193c32884af104d117e18e831f108e0bac26583910c9e194425788ba88bb0c6c18f886117fe21b2171c45d05c61faa22ec6ab0a12047418d831d063e132c3e68815108e408425781c9034e1a4c22c883f0c3e1fac70782c317f50b8e08e831d063e073c1748f990e5e1e9c3d8864f0ca21f3c3a484af05c6209a0eac4ef0d56047418c831d0e46075425e845d1176209c0e487eb05d2383c1618c9d0e8a1d0c1dc87d70f9e0e2c31e85a30d1619d20eac6ab023a215c0ea850f039a07243af87fa83ab1c8c35587a70f621f3c3a481d50392114c171c2e91c1e22fc45d41d58e46209c328867705c60ba440d888302be075222ec723097a216a207c11d085e0f421c8c11d07221cbc0e4881482bb0f4408ec319063e116c08e815d0f76103c22e84350e1d1176207845b02ba1eec3c3846a88a70c24441440f823a0c7c18c845b02ba1eec18d8453033e147c4148787118211b421a88aa82bb057422d811d081e3f3c44d415d8a12057444b845d08bd103e08e845b09d2119c4599055023a116c18c831f086a119c41f853d0a7214fc309811d06320c7c45481071ce639ac2078e6888cf119c30b88e088cf207c233889e89d313a444b445f8c2e225208ec8db023a14240ae861708bd13a6232881e88bf047422d845f0dfe13a43dd870f08d711ac416470f8e1e208a37fc45d08c622ba274c8a908d222d222fc11d08b61e1c44b845d11290bd66bd8324823b0474271889a823b226c17a811d11c50bd622d82f50f76225a17ac45b05ea1e1c44b42f5912a0bd446d88b485eb11b440f415583b6220a08ec4fd09ce138c27484d71142225441d88991372117c0aa879b113e3e6c415887507aa0f2417a811d100a22440df80b70dfd238e27188e1903e118444a48db88b61eec3c388db103e226c237889e91b7138c46d889491571c3c455482d88d220b246dc45b0f0e236c236889e91b7116c3dd881e852b0a543f548c59122174c43348bf8ca21ab433b47bb86360c7c3dd44df8c520ab21f7c2f505e20b1a1e8c857117e220c18d831d05120a2c1388805113a219c1e883d7018a22441f784df05ce20ea45fc8bf03be201245fc025003e008c00c8851116f0a243f5488786061faa43ec5470f5d210e796832883f315440fc481d8ace17c2407c87d17fe22da211c65900460c6427980af084520361e585c786360c742e3447f824a11fa1aec3cd06b902ae2e480aa90130c6418e80af09e60e4a400c1df110511fe18d831f08fe114a3fec025003e008c00c88508fdf20045ff88088d6b1fbc46086b511851fbe35786b1117d1fb60e28cc08fd70c2c44147e3850a215a3e6c7cd098a132c45c47cd908612f442047bb824a114a3c3c6271e011de676a8edd082a3b0a26cc4d90e45196618e831f0cb2254a2e9c5d306360c7406883b68ebf02bc0c544818d061a547fc85f106360c7c24045c78b8e0eba392cccb10751c8e0b0902087470e8c3fe82710ffd0e8e14483a28e27073c16f8b948e1f11bc232870f115e189c454470f88b6119478088a88e0f07440c346fb9cb6398c24c8e5e833318a40cc82ae8dbf056c0c341d583aa061a351c8e30512291a147c8ed051e2a6a348c1d114a11a3e40e81848d1b0f3428e46338ef20f12204c8c50811157e2af8633196119e616f86788b2716442c986a48d133dbc2a085971dfd1a1627184348ce71804204426f8c4e09ba332c69b0c9919863038540873b3bac1ce424d849a09842c58701001608d231fc26d1e0a3cf22fdc5970bf518ae0198326800f151400346098a8a15345d945fb854e0904048826c8b97036c0188081013a1b643718ef90eae08d429383268b7f1d5c3a545a7818a09b22c6c03700e50f4606385c707a23bea2bfc5970871077624281dc8a233e9c08644f7814a17c218aca2b11da016c4a842cb8a9a318214ec13921390a060218217211106c621581b084a31c3c38e8296848f3de42b74233874a14720f8c9030ebd06c630084a5081106ae0fd826c8223131469740f988663012050ccdf1a4e08140f2869905f6068c0d582fd05fe31cc07c80a11b72061c0ba81b1198a091c8438c3f1b0a370c3418c2b062a020c12d8671005e04444f489e103e21b620d8c20505f60bfc11940a181420a041c281b084670b2c4ec41b198e6349c6158171034606ac0c180a1050208140d881b505fa18941c182a31b86096c4e1411181061632050c0a11b86421c6628d27036206d40d181ab12c61892050ccdf0142331408887130e4a349c1658205036206d40d181ab18e6189407c82a3053904460508cc51a4e162c1028251059608ca050c1a3035604440508c3f030504460188c3f1855028669382ff05f6091c6c28c7301f230fc2c48311040a07940da8c2b04b6020c0b880a10db21b7c37187590d761bac3e683550082010c0888109142e25e424b8be9081a04bc3348db9006e13d469a807289c3141431544df83a602bc84144b387e612ca055c0c501560fee83183d9071217ca0b2c16507f612c222ac2a9136d045e17a81170dfd108e1c688870729094e129868487df3b1c76683991d950eae31482ae86833fec0c141f183e21aea140c2811ab60d0412c824d17c2304a1a0ccef08460a04351834107560fbc0f4845487df33bc10282fd05fe) (q (ReplayFast.packedGroup 6 0x207c08e83d10912226c35c81cf110e215c1458271113a219c2bc80c51f6223347d18fc9045e0ee42d180990a26097438c87b0818701dc012801f0046006440f880502aa0a2442840ab8156201405dc7e3109902ae055884d10ea0acc40040ab814601dc7cd881e80ef056403b884d057e200203bc159015601dc05d889d01460f648318579041102ee0ac81df11060ad40a9887503220452055c125014604741e8812f06360c7c5ff872880ef04bc0ac81df11060ad40a980ab0032007c03b889d004614f41228875201a2192055c15907ae028c0978019003e01dc2bc815902a602ac0ef81130d36199405d80af0c2e1b7205dc31906360c7418f83f5071a1164217848c815704bc00c801f00ee056405181df11060ad40a980250046030c055857907b2418c05d85f70972168c340870307122144441827110d60c6418f8887060a09c4588886310e620dc12585c481873f5c09783d50a7a078401182450a7e148426b86670146140400c801f00ee08945f780c311a621d20accf9d02a6028c01181590fd60ad40af88748323028c011815f83f602dc0d78fd482b3219c00f8019004a008c402827310a1054e3f582b510ea1fac15f884d0146137c0fd83ab034e008c29e824305a504963f582b510e902de31482b08147028c0a98125113a16dc05b412581ee215a08ac27f10cd03de14587ea816f056407b831b063e0f5c2f9869b0de60572051c15f016e045c0a980a309e604544294117916e201205bc83b02b203dc08e80b702be056408b812507b6174c0ed8870824b064407b853f00460c6400c831d0166427c1c7411783220c6c18f815f024a116434d861d17fe054c2db85f302a616dc0af83b902aa12e440e81c1113e1acc0ac811d0a7e14f429c863b0fb61eb408b88791d6a0b9c17b419182a6008c18c8019063a064c0c885b701660e4a0c9c0230632006418e80b30719064618d831f02be049422c869b02b20c741ed83b703520644051887e832305641ed85d302a6008c29e82431ee9057e0ac80f7023a12541e8415982b23f5c0a9415982a6009400f80230032201405a83d3113a0a3442841538a7e03dc30d41178d62143208ac15f0e0d042e36485f2817f19e47888f98816f122c1e840a38a7e03dc30d865901ee225405180bf1132042c44f82f30caa3f5c08a83d302b2130c05b865509f60bcc44e88970d5e16f430f87990fb104560518115022e215441d411781ee047424883d0822b02fc05182f31132195408583d302b202de27d889f06360c7c5ff847f103e227440288750d5e16f405b87ec8217224405f83c9014502fe05180b586320c7427381e30719028e44f80a3016a22e442d86b1023a0c6418e85b7116e202c1eb83f710120e2c04c88410972054c1708192816b028c44d80f7112a16dc07b80b509e612040ae40b5907612ec2db81590caa227c08e8319063a06ac3d287a70e721e5c37c84a309420f8c1f080b504be1fac16e8f9102160b3c64c82d10832020c15b8ee3049608d4388829e816b12ec08e889f03561e9c37c8191101a16dc18c831d02ba02d444182dd0216326404c82b707ee117413e81c8816b070c44f86b102b2195427d82f3016a077c05f40b5823a227c0d587b10386056427d80b510d2117405b811704c502d644f86b105e603dc08e831b063e02d42d28115052a07542e085cd0c3a11640ed848e852b04740d587b103861ac40ac84fb05e6188408b85cd0b82076c41040bf900e1ffc0e481db017e170466087fa8147227405187eb0516216a051c89b0d6a227c07b811d052a20141ae82e30b7a228c0c884bb0fd6075415b8f990f52176c05142e381ee225435a8295100a0b8c1dd865509f60bcc44f811d06360c7c0c884bb0a1a1e943d9862110ea2ffc44b42e386ba195427d82f3113e03dc08e88a3032212ec0ea86210f6617343d2883d0a1a0ee4211426383b620620f1c023003213ac7eb80b283571ac433740f78c3203da0a7c0c5035503de18c831f01ee053c2428684829f03dc08e889b1f3a22840a781e30ffa227c144880503b201bc0628efd1f4221d41dc826283c7009400f8023003221440e2c27110cd053e0aa80f6823301bc71540f781ee226c18382e3107604741e8847705c62284392814f09b213941c88119103e071c0e2888303c6201a0a7c6a90d4e230a08cc4d907220c6c18e83bf035204642dd83b71121046626c83910232201405a88c4823313640a782f10742046444f861f112d0efe0eb8186874313f427d88b0829f194444c411989b20e440eb831b063a061c0a781a9129204641e483b08233208408c88a4872313fc40f889f113a225c402889902321a9c30f85bd077e02dc0e2865105e21edc4a4878f0e7e414424e83a085e30bc43f542e381ee0b8c44d435d86360c741ae42e382da008c00c82e301660c1e27183d520c62172171c53d06320c7417185b909c60f4c1c642e386320c74271839283ab0c6c18f887717fe22920e4c31b063e1fba07bc11d06320c740ea8833118e1ac40e484ef01ee32ec1dc838d015e217440985c70fa2229a07bc7a90fae03dc16184528393075446388331092103c0e487ea81ef1ac408e831b063e03da0e4c6b10392047418d831f05860b8c07bc63d01ee188440742e3823a1f6c3ee87ad0e9219bc183840105ba22020eac1d5081e) (ReplayFast.packedGroup 6 0x4438681b30a0214140d281ad0d3a140c22d814b02fe1854157810509ea060c0548f471f26015c167409b80460044386840d085e10cc04d8bcb177e2f545f380b917d9026e0118011085e10cc07a840d0e1a06dc0d981a5035a026c6818cf30c4a31441998c088137008c008842f086603d4386809b18e2352c6d780ed050225c410e899481db1b5c2df409b80460044217843301ea103404d80ed0086085c1fb8c7707a203ec25b40ed80460044217843301ea026c20685050a0e043c08480ed0d9a1b5c62186bd0eae0d241948c650a4a10dc83b410f862e008c0088c7707a226ac07d897f008a043c29585290a4a151c3728dc70d7a1dec35d837106720c7c1a68d88821306940d98023002210bc0a3809b0a0a141c09c80ed18860d24632829d086e042430b89a6821314140d282c1061e25da076c40d017303ec1fa409b80460044219840d18be0ed418686e50dce1dec3678281135a026c66b4087804600443868567010e03fc09d80b908660ed467980f517aa352c09b830d04320cb420540b98ace03fc09d802300221c3435081b7034a062405c8d0319e60e141bb83831822340407685ef07be346205cc1a50366159c0a180ff010e062410d832d0056008c008870d02660184366870913660a8c66e80870436159c07f8133065a00ac03086cd0e1226cc15186d30dd6008c00885010a0603ec1868109017205b42a184f50d0233aa05cc0fb062e04cc043821b065a00ac0f28549004614040d280610d9a1b4c36b87090d761bac39987c313660fa405c810907de15bc15282b702a218dc3fa830f12f506262b380ff027630145ea413b834a06cc0a180870046004438685010a0a103c09d848d080104ee2a28033034a06cc0a185490ace1404282832d043604ec0c4848f0c6a3dcc3e086d50eaa018432b81330832340a0c4c1b7036606940d686251b5e08240c4440f810e008c008870d036e06cc0d281ad081a10bc200832d0cae086c3ab82090dae0c64312440180662f2c5f38bed170e170c18642479fea098a0a2c433065d04ee05e845b065a15240d985010a0a069407f8145063204ec12343b58046004421784331a9d07e601181f90021015e1da805683f310bc1df418799ae0a8c0fc40f581ea00cc0168bbe81eb317c0158bd48047008c30c84b9034a06b40c380f487ef04e410b905e87eb04dc0198a1a87a306dc0d981a5035a0f421f2c5590af90f8e46a836087b300cc28840f58a02140c05180f5097e12f450543ab9a8620bc65c40238756008c28085050c2a122a1e8c62517da04cc63b43ab8a0614041ec83ab034a0c3c3c581b7036606b41f183d10c4a0c0c69543e38c2a008a1ecc697004612e41ec868287c3046c61443d999fa008c0db8501034a141c2db83d907c2352c1c383791b360cbc076906687c333f41ec842118e10f6620b841507b20eac1f083e3070e0de4601811b076a31b4634839918c90f8e20b841518bd0f661b68c5e80470eac01183d91061008e280850300460f8c25d84c114450f8e2818501004628842638a1c87c30f8426185010a06141c50684c9171d0f8628085030a0e283c25d8a0c87b30eac280850307b2333c50943d98a02140c26584c517250f4628085050de90efe3258b26875712e44b743a3836606943258146865b010c0228704823b07ec40181eb024e0a5417940b182c2047419680b0874316cc13143918c16098a089c113071b182c13f41c7838e1acc6b5432580660c9202bc1b3036e015a1c5c7ab0f1a255c2308aca80a7014c3ba435d83a602bc27782dd0309090e04b85a10485033e067802686830004006810e84a3092c1288972863f03ec1f8418d84c606342bd431d89aa11dc28f819f20590c6e2b985250ae10c660158bdc860f156c44240b189de058408e835901620e3200cc0190d110c1600c866085e7006481141978032065a11bc019046d067600c819c85e3006432e4169803205a2171c01906810b8600c886e85bb00647fd42d38032188a168c0190df90b3e00c867a855700641f2429f8032127a14ac0191edd09fe00c89fc84ef00643f8411f8032047a137c0191ddd009e00c802684c700642a041dd89c6077212ec5470fcd02fe35680be845f00c41924209842e23620f1c47904dd049e09382aa82fb05f463541d582fa351a0e4c17d17c507160be8da6835705f46d041a782fa327a0ccc17d19fd064e0be8cc2832305f4612415f82fa36b20aec17d1af905660be8d9882ab05f46b3415382fa3672092c0191f3d047626d8740822f0ad46534115818e3bea07bc17d1a45030e2ac82291f0d02ee222900a816b191c35240ab8bd22232051cb81140e13145ba40778842106475c40258032197c33188d08047130c26684c91751007e7148ecf02e6397200cc85701ee009400f8023003201dc4288117015622740ef8faf038a220a03bc023004a007c00c8851113a0ee40518077023a0c2c4418df50249028e4508615014502ae05180c3017602ac426889d100a007c29c820b1f2a077c441827710cd02ae3fe80ab022a0a0c42640ab822a057405580a306360c7c5ff889d02a61ca4051848307b202d440f4153814618a47ef83a2816b225403b811d016a332c4508789107504961e9889a822b028c0cc8882818715e444e40ab9f36028a03bc0ab0146030c0ef888300ee))) (q (ReplayFast.packedGroup 6 0x660ff826500320a6417482ff015617d2183c225069a1dba14cc2e9060a0c2c14c83071f662392183c29903fe0994183434d83d60ba41c182dd04da0bcc1a6832c870724d40f581ff03fa09541678fb31dfe02cc1a6c1a107121b7a1a4c3851bee3a1475883171d6d091e16c8663048d0cce6fd82591bb10cb601d8940860b09b40d4826913463dfc2fd42998ba20c1213fc5f10182181c13f416782ce0cb41674255854e0b3a125c29904ae095471142498496092412a8e12854f0a9c196c16305cd0c7e09c81331cc10a6670d82591d59011e02381331c15092e70d824b1d1500ae0158ee080ef37ac7558e9f1c86151403b909a80133a946f58eab1d5a3a8c75080091049061e0c38eda836f37ec7708ead1d8a15140db8e6680c71f043e186d50e3e018c14c8641056a1d1a18cc163010d0ba6060860b05290b9e11d824685070a0c35142cd85ce0b344f942e785d20b9c505431781be084c0fb42dd818a0b72182c0c10b220c1479e430785fe0c1a187c633130d0c1e09d8018850b0c246a2428385060a1448542f18086017a176cb6905162cd216ec63f04da0304303829483ef010c016805f0d9a1b5c384875703ee14943d742cd85da2cf2163c54517650aee2a28bb885530b4c32642a58aee091a14ec2dd010d0a361eb87e4809301246ea42099c9e394472382091c910a062bb83a084e309c4476427585e212ba139c2a9059a1152138caad077a2ad2104c39907720822127c52f0b060fc424b836084370e6448c42098a16146c5ae41f9856e25d20facf0504f1009617d8025013507ce55c8ab108c62ad20f2c4cb097a28120dcc163004d06de099821d0d7d06ce014824e835b06847e841a58af23e8a0c6c1d9018a021a0b3c23902ce3fa477f4189883611c20c1c44d094e12a404d8011176100ae7338dfb1d9200ac36686d70d7a1d5c0c18edf031a3b140c48edb080e3b5c2148c04831b261c6fd41839bf600ac36b8757031a38cc0c18ec508422e220c1c02b008a1b3435e87a30dae1f0c3698795044604cc0c48edb083a18e418d84750776060a0c6c4b91bf600ac36b87570d9a1af4099809902e6261c0c58ec503123b6c0a4841d080e24dc2168ed680570114111802a831310c4602402b826600ac03041879eba083c0c38ee1123a089c6fd8e870086062438586d50632399a0c4cf5d041e061c770891d1bf6089c7438ead027206241518e9c8313010c0f9827304e2018c0c682c6830f061c7ae81890f721f043e187090dda1b543658ead034a37ec1128e871cce04dc16482710e020d04206832e834b04e40318289059106267ae8ead030e062418d418d8e661b4a0c4c1871cce3a7409b81890e621cd438486d5031a37ec1128e870a9a0a8c13a81f4831b04dc146806283130a2c16441878c723ab20c1c37b1da5060630d80530bfa17fc2f5809a80a7216430d40118022014a0bfc011060d05b6008818c8157004405540b5802202d20a8c0110b25052e0088408828b00442d74143802221ea045c011011504ee008888c82370044469410f80221552084c0110f6903fe008903881db00442b040bd80223c3205cc0111e2902760088f3a813700443524087802206e2040c1d31321003e00780050139015e008867d0b6a158413140479c2208946ec402f8a5a0d4a008c011013603fa011c2291e8d0046008820f13e2015a008c02f0066004404d90130179004604d874f0d82004401780bd0a9215143684011808e008c00885010a0a020404380b91b3d021e01180110a02141404380b9885e122a043c1a50366051c05c8c2f035a06dc31280570046004434e8037010e0e9c187825304b21012043c0570366069434e8d1505620c3c15d4081810204bc31a802f0046004438683a3017a20e42a4854501fe00cc37b8d0304324012040c0570d3a24b4040822b0c990206023892d036e06cc0d281ad0d3a189418782af1289011e011801101da020421b870d18e2116c01783210366140428281a5073e011c30b81470301011e22d850116ce011c04340ed8046004407681091ad20dfc60e4109890e015a076c09b00ae121c05e8705005e1514018809901da0ca43a786c1170e33e204dc91d00ad02062828501010206040d281b3013503ee02582291f7903d617588d681db00bc1908023002210441cf870d07c10206282861716c600bc1908023002210441cf870d18e100be0d981a5010200bc04dc45b028d00be01780ed076a0efc6a7402f81da00bc60b809b1a86015c01180110d42141c05e8389090e357c69e80b91a9217bc370408181da14042828081076a12346a740818a0214140c0845b00ae1a7448e864c805f00bc30b85050a0200bc1da818100460044017842f008f06cc0d28146805f03b462f80ed005e353c01180110e1a352c02b85050a0e0e7c0408c4b1a7a10dc02383a319e604dc4cc408181da353c28085050dea1a74326404781da00bc6a781b30a0214140d2814702fd00be0768081077e046c01780468103020c04083aa808f008c008870d01da352c07d8057090e34f41df8839008e33cc05e821903ca0c5c362870b030d03b60118011028a015a05cc02306fe004204dc02306e60042043c4651309015e02b8087017a07e41e8802300221c346d78c77034a06cc0a1809b180a353c20c898480af026c04380bd0046) (q (ReplayFast.packedGroup 6 0x3bec11c862700a102ae05e814b03be15f42ac80aa82970a4c05ec121014200242eb80af062a381c0528f5d1e8e07b46fe8ddb002e378c2a381a9030e160c2d487cb0eaa265c20684211f06380c70080bd094e052a0d4c121001202bc18a8df3152e06a451542bf862a09c46ff41218012048430b824a84473d9c2fc4219821e098a10bc6f1042e088c6f342178432085c70242238446085c7444127824e0ab213dc27b07210a2e2c0828b0c2a16e213dc59b0b3e02f202dc98b00b6247a11cc29f075d06e616a82d7047206e2055c0af015609ea0fac1f517550ae65158ab90ad22ada15bc26b17dd03ae2cc80ea8347046c0d1406580ca095a15acecf1c6a05c473642879c6e05c473a4205850e0812159c67102ee2222145c5350af90a1e1438a7d0572253a00ac037014a1f5400a828b05c20a6a0b3c38f02ce0e52140c28115350a6e0048a6d174e28aa14bc29504d909ae837804b20da0314135428d879a0452145c0af00f109960a686c7192502c61e580b084b310841924255801213da129c0091e310946004829a83c7002414b418d85fe0632094c12903c503b60f780ec837b06f42ea41e7805a11f2042c1e70109029600480a4838f0954396418f831e3cd475f4195988a3fdc793418f9d5e387c75f8eb30a8e00c42d48ff71889061e2ba8390827b0984128410b95722a6c15b8a7e815f0f5c146813d021602ba096c951057e2ad2057c1df00120ad413280af20c2332c40b81871e3a094c12c812d129e2aac4e38a9f032a29f2096c009015e205c15a826503be332c1459061030e0f5c78e825304b2159c096818f038e016407780a507f5063e54489c3031e2a02096c95d129a04b449940af856a077c004865b056a099414581df00120acc1eb80af0583247407742bf95720fe453f428b87ae0a2a15ac2bf07ae0ad215fc57905190ad61c685f482f705ec04d410b87ae042a159c9c915762ad46da8a9a8563254453f8da515690aae2d981270561042e2db810a854f0024125428b801202942fa4287857e0acc4a6408187720202090caaf02422ad2141caaf156a11a455c425984b22b1a140cabb05d62722139cbc71e490996004845b20c2092a12ccaa912b627543c48adc84af25447798ab484ab095455482bf12b5095616082c5129d092e3068ab8840b28a449f82b5144d03b610280ec83cb2a6c64b8ab4836f00d473881b7004d028e05181e5141612fc5bd402585a60092124c8ad173109063198f5084170e641e289110e3507ee237891a8037006c12041f983f6263c0fc896683f742a415a82c31631024e0498244814f02b405382d0830f124c40b8490813b02740c341e98cbe0b620dbc11f063106d60a885b8835308741088de6825b1884096408781ce038c043404f809e082a0d1c0ed0415061e32f826282f71384317826282d3131c7914167894a1dc2093c6310c5a098a089c169096903ae2ce809a81230dfc21a40778bf609a2015c3fd0e550026004802b06160a34141404784420b1a015c00919da05ea004c30b0226292403b802b0ec20024125811301d615e4060830b044e24740f58f0505e60684048812705560e0a015c113008e059c089800901d615e4060830b044e24740f5825f1e0a0cb417981a1035a049c01586df07060e1473e8ea51bd60c5c74f416784ae044c00480eb0af203041858077044e24740f5804704be3c1419682f3034206bc7c081270dbe00ac1c18348822703ac0048579018201dc0f440eb80f6077c6248009044e02ae17485a680ef002411380770156179c1858577149207ac3fc8f0505e6024415340ab80f601de004891d015617b403b80b38bce04ec14040ab8012089c0ef82dd189101de0d181b501e5006600c80638616240200cc3050182185479e40098012011c00481df18920f5c00481df0031011e1858a488033312408980c10be9002600480191f450026004830b05d2169c6a2402b80c60cb2004c01905d217c400c8009044a1d84132802b06122eb46a2402b8032002403b876104ca07fc0fe81671c3202ac03d8c05044a0ccc12581ef01de3f2469a83cd06ee147430c802b030e09647188e2d0bc204e44c6402b980a109413a802b04b238bc0238938815701ec00c8009044a01dc10780ef0d1a034c19981b704b238941438e2680ef006417485f1003200243b0826503fe07f40b3822500ee01ee1858d4480ef077c07581d305b5002600c82e90be20022031c37f0dbd0026174893503d602cc0d481fd05d224d416781fb03fe089400c81eb041e09940b38009061235140f581fd041e0ba400c822503fe07ec49a82cf035209940b380af00133864132893505fe097c03d81df00c60dec004406380f6034c70c800907aa039c1e6837f055603fc28e8275049201dc0558617015618d417687790bc20c6c3ef80631bf102ae139828b015501de03b8ea1008a37aa124c02b1d5900260698efb073a3e8428e8b39131a2c5c15a800883530ba449a81eb035202ce7d98285016506a613281ff03fa059c0f581a90612217a0d4c07b03be0b6a00cc2e903d6006480f826d04d20bcc2d381a9034206bc04880cd0bf6095416b86930aca0d0c124807305331c840a34249845a006614c834d03d608940ff81fb060e00647ac81a101920aac124830b070616cc1c8438388f60a24055d0a912e9) (ReplayFast.packedGroup 6 0x19b40b084dd1fba266c1ac849b01622e1434a8699024e05945be80810d56088c1ee83f3019624845b883b7039a0cc405481d108822632054c9e5021202a4347408182c213741dc808120ce266c1ac869502ca25b4065c1a113ca032a111c3590519014602880af1afd08662fa80a10be5063e0768d44830f00244e4417b831e061c71081711ca103b64d1859701da183c13140ed8a6e19f4076817b018a0a5a10bc0af00121cea0eec32f0072077403941158b9e04541d980630b9e0ebc2ab85f4840b163411642018a8a08020a8c0ef02a108060a58c0c83f7151c1394145815e23b2009c145002500661128018803f062c138801f139106be602818c805f1d6435e8045073200bc19c404f835e0abc0274047805a011a0a1c03f028506d6427857b0c9206d20a3c1a1035e051a059c1fb0143028405941fb923a004a050c2ff05f202820fcc431007907d611383e4821b10740ba810c83db160454b802483d7157c15641e9808a237a03ac03500e9066e025807481fb1e3c0cd80fd088507661308a748237151c08d40478bc2150c00480470a5a046a0dcc009178506a60578ab6806f192c21780370c35058e0418a171fee3fba01bc67f006d049683f8ff7166103ce0c580f3139100fe33e85b10bce00de09d8218803b06b401b822b1095005e00b80a500ed005e00b81eb007e00dc0128292802f005c14a860f03b1005e0f681250b2e0bcc0b18f7f134609b40d781a1003a06e40d482a50d2608b42b280cd0532005a0f3c34d1e8d07662e48f3c838f019c00a41ad80ce08ac00a407980f2004a03ac01500ce01d20d1c4d507e60c7428f86931b950636113822b0049060633885ac82ff192c0c04123956e23b41e08ab4823f0cfc22b41178ef60fb2079c0f315a20a1a079ce611c5a05cc76c40c783c2031c1e780f2805700240154111957229fc54d811712a100ae03380af14fe2ae455a895100562ada081c111156502de0048067015e35da053c009155d024e55a8a9b0506325a045c17f068d01be02a802680d7048422c406783b2040c04982fd0246022c053806700d601bc05b80268127040c05380e100de01ac03381d9031a023c0d6811f012608fa0c6c0a7015e01bc15b829a8233002469c40a7814e040e0c681af02320314081417b82f6268a0c6c18d1f8d040e057829a812b040c04a84ad07c50636037806b03d9024e037906d1f0e09ac0c685350125056e4e781a2820b3d640278268804304140ad8020837713e427e84ff171506de10a824c835b0bec0db41a985ce091a023c02d008d068e56b8acf098a27420c7c18702ee05d4704401f803e0ad20c3ce431d5205cc70d417b8b2e18447f1412b8a6e18b409541799df60d12068c94b0761007e0bc801e802f005c6ac40cd840203340688342824b09dc7e1812482f305d40bb8e0c828719f40a14125824a099a0a8c5e51241052e00581e6819f3d4c28e827702f2099a065c0cb019d049e0b084b082431a4c34d869f02f5046e0c385a8816f005c0f640ab81ae222a012c025035a3c140ed80a1815e014600486428043005c010402580a20094050838d111d0286012822d0236028405b814a81430284012805107a602aa050c025045a3d1a046c2cd05010096046811b004a15e40288f570b66049c0fc408d823617b4057808d04460322046c0250aee046c1d08051199615e47ab85ed0ace02bc49183890ee60234290851b0376067c22d8009055607a453f82db15720bdc54d402580a2046c012812100a2046c7ab814a804b3d5c2f380af0b6600940504121823617b4090811b0bda01447ab80af07120544290411b8236014205ed01d087102de7ab8051817a08b40048051015e0c2c0fa81af016e08145aa8a2a825b3c2c4a840bd80a215e43258012814301dc13c405180a20024185865a80a3028402885ed017a048611180af0193002447640bd80a2002405788ed017a1fe4536827d06162a6a05ed0310afe407c0908271025a3d1a055cb55045a02bc111800911b9014602880a1845a2d540504051817a002402881a3077202ac2eb80c909261fa409640c9801237cc75f8e1f1d4e035c0c782b306ca3aea028c1a3017a0c2c05785d70026125424988cb062a10346f68df71bae28ac018827903ea2ed41e588bd019201442598360834702f42b380af0446002447b88c911e60e5425c81fb0c3e188447887e911d102f67a380ab017a068c24987e900120ee409641a38bae37cc7578ebf005a00241b4837f1d663aec5da84211c9d061e790832682971f4c2d98126824308ec09340ab88b6004c1168579054d014673f82131bdd004e0a58121030e02ac0c380af002604842a985ed1eae148c0d080511dfe09e20c3c013030e02944474187802602bc09085ed152e3d5c2918151834207d2090c121029700240098f571a710486009811b87a602f605285f2815716cc15440a1801228aa009c149002501462cb81868027002451580bd00a23d9433280ab0142085c0f68013034502f60048a2b0156046c0288009017a0ae475e411b80a20024055814b0cca3d9408d812106160812090c0af0241052e05580af00120c2c0e38121862a37ca05ec951058a2ae2055c0510012092c32686170c4e0e2a028c051051602aa028c121014202ac00480af0bda179c0d48575030e0afc29d859502a2)))) (q (q (ReplayFast.packedGroup 6 0x30c407f84170842309c60a8601088a3c0c85541dd985a02d4618841d01ff063c0c840b5832202d41bb8c14816b07740c884190066107c6138c2d0c02145407f8c3701a6192c33f848b013a111c05a40ff832215141be8365187a03fc610421582762e220eec1dd182a00cc0f8421185ea11c20f8c19106ca30841be81b5187907761bb8190839b13f427c813503e2043a0e0c9071a8106fe1b48bde837b33ec1818d20837700b40198bbc82af13fc27e84f908e21e443ca86bd0ea6055a0dac39b120d06562528b64831f13fc27c8b6707922d5a0c1c4ff09fa157204ac08309fe13ec4778150802311141d283430376025428c801082ff04ec7a8416d89fe13f43b287590eb61d340abc9ef066d054627d84f911f5053609b879508e5050e3a98173122d04f647f8763143d04ee796890481130dd41c08009032605741ab80890b1e1db438b823504be018a098c37502b902ae00480aa8247241c3b58126822b150c00f8f1a821f13fc27e81568213097c08440ff864e03d63b1890680bf0ea4026805e8183030410c40eb939207040df88ea81bb091c0da40d5848e050a01bc247006d00fe123803e81a7091c0bf408b848e022a064c24704f502e612380ea810f091c04340b7848e060a008c247002102d6123816c8147091c05a40a1848e04ea04ec247021d026e12380fe812f091c7b44085848e026a029c64b084e014a040c21d04223772009c247002501fe349809c80bf091c0e8829c804b132c07a401f841e27c400f80251bd208445aa4025843e2d5200fc21d16a90066805812900dd003e0078e57004a399448e8de10032397406f8e43003e30142188149063e233a00cc00f1cae0094732891d1bc2002400c8e6706f60ddc7058363180a398c06b80291cb6162462286d9085a1d643938e5e804b009472e800f1cae017c1bd8e0a80bf017c6f080191cce150c004800f1cae00a41b182391cb5017e00c8e670bc2150c004800f1cae0d8c1bd83771cb6382c2c48f2701061f143ac8355197a1bea012c0190ace0ee411f400f801e3784012801f02dd009600c8e67004a39942f08e3b042a151c02f8e3f175e1ee4030cef90e1206da02fc0251cca38ec2a680191cce178410a8547175e0aec30487b90f7a382c00087090f921c04129825f005f160c1504025801e24746f0400f8032399c00780471cc9003e00480191cce151c3d787570dc6003c70580d70366002c09f821d1c85003e00c8e670a8e1ebc3ab86d7005a00243a687510f92003c72e802f049a38ec109804300c2037406a80590642007c6298c571c860094098837f1cc6017c71f82850ee5017e38485470622162c5988bbb1a1e0214354866b0bb2153c4a4405d80860732017c009003e23b2007c0191cce151c3d787510f921d5c38f85e301be003c7058f47041e00ba007c0191cce00b400481a30b12396c2c58e3f01be151c3d7874f0eee178c1e28397012e1d443e485ab078e1aac2c383b90eae1b8c3a6877b064202640d9805d172e003c0b3807f1cbe06f41274049805208e2017c0090032399c0f18f271776097c02f401f814a002400c8e67005e395c2a3801f1cba034c0248de1035a03940e382251cca382c10785a71c761784018813d032a017e71f82431cb501260178e570032399c0238e651c86087400c8e67015e034c09f804303ea38ea017c0af00122adc05280af0032399c2f08e65035a378460281f50b4e390c0ef80b708620c7a00fc0af0032399c00485e3156d006600c801f1cba00bc0578389058209a2017c0190712382c00f8e5d01b6032200fc37d0033006402f824700320e1c70580491cca24746f0802f00120ee4077801f072e0db472d8115010606cc36c875906a60d442c186fb04c6180c30280b90245007e1dc801e809300bc00c83871c16398c00483791cba036c2f280491cc2142c0a28b7c8093006483883871c16378406b8009028a012402fc3791cb901261dc8150805f00641c38f5706f200bc0f08f5500a100be00c836d1cb60e1c70583791cba036c0178de103ba0134024821b1cb100be00c83871c160db472d808306f2397406d8f570a12002401481b30db21b6c367877707860f1c485802f072e17941488e591cca017c0208f768033006405080af0bae398c0048ab50b6e2aec25e84c709962acc55789c90102062c13883811cb902860528019015e3d5c0b280a1111d006600c8f57014602946a28fb300a1028e00c8f57031d015e00485ca8033002402b80190246397200cc0571cc600241c0836707b6382c0c58e5b072e020c4e4801906a212fc55a40199cb6020c004876d0dc606cc6f0801913e1015e1238e571cc6002406980b11c7e09ac1c083671c16062c72d8031212e1b6477c8759029a324c13084970df638ec3008057014509ae72e826b035a09a2135ce5d001203bc1ba80a5051a1cea134c1b91cc9099e057873a849b089c7a3424785fe0be4028421781a609241e28509072e085a0f4c0d70426091c29981e8848f01142a882131a1d08fe2fb81b884770e5c28e42398bc2035c0ca42238b16068a0e6c213027d017606c80290dae1b8c02e800b1e5d068e2f1811a82cb00241478a2a802b0054033816e816702cc15441278a8e3c9a08fc54518450426180805081db18bc08f40cb88ee068a058c0af01d902a612d82b28103) (q (ReplayFast.packedGroup 6 0x7e4006c00d18ba022c04e800d1a9a075400784ff11f21e0c3be86ef0eb6060c64a80cb0156355c0728c3517a502ae0c18c9509fe13f40658d570156152c09783410679032e3258227152d02ae0c18c9509fe355c61a8a4517a5022e00681d5001e022c20b80aa816b0dfc007409d801a0274209808a81570dfc6a8409d801a003c27e84f9013a1df43ad8793030602ac0ea8c5d192a07345e98471006a039418940ab801e0dec04e877f0ece003c1c281ab09fe0e1c1b7815f0d0e057204ec00d11f2022e007801198ba0dec0be400d89fe13ec27e80110822022c1f683eb000a0032045c4ff09fa1df4361875b0ea60cd419b852513dd00de1bf8dba8023004420a8419001e05f41bf8c78802300dc3a686bd0ef6043c0c1890511f2004201bc4fb09fa00dc1f683eb000a2f5a01bc77d0eb6043c0c18037120a004600889050306022c07c8c7e8117043c5de40378efa1d6c0c1810f06420854008803717ee2f043258559152e06342bd4037842a1df43ad8183006e014e0d38969038900de01982150efa1d6c0c1800f01ca00dc0b78cac806f060c007802300520cac65940298702003a008c00f17d632940118dbe801b00342948843066d003e029803706ca0404007803701560044065818e802300a4080400f801e022c04e8421083236ec6d880111ade02d406e8dc8816b003c04e8421011636ec20c8db1002235bc01b840d016a00c432580d301aa03b409086bd0e9a3d42090c10f03062fc44b48ca8813b022c0078c7918ea1054637801118c6037463f809d0f3a1af40878183177a03e64b48c408023014c008803681bb003c2a280b5006204ec193409d801e31e40458c75081a00dc19084fb09f2034c33484d301f20af2045c095001d014e007812100a6022c04ac41f083631e2045c0b5011623fc3ac874d045e003a045c05308b6048400780b509f613e46c58c67013a05cc26887a10ea61d2a029c121006e02d400784fb09f2022c6c58c671b0e05cc210809509a21e843a98b89132e36446cb864b0bda0354029408b824200dc05a800f006223fc3b487a1024a05340da808b027a192c2f680d501b904f600780b5027a15146e4815118fd053605a88ff0eb21d34007840d029a058463f8545122505860908037001e0c840b0414d881a048401b800f064210840a68dc902c3034c32580d50725053600781438a8a18aa092c00f016a36ec63a842102a1048608084d701550276007809d18cd02ae08080ab006d040627c8009156903e605a817102ee31e2076c00f190610846e6409d883e361a014c03709fe13f4014403782fa02d4007803109f613e407c815f006e06ac2108143065500de00780f902be151c0768159016a13ec215803702a6107c09e819502b900de07c815f006e071404e815501da0564215800f0c020c842228403071d027605a800f006205fa01bc0ed02b210ac05a800f01f2057c2a38601006200dc20f81530c96323c334867f013a03dc131817104b604940b181930b42057201bc0ed02b210ac05a800f01f2057c2a3860109fe13ec09e815d0362100c08083ff06b60a7c0908263006e155c22b40f981da0564300800f016a13f427c80f9038a05842158371213e057431a864b11fe054c0cc8769083e05320b0c0b5001e00c427d84f9035610840b984d10f4213b207cc00f016a13ec27c854501f206ac210817306be287a07cc00f0a8a02d41b8891302b903b605a800f083223e43bf86c30ece1e7c3a9899702be13ec27c88ff02ba0dc447d81aa8117022c641409589f613e46c58c670bba3602045cdcd012a365a042c67d0116112404240a3882e23e2007c0f909fe13f427c800f00d72dbc014c3c916b1003e0078c5d016a00a403582031aa101ae07c84ff09f601ac1e484d716b501ae01484f9001e317405a8a0702e23472014c90f001e03e427f84fb09f200a40358b7516ba0b940b083a5067e08dc1c9406b831203e2014c0f909fe13ec03581d7030a0584014406b912613fc27d84f916ea2d7417281610d2206140d0819d053e14d407683b700d6109c24a84ab014506260eb818502c202ae27f84fb00530f245ad400f81f20ddc0c580b509fe0de41b18377043600a400781f102e637340558d8a801f0ddc1b1837918f2320c63388ff0ed21e840c4800e84370ddc10d8c7903e205dc007421b86ee0d8c10d832f04062fc210dc40d085a07c40b98db11b16114447c4191883a073207cc0b503aa05f40c880f90356080e0b981f189fe13ec27c8a01140e126c5024191921e062a0c4c4fb09f205dc33884d281ff14941018790816b30040c884ff09f602d420680ff182a00cc10e8c3d06ce30840c48c2d084e309c47c877f0d861d9c3a9834f0a4e0ca20c4c0ff182a00cc05a840d03e230c427e84f904b21d4c3ca821b0311087607f8c15006602d420684fd09f20cac3a687530ef61e5447c8c27084e30b423880b5081a03fc60a803306561d343bd88f9184e109c616821b826e303a0eec545065103fe05a840d085a309c47c877f0ece03fc6108191120e0de461e40ff86c6064205ac191016a30c40ee80ff186e034c325866901aa30f410c8c051829086627d84f9084200cc2a384ce81ff02d461880ff1836086460a8421042908660c884ff065e2edc1bc8363186a30f4610875d0ece241a07fc1dd016a) (ReplayFast.packedGroup 6 0x2f4c038876d0012018c181873d05de10ea011c011003a34740ea800d016a35440ba8cf100b204cc004830313920c247c5894e804300cc00780030042054c6df8d291a1231d402a8036804300cc000800f00c2008421780b502aa05f401181590c021114201815d01160e240af402180660164030800109fa01a40108c791ade08840118db1088a02ec1168a5480d3066407b81ab02fa01562a28054804300cc0308545000200846318d1f19ee0156099842102ea0f62010c03300b213fc27d84f90042033c02a801f045a295c52c849b14a50086007803b011e3d1c034822d019a02ec28e806f08960f340104069801e3d1c11680558ac6402c02a8f1d0419018600781c51a6631fc05a8dc9010e012e33882188067000c007804b1b7e07145fb836918fe3644019806306fe374c6e484210369012e00780030096054c1b48d8701160102025c00f000201840258bd903922f0405d856300aa2f948058233199a06ec5de841908922f7c0da8bfd03ce025a025c061001e018c034804b044a01d2034c00f034e32cc1b4808b1935018600781ef00c23d1c1168063801e0dd47a38001014a01ac29a806301c20394034817902a9018e00781e700c616cc035c00f014a00240f390311e8e13e403580730616223c47340738112003a035c001001e02bc07280690b7202140aa406183de003c01d800900c2023c7a3822d00d6022c0398e19048616840b5901f06c101ae00481ef0002003c6bc815f1a2e34dc67481eb009a0394181806a811700242f0812280e707bc000800f1ac6057467d81bd19b607ac02680e500d70a8c03981db14f90186007800900c2064c66883690bc2048c65f40618012003c27d826100c2057c1b482651b2d0186004854500c217841d64023883223f432b401d83f2003a008c003001e054c1bd8d4c801b008c00740038006004422d8149001a107c019806b17922f3409b8985003a2f9447c8c5b061900760088003001a107c27d84f908562fc408681750dd21e7c26840118006007400881c5012a04dc0cc4011803a003c0088003001a107c01980e500a604bc1b4808b012b000c006841f006613f427c8d8f03b9022e6c881b5010f0e046e9401d803a00460008003001a107c01984fd09f233dc09b8210801b0004007800d001e00440ea806b17a600d4072884b00a6083c09780710eda1b2c00e8d1d1aae33c41818639059101c606581d480d70024001813500b2116c0a489508023000c007837b001e0e140d584ff070e0dbc045815f02ba1a1c38a80a28007003c001801080470dec62e400d9a760dec0aa400586fe35ba001c0030002003c0be8c63000a039c071809b00120034011840d012a42b433984a9089e021a011c4fb09fa13e45b7823116e9003600780e509fe031c556400582fa000c00784fb09f2008c0028b7507e600345b34005800a2ef4011800118c605f400184ff09f601ac5ad83f316ae025428b80b680d70004631817d001e0e946338381190603d443e402382fa13fc27e84f900d500160008c63000a007463f4005801e05f4002800d86fe0252002c545001e00046318053025e13f427c84710f2a1efc0b78c4f05963102001c001001e13ec27e84f918de318c2088023001a014c097800308e2001408b8790801b2ef40dd800d18dd014e02684f0804731bc0be800f01ca06ec5de800d800604e4627400389fa13e4208847109f613f43c887950ef61d4c5eb83ea800300040118c7f004605f4482800d00a6003c06a837f06d2000a011c00d0002014c007802302a636fc10a8421006d01061c08dc48047003400084ff09fa13e420f82151a2204dc23880ff02ad0036000800d03aa355c06989048003014c006800f00820dfc0008d4d1aa2032c3b2875b0306325462e819100462f4a000c00f00820da41bf80d500a60004001c6bd0e9a000c0388d8680071d743b384ff09f6000c293834e80e3365c6c5854708360c8a000c00f00820da427f84fb09fa043c0c18337066a002c0008525064e1d343ac835117be008c64d404181aa014c006800f09fe13f40ea815302be151c055809d006a06b40ae83730356106c19181570e9a04bc35e8183066e069c020822900e10356029800d001e13fc27d84fd07020e241ba81d502a606ac0ae841b01aa149c292834f0f020cd206ac4ff09f613f4001816d066e002c1a840ab801a07540e48547188e043a04ec4ff09fa151c48380030eb20cdc3a68d2480a70034029809d01562f4c08780d38eba1d9c065c00f07020da40e08d5c81570274029800d001e0e041b48d5d1a82241c3b2875b0306241464a89691aad0276029800f013a151448280030d7a1d34315836918cd0276029809d0eba1af43b3874d015600a4641890718ce0da400740ab89fe13ec31585270a8e0d3c014800f06d2365a04ec053001e13fc27d84fd021e060c19b8335001600040208525064e1d343ac8351013a039403a816f045632b204ec053037e003a029c00d03aa014c0e4802d0155014e00681d500a61af43a6809d035a07140a1817c813b014c35e874d0139014e0c1890500a5027600681d502de069c0be818300661d743b3809c8157043c3ae86bd0ece1d3404ec00f09fe13ec19385270a8e0d3c098815e801b0034045c00f007a0dec2168158801b003c04e800d01160dec0a9408b801e))) (q (q (ReplayFast.packedGroup 6 0x24746ef82271c72035c02e40078062178408d4003800e382472880011c960024001800b1caa0d8c72480830b12004448e8c051bbe06cc36c87590e4e0072008c0011c960d8c7248e550012394c02085430092377a005c00b0007001c70480011c96391400180631bbe035c01a8e530bda07d40038e090012000c0318ddf1c8a000472583671c92020c0d986db0d9e035c0188e39006e0bc2001ce451caa004410780031ca6007c02380151bbd000e008800707260004725891d041e00dc0f681f50ab217ac00140119c8a39542a380071c1200240088ddf01ae052c09f40118022247472940119caa001c70480310002392c2b380470bc2377c02581c702de182471c400b80020de472540078002392c1c08029000e39147288e550002392c00483691c92002c00885891c8a151c0c08e4280231f2c3aa891d10fa377a005c03b0002392c72985e1008e002c6ef87c50f8e03940b78ef90e121b0471c801f023e06dc7238e3d00a61dcc008814110aa017c1ed4029800e39147288e550052394c0008e4b06d239242c48009123a377c3f986711c8500a672880071c8a393c20d8e550a8e0c8c3a887c90017000472580090bc20182003c00106f6392a000c0011c8a001c704800b06de3922005c0011c8a001c704803d00023914005801d885a3932005c01d1ca2001c70480011c8a002c0fc8499005200b42ab86170af500b600e8e511c9e142c1a583b9041203444b08b7480533944727850b00160ee405780210a3624746ef814900b6296200ec0011c8a001c1c28e088017000472283b90071001e0008e45077200e4003891d1bbd001e0008e45000e0db400380d90002391472a85e306d639440548e42800f39240038e53000239140198009010606cc36d86cf000e394c06c805903ea38e401b804311bd001e0008e450772159c01440018002001c2f28e52800f001c72a80631bbe002c12681e71c7200dc81880df0ad607da005c009000e39540318ddf1c1203641dc82c111d9001e2f180018002377c0058e550642006c48e8225000e394a000c00b1caa000470480df008e0174729824d1c71002e0058e3d000238240f390308017002c6ef80631caa151c2c580090b521f1477c801d1ca6046c39b825f04c203ec71c401d80c639541908a11000d002e004802d0016088c72a400b8002382406f83751e8e079c724820b1c8e002c729824d0042076471c400b800238247a380df00b2159c187823b045900060008ddf01b200bc729803101320ee4077800b1c8e00fc71e801d1caa090402e8397196a38e201fc05704be098471c82270fc10076004801c801700046ef802f1ca60ee404c80ef001203640058e55008a38f400ec01d007e23d2022c0011bbe00bc729800b1caa036402b81e90416097c71c8e490ab2089c48a812b040d00764d180210035002e0008ddf008a002406c803101320c841dc85a30a8e3d440d1825d072a09243a687510a5a12e435e87c920ee0f9c2d54001805e394c018809906420ee462680631caa151c00480db03f638f45cc811b04920904804874d0eae1d4429685310b0a161c1cb800b00fa1af437187c91896059c04f85ab1c8e39340e186ab067610f400e843f086e0002017c04d00c600bc72a404d9bbe036401ac00904420802017c8110b461d3c3bb85450ace085c1dc85f700a9001e72285df0ace38e42a680071c12007c15d40079c72153472285df0ace007c08a80070f7a097c13087c91c7a00bc12940118bae018c72a8009003602941078021111e394c2fb827f108a0f2c0258e09006a0dfc1b4837b1ca2392472281270f8a1f1c77c87090d82047c7238225009a00442b68e39022614d40db815b1c7a074405e406380360294031822b1c96394c2fa81b880c700241be8381031605ec4e44061824e0da4724404b841e010472280311caa394c1128e390bc21822020ce531caa0d8c1bb8e491ca2162412987c50eb21c9c65e8e4c807300a46ef80390082083c0cd801e808300a46ef8e531c961794020804b0bee01841b780551c11018672a85431c9617940048e49142a1f1c36089f1175e089471c405581b62482025ce531c96179400483871c12036c0a289208083394c05781b91c9500a67298e4b047e394c72580df04421794004838706da3824724808303661b6c38e802880370c2c0b280af0231004e2ba8013020a01fc2cf801a806f02046ef82131c71000e32280b9000500ce0108f5c804702c47d9401b80360912008c021015e004410240218af203040c6857900420024019824b06ee0dec004802301e500ce48e81490047008c0c6402983c604241284023886206ba010c3d30181000600080fc803b00043db4011809a08b2007c45b00ca092a006c26704e100160578005123e2cdc1448ab4800b02bc0c384cb157624941448b3c800702841314001801e00340008557000600440fc864b03aa15ec845801d016a0082001c003001e00140a98037000600140a9800f0082000c00281530a8e003c00483691b0e241c2c487590f8a06046944021801a00042ab800f09fe13ec27c836907a63c1c13a8b8e800b0c8400680010aae192c2bd818d01e10006000800f02aa0dec69d80291af2347c631804b0009007627f84fd084e11145ac83c9091500360108011003a075468e8cf1001a02d46a881750046) (ReplayFast.packedGroup 4 0x169c0fe81ef0046019c05781ad00da2adc088802b19a602340f080e505c5001e004800680030024000800780ce2542000c001102e001c000801b014a169c0fe800b1e821e1401d835d06f6002c06280a5000e006c3c289350b4e07f40008f410076009c04d80110121002e0098001000e074c005819f003602942d3814f001d004600080070016006c0ef80a5029e019c004845b0021003e0ef806700120f3428e800e8027000400381d30016067c00d81df014a169c0a7806701de24d4004803b0032003e0078011825a02340f2400b814a169c00483b901de24d41dc80af0e76250c0568018800f002c03380a5003606b40ef814f0046002400381a88017019c05285a70036016400081df03fe3ecc0a78009077206a4005826f0252095c0968a9b0d6e0ac2005c23d032d001e0968cd28003029c00d80a50b4e07f40a78023000e302c00489c9020e077c0338009025a0002003c01b03be019c0578009035a01b455b812d0002334c08380e901ca0b8c4e44003800615d401080070c5203247ac804f0ff1001e00180210b9202bc00980790186051c13640039f4616cc059400180060004725800706ee3912003c003000e3954000837d1c95001e00180011c96001c1bf8e08800f002c72980030002392c00483651c921624003400b8036)) (q (ReplayFast.packedGroup 3 0x4742e480090006001c54d8ab515762a34005865305be003c2d180770e2605a40ff8ab3155e19b41d0400f956a2a6c010884520ca042c46b81e5012612f40f989291565001e185805100120ee40074003861601440048003000e003e80d800c800f0c2c02888cd023a002400240038616014408e80090772000c002c10b000d000e18580510012069400185a315362ad455d8005151a116c05f4007800e2722005c1cb039e23ca000c00100a1001e55d8ab5004a2a6a000c01b014a053c2d381ef0002001c01540018c2a0002003cfd70003077c000801b014a169c0f7814f005632840008009000e029400d814f144a) (ReplayFast.packedGroup 2 0x60c2c000400380f6006c010830b00a217245d0830b00a21724010888f00120c2c02885c9023a000c00585a315762a6c35689c9011a03ac47685b3000e14dc1c880050772003406d8fb70205002e01085f720ca0ee400240038006008418580510fee0954003c3a103fe005a001c30b00a2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23947 : (runProg 6 (evenMask 217) (s23947,get4 s23947 0) p23947).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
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
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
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
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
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
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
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
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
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
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  intro h24 h36 h82 h86 h88 h90 h100 h102 h122 h128
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u89 := (R u122 (R u90 (R u82 Z1323 82) 90) 122)
  have u92 := (R u122 (R u90 (R u82 Z1329 82) 90) 122)
  have u94 := (R u122 (R u90 (R u82 Z1332 82) 90) 122)
  have u74 := (R u122 (R u90 (R u82 Z1334 82) 90) 122)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u122 (R u113 (R u82 Z2576 82) 113) 122)
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s23947 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4000,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z951,(R (R Z5149 u36 36) u100 100),Z951,Z951⟩,⟨Z2125,(R Z6031 u74 74),Z2125,Z2125⟩,⟨(R u122 (R u113 Z2946 113) 122),Z6869,(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨(R u1 Z200 1),Z4512,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u24 Z1192 24),(R Z5345 u86 86),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2278,(R Z6160 u74 74),Z2278,Z2278⟩,⟨(R u122 Z3220 122),(R Z7338 u92 92),(R u122 Z3220 122),(R u122 Z3220 122)⟩⟩,⟨⟨(R u65 Z447 65),Z4810,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1606,Z5503,Z1606,Z1606⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6468 u92 92),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3462⟩,⟨⟨Z697,Z5011,Z697,Z697⟩,⟨(R u102 Z1966 102),(R (R Z5785 u36 36) u100 100),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R (R Z2699 u100 100) u114 114),Z6607,(R (R Z2699 u100 100) u114 114),(R (R Z2699 u100 100) u114 114)⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4092,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z989 24),Z5186,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2154,Z6071,Z2154,Z2154⟩,⟨(R u63 Z3025 63),(R Z6978 u92 92),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z272 u38 38),(R (R Z4588 u36 36) u100 100),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1260 u26 26),(R Z5367 u86 86),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2318,Z6268,Z2318,Z2318⟩,⟨(R u127 Z3260 127),(R (R Z7634 u92 92) u94 94),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4865 u36 36) u100 100),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1712,Z5650,Z1712,Z1712⟩,⟨(R Z2504 u128 128),(R Z6503 u94 94),(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3553⟩,⟨⟨(R u79 Z744 79),Z5041,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2001,Z5856,Z2001,Z2001⟩,⟨(R u113 Z2745 113),Z6639,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3746⟩⟩,⟨⟨⟨Z88,Z4172,Z88,Z88⟩,⟨(R (R Z1071 u81 81) u86 86),Z5236,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2211,(R Z6107 u74 74),Z2211,Z2211⟩,⟨Z3096,(R Z7077 u74 74),Z3096,Z3096⟩⟩,⟨⟨(R u79 Z328 79),Z4716,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1412,(R Z5397 u86 86),Z1412,Z1412⟩,⟨Z2354,Z6322,Z2354,Z2354⟩,⟨Z3320,(R Z7685 u92 92),Z3320,Z3320⟩⟩,⟨⟨Z600,Z4924,Z600,Z600⟩,⟨(R Z1812 u100 100),Z5731,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),Z6539,(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,Z3614⟩,⟨⟨(R u15 Z761 15),(R Z5073 u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2050,Z5967,Z2050,Z2050⟩,⟨(R u63 Z2826 63),Z6680,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3799⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4320,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u24 Z1130 24),Z5299,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2246,(R Z6134 u74 74),Z2246,Z2246⟩,⟨(R u127 Z3164 127),(R (R Z7123 u74 74) u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z380,Z4773,Z380,Z380⟩,⟨Z1508,(R (R Z5454 u36 36) u100 100),Z1508,Z1508⟩,⟨(R u102 Z2383 102),(R Z6432 u89 89),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3378,(R Z7730 u94 94),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4956 u36 36) u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1923,(R (R Z5766 u36 36) u100 100),Z1923,Z1923⟩,⟨(R u113 Z2635 113),Z6570,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3649⟩,⟨⟨(R u79 Z793 79),Z5101,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2089,Z6002,Z2089,Z2089⟩,⟨(R u24 Z2872 24),(R (R Z6737 u74 74) u94 94),(R u24 Z2872 24),(R u24 Z2872 24)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4028,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z966 u81 81),(R (R Z5154 u36 36) u100 100),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2134,Z6042,Z2134,Z2134⟩,⟨(R u122 Z2994 122),(R (R Z6889 u74 74) u92 92),(R u122 Z2994 122),(R u122 Z2994 122)⟩⟩,⟨⟨(R u1 Z213 1),Z4540,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u24 Z1196 24),(R Z5351 u86 86),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2287,Z6236,Z2287,Z2287⟩,⟨(R u63 Z3235 63),Z7389,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z480 u26 26),Z4838,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R (R (R Z1653 u88 88) u92 92) u94 94),(R (R Z5598 u36 36) u100 100),(R (R (R Z1653 u88 88) u92 92) u94 94),(R (R (R Z1653 u88 88) u92 92) u94 94)⟩,⟨Z2454,(R Z6475 u92 92),Z2454,Z2454⟩,Z3498⟩,⟨⟨(R Z721 u94 94),(R (R Z5016 u36 36) u100 100),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u102 Z1970 102),Z5820,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u49 Z2706 49),Z6612,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4108,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1006,(R Z5197 u86 86),Z1006,Z1006⟩,⟨Z2167,Z6080,Z2167,Z2167⟩,⟨(R u127 Z3051 127),(R Z6985 u94 94),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u102 Z282 102),Z4652,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1366,(R Z5371 u86 86),Z1366,Z1366⟩,⟨Z2328,Z6279,Z2328,Z2328⟩,⟨(R u63 Z3266 63),(R (R Z7639 u92 92) u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4886,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1736 u36 36),Z5662,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2511 49),(R Z6515 u94 94),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3561⟩,⟨⟨(R u79 Z748 79),Z5046,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2010,Z5865,Z2010,Z2010⟩,⟨(R Z2776 u38 38),Z6644,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4188,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1078 24),Z5261,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2223,(R (R Z6118 u74 74) u89 89),Z2223,Z2223⟩,⟨Z3105,(R (R Z7110 u74 74) u92 92),Z3105,Z3105⟩⟩,⟨⟨(R u79 Z340 79),(R Z4735 u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1420 u26 26),(R Z5402 u86 86),(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨Z2361,Z6336,Z2361,Z2361⟩,⟨Z3327,(R Z7703 u94 94),Z3327,Z3327⟩⟩,⟨⟨(R (R Z615 u74 74) u92 92),Z4935,(R (R Z615 u74 74) u92 92),(R (R Z615 u74 74) u92 92)⟩,⟨Z1817,Z5739,Z1817,Z1817⟩,⟨Z2594,Z6544,Z2594,Z2594⟩,Z3619⟩,⟨⟨(R u15 Z765 15),(R (R (R Z5078 u36 36) u86 86) u100 100),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u102 Z2058 102),(R Z5983 u92 92),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u127 Z2841 127),Z6691,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3813⟩⟩,⟨⟨⟨Z173,Z4340,Z173,Z173⟩,⟨(R Z1177 u88 88),(R Z5315 u86 86),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2254,(R Z6140 u74 74),Z2254,Z2254⟩,⟨Z3177,(R Z7131 u74 74),Z3177,Z3177⟩⟩,⟨⟨Z397,(R Z4786 u86 86),Z397,Z397⟩,⟨Z1515,Z5461,Z1515,Z1515⟩,⟨(R u102 Z2389 102),(R Z6443 u89 89),(R u102 Z2389 102),(R u102 Z2389 102)⟩,Z3415⟩,⟨⟨(R u79 Z659 79),Z4987,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u102 Z1954 102),(R (R Z5771 u36 36) u100 100),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2665,Z6576,Z2665,Z2665⟩,Z3666⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5126,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2102,Z6010,Z2102,Z2102⟩,⟨Z2888,Z6776,Z2888,Z2888⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4040,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 Z975 24),Z5173,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2138,(R Z6056 u92 92),Z2138,Z2138⟩,⟨(R u122 (R u90 Z3001 90) 122),(R Z6921 u94 94),(R u122 (R u90 Z3001 90) 122),(R u122 (R u90 Z3001 90) 122)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4560 u36 36) u100 100),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1200 24),(R Z5357 u86 86),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R Z2292 u100 100),(R Z6248 u92 92),(R Z2292 u100 100),(R Z2292 u100 100)⟩,⟨(R u63 Z3247 63),(R Z7440 u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z484 u26 26),Z4855,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5606,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2478,(R Z6483 u92 92),Z2478,Z2478⟩,Z3521⟩,⟨⟨(R u15 Z727 15),(R (R Z5020 u36 36) u100 100),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u102 Z1974 102),Z5839,(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R u113 Z2727 113),Z6619,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3725⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4119,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1025,(R Z5206 u86 86),Z1025,Z1025⟩,⟨(R u122 Z2176 122),Z6087,(R u122 Z2176 122),(R u122 Z2176 122)⟩,⟨(R u127 Z3062 127),(R Z6989 u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u102 Z291 102),Z4676,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R Z1393 u89 89),(R (R (R Z5376 u36 36) u86 86) u100 100),(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨Z2343,Z6286,Z2343,Z2343⟩,⟨(R u63 Z3270 63),(R Z7650 u92 92),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z573,Z4898,Z573,Z573⟩,⟨Z1765,Z5704,Z1765,Z1765⟩,⟨(R u49 Z2520 49),(R Z6522 u94 94),(R u49 Z2520 49),(R u49 Z2520 49)⟩,Z3581⟩,⟨⟨(R u79 Z752 79),Z5051,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2025,Z5934,Z2025,Z2025⟩,⟨Z2781,Z6659,Z2781,Z2781⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4264 u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1085,Z5267,Z1085,Z1085⟩,⟨Z2236,(R (R Z6124 u74 74) u92 92),Z2236,Z2236⟩,⟨(R u63 Z3127 63),(R (R Z7114 u74 74) u92 92),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4748,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1471,(R Z5411 u86 86),Z1471,Z1471⟩,⟨(R Z2370 u38 38),Z6343,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3353,(R Z7715 u94 94),Z3353,Z3353⟩⟩,⟨⟨(R u15 Z620 15),(R (R (R Z4942 u36 36) u86 86) u100 100),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R Z1893 u38 38),Z5748,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2610 49),Z6555,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3635⟩,⟨⟨(R u79 Z785 79),(R Z5084 u86 86),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2066,Z5990,Z2066,Z2066⟩,⟨(R u127 Z2850 127),Z6702,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3830⟩⟩,⟨⟨⟨Z188,Z4360,Z188,Z188⟩,⟨(R u24 Z1184 24),(R Z5320 u86 86),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨(R Z2264 u36 36),(R Z6148 u74 74),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3197,(R Z7156 u74 74),Z3197,Z3197⟩⟩,⟨⟨(R Z403 u88 88),(R Z4793 u86 86),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5470 u36 36) u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2393,(R Z6455 u92 92),Z2393,Z2393⟩,Z3432⟩,⟨⟨Z688,Z4991,Z688,Z688⟩,⟨(R u102 Z1958 102),(R (R Z5776 u36 36) u100 100),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R Z2672 u36 36),Z6588,(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3684⟩,⟨⟨Z934,Z5137,Z934,Z934⟩,⟨Z2108,Z6015,Z2108,Z2108⟩,⟨(R (R Z2907 u88 88) u128 128),(R Z6822 u92 92),(R (R Z2907 u88 88) u128 128),(R (R Z2907 u88 88) u128 128)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4064,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z979,Z5179,Z979,Z979⟩,⟨Z2145,Z6066,Z2145,Z2145⟩,⟨(R u122 (R u90 Z3010 90) 122),Z6944,(R u122 (R u90 Z3010 90) 122),(R u122 (R u90 Z3010 90) 122)⟩⟩,⟨⟨Z247,(R (R Z4572 u36 36) u100 100),Z247,Z247⟩,⟨(R u24 Z1207 24),(R Z5362 u86 86),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2300,Z6260,Z2300,Z2300⟩,⟨(R u127 Z3256 127),Z7469,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4860 u36 36) u100 100),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5615 u36 36) u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2498,(R Z6488 u92 92),Z2498,Z2498⟩,Z3534⟩,⟨⟨(R u15 Z737 15),Z5036,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1978,Z5847,Z1978,Z1978⟩,⟨(R u113 Z2738 113),Z6631,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4148,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1063,Z5215,Z1063,Z1063⟩,⟨Z2193,Z6092,Z2193,Z2193⟩,⟨Z3091,(R (R Z7056 u74 74) u92 92),Z3091,Z3091⟩⟩,⟨⟨(R u15 Z314 15),Z4696,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1402,(R (R (R Z5380 u36 36) u86 86) u100 100),Z1402,Z1402⟩,⟨Z2348,Z6312,Z2348,Z2348⟩,⟨(R u63 Z3274 63),(R Z7674 u92 92),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z585,Z4916,Z585,Z585⟩,⟨(R Z1788 u36 36),(R (R Z5714 u36 36) u100 100),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2532 113),Z6534,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3589⟩,⟨⟨(R u79 Z757 79),Z5055,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2030,Z5956,Z2030,Z2030⟩,⟨(R (R Z2801 u86 86) u114 114),Z6674,(R (R Z2801 u86 86) u114 114),(R (R Z2801 u86 86) u114 114)⟩,Z3793⟩⟩,⟨⟨⟨Z141,(R Z4288 u86 86),Z141,Z141⟩,⟨(R u24 Z1092 24),(R (R Z5273 u36 36) u100 100),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2241,(R (R Z6128 u74 74) u94 94),Z2241,Z2241⟩,⟨(R u127 Z3153 127),(R (R Z7119 u74 74) u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z366,Z4757,Z366,Z366⟩,⟨(R Z1497 u94 94),(R Z5415 u86 86),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2378,(R Z6416 u89 89),Z2378,Z2378⟩,⟨Z3372,(R Z7723 u94 94),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z634 15),(R Z4949 u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u102 Z1899 102),(R (R Z5762 u36 36) u100 100),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2624 113),Z6560,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3642⟩,⟨⟨(R u79 Z789 79),Z5090,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2076,Z5995,Z2076,Z2076⟩,⟨(R u24 Z2863 24),(R Z6720 u94 94),(R u24 Z2863 24),(R u24 Z2863 24)⟩,Z3861⟩⟩,⟨⟨⟨(R Z192 u100 100),Z4456,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R u24 Z1188 24),(R Z5326 u86 86),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2271,(R Z6155 u74 74),Z2271,Z2271⟩,⟨Z3201,(R Z7168 u74 74),Z3201,Z3201⟩⟩,⟨⟨(R u1 Z414 1),(R Z4798 u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5490,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6460 u92 92),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3452⟩,⟨⟨Z693,Z5007,Z693,Z693⟩,⟨(R u102 Z1962 102),(R (R Z5781 u36 36) u100 100),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2691,Z6595,Z2691,Z2691⟩,Z3691⟩,⟨⟨Z941,Z5143,Z941,Z941⟩,⟨Z2115,Z6020,Z2115,Z2115⟩,⟨(R u49 Z2929 49),(R Z6835 u94 94),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4008,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z952,(R (R Z5151 u36 36) u100 100),Z952,Z952⟩,⟨Z2130,(R Z6032 u74 74),Z2130,Z2130⟩,⟨(R u113 Z2952 113),Z6874,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4516 u36 36) u100 100),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u24 Z1193 24),(R Z5348 u86 86),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2280,(R Z6163 u74 74),Z2280,Z2280⟩,⟨(R (R Z3227 u94 94) u128 128),(R Z7340 u92 92),(R (R Z3227 u94 94) u128 128),(R (R Z3227 u94 94) u128 128)⟩⟩,⟨⟨(R u65 Z450 65),Z4827,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u24 Z1617 24),Z5505,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6472 u92 92),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3464⟩,⟨⟨(R (R Z718 u74 74) u94 94),(R (R Z5013 u36 36) u100 100),(R (R Z718 u74 74) u94 94),(R (R Z718 u74 74) u94 94)⟩,⟨(R u102 Z1967 102),(R (R Z5786 u36 36) u100 100),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2700,Z6608,Z2700,Z2700⟩,Z3706⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4096,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z990,Z5189,Z990,Z990⟩,⟨(R Z2159 u58 58),Z6074,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u127 Z3045 127),(R Z6980 u92 92),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z273 u38 38),Z4624,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1343,(R Z5368 u86 86),Z1343,Z1343⟩,⟨Z2319,Z6272,Z2319,Z2319⟩,⟨(R u127 Z3261 127),(R (R Z7635 u92 92) u94 94),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4866 u36 36) u100 100),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z5653 u36 36) u100 100),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R Z2505 u128 128),(R Z6507 u94 94),(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3557⟩,⟨⟨(R u79 Z745 79),Z5042,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2002,Z5858,Z2002,Z2002⟩,⟨Z2753,Z6640,Z2753,Z2753⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4176,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1072 u81 81) u86 86),(R (R Z5237 u36 36) u100 100),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2212,(R Z6108 u74 74),Z2212,Z2212⟩,⟨(R Z3097 u58 58),(R (R (R Z7107 u74 74) u92 92) u94 94),(R Z3097 u58 58),(R Z3097 u58 58)⟩⟩,⟨⟨(R u79 Z331 79),Z4724,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1413,(R Z5399 u86 86),Z1413,Z1413⟩,⟨Z2355,Z6323,Z2355,Z2355⟩,⟨Z3324,(R Z7694 u94 94),Z3324,Z3324⟩⟩,⟨⟨(R (R Z612 u74 74) u92 92),Z4926,(R (R Z612 u74 74) u92 92),(R (R Z612 u74 74) u92 92)⟩,⟨(R Z1813 u100 100),Z5733,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2542 49),Z6540,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3615⟩,⟨⟨(R u15 Z762 15),(R Z5075 u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z2052 u36 36) u38 38),Z5968,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u127 Z2834 127),Z6682,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3800⟩⟩,⟨⟨⟨(R Z166 u36 36),Z4324,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1155,Z5310,Z1155,Z1155⟩,⟨Z2248,(R Z6135 u74 74),Z2248,Z2248⟩,⟨(R u127 Z3165 127),(R (R Z7124 u74 74) u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z383,(R (R Z4774 u36 36) u100 100),Z383,Z383⟩,⟨Z1509,Z5457,Z1509,Z1509⟩,⟨(R u102 Z2385 102),(R Z6436 u89 89),(R u102 Z2385 102),(R u102 Z2385 102)⟩,⟨Z3380,Z7746,Z3380,Z3380⟩⟩,⟨⟨(R u79 Z656 79),Z4979,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u102 Z1951 102),(R (R Z5768 u36 36) u100 100),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u113 Z2636 113),Z6571,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3661⟩,⟨⟨(R u79 Z794 79),Z5116,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2090,Z6003,Z2090,Z2090⟩,⟨(R u24 Z2875 24),(R Z6743 u74 74),(R u24 Z2875 24),(R u24 Z2875 24)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4032,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z967 u81 81),(R (R Z5156 u36 36) u100 100),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2135,(R Z6052 u89 89),Z2135,Z2135⟩,⟨(R u122 (R u90 Z2995 90) 122),(R (R Z6890 u74 74) u94 94),(R u122 (R u90 Z2995 90) 122),(R u122 (R u90 Z2995 90) 122)⟩⟩,⟨⟨(R u65 Z221 65),Z4544,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1197 24),(R Z5352 u86 86),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨(R Z2289 u100 100),(R Z6242 u89 89),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R u63 Z3237 63),(R (R Z7423 u92 92) u94 94),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z481,(R (R Z4849 u36 36) u100 100),Z481,Z481⟩,⟨(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128),Z5601,(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128)⟩,⟨Z2465,(R Z6476 u92 92),Z2465,Z2465⟩,Z3505⟩,⟨⟨(R (R Z722 u74 74) u94 94),(R (R Z5017 u36 36) u100 100),(R (R Z722 u74 74) u94 94),(R (R Z722 u74 74) u94 94)⟩,⟨(R u102 Z1971 102),Z5824,(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R u49 Z2707 49),Z6615,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4112,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u82 Z1012 82),(R (R (R Z5198 u36 36) u86 86) u100 100),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R u122 Z2168 122),Z6082,(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨(R u127 Z3056 127),(R Z6986 u94 94),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z284,Z4660,Z284,Z284⟩,⟨(R (R Z1388 u89 89) u92 92),(R Z5372 u86 86),(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,⟨Z2338,Z6280,Z2338,Z2338⟩,⟨(R u63 Z3267 63),(R (R Z7640 u92 92) u94 94),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4890,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1737 u38 38),(R (R Z5668 u36 36) u100 100),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2513 49),(R Z6516 u94 94),(R u49 Z2513 49),(R u49 Z2513 49)⟩,Z3572⟩,⟨⟨(R u79 Z749 79),Z5047,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2015,(R Z5882 u74 74),Z2015,Z2015⟩,⟨(R Z2777 u38 38),Z6646,(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4192 u86 86),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1079 24),Z5264,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2224,(R (R Z6120 u74 74) u89 89),Z2224,Z2224⟩,⟨(R u122 Z3111 122),(R (R Z7111 u74 74) u92 92),(R u122 Z3111 122),(R u122 Z3111 122)⟩⟩,⟨⟨(R u79 Z341 79),Z4738,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1452,(R Z5404 u86 86),Z1452,Z1452⟩,⟨Z2364,Z6338,Z2364,Z2364⟩,⟨Z3328,(R Z7707 u94 94),Z3328,Z3328⟩⟩,⟨⟨(R Z616 u92 92),(R Z4937 u86 86),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1871,Z5743,Z1871,Z1871⟩,⟨(R u49 Z2597 49),Z6548,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3620⟩,⟨⟨(R u15 Z766 15),(R Z5080 u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 Z2059 102),(R Z5984 u92 92),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u127 Z2846 127),Z6692,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3816⟩⟩,⟨⟨⟨Z178,Z4344,Z178,Z178⟩,⟨(R Z1179 u88 88),(R Z5316 u86 86),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2255,(R Z6143 u74 74),Z2255,Z2255⟩,⟨Z3185,(R Z7133 u74 74),Z3185,Z3185⟩⟩,⟨⟨(R Z400 u88 88),(R Z4788 u86 86),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1516,Z5463,Z1516,Z1516⟩,⟨Z2390,(R Z6444 u89 89),Z2390,Z2390⟩,Z3417⟩,⟨⟨(R u79 Z660 79),Z4988,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u102 Z1955 102),(R (R Z5772 u36 36) u100 100),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R Z2668 u36 36),Z6580,(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3668⟩,⟨⟨(R u90 (R u82 Z904 82) 90),Z5127,(R u90 (R u82 Z904 82) 90),(R u90 (R u82 Z904 82) 90)⟩,⟨Z2104,Z6011,Z2104,Z2104⟩,⟨Z2891,(R (R Z6818 u92 92) u94 94),Z2891,Z2891⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4048,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z976 24),Z5174,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2140,Z6062,Z2140,Z2140⟩,⟨(R u122 Z3003 122),(R Z6934 u92 92),(R u122 Z3003 122),(R u122 Z3003 122)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4561 u36 36) u100 100),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u24 Z1201 24),(R Z5359 u86 86),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R Z2293 u100 100),(R Z6250 u94 94),(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨(R u127 Z3253 127),(R Z7442 u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z485 u26 26),Z4856,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5607,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2479,(R Z6484 u92 92),Z2479,Z2479⟩,Z3522⟩,⟨⟨(R u15 Z730 15),Z5029,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u102 Z1975 102),Z5843,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u113 Z2731 113),Z6620,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3726⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4120,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1045,(R Z5207 u86 86),Z1045,Z1045⟩,⟨(R u122 Z2179 122),Z6088,(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R u127 Z3063 127),(R Z6990 u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z294 u86 86),Z4680,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1399,(R (R (R Z5377 u36 36) u86 86) u100 100),Z1399,Z1399⟩,⟨Z2344,Z6287,Z2344,Z2344⟩,⟨(R u63 Z3271 63),(R Z7662 u92 92),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z579,(R Z4905 u86 86),Z579,Z579⟩,⟨Z1783,(R (R Z5709 u36 36) u100 100),Z1783,Z1783⟩,⟨(R u49 Z2524 49),(R Z6523 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3585⟩,⟨⟨(R u79 Z753 79),Z5052,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2027,Z5942,Z2027,Z2027⟩,⟨(R u102 Z2782 102),Z6660,(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4268 u86 86),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1086,(R (R Z5269 u36 36) u100 100),Z1086,Z1086⟩,⟨Z2237,(R (R Z6125 u74 74) u94 94),Z2237,Z2237⟩,⟨(R u63 Z3128 63),(R (R Z7115 u74 74) u92 92),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z353,Z4749,Z353,Z353⟩,⟨(R (R Z1494 u89 89) u94 94),(R Z5412 u86 86),(R (R Z1494 u89 89) u94 94),(R (R Z1494 u89 89) u94 94)⟩,⟨(R Z2372 u38 38),(R (R Z6408 u89 89) u94 94),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3355,(R Z7716 u94 94),Z3355,Z3355⟩⟩,⟨⟨(R u15 Z621 15),(R Z4945 u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1894 u38 38),Z5749,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2621 113),Z6556,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3637⟩,⟨⟨(R u79 Z786 79),(R Z5085 u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z2070 102),Z5991,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u127 Z2852 127),Z6703,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3854⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4368,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u24 Z1185 24),(R Z5323 u86 86),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2265,(R Z6150 u74 74),Z2265,Z2265⟩,⟨(R Z3198 u58 58),(R Z7159 u74 74),(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨(R Z404 u88 88),(R Z4795 u86 86),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5471 u36 36) u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u102 Z2394 102),(R Z6456 u92 92),(R u102 Z2394 102),(R u102 Z2394 102)⟩,Z3433⟩,⟨⟨Z689,Z4997,Z689,Z689⟩,⟨(R u102 Z1959 102),(R (R Z5777 u36 36) u100 100),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R Z2673 u36 36),Z6590,(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3686⟩,⟨⟨Z938,(R (R Z5138 u36 36) u100 100),Z938,Z938⟩,⟨Z2110,Z6016,Z2110,Z2110⟩,⟨(R (R Z2909 u88 88) u128 128),(R Z6824 u92 92),(R (R Z2909 u88 88) u128 128),(R (R Z2909 u88 88) u128 128)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4076,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z980,Z5182,Z980,Z980⟩,⟨Z2147,Z6067,Z2147,Z2147⟩,⟨(R u122 (R Z3012 u114 114) 122),(R (R Z6971 u92 92) u94 94),(R u122 (R Z3012 u114 114) 122),(R u122 (R Z3012 u114 114) 122)⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4576 u36 36) u100 100),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u24 Z1208 24),(R (R (R Z5363 u36 36) u86 86) u100 100),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2302,Z6263,Z2302,Z2302⟩,⟨(R u127 Z3257 127),(R (R Z7573 u89 89) u92 92),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4862 u36 36) u100 100),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5635,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2501 u128 128),(R Z6494 u94 94),(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3536⟩,⟨⟨(R u15 Z741 15),Z5037,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1980,Z5848,Z1980,Z1980⟩,⟨(R u113 Z2739 113),Z6632,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3741⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R Z4152 u36 36) u100 100),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1064,Z5218,Z1064,Z1064⟩,⟨Z2198,Z6094,Z2198,Z2198⟩,⟨(R Z3092 u58 58),(R (R Z7057 u74 74) u94 94),(R Z3092 u58 58),(R Z3092 u58 58)⟩⟩,⟨⟨(R u15 Z315 15),Z4704,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1403,(R (R (R Z5381 u36 36) u86 86) u100 100),Z1403,Z1403⟩,⟨Z2349,Z6314,Z2349,Z2349⟩,⟨Z3317,(R Z7678 u92 92),Z3317,Z3317⟩⟩,⟨⟨Z587,Z4917,Z587,Z587⟩,⟨(R Z1789 u36 36),(R (R Z5715 u36 36) u100 100),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2534 113),Z6535,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3595⟩,⟨⟨Z758,Z5056,Z758,Z758⟩,⟨Z2038,(R Z5958 u74 74),Z2038,Z2038⟩,⟨Z2806,Z6675,Z2806,Z2806⟩,Z3794⟩⟩,⟨⟨⟨Z158,(R Z4296 u86 86),Z158,Z158⟩,⟨Z1096,(R (R Z5274 u36 36) u100 100),Z1096,Z1096⟩,⟨Z2242,(R Z6130 u74 74),Z2242,Z2242⟩,⟨(R u127 Z3154 127),(R (R Z7120 u74 74) u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u24 Z369 24),Z4761,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1502,(R Z5416 u86 86),Z1502,Z1502⟩,⟨(R u102 Z2379 102),(R Z6419 u89 89),(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨Z3373,(R Z7725 u94 94),Z3373,Z3373⟩⟩,⟨⟨(R u79 Z645 79),(R Z4950 u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u102 Z1900 102),(R (R Z5763 u36 36) u100 100),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2632 113),Z6562,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3644⟩,⟨⟨(R u79 Z790 79),Z5091,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R Z2081 u100 100),Z5996,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u24 Z2866 24),Z6726,(R u24 Z2866 24),(R u24 Z2866 24)⟩,Z3863⟩⟩,⟨⟨⟨(R Z193 u100 100),Z4460,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨(R u24 Z1189 24),(R Z5340 u86 86),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2272,(R Z6156 u74 74),Z2272,Z2272⟩,⟨(R Z3203 u58 58),(R Z7170 u74 74),(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨(R u1 Z415 1),Z4802,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5493,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6463 u92 92),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3456⟩,⟨⟨Z694,Z5008,Z694,Z694⟩,⟨(R u102 Z1963 102),(R (R Z5782 u36 36) u100 100),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R (R Z2694 u100 100) u114 114),Z6602,(R (R Z2694 u100 100) u114 114),(R (R Z2694 u100 100) u114 114)⟩,Z3697⟩,⟨⟨Z948,Z5144,Z948,Z948⟩,⟨Z2116,Z6022,Z2116,Z2116⟩,⟨(R u49 Z2932 49),(R Z6837 u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3976⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4012 u36 36) u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z964 u81 81),(R (R Z5152 u36 36) u100 100),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2131,Z6038,Z2131,Z2131⟩,⟨(R u113 Z2955 113),Z6875,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z211 1),Z4528,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u24 Z1194 24),(R Z5349 u86 86),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2281,(R Z6164 u74 74),Z2281,Z2281⟩,⟨(R u63 Z3233 63),(R Z7341 u92 92),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4835,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u24 Z1624 24),Z5587,(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6473 u92 92),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3465⟩,⟨⟨(R Z719 u74 74),(R (R Z5014 u36 36) u100 100),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u102 Z1968 102),(R (R Z5787 u36 36) u100 100),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u49 Z2701 49),Z6610,(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4100,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u82 Z999 82),(R Z5193 u86 86),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2164,Z6075,Z2164,Z2164⟩,⟨(R u127 Z3049 127),(R Z6982 u94 94),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z275,Z4628,Z275,Z275⟩,⟨Z1349,(R Z5369 u86 86),Z1349,Z1349⟩,⟨Z2326,Z6275,Z2326,Z2326⟩,⟨(R (R u127 Z3263 127) u128 128),(R (R Z7636 u92 92) u94 94),(R (R u127 Z3263 127) u128 128),(R (R u127 Z3263 127) u128 128)⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4867 u36 36) u100 100),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5656,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u49 Z2509 49),(R Z6512 u94 94),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3559⟩,⟨⟨(R u79 Z746 79),Z5043,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2004,Z5859,Z2004,Z2004⟩,⟨Z2768,Z6642,Z2768,Z2768⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4180,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1074 u81 81) u86 86),Z5245,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2217,(R Z6110 u74 74),Z2217,Z2217⟩,⟨(R u122 Z3099 122),(R (R Z7108 u74 74) u92 92),(R u122 Z3099 122),(R u122 Z3099 122)⟩⟩,⟨⟨(R u79 Z334 79),Z4728,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1414,(R Z5400 u86 86),Z1414,Z1414⟩,⟨Z2358,Z6330,Z2358,Z2358⟩,⟨Z3325,(R Z7695 u94 94),Z3325,Z3325⟩⟩,⟨⟨(R Z613 u74 74),(R (R Z4927 u36 36) u100 100),(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R Z1814 u100 100),Z5734,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2544 49),Z6542,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3616⟩,⟨⟨(R u15 Z763 15),(R Z5076 u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R Z2053 u36 36) u38 38),Z5970,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u127 Z2837 127),Z6683,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3810⟩⟩,⟨⟨⟨(R Z167 u36 36),Z4328,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1167,Z5311,Z1167,Z1167⟩,⟨Z2249,(R Z6136 u74 74),Z2249,Z2249⟩,⟨(R u127 Z3166 127),(R (R Z7125 u74 74) u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z392,Z4781,Z392,Z392⟩,⟨Z1510,Z5459,Z1510,Z1510⟩,⟨Z2387,(R Z6438 u89 89),Z2387,Z2387⟩,Z3412⟩,⟨⟨(R u79 Z657 79),Z4980,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u102 Z1952 102),(R (R Z5769 u36 36) u100 100),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨Z2645,Z6574,Z2645,Z2645⟩,Z3663⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5120,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2095,Z6007,Z2095,Z2095⟩,⟨(R u24 Z2878 24),(R Z6767 u92 92),(R u24 Z2878 24),(R u24 Z2878 24)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4037,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z969 u81 81),Z5167,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2136,(R Z6054 u92 92),Z2136,Z2136⟩,⟨(R u122 Z2997 122),(R Z6894 u74 74),(R u122 Z2997 122),(R u122 Z2997 122)⟩⟩,⟨⟨(R u65 Z225 65),Z4548,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u24 Z1198 24),(R (R (R Z5353 u36 36) u86 86) u100 100),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R Z2290 u100 100),(R Z6244 u89 89),(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨(R u63 Z3239 63),(R Z7429 u92 92),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z482 u26 26),Z4852,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z5604,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨Z2475,(R Z6480 u92 92),Z2475,Z2475⟩,Z3517⟩,⟨⟨(R (R Z723 u74 74) u94 94),(R (R Z5018 u36 36) u100 100),(R (R Z723 u74 74) u94 94),(R (R Z723 u74 74) u94 94)⟩,⟨(R u102 Z1972 102),Z5825,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u49 Z2717 49),Z6616,(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4116,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1021 u88 88) u92 92),(R Z5204 u86 86),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨(R u122 Z2170 122),Z6083,(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨(R u127 Z3057 127),(R Z6987 u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u102 Z286 102),Z4664,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R (R Z1389 u89 89) u92 92),(R (R (R Z5374 u36 36) u86 86) u100 100),(R (R Z1389 u89 89) u92 92),(R (R Z1389 u89 89) u92 92)⟩,⟨Z2339,Z6283,Z2339,Z2339⟩,⟨(R u63 Z3268 63),(R (R Z7641 u92 92) u94 94),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4891,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u102 Z1756 102),Z5694,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u49 Z2514 49),(R Z6519 u94 94),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3578⟩,⟨⟨(R u79 Z750 79),Z5049,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2022,Z5890,Z2022,Z2022⟩,⟨(R Z2778 u38 38),Z6647,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4216 u36 36) u100 100),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1080 24),Z5265,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2229,(R (R Z6121 u74 74) u92 92),Z2229,Z2229⟩,⟨(R (R Z3122 u92 92) u128 128),(R (R Z7112 u74 74) u92 92),(R (R Z3122 u92 92) u128 128),(R (R Z3122 u92 92) u128 128)⟩⟩,⟨⟨(R u79 Z343 79),Z4740,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1465,(R Z5407 u86 86),Z1465,Z1465⟩,⟨Z2367,Z6340,Z2367,Z2367⟩,⟨Z3351,(R Z7713 u94 94),Z3351,Z3351⟩⟩,⟨⟨(R (R Z617 u74 74) u92 92),(R Z4939 u86 86),(R (R Z617 u74 74) u92 92),(R (R Z617 u74 74) u92 92)⟩,⟨Z1886,Z5746,Z1886,Z1886⟩,⟨(R u49 Z2598 49),Z6551,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3632⟩,⟨⟨(R u15 Z767 15),(R Z5081 u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 Z2060 102),(R Z5987 u94 94),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u127 Z2847 127),Z6695,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3817⟩⟩,⟨⟨⟨Z179,Z4348,Z179,Z179⟩,⟨(R Z1180 u88 88),(R (R (R Z5317 u36 36) u86 86) u100 100),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2258,(R Z6144 u74 74),Z2258,Z2258⟩,⟨Z3187,(R Z7154 u74 74),Z3187,Z3187⟩⟩,⟨⟨Z401,(R (R (R Z4789 u36 36) u86 86) u100 100),Z401,Z401⟩,⟨Z1520,(R (R Z5466 u36 36) u100 100),Z1520,Z1520⟩,⟨(R u102 Z2391 102),(R (R Z6452 u92 92) u94 94),(R u102 Z2391 102),(R u102 Z2391 102)⟩,Z3418⟩,⟨⟨Z671,Z4989,Z671,Z671⟩,⟨(R u102 Z1956 102),(R (R Z5774 u36 36) u100 100),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R Z2670 u36 36),Z6584,(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3670⟩,⟨⟨(R (R (R u82 (R Z913 u81 81) 82) u86 86) u114 114),(R (R Z5128 u36 36) u100 100),(R (R (R u82 (R Z913 u81 81) 82) u86 86) u114 114),(R (R (R u82 (R Z913 u81 81) 82) u86 86) u114 114)⟩,⟨Z2105,Z6012,Z2105,Z2105⟩,⟨Z2897,(R Z6819 u92 92),Z2897,Z2897⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4052,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 Z977 24),Z5177,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2141,Z6063,Z2141,Z2141⟩,⟨(R u122 (R u90 Z3004 90) 122),(R Z6935 u94 94),(R u122 (R u90 Z3004 90) 122),(R u122 (R u90 Z3004 90) 122)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4564 u36 36) u100 100),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u24 Z1202 24),(R Z5360 u86 86),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R Z2294 u100 100),Z6255,(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨(R u127 Z3254 127),Z7456,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z512,Z4857,Z512,Z512⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5612 u36 36) u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2491,(R Z6486 u92 92),Z2491,Z2491⟩,Z3524⟩,⟨⟨(R u15 Z731 15),Z5033,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u102 Z1976 102),Z5844,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u113 Z2732 113),Z6622,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4128 u86 86),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1046,Z5211,Z1046,Z1046⟩,⟨(R Z2184 u74 74),Z6090,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3071,Z7018,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z308 15),Z4688,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1400,(R (R (R Z5378 u36 36) u86 86) u100 100),Z1400,Z1400⟩,⟨Z2345,Z6288,Z2345,Z2345⟩,⟨(R u63 Z3272 63),(R Z7670 u92 92),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z580,(R (R Z4911 u36 36) u100 100),Z580,Z580⟩,⟨(R Z1786 u36 36),(R (R Z5710 u36 36) u100 100),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2530 113),(R Z6524 u94 94),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3586⟩,⟨⟨(R u79 Z754 79),Z5053,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2028,Z5954,Z2028,Z2028⟩,⟨(R u102 Z2787 102),Z6664,(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4272 u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1090 24),(R (R Z5271 u36 36) u100 100),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2238,(R (R Z6126 u74 74) u94 94),Z2238,Z2238⟩,⟨(R u63 Z3140 63),(R (R Z7116 u74 74) u92 92),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u24 Z359 24),Z4750,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R (R Z1495 u89 89) u94 94),(R Z5413 u86 86),(R (R Z1495 u89 89) u94 94),(R (R Z1495 u89 89) u94 94)⟩,⟨Z2375,(R Z6410 u89 89),Z2375,Z2375⟩,⟨Z3357,(R Z7720 u94 94),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z622 15),(R Z4946 u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1896 u38 38),Z5750,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2622 113),Z6558,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3639⟩,⟨⟨(R u79 Z787 79),(R Z5086 u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z2071 102),Z5992,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z2855,Z6704,Z2855,Z2855⟩,Z3858⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z4432 u36 36) u100 100),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u24 Z1186 24),(R Z5324 u86 86),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨(R Z2268 u36 36),(R Z6151 u74 74),(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨(R Z3199 u58 58),(R Z7163 u74 74),(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨(R Z405 u88 88),(R Z4796 u86 86),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5472 u36 36) u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2397,(R Z6458 u92 92),Z2397,Z2397⟩,Z3434⟩,⟨⟨Z690,(R (R Z5002 u36 36) u100 100),Z690,Z690⟩,⟨(R u102 Z1960 102),(R (R Z5779 u36 36) u100 100),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2678,Z6592,Z2678,Z2678⟩,Z3688⟩,⟨⟨Z939,Z5140,Z939,Z939⟩,⟨Z2112,Z6018,Z2112,Z2112⟩,⟨(R (R Z2910 u88 88) u128 128),(R Z6826 u92 92),(R (R Z2910 u88 88) u128 128),(R (R Z2910 u88 88) u128 128)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4081 u36 36) u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z987 24),Z5183,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2149,Z6068,Z2149,Z2149⟩,⟨Z3018,(R Z6975 u92 92),Z3018,Z3018⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z4580 u36 36) u100 100),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1256 u26 26),(R Z5365 u86 86),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2313,Z6264,Z2313,Z2313⟩,⟨(R u127 Z3258 127),(R (R Z7586 u89 89) u94 94),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4863 u36 36) u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5639,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2502,(R Z6495 u94 94),Z2502,Z2502⟩,Z3546⟩,⟨⟨(R u79 Z742 79),Z5038,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1989,Z5849,Z1989,Z1989⟩,⟨(R u113 Z2743 113),Z6635,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3742⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4160,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1065,Z5219,Z1065,Z1065⟩,⟨Z2203,Z6095,Z2203,Z2203⟩,⟨(R Z3094 u58 58),(R (R Z7070 u74 74) u92 92),(R Z3094 u58 58),(R Z3094 u58 58)⟩⟩,⟨⟨(R u15 Z318 15),Z4708,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1404,(R Z5390 u86 86),Z1404,Z1404⟩,⟨Z2351,Z6318,Z2351,Z2351⟩,⟨Z3318,(R Z7679 u92 92),Z3318,Z3318⟩⟩,⟨⟨Z588,Z4920,Z588,Z588⟩,⟨Z1791,(R (R Z5716 u36 36) u100 100),Z1791,Z1791⟩,⟨(R u113 Z2535 113),Z6536,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3604⟩,⟨⟨(R u15 Z759 15),Z5062,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2039,(R Z5959 u74 74),Z2039,Z2039⟩,⟨(R u63 Z2814 63),Z6676,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3795⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4300 u86 86),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1101 u18 18),(R (R Z5275 u36 36) u100 100),(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨Z2243,(R Z6131 u74 74),Z2243,Z2243⟩,⟨(R u127 Z3162 127),(R (R Z7121 u74 74) u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u24 Z370 24),(R Z4768 u86 86),(R u24 Z370 24),(R u24 Z370 24)⟩,⟨Z1503,(R Z5417 u86 86),Z1503,Z1503⟩,⟨Z2381,(R Z6428 u89 89),Z2381,Z2381⟩,⟨Z3375,(R Z7727 u94 94),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z646 79),(R Z4951 u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u102 Z1906 102),(R (R Z5764 u36 36) u100 100),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2633 113),Z6563,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3645⟩,⟨⟨(R u79 Z791 79),(R (R Z5092 u36 36) u100 100),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2083,Z5998,Z2083,Z2083⟩,⟨Z2870,(R Z6732 u74 74),Z2870,Z2870⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4468,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1190 24),(R Z5341 u86 86),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2274,(R Z6158 u74 74),Z2274,Z2274⟩,⟨(R u122 Z3208 122),(R (R Z7332 u92 92) u94 94),(R u122 Z3208 122),(R u122 Z3208 122)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4803 u36 36) u100 100),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5495,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6466 u92 92),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3458⟩,⟨⟨Z695,Z5009,Z695,Z695⟩,⟨(R u102 Z1964 102),(R (R Z5783 u36 36) u100 100),(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R (R Z2696 u100 100) u114 114),Z6603,(R (R Z2696 u100 100) u114 114),(R (R Z2696 u100 100) u114 114)⟩,Z3699⟩,⟨⟨Z949,Z5146,Z949,Z949⟩,⟨Z2121,Z6023,Z2121,Z2121⟩,⟨(R u122 (R u113 Z2940 113) 122),Z6843,(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩,(R Z3988 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4020,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z965 u81 81),(R (R Z5153 u36 36) u100 100),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2133,Z6040,Z2133,Z2133⟩,⟨(R u122 Z2992 122),Z6876,(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨(R u1 Z212 1),Z4536,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u24 Z1195 24),(R Z5350 u86 86),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2284,Z6234,Z2284,Z2284⟩,⟨(R u63 Z3234 63),(R Z7351 u94 94),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z472,Z4836,Z472,Z472⟩,⟨Z1629,Z5595,Z1629,Z1629⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6474 u92 92),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3467⟩,⟨⟨(R (R Z720 u74 74) u94 94),(R (R Z5015 u36 36) u100 100),(R (R Z720 u74 74) u94 94),(R (R Z720 u74 74) u94 94)⟩,⟨(R u102 Z1969 102),Z5818,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u49 Z2705 49),Z6611,(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3710⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z4104,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u82 Z1000 82),(R Z5195 u86 86),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u122 Z2165 122),Z6079,(R u122 Z2165 122),(R u122 Z2165 122)⟩,⟨(R u127 Z3050 127),(R Z6983 u94 94),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u102 Z277 102),Z4648,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1364,(R Z5370 u86 86),Z1364,Z1364⟩,⟨Z2327,Z6276,Z2327,Z2327⟩,⟨(R u63 Z3265 63),(R (R Z7638 u92 92) u94 94),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4880,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5661,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2510 49),(R Z6514 u94 94),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3560⟩,⟨⟨(R u79 Z747 79),Z5045,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2009,Z5863,Z2009,Z2009⟩,⟨(R Z2774 u38 38),Z6643,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4184,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1075 u81 81),(R (R Z5258 u36 36) u100 100),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2218,(R Z6112 u74 74),Z2218,Z2218⟩,⟨(R u122 Z3100 122),(R (R Z7109 u74 74) u92 92),(R u122 Z3100 122),(R u122 Z3100 122)⟩⟩,⟨⟨(R u79 Z335 79),Z4732,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1415 u26 26),(R Z5401 u86 86),(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨Z2360,Z6332,Z2360,Z2360⟩,⟨Z3326,(R Z7700 u94 94),Z3326,Z3326⟩⟩,⟨⟨(R (R Z614 u74 74) u92 92),Z4934,(R (R Z614 u74 74) u92 92),(R (R Z614 u74 74) u92 92)⟩,⟨(R Z1815 u100 100),Z5737,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2547 49),Z6543,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3618⟩,⟨⟨(R u15 Z764 15),(R Z5077 u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R Z2056 u36 36) u38 38),(R Z5982 u92 92),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u127 Z2840 127),Z6684,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3811⟩⟩,⟨⟨⟨Z172,(R (R Z4332 u36 36) u100 100),Z172,Z172⟩,⟨(R Z1176 u88 88),(R Z5314 u86 86),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2252,(R Z6139 u74 74),Z2252,Z2252⟩,⟨Z3175,(R (R Z7126 u74 74) u94 94),Z3175,Z3175⟩⟩,⟨⟨Z394,(R Z4784 u86 86),Z394,Z394⟩,⟨Z1514,Z5460,Z1514,Z1514⟩,⟨(R u102 Z2388 102),(R Z6440 u89 89),(R u102 Z2388 102),(R u102 Z2388 102)⟩,Z3413⟩,⟨⟨(R u79 Z658 79),(R (R Z4981 u36 36) u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u102 Z1953 102),(R (R Z5770 u36 36) u100 100),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2647,Z6575,Z2647,Z2647⟩,Z3665⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5124,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2096,Z6008,Z2096,Z2096⟩,⟨Z2886,Z6774,Z2886,Z2886⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4039,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z970,Z5168,Z970,Z970⟩,⟨Z2137,(R Z6055 u92 92),Z2137,Z2137⟩,⟨(R u122 (R u90 Z2998 90) 122),(R Z6896 u74 74),(R u122 (R u90 Z2998 90) 122),(R u122 (R u90 Z2998 90) 122)⟩⟩,⟨⟨(R u65 Z226 65),Z4552,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1199 24),(R Z5356 u86 86),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2291,(R Z6246 u92 92),Z2291,Z2291⟩,⟨(R u63 Z3242 63),(R Z7439 u94 94),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R Z483 u26 26),Z4854,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R (R (R Z1656 u88 88) u94 94) u128 128),Z5605,(R (R (R Z1656 u88 88) u94 94) u128 128),(R (R (R Z1656 u88 88) u94 94) u128 128)⟩,⟨Z2477,(R Z6482 u92 92),Z2477,Z2477⟩,Z3519⟩,⟨⟨(R u15 Z726 15),(R (R Z5019 u36 36) u100 100),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u102 Z1973 102),Z5828,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u49 Z2719 49),Z6618,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4117,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1023,(R Z5205 u86 86),Z1023,Z1023⟩,⟨(R u122 Z2174 122),Z6084,(R u122 Z2174 122),(R u122 Z2174 122)⟩,⟨(R u127 Z3061 127),(R Z6988 u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u102 Z288 102),Z4668,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R (R Z1390 u89 89) u92 92),(R (R (R Z5375 u36 36) u86 86) u100 100),(R (R Z1390 u89 89) u92 92),(R (R Z1390 u89 89) u92 92)⟩,⟨Z2342,Z6284,Z2342,Z2342⟩,⟨(R u63 Z3269 63),(R Z7647 u92 92),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z565,Z4895,Z565,Z565⟩,⟨(R (R Z1762 u100 100) u114 114),Z5701,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u49 Z2518 49),(R Z6520 u94 94),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3579⟩,⟨⟨(R u79 Z751 79),Z5050,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2024,Z5930,Z2024,Z2024⟩,⟨(R Z2779 u38 38),Z6656,(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4256 u86 86),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1084,Z5266,Z1084,Z1084⟩,⟨Z2230,(R (R Z6123 u74 74) u92 92),Z2230,Z2230⟩,⟨Z3124,(R (R Z7113 u74 74) u92 92),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4741 u36 36) u100 100),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1470,(R Z5408 u86 86),Z1470,Z1470⟩,⟨(R Z2369 u38 38),Z6342,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3352,(R Z7714 u94 94),Z3352,Z3352⟩⟩,⟨⟨Z618,(R Z4941 u86 86),Z618,Z618⟩,⟨(R Z1892 u38 38),Z5747,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2609 49),Z6552,(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3633⟩,⟨⟨(R u15 Z768 15),(R Z5083 u86 86),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2065,(R Z5988 u94 94),Z2065,Z2065⟩,⟨(R u127 Z2849 127),Z6696,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3823⟩⟩,⟨⟨⟨Z184,Z4356,Z184,Z184⟩,⟨(R u24 Z1183 24),(R Z5319 u86 86),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2261,(R Z6147 u74 74),Z2261,Z2261⟩,⟨Z3191,(R Z7155 u74 74),Z3191,Z3191⟩⟩,⟨⟨(R Z402 u88 88),(R Z4792 u86 86),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R Z1526 u26 26),(R (R Z5469 u36 36) u100 100),(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨(R u102 Z2392 102),(R Z6454 u92 92),(R u102 Z2392 102),(R u102 Z2392 102)⟩,Z3420⟩,⟨⟨Z684,Z4990,Z684,Z684⟩,⟨(R u102 Z1957 102),(R (R Z5775 u36 36) u100 100),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z2671 u36 36),Z6587,(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3680⟩,⟨⟨Z917,Z5136,Z917,Z917⟩,⟨Z2107,Z6014,Z2107,Z2107⟩,⟨(R Z2906 u128 128),(R Z6821 u92 92),(R Z2906 u128 128),(R Z2906 u128 128)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4060 u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z978,Z5178,Z978,Z978⟩,⟨Z2143,Z6064,Z2143,Z2143⟩,⟨(R u122 (R u90 Z3007 90) 122),Z6941,(R u122 (R u90 Z3007 90) 122),(R u122 (R u90 Z3007 90) 122)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4568 u36 36) u100 100),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 Z1205 24),(R Z5361 u86 86),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2295,Z6256,Z2295,Z2295⟩,⟨(R u127 Z3255 127),Z7463,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4858,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5614 u36 36) u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2495,(R Z6487 u92 92),Z2495,Z2495⟩,Z3525⟩,⟨⟨(R u15 Z734 15),Z5035,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1977,Z5846,Z1977,Z1977⟩,⟨(R u113 Z2733 113),Z6623,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z4132,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1048,(R (R Z5212 u36 36) u100 100),Z1048,Z1048⟩,⟨Z2191,Z6091,Z2191,Z2191⟩,⟨Z3089,Z7027,Z3089,Z3089⟩⟩,⟨⟨(R u15 Z309 15),Z4692,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1401,(R (R (R Z5379 u36 36) u86 86) u100 100),Z1401,Z1401⟩,⟨Z2347,Z6310,Z2347,Z2347⟩,⟨(R u63 Z3273 63),(R Z7671 u92 92),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z581,Z4914,Z581,Z581⟩,⟨(R Z1787 u36 36),(R (R Z5713 u36 36) u100 100),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2531 113),(R Z6527 u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3587⟩,⟨⟨(R u79 Z755 79),Z5054,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2029,Z5955,Z2029,Z2029⟩,⟨(R u102 Z2793 102),Z6668,(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3774⟩⟩,⟨⟨⟨Z139,(R (R (R Z4276 u36 36) u86 86) u100 100),Z139,Z139⟩,⟨(R u24 Z1091 24),(R (R Z5272 u36 36) u100 100),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2240,(R (R Z6127 u74 74) u94 94),Z2240,Z2240⟩,⟨(R u127 Z3152 127),(R (R Z7118 u74 74) u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u24 Z365 24),(R Z4752 u86 86),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R (R Z1496 u89 89) u94 94),(R Z5414 u86 86),(R (R Z1496 u89 89) u94 94),(R (R Z1496 u89 89) u94 94)⟩,⟨(R u102 Z2376 102),(R Z6412 u89 89),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3359,(R Z7721 u94 94),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z630 15),(R Z4948 u86 86),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1897,(R (R Z5761 u36 36) u100 100),Z1897,Z1897⟩,⟨(R u113 Z2623 113),Z6559,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3641⟩,⟨⟨(R u79 Z788 79),(R Z5087 u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u102 Z2072 102),Z5994,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z2859,(R Z6719 u92 92),Z2859,Z2859⟩,Z3860⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4440,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R u24 Z1187 24),(R Z5325 u86 86),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2269,(R Z6152 u74 74),Z2269,Z2269⟩,⟨(R Z3200 u58 58),(R Z7165 u74 74),(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨Z406,(R Z4797 u86 86),Z406,Z406⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5489,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2401,(R Z6459 u92 92),Z2401,Z2401⟩,Z3437⟩,⟨⟨Z691,Z5006,Z691,Z691⟩,⟨(R u102 Z1961 102),(R (R Z5780 u36 36) u100 100),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2680,Z6594,Z2680,Z2680⟩,Z3690⟩,⟨⟨Z940,Z5141,Z940,Z940⟩,⟨Z2113,Z6019,Z2113,Z2113⟩,⟨(R (R Z2911 u88 88) u128 128),(R Z6827 u92 92),(R (R Z2911 u88 88) u128 128),(R (R Z2911 u88 88) u128 128)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4084 u36 36) u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 Z988 24),Z5185,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2151,Z6070,Z2151,Z2151⟩,⟨(R u63 Z3024 63),(R Z6977 u92 92),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z271 u38 38),(R (R Z4584 u36 36) u100 100),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R Z1259 u26 26),(R Z5366 u86 86),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2317,Z6267,Z2317,Z2317⟩,⟨(R u127 Z3259 127),(R (R Z7633 u92 92) u94 94),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4864 u36 36) u100 100),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5647,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2503 u128 128),(R Z6499 u94 94),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3551⟩,⟨⟨(R u79 Z743 79),Z5039,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1990,Z5853,Z1990,Z1990⟩,⟨(R u113 Z2744 113),Z6636,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3745⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z4168,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R (R Z1070 u81 81) u86 86),Z5221,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2204,(R Z6106 u74 74),Z2204,Z2204⟩,⟨(R Z3095 u58 58),(R (R Z7071 u74 74) u94 94),(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R u15 Z320 15),Z4712,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1411,(R Z5393 u86 86),Z1411,Z1411⟩,⟨Z2352,Z6319,Z2352,Z2352⟩,⟨Z3319,(R Z7680 u92 92),Z3319,Z3319⟩⟩,⟨⟨Z590,(R Z4921 u86 86),Z590,Z590⟩,⟨Z1808,Z5725,Z1808,Z1808⟩,⟨(R u113 Z2537 113),Z6538,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3613⟩,⟨⟨(R u15 Z760 15),Z5070,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2040,(R Z5960 u74 74),Z2040,Z2040⟩,⟨(R u63 Z2821 63),Z6679,(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3797⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4304 u86 86),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1129,Z5295,Z1129,Z1129⟩,⟨Z2245,(R Z6132 u74 74),Z2245,Z2245⟩,⟨(R u127 Z3163 127),(R (R Z7122 u74 74) u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u24 Z372 24),Z4769,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1504,Z5443,Z1504,Z1504⟩,⟨(R u102 Z2382 102),(R Z6430 u89 89),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3376,(R Z7728 u94 94),Z3376,Z3376⟩⟩,⟨⟨(R u79 Z647 79),Z4955,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1911,(R (R Z5765 u36 36) u100 100),Z1911,Z1911⟩,⟨(R u113 Z2634 113),Z6564,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3647⟩,⟨⟨(R u79 Z792 79),Z5097,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2084,Z5999,Z2084,Z2084⟩,⟨Z2871,(R (R Z6736 u74 74) u92 92),Z2871,Z2871⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z4476 u36 36) u100 100),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u24 Z1191 24),(R (R (R Z5342 u36 36) u86 86) u100 100),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2275,(R Z6159 u74 74),Z2275,Z2275⟩,⟨(R u122 Z3209 122),(R Z7335 u92 92),(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩,⟨⟨(R u1 Z426 1),Z4809,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5502,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6467 u92 92),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3460⟩,⟨⟨Z696,Z5010,Z696,Z696⟩,⟨(R u102 Z1965 102),(R (R Z5784 u36 36) u100 100),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R (R Z2697 u100 100) u114 114),Z6604,(R (R Z2697 u100 100) u114 114),(R (R Z2697 u100 100) u114 114)⟩,Z3701⟩,⟨⟨Z950,Z5147,Z950,Z950⟩,⟨Z2122,(R Z6030 u74 74),Z2122,Z2122⟩,⟨(R u122 (R u113 Z2943 113) 122),Z6864,(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩,Z3992⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23947 ok23947)
