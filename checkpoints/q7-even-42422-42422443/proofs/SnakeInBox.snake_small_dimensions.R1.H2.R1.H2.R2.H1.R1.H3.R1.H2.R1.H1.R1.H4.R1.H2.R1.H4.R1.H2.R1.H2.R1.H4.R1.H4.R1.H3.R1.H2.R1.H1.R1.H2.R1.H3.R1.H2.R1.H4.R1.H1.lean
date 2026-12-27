import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1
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
private def s33918 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 141304224653533) (lf 7305577260705321746440) (lf 90117)) (node (lf 1319067) (lf 113260637044780) (lf 7305757423382114566186) (lf 1319067)) (node (lf 138001394393259) (lf 837765192095219756) (lf 138001394393259) (lf 138001394393259)) (node (lf 121510733439179) (lf 909832137485139980) (lf 121510733439179) (lf 121510733439179))) (node (node (lf 92919001325703) (lf 3244301) (lf 7674737322161552801800) (lf 92919001325703)) (node (lf 6715398561535624495238) (lf 702645107706527768) (lf 7453367412465659838520) (lf 6715398561535624495238)) (node (lf 5704884293) (lf 837765194645454894) (lf 5704884293) (lf 5704884293)) (node (lf 1925351) (lf 1004418176631062564) (lf 1925351) (lf 1925351))) (node (node (lf 3422773267) (lf 3473729) (lf 8117450174931155845132) (lf 3422773267)) (node (lf 59926403915789) (lf 963853888912982040) (lf 59926403915789) (lf 59926403915789)) (node (lf 59929625468941) (lf 981890277923455040) (lf 59929625468941) (lf 59929625468941)) (node (lf 110016824881924623630630956) (lf 134148203995184) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 88520954912905) (lf 3457393) (lf 7305712384087305895972) (lf 88520954912905)) (node (lf 12416491669) (lf 927827291588378652) (lf 12416491669) (lf 12416491669)) (node (lf 7852433477) (lf 138546787582048) (lf 7852433477) (lf 7852433477)) (node (lf 9224480056519836713138) (lf 1098986069003329604) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 1204363) (lf 1007735) (lf 8707601867903835865096) (lf 1204363)) (node (lf 4362346525) (lf 954858784151855150) (lf 882806686598234160) (lf 4362346525)) (node (lf 68723839311917) (lf 100063611633708) (lf 68723839311917) (lf 68723839311917)) (node (lf 68725718605909) (lf 738671709124853780) (lf 68725718605909) (lf 68725718605909))) (node (node (lf 13624254603) (lf 3408159) (lf 6272631652368769122316) (lf 13624254603)) (node (lf 10920724715757726105608) (lf 7600815246673852039192) (lf 8707854098070271393852) (lf 10920724715757726105608)) (node (lf 1035941177349128326) (lf 954858784957300782) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 6778560549) (lf 909832139229970470) (lf 6778560549) (lf 6778560549))) (node (node (lf 10182728842672787832836) (lf 3293515) (lf 6936741465019331723284) (lf 10182728842672787832836)) (node (lf 131403384971407) (lf 9298140881439586730008) (lf 131403384971407) (lf 131403384971407)) (node (lf 113813078204559) (lf 105561170116672) (lf 113813078204559) (lf 113813078204559)) (node (lf 7449960495) (lf 860290895269298232) (lf 7449960495) (lf 7449960495))) (node (node (lf 10537361547) (lf 3375485) (lf 9002857874867945439268) (lf 10537361547)) (node (lf 30239992635415) (lf 927833887449907240) (lf 30239992635415) (lf 30239992635415)) (node (lf 134704470204565) (lf 860280996443275272) (lf 134704470204565) (lf 134704470204565)) (node (lf 8121147495) (lf 1004418179181199434) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 4630814725) (lf 2023647) (lf 7674611221371986198536) (lf 4630814725)) (node (lf 1351843) (lf 981886984287633466) (lf 936857579513495600) (lf 1351843)) (node (lf 1135012671898730652) (lf 1135012667535654956) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 105181121531399715324264476) (lf 909832138022010900) (lf 105181121531399715324264476) (lf 105181121531399715324264476))) (node (node (lf 85771370446980) (lf 3244331) (lf 7231889365801174908940) (lf 85771370446980)) (node (lf 58827831877675) (lf 6715398552731947221016) (lf 8707800062571324244042) (lf 58827831877675)) (node (lf 99740291233317385855918146) (lf 7600923349557583544374) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16040911047) (lf 1004413778987139114) (lf 16040911047) (lf 16040911047))) (node (node (lf 14295441557) (lf 3293529) (lf 8707691946493453205524) (lf 14295441557)) (node (lf 62126769446953) (lf 85768349777948) (lf 62126769446953) (lf 62126769446953)) (node (lf 7584096337) (lf 117655797940300) (lf 7584096337) (lf 7584096337)) (node (lf 13577380161132323242064) (lf 1004410481660166204) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 51129237020685) (lf 783715955561054232) (lf 828753594659766310) (lf 51129237020685)) (node (lf 9076653869361651826838) (lf 819747497601056808) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108007568553951430) (lf 945860934235734024) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8389615707) (lf 1098992671106433104) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 79187223900077411688054791) (lf 17249050865) (lf 6936804508817045258248) (lf 79187223900077411688054791)) (node (lf 56628540153895) (lf 138549404860492) (lf 8117450195821876772914) (lf 56628540153895)) (node (lf 96718788228421268019740704) (lf 117655797940268) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1827031) (lf 860278799299035172) (lf 1827031) (lf 1827031))) (node (node (lf 14026924173) (lf 3309875) (lf 8707664920497642422284) (lf 14026924173)) (node (lf 26941055131661) (lf 819738701508034584) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388921869) (lf 864793391090106426) (lf 44535388921869) (lf 44535388921869)) (node (lf 7181262891) (lf 108864469516336) (lf 7181262891) (lf 7181262891))) (node (node (lf 14429642899) (lf 3514795) (lf 765702099828031524) (lf 14429642899)) (node (lf 102816619585683) (lf 9297996768450533867548) (lf 102816619585683) (lf 102816619585683)) (node (lf 8043744303020015894674) (lf 963886874932985940) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7852679251) (lf 909834889686761540) (lf 7852679251) (lf 7852679251))) (node (node (lf 121506572181645) (lf 819744752848519196) (lf 8707773021182350671910) (lf 121506572181645)) (node (lf 106115288719513) (lf 1134999473396219944) (lf 106115288719513) (lf 106115288719513)) (node (lf 991317) (lf 860280996711710732) (lf 991317) (lf 991317)) (node (lf 68727329366109) (lf 1099008059235991647) (lf 68727329366109) (lf 68727329366109))))) (node (node (node (node (lf 155655) (lf 139104664527037) (lf 9002677715489687502856) (lf 155655)) (node (lf 1826977) (lf 10939531308) (lf 7305793452179133595690) (lf 1826977)) (node (lf 9224227824150620029098) (lf 954858784151683116) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 138003407855819) (lf 1004417075508805644) (lf 138003407855819) (lf 138003407855819))) (node (node (lf 11342651529) (lf 3178773) (lf 8707773004689676255240) (lf 11342651529)) (node (lf 8486322024707295297670) (lf 7084252369413516525592) (lf 7674737348549831868472) (lf 8486322024707295297670)) (node (lf 125358554259650) (lf 7600923345159537033262) (lf 125358554259650) (lf 125358554259650)) (node (lf 1990891) (lf 1062954526426628132) (lf 1990891) (lf 1990891))) (node (node (lf 10403094675) (lf 3178821) (lf 8117477196528920117260) (lf 10403094675)) (node (lf 90673421238059478307602444) (lf 83570937397272) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1695823) (lf 1135012667535753280) (lf 1695823) (lf 1695823)) (node (lf 110016824881924623227781164) (lf 882803389875388466) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 828750302635278484) (lf 3178869) (lf 6936804524210208047140) (lf 828750302635278484)) (node (lf 16443220133) (lf 981870487116922908) (lf 16443220133) (lf 16443220133)) (node (lf 51132995510293) (lf 105014769737770) (lf 51132995510293) (lf 51132995510293)) (node (lf 13724936103172250681428) (lf 1004417079401119814) (lf 13724936103172250681428) (lf 13724936103172250681428)))) (node (node (node (lf 1597587) (lf 909407) (lf 6789149491433807593480) (lf 1597587)) (node (lf 6510092321) (lf 107214061436974) (lf 1062950674377408560) (lf 6510092321)) (node (lf 11658900736126696767532) (lf 954865381221548076) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 68725718605853) (lf 1004396185324437524) (lf 68725718605853) (lf 68725718605853))) (node (node (lf 13624369291) (lf 3522847) (lf 7231862344203410636812) (lf 13624369291)) (node (lf 12416524455) (lf 9297915701458217795608) (lf 9002902928456405270596) (lf 12416524455)) (node (lf 581701) (lf 963865984212058158) (lf 581701) (lf 581701)) (node (lf 1876133) (lf 1004423674323501094) (lf 1876133) (lf 1876133))) (node (node (lf 10182981046451145187332) (lf 3457357) (lf 909808493555744788) (lf 10182981046451145187332)) (node (lf 1071961176664260750) (lf 1080947481506611224) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8781650092566125265038) (lf 1135012667536113728) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175194343) (lf 891817741928415288) (lf 16175194343) (lf 16175194343))) (node (node (lf 14698111123) (lf 3506557) (lf 8707745998485074772004) (lf 14698111123)) (node (lf 93696104730989123407757334) (lf 1080956277062205480) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1098995421161226388) (lf 860288693024784392) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 7986667575) (lf 1062960575552520266) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 13221568645) (lf 9445859000902036996286) (lf 846751500763267080) (lf 13221568645)) (node (lf 1351717) (lf 105564055633984) (lf 1062960569982206000) (lf 1351717)) (node (lf 516151) (lf 6443073580) (lf 516151) (lf 516151)) (node (lf 139103053717661) (lf 936830092729516052) (lf 139103053717661) (lf 139103053717661))) (node (node (lf 3154239495) (lf 3391789) (lf 8707628891700623392780) (lf 3154239495)) (node (lf 90068884478223274941366282) (lf 7600842268271616311320) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99740291233317385788735498) (lf 864791192066850870) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15503777959) (lf 990896932791222314) (lf 15503777959) (lf 15503777959))) (node (node (lf 14295408773) (lf 3539291) (lf 8707745989688981749780) (lf 14295408773)) (node (lf 11216124835161333661736) (lf 7084333436405832597532) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 102158438020456222141603906) (lf 119854821228620) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13577380161132323012656) (lf 936853738470637628) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 85837127663781805736280084) (lf 963859940656201752) (lf 1062940778772693030) (lf 85837127663781805736280084)) (node (lf 35737953558553) (lf 8855274917277769089064) (lf 35737953558553) (lf 35737953558553)) (node (lf 9076798001593970114710) (lf 1004423672310235144) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599019) (lf 1004423677276291154) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 13355786375) (lf 3162371) (lf 8707691939896383438856) (lf 13355786375)) (node (lf 56628003266567) (lf 117658683899990) (lf 9002902918560800620594) (lf 56628003266567)) (node (lf 9445602264933595545760) (lf 138546787385388) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 876645) (lf 860288694903832612) (lf 876645) (lf 876645))) (node (node (lf 14027071629) (lf 3473719) (lf 7453313345080875483148) (lf 14027071629)) (node (lf 59926403964965) (lf 837753100017549336) (lf 59926403964965) (lf 59926403964965)) (node (lf 59929625469003) (lf 1080966172667117626) (lf 59929625469003) (lf 59929625469003)) (node (lf 15906726059) (lf 111057050353712) (lf 15906726059) (lf 15906726059))) (node (node (lf 7896026202252887867526) (lf 3228003) (lf 7231889378995314442276) (lf 7896026202252887867526)) (node (lf 12416606373) (lf 864776896805077020) (lf 12416606373) (lf 12416606373)) (node (lf 1744981) (lf 9298239993616737894484) (lf 1744981) (lf 1744981)) (node (lf 8255332435) (lf 936856481008582724) (lf 8255332435) (lf 8255332435))) (node (node (lf 8117288054694580748428) (lf 89620667629596) (lf 891806189405732906) (lf 8117288054694580748428)) (node (lf 12416524441) (lf 954855486422417448) (lf 12416524441) (lf 12416524441)) (node (lf 794649) (lf 860285394758287372) (lf 794649) (lf 794649)) (node (lf 114852675792889672658419772) (lf 630578717843881992) (lf 114852675792889672658419772) (lf 114852675792889672658419772))))) (node (node (node (node (lf 1106053) (lf 9445872513900345131196) (lf 6567779555349635563528) (lf 1106053)) (node (lf 1826971) (lf 13087211564) (lf 7674737340853250474026) (lf 1826971)) (node (lf 1548349) (lf 95665565057068) (lf 1548349) (lf 1548349)) (node (lf 9224371956933029609626) (lf 990868890211549196) (lf 9224371956933029609626) (lf 9224371956933029609626))) (node (node (lf 5033271307) (lf 3326229) (lf 8707854069482969071624) (lf 5033271307)) (node (lf 22542605918217) (lf 8855139800492854706200) (lf 7305793462074738245692) (lf 22542605918217)) (node (lf 5839118407) (lf 864786794020339758) (lf 5839118407) (lf 5839118407)) (node (lf 1597603) (lf 105014500917286) (lf 1597603) (lf 1597603))) (node (node (lf 14161207443) (lf 3342661) (lf 9003074034455920082956) (lf 14161207443)) (node (lf 25841409253391) (lf 927825094175735832) (lf 25841409253391) (lf 25841409253391)) (node (lf 100949364644900102929465358) (lf 954868682172563520) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1135039063399416036) (lf 936853737799548978) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1269787) (lf 3342709) (lf 7674674287159932289060) (lf 1269787)) (node (lf 1098981675520901284) (lf 1134992876326617116) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 134705007206611) (lf 134153237332063) (lf 134705007206611) (lf 134705007206611)) (node (lf 139104664576213) (lf 1062958370959122502) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 1409359877) (lf 2105583) (lf 8707610875103090622472) (lf 1409359877)) (node (lf 1319065) (lf 1135002774548742190) (lf 936852081955274800) (lf 1319065)) (node (lf 106115557187741) (lf 105558217064492) (lf 106115557187741) (lf 106115557187741)) (node (lf 68725987057741) (lf 860285395295158292) (lf 68725987057741) (lf 68725987057741))) (node (node (lf 42333143932939) (lf 3260709) (lf 8117306059743079727116) (lf 42333143932939)) (node (lf 11342749833) (lf 864774695634173976) (lf 8707800059272789360708) (lf 11342749833)) (node (lf 581641) (lf 95665565466670) (lf 581641) (lf 581641)) (node (lf 16443547845) (lf 860285396771553322) (lf 16443547845) (lf 16443547845))) (node (node (lf 10537312403) (lf 3490127) (lf 7305712375291212873748) (lf 10537312403)) (node (lf 35737416622125) (lf 6420223628153316507676) (lf 35737416622125) (lf 35737416622125)) (node (lf 53331750412365) (lf 1135020364117164108) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040943791) (lf 945860937456959544) (lf 16040943791) (lf 16040943791))) (node (node (lf 8043618171440365453450) (lf 3408255) (lf 8707773020082839044132) (lf 8043618171440365453450)) (node (lf 101717107859607) (lf 783718699239850024) (lf 101717107859607) (lf 101717107859607)) (node (lf 5839151175) (lf 1004410478170505224) (lf 5839151175) (lf 5839151175)) (node (lf 16577781943) (lf 945870283775557712) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 11074183301) (lf 8658067553) (lf 1062924286098276360) (lf 11074183301)) (node (lf 10773348921001831055364) (lf 105564055797824) (lf 1099008059235991600) (lf 10773348921001831055364)) (node (lf 1564855) (lf 113256140750892) (lf 1564855) (lf 1564855)) (node (lf 138553297944732) (lf 990896931314827284) (lf 138553297944732) (lf 138553297944732))) (node (node (lf 1171591) (lf 3506479) (lf 882782497342357516) (lf 1171591)) (node (lf 129205167022219) (lf 783709904489005080) (lf 129205167022219) (lf 129205167022219)) (node (lf 1053962173398212802) (lf 927841586850152502) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 131956832239784) (lf 1098983323848310826) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 3691192343) (lf 3293533) (lf 9003001981259928535060) (lf 3691192343)) (node (lf 11289668611578869858322) (lf 9297942725255005323292) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 102158438020456222074355730) (lf 138546787385420) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16175194321) (lf 990896933999181884) (lf 16175194321) (lf 16175194321))) (node (node (lf 86322065875085) (lf 1080953530968047640) (lf 6936804525309719674918) (lf 86322065875085)) (node (lf 66524279136281) (lf 8043645199630836695080) (lf 66524279136281) (lf 66524279136281)) (node (lf 8120967255) (lf 1098953083654496264) (lf 8120967255) (lf 8120967255)) (node (lf 16846315707) (lf 1098993770618060882) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 13355901063) (lf 3318163) (lf 8707709954294892953608) (lf 13355901063)) (node (lf 88859811120682653817520134) (lf 119859854442586) (lf 9002920932959310135346) (lf 88859811120682653817520134)) (node (lf 581699) (lf 7084369475098456277038) (lf 581699) (lf 581699)) (node (lf 942183) (lf 1004410480049553444) (lf 942183) (lf 942183))) (node (node (lf 114358739894408) (lf 3391803) (lf 7453331359479384997900) (lf 114358739894408)) (node (lf 33538393350181) (lf 7600923333064909127704) (lf 33538393350181) (lf 33538393350181)) (node (lf 59928820162629) (lf 963872581281824826) (lf 59928820162629) (lf 59928820162629)) (node (lf 16846250155) (lf 115455096930352) (lf 16846250155) (lf 16846250155))) (node (node (lf 31338296188949) (lf 3178861) (lf 828752495148138532) (lf 31338296188949)) (node (lf 12685041813) (lf 927827290380402716) (lf 12685041813) (lf 12685041813)) (node (lf 64327672045651) (lf 1135024762163822678) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846332147) (lf 1004418178778546244) (lf 16846332147) (lf 16846332147))) (node (node (lf 8117414157133615890572) (lf 864783498371137576) (lf 1098971775351783466) (lf 8117414157133615890572)) (node (lf 33539064487979) (lf 981877084186689576) (lf 33539064487979) (lf 33539064487979)) (node (lf 1794139) (lf 860290892316508172) (lf 1794139) (lf 1794139)) (node (lf 114852675792886373586534460) (lf 8707493781512778776584) (lf 114852675792886373586534460) (lf 114852675792886373586534460))))) (node (node (node (node (lf 1138823) (lf 9445872510601273245884) (lf 7305649318299359805448) (lf 1138823)) (node (lf 1564815) (lf 864786796906020910) (lf 846774590507466800) (lf 1564815)) (node (lf 33539064438813) (lf 100060658843692) (lf 33539064438813) (lf 33539064438813)) (node (lf 53332555817037) (lf 1062972117002059788) (lf 53332555817037) (lf 53332555817037))) (node (node (lf 80396297311661228071944203) (lf 3391773) (lf 666609713886167052) (lf 80396297311661228071944203)) (node (lf 31339370061861) (lf 6420223625954293252120) (lf 8707755018878469062716) (lf 31339370061861)) (node (lf 127008023109831) (lf 1080959575597350958) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315693637) (lf 882810541465698342) (lf 7315693637) (lf 7315693637))) (node (node (lf 7748434236364146507923) (lf 3342663) (lf 7231862348601457147924) (lf 7748434236364146507923)) (node (lf 91277957943850287122137102) (lf 963853889584152600) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 114912858300559) (lf 9298122889031309770816) (lf 114912858300559) (lf 114912858300559)) (node (lf 138554573168868) (lf 990889780932476978) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 6107144219) (lf 3449251) (lf 7305757420083579682852) (lf 6107144219)) (node (lf 1098981675520786580) (lf 783718697226567720) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 134704470319253) (lf 666607518017028104) (lf 134704470319253) (lf 134704470319253)) (node (lf 16980549861) (lf 936859779543466058) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 2483134469) (lf 2056431) (lf 6789167505832317108232) (lf 2483134469)) (node (lf 303139) (lf 864793393975787578) (lf 936856480001851440) (lf 303139)) (node (lf 12953559197) (lf 981890277923356716) (lf 12953559197) (lf 12953559197)) (node (lf 51132995575837) (lf 882786897200971796) (lf 51132995575837) (lf 51132995575837))) (node (node (lf 81000834017453136196747268) (lf 3211559) (lf 8707610877302113878028) (lf 81000834017453136196747268)) (node (lf 32438747504683) (lf 83569326522392) (lf 9003002007648207601732) (lf 32438747504683)) (node (lf 663561) (lf 7084387493895012302902) (lf 663561) (lf 663561)) (node (lf 1958119) (lf 882798991828877354) (lf 1958119) (lf 1958119))) (node (node (lf 10537345173) (lf 3277139) (lf 7305739396888977145876) (lf 10537345173)) (node (lf 62126769446959) (lf 756690507358601244) (lf 62126769446959) (lf 62126769446959)) (node (lf 62128917192783) (lf 116556286296140) (lf 62128917192783) (lf 62128917192783)) (node (lf 8855513644349823500462) (lf 1062954527768805432) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 18143888187405) (lf 3539327) (lf 765703199339659302) (lf 18143888187405)) (node (lf 135801968320663) (lf 8855220874082240544808) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116164807) (lf 909832137216704520) (lf 135804116164807) (lf 135804116164807)) (node (lf 8121131065) (lf 990906273606893648) (lf 8121131065) (lf 8121131065)))) (node (node (node (lf 1105927) (lf 8658034753) (lf 7748434226463977652232) (lf 1105927)) (node (lf 1026913085091496068) (lf 1135012667535679552) (lf 7305793456577180106802) (lf 1026913085091496068)) (node (lf 96716463925156082222497824) (lf 116554675683372) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 778331) (lf 1062930883168428052) (lf 778331) (lf 778331))) (node (node (lf 13892706443) (lf 3162419) (lf 945832893065068556) (lf 13892706443)) (node (lf 1053944578863022218) (lf 6863008534118911098904) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8634058124478159274122) (lf 1080963974181027894) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16107995304) (lf 103360468844592) (lf 16107995304) (lf 16107995304))) (node (node (lf 10268893319) (lf 3408225) (lf 7231871364596804927524) (lf 10268893319)) (node (lf 12282388627) (lf 837755297698627612) (lf 12282388627) (lf 12282388627)) (node (lf 133605361361107) (lf 954876377143345230) (lf 133605361361107) (lf 133605361361107)) (node (lf 17248952529) (lf 1098983325056270396) (lf 17248952529) (lf 17248952529))) (node (node (lf 88521223348365) (lf 756694358065217564) (lf 7453367402570055188518) (lf 88521223348365)) (node (lf 66524279021593) (lf 9298023796645367906344) (lf 66524279021593) (lf 66524279021593)) (node (lf 8120885273) (lf 1004384090159480844) (lf 8120885273) (lf 8120885273)) (node (lf 9298289549712696230074) (lf 1062972122370768988) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 2751668233) (lf 3211529) (lf 7674728314962298044424) (lf 2751668233)) (node (lf 100616656707719) (lf 13087211616) (lf 7305757431078695960632) (lf 100616656707719)) (node (lf 1630403) (lf 819750797746552878) (lf 1630403) (lf 1630403)) (node (lf 1925349) (lf 936853736860024868) (lf 1925349) (lf 1925349))) (node (node (lf 1204243) (lf 3350935) (lf 9002857861673805905932) (lf 1204243)) (node (lf 59927477755949) (lf 8855301930079440338968) (lf 59927477755949) (lf 59927477755949)) (node (lf 59928820162573) (lf 1080966172667281466) (lf 59928820162573) (lf 59928820162573)) (node (lf 68727060930637) (lf 122610311200816) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 3825410057) (lf 3342701) (lf 936838887815643172) (lf 3825410057)) (node (lf 16443138197) (lf 85768350040092) (lf 16443138197) (lf 16443138197)) (node (lf 64327135158293) (lf 1135026961187078234) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880243) (lf 1062957277017636932) (lf 16577880243) (lf 16577880243))) (node (node (lf 221199) (lf 102265520603180) (lf 6936804527508742930474) (lf 221199)) (node (lf 94905178124558541550665754) (lf 1080956277599633448) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 104575551798932480008470554) (lf 882782499154460684) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 139105067180221) (lf 666607514862911496) (lf 139105067180221) (lf 139105067180221)))))) (node (node (node (node (node (lf 155653) (lf 141304224653501) (lf 7453151213295266594824) (lf 155653)) (node (lf 1319063) (lf 116559171977260) (lf 7453331375972059414570) (lf 1319063)) (node (lf 102816351084699) (lf 864786790262095916) (lf 102816351084699) (lf 102816351084699)) (node (lf 138003542139091) (lf 909804096918732812) (lf 138003542139091) (lf 138003542139091))) (node (node (lf 10268778629) (lf 3260685) (lf 8707754990291166740488) (lf 10268778629)) (node (lf 8486322024707362447522) (lf 6420169582758764707864) (lf 7674728341350577111096) (lf 8486322024707362447522)) (node (lf 6778626117) (lf 837765196256067630) (lf 6778626117) (lf 6778626117)) (node (lf 1990887) (lf 990896932388569124) (lf 1990887) (lf 1990887))) (node (node (lf 5570256915) (lf 3506497) (lf 8707745985290935238668) (lf 5570256915)) (node (lf 59927477723149) (lf 981868287690899480) (lf 59927477723149) (lf 59927477723149)) (node (lf 100344237589254090412032012) (lf 105559559340096) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 110016382146554406048989228) (lf 860288695843356722) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 101715094446217) (lf 3482023) (lf 7453286336677250744356) (lf 101715094446217)) (node (lf 16443187365) (lf 954848889352650780) (lf 16443187365) (lf 16443187365)) (node (lf 5704818709) (lf 1135039055815180400) (lf 5704818709) (lf 5704818709)) (node (lf 2007157) (lf 1099000917779185732) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1335435) (lf 1007727) (lf 9002749773083725561864) (lf 1335435)) (node (lf 6509830173) (lf 981880387217866798) (lf 891813885987192880) (lf 6509830173)) (node (lf 68723839311901) (lf 1135007169977434156) (lf 68723839311901) (lf 68723839311901)) (node (lf 51133398294557) (lf 860278798225293332) (lf 51133398294557) (lf 51133398294557))) (node (node (lf 11476787339) (lf 3440927) (lf 738667307924226060) (lf 11476787339)) (node (lf 92919941079177) (lf 756688306724732952) (lf 7453376426261984362564) (lf 92919941079177)) (node (lf 1035945575395639430) (lf 954858786567913518) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1941733) (lf 936853736994242598) (lf 1941733) (lf 1941733))) (node (node (lf 10182981046451145187346) (lf 3342667) (lf 8707628896098669903892) (lf 10182981046451145187346)) (node (lf 131403384938639) (lf 1080947480969609240) (lf 131403384938639) (lf 131403384938639)) (node (lf 8781650092566125297862) (lf 1135012667535917120) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7449927727) (lf 882810542673657912) (lf 7449927727) (lf 7449927727))) (node (node (lf 12550643867) (lf 3391869) (lf 7305793448880598712356) (lf 12550643867)) (node (lf 65424633258023) (lf 954855485616783400) (lf 65424633258023) (lf 65424633258023)) (node (lf 1098999269653364932) (lf 105012487651336) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8121147479) (lf 990902981514461258) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 9463472261) (lf 2023615) (lf 8707628889501600137224) (lf 9463472261)) (node (lf 1368227) (lf 102265520914490) (lf 1062958370958917680) (lf 1368227)) (node (lf 1564735) (lf 113254932774956) (lf 1564735) (lf 1564735)) (node (lf 139103053766869) (lf 909808494965243924) (lf 139103053766869) (lf 139103053766869))) (node (node (lf 1171471) (lf 3260715) (lf 7305676342096147333132) (lf 1171471)) (node (lf 32438747488267) (lf 6862972505321892069400) (lf 8707854105766852788298) (lf 32438747488267)) (node (lf 99739700883462732043010058) (lf 7822284278442500816950) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040911015) (lf 936853737262678058) (lf 16040911015) (lf 16040911015))) (node (node (lf 10537312389) (lf 3359067) (lf 8707709960891962720276) (lf 10537312389)) (node (lf 11215908654132681343016) (lf 1080949679992438812) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 16174948559) (lf 1135024762163740748) (lf 16174948559) (lf 16174948559)) (node (lf 13577380161132323242032) (lf 1004411581171810364) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 51131384569877) (lf 878297595049787416) (lf 846767993437683750) (lf 51131384569877)) (node (lf 9076653868811560468630) (lf 819747499211669544) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 999917328870719638) (lf 1004418174752014344) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8389615675) (lf 1098992666073096272) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 9597689991) (lf 17249050817) (lf 7231952413996934955016) (lf 9597689991)) (node (lf 56627600613383) (lf 116559172075604) (lf 9002893911361545863218) (lf 56627600613383)) (node (lf 106115557171361) (lf 119853210615852) (lf 106115557171361) (lf 106115557171361)) (node (lf 1827023) (lf 860280998322323492) (lf 1827023) (lf 1827023))) (node (node (lf 14026924169) (lf 3326259) (lf 6936804511016068513804) (lf 14026924169)) (node (lf 59926672416811) (lf 8855256894083166552088) (lf 59926672416811) (lf 59926672416811)) (node (lf 51132458688581) (lf 9298023806540972556346) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040960235) (lf 108858027065392) (lf 16040960235) (lf 16040960235))) (node (node (lf 12282159239) (lf 3539297) (lf 6567806592340562624548) (lf 12282159239)) (node (lf 133603213631667) (lf 864776895462899740) (lf 133603213631667) (lf 133603213631667)) (node (lf 8929188018558074372242) (lf 963886876543598676) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7852679219) (lf 909834883244310596) (lf 7852679219) (lf 7852679219))) (node (node (lf 121508719730837) (lf 837759151358033948) (lf 828755793683021866) (lf 121508719730837)) (node (lf 101717107875993) (lf 927833888658145320) (lf 101717107875993) (lf 101717107875993)) (node (lf 696345) (lf 765688908842614796) (lf 696345) (lf 696345)) (node (lf 68727329366077) (lf 5460866824533992112136) (lf 68727329366077) (lf 68727329366077))))) (node (node (node (node (lf 155659) (lf 139104664395965) (lf 6125057697579801018376) (lf 155659)) (node (lf 1269911) (lf 13087014956) (lf 7674728333653995716650) (lf 1269911)) (node (lf 9224227824150620029082) (lf 981880382318559276) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956933029675210) (lf 945860934504169484) (lf 9224371956933029675210) (lf 9224371956933029675210))) (node (node (lf 756688309476966532) (lf 3195157) (lf 9002920909869565952008) (lf 756688309476966532)) (node (lf 1384489) (lf 702645109854011416) (lf 8707755016679445807160) (lf 1384489)) (node (lf 116561454579844) (lf 7822284274044454305838) (lf 116561454579844) (lf 116561454579844)) (node (lf 1925283) (lf 1098983323445657636) (lf 1925283) (lf 1925283))) (node (node (lf 12013707411) (lf 3227973) (lf 8707773006888699510796) (lf 12013707411)) (node (lf 1433647) (lf 1134990677303197720) (lf 1433647) (lf 1433647)) (node (lf 44535523139655) (lf 927847082797678656) (lf 44535523139655) (lf 44535523139655)) (node (lf 139104396091627) (lf 1004410480989077554) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 828746454143238280) (lf 3228021) (lf 7231952429390097743908) (lf 828746454143238280)) (node (lf 16443220117) (lf 9298140883638609985564) (lf 16443220117) (lf 16443220117)) (node (lf 64327672045589) (lf 107764958093380) (lf 64327672045589) (lf 64327672045589)) (node (lf 13724918087124272316500) (lf 1004418178912763974) (lf 13724918087124272316500) (lf 13724918087124272316500)))) (node (node (node (lf 7158066364012550996100) (lf 115457138689183988937637950) (lf 7231871349203642138632) (lf 7158066364012550996100)) (node (lf 10805813401) (lf 1080959579020197934) (lf 882808885621522480) (lf 10805813401)) (node (lf 11658900734477227884572) (lf 102261024309292) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 53332555767885) (lf 105013292957716) (lf 53332555767885) (lf 53332555767885))) (node (node (lf 13624500363) (lf 3178789) (lf 7305649320498383061004) (lf 13624500363)) (node (lf 11342766217) (lf 783709901133545496) (lf 7674755369545411149892) (lf 11342766217)) (node (lf 4765294601) (lf 981880382721572910) (lf 4765294601) (lf 4765294601)) (node (lf 16443613413) (lf 1062954526560845862) (lf 16443613413) (lf 16443613413))) (node (node (lf 86321931657363) (lf 3490125) (lf 1062930883168043028) (lf 86321931657363)) (node (lf 1071961176664227982) (lf 9298239960631389061144) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8781650092016033906830) (lf 981897974504865868) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194319) (lf 909832140437930040) (lf 16175194319) (lf 16175194319))) (node (node (lf 12550627467) (lf 3539325) (lf 9002893903664964468772) (lf 12550627467)) (node (lf 93696104730988573316399126) (lf 92367030157352) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9003002017000365523092) (lf 860290892048072712) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577880279) (lf 1062960569982378058) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 10000375941) (lf 2105473) (lf 882780298319101960) (lf 10000375941)) (node (lf 10773096719422698307588) (lf 927847087293972544) (lf 990906273405468720) (lf 10773096719422698307588)) (node (lf 516143) (lf 8053686316) (lf 516143) (lf 516143)) (node (lf 138553297944788) (lf 1004417076045676564) (lf 138553297944788) (lf 138553297944788))) (node (node (lf 5301723143) (lf 3457325) (lf 801717702841729036) (lf 5301723143)) (node (lf 90068884532266470469812234) (lf 7822203197156533583896) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 129207314800843) (lf 9298023804341949300790) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175128745) (lf 990885382885965866) (lf 16175128745) (lf 16175128745))) (node (node (lf 7822122132367603810436) (lf 3178845) (lf 9002893894868871446548) (lf 7822122132367603810436)) (node (lf 1466419) (lf 783712103512260636) (lf 1466419) (lf 1466419)) (node (lf 102157552558725185994768402) (lf 1135026961187029068) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 13577380161132188794928) (lf 936852082962071612) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 85837127663781805736280076) (lf 963877532842246168) (lf 1098969576328527910) (lf 85837127663781805736280076)) (node (lf 66524816023607) (lf 837761897721184296) (lf 66524816023607) (lf 66524816023607)) (node (lf 6510272597) (lf 1062924286098661384) (lf 6510272597) (lf 6510272597)) (node (lf 16980599003) (lf 1062964973599031378) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 11208351879) (lf 3219847) (lf 9002839845076273135624) (lf 11208351879)) (node (lf 56628540137479) (lf 117660831383638) (lf 7674755359649806499890) (lf 56628540137479)) (node (lf 1153027620231151776) (lf 131949449314348) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 942181) (lf 860290893927120932) (lf 942181) (lf 942181))) (node (node (lf 14027071625) (lf 3506487) (lf 8707691942095406694412) (lf 14027071625)) (node (lf 33538124898317) (lf 8855274908481676066840) (lf 33538124898317) (lf 33538124898317)) (node (lf 51132458688525) (lf 1135009369000869946) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040943819) (lf 122609103093808) (lf 16040943819) (lf 16040943819))) (node (node (lf 1253401) (lf 3260771) (lf 7305676355290286866468) (lf 1253401)) (node (lf 12416606357) (lf 8855301932278463594524) (lf 12416606357) (lf 12416606357)) (node (lf 5704933445) (lf 981902372954128470) (lf 5704933445) (lf 5704933445)) (node (lf 8255332403) (lf 1004417079266902084) (lf 8255332403) (lf 8255332403))) (node (node (lf 8117414157133615939732) (lf 1134996726765027356) (lf 909820588183650346) (lf 8117414157133615939732)) (node (lf 106115288604825) (lf 963862685677174824) (lf 106115288604825) (lf 106115288604825)) (node (lf 8120967193) (lf 801717705861644300) (lf 8120967193) (lf 8120967193)) (node (lf 114852675792889672658288700) (lf 6789032397843495747592) (lf 114852675792889672658288700) (lf 114852675792889672658288700))))) (node (node (node (node (lf 1138821) (lf 9445872513900345000124) (lf 6789140484234552836104) (lf 1138821)) (node (lf 1237135) (lf 138549404860460) (lf 8707755008982864412714) (lf 1237135)) (node (lf 35738222026797) (lf 1135002771930857516) (lf 35738222026797) (lf 35738222026797)) (node (lf 9224371956382669815962) (lf 1004423672578670604) (lf 9224371956382669815962) (lf 9224371956382669815962))) (node (node (lf 2885804043) (lf 3375385) (lf 9003001974662858768392) (lf 2885804043)) (node (lf 31339370061863) (lf 702645112806801432) (lf 7453367414664683094076) (lf 31339370061863)) (node (lf 6912925767) (lf 9298023799943902789678) (lf 6912925767) (lf 6912925767)) (node (lf 8929278100447367282850) (lf 860285396503117862) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 12013756563) (lf 3211591) (lf 6272631656766815633428) (lf 12013756563)) (node (lf 61026049810471) (lf 7896161310237346398232) (lf 61026049810471) (lf 61026049810471)) (node (lf 100949364644900102929432590) (lf 9298113881832055013440) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 131957302051044) (lf 936846585403932722) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 1946378259) (lf 3252619) (lf 8707691955289546227748) (lf 1946378259)) (node (lf 1098981675520901268) (lf 1080949680529866780) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 121510330785941) (lf 630578720997998600) (lf 121510330785941) (lf 121510330785941)) (node (lf 16980549875) (lf 1062972120894373958) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 2483101701) (lf 2105567) (lf 9002758780282980319240) (lf 2483101701)) (node (lf 12953329817) (lf 864791194952532022) (lf 1062952873400696880) (lf 12953329817)) (node (lf 12685107357) (lf 927847081589604396) (lf 12685107357) (lf 12685107357)) (node (lf 53332555702301) (lf 860288693830090772) (lf 53332555702301) (lf 53332555702301))) (node (node (lf 42334217805837) (lf 3309861) (lf 8707601870102859120652) (lf 42334217805837)) (node (lf 12416524425) (lf 83567984345112) (lf 9002947964452679057476) (lf 12416524425)) (node (lf 663621) (lf 1135002771931267118) (lf 663621) (lf 663621)) (node (lf 15369543845) (lf 860288695306485802) (lf 15369543845) (lf 15369543845))) (node (node (lf 117108525670547) (lf 3162451) (lf 7453286327881157722132) (lf 117108525670547)) (node (lf 62125695688749) (lf 7084306414808068325404) (lf 62125695688749) (lf 62125695688749)) (node (lf 62127843434573) (lf 981901273039798348) (lf 62127843434573) (lf 62127843434573)) (node (lf 16040911055) (lf 1004418177973239864) (lf 16040911055) (lf 16040911055))) (node (node (lf 1286173) (lf 3441023) (lf 8707800041680603316260) (lf 1286173)) (node (lf 135802102669479) (lf 7600842277067709333544) (lf 135802102669479) (lf 135802102669479)) (node (lf 7986667591) (lf 891817738707189768) (lf 7986667591) (lf 7986667591)) (node (lf 16577650871) (lf 945870277333106768) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 13221666949) (lf 8658067521) (lf 6936777487219280986120) (lf 13221666949)) (node (lf 10773348923200854310916) (lf 1080969474624847936) (lf 6936804531906789441586) (lf 10773348923200854310916)) (node (lf 1564847) (lf 113257751363628) (lf 1564847) (lf 1564847)) (node (lf 138553297895580) (lf 990873288258060308) (lf 138553297895580) (lf 138553297895580))) (node (node (lf 1433743) (lf 3211569) (lf 891789696731316236) (lf 1433743)) (node (lf 837765199679471754) (lf 8855220865286147522584) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 981897982089117834) (lf 963870382258569270) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 131956832239784) (lf 105015306240048) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 5838659591) (lf 3342685) (lf 747687701318516772) (lf 5838659591)) (node (lf 11289920813158002606098) (lf 7084369465202851627036) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 120410953392339) (lf 131949449314380) (lf 120410953392339) (lf 120410953392339)) (node (lf 17248952557) (lf 990895278490615868) (lf 17248952557) (lf 17248952557))) (node (node (lf 121506572230805) (lf 89620399194136) (lf 7674674288259443916838) (lf 121506572230805)) (node (lf 35737953443865) (lf 864783493874843688) (lf 35737953443865) (lf 35737953443865)) (node (lf 6510272537) (lf 1099000913752653832) (lf 6510272537) (lf 6510272537)) (node (lf 16846250203) (lf 1099000918718709842) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 13356032135) (lf 3326211) (lf 9002857859474782650376) (lf 13356032135)) (node (lf 100617059377319) (lf 1135026963804553306) (lf 7748569357542543196210) (lf 100617059377319)) (node (lf 614467) (lf 819750794793762862) (lf 614467) (lf 614467)) (node (lf 942187) (lf 891817740586237988) (lf 942187) (lf 942187))) (node (node (lf 114359947870348) (lf 3506491) (lf 7674692288364302270476) (lf 114359947870348)) (node (lf 26941055082509) (lf 7822284261949826400280) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388872717) (lf 963872582892437562) (lf 44535388872717) (lf 44535388872717)) (node (lf 15772246187) (lf 122609640030256) (lf 15772246187) (lf 15772246187))) (node (node (lf 31337759285257) (lf 3244397) (lf 846766893926055972) (lf 31337759285257)) (node (lf 16443220147) (lf 954848888547278876) (lf 16443220147) (lf 16443220147)) (node (lf 51132995624981) (lf 1135024762164019286) (lf 51132995624981) (lf 51132995624981)) (node (lf 16443662547) (lf 990899682979577924) (lf 16443662547) (lf 16443662547))) (node (node (lf 270363) (lf 1134999476013858856) (lf 6936777505910978658346) (lf 270363)) (node (lf 67624059232299) (lf 1080956277062631464) (lf 67624059232299) (lf 67624059232299)) (node (lf 51133398278219) (lf 846753702135431180) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105067245805) (lf 6051198663690790535176) (lf 139105067245805) (lf 139105067245805))))) (node (node (node (node (lf 1204359) (lf 1056891) (lf 7453223270889304653832) (lf 1204359)) (node (lf 1826959) (lf 95668450983982) (lf 882803388063301680) (lf 1826959)) (node (lf 68723570860077) (lf 954863182198259756) (lf 68723570860077) (lf 68723570860077)) (node (lf 68725987057755) (lf 1098983321835044876) (lf 68725987057755) (lf 68725987057755))) (node (node (lf 9597722763) (lf 3490077) (lf 6789068428839538032652) (lf 9597722763)) (node (lf 26940786647049) (lf 6715371531134182948888) (lf 8117477222917199183932) (lf 26940786647049)) (node (lf 118211393151111) (lf 95665565302830) (lf 118211393151111) (lf 118211393151111)) (node (lf 7315693605) (lf 882796792805621798) (lf 7315693605) (lf 7315693605))) (node (node (lf 1220629) (lf 3162443) (lf 8707601874500905631764) (lf 1220629)) (node (lf 91277957943849737030778894) (lf 963853891194765336) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 131405666967751) (lf 981890278326222912) (lf 131405666967751) (lf 131405666967751)) (node (lf 1957999) (lf 1004423675128807474) (lf 1957999) (lf 1957999))) (node (node (lf 6107389979) (lf 3539321) (lf 7453331372673524531236) (lf 6107389979)) (node (lf 1499191) (lf 837761893560320040) (lf 1499191) (lf 1499191)) (node (lf 134705007206597) (lf 1004384089891045384) (lf 134705007206597) (lf 134705007206597)) (node (lf 16980549845) (lf 1004417079669555274) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 4630618117) (lf 2056415) (lf 6936741458422261956616) (lf 4630618117)) (node (lf 319523) (lf 102265520750650) (lf 990899676335603760) (lf 319523)) (node (lf 16980123837) (lf 105559559241772) (lf 16980123837) (lf 16980123837)) (node (lf 68725718491165) (lf 1004410478975811604) (lf 68725718491165) (lf 68725718491165))) (node (node (lf 9887797121271134789636) (lf 3424553) (lf 765688905688498188) (lf 9887797121271134789636)) (node (lf 25841543503883) (lf 1080947480969183256) (lf 8707800060372300988486) (lf 25841543503883)) (node (lf 1663051) (lf 7822257256844736544822) (lf 1663051) (lf 1663051)) (node (lf 2023655) (lf 1004410480452206634) (lf 2023655) (lf 2023655))) (node (node (lf 117108525703317) (lf 3293523) (lf 7453313349478921994260) (lf 117108525703317)) (node (lf 35737416605737) (lf 783712100156801052) (lf 35737416605737) (lf 35737416605737)) (node (lf 6510223437) (lf 1135023662652096588) (lf 6510223437) (lf 6510223437)) (node (lf 1974385) (lf 1098983324787834936) (lf 1974385) (lf 1974385))) (node (node (lf 33537319477269) (lf 734172511369134104) (lf 6936741474914936373286) (lf 33537319477269)) (node (lf 7010591510958326464662) (lf 783718702192640040) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 118211661586583) (lf 909801897895477256) (lf 118211661586583) (lf 118211661586583)) (node (lf 13872528070710259515448) (lf 1004423677142073424) (lf 13872528070710259515448) (lf 13872528070710259515448)))) (node (node (node (lf 2617319431) (lf 8657969249) (lf 8117369107938839773192) (lf 2617319431)) (node (lf 1368103) (lf 117653516156963) (lf 7453367409167124955186) (lf 1368103)) (node (lf 96718788228421268288241712) (lf 1080980466318344236) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 778327) (lf 1062972117538930708) (lf 778327) (lf 778327))) (node (node (lf 11745222791) (lf 3195187) (lf 990868890009862156) (lf 11745222791)) (node (lf 8633913991695749628042) (lf 7084369463003828371480) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 44535388921925) (lf 7822284280641524072506) (lf 44535388921925) (lf 44535388921925)) (node (lf 1925227) (lf 107764957872176) (lf 1925227) (lf 1925227))) (node (node (lf 12282175639) (lf 3440993) (lf 7674593222366639472676) (lf 12282175639)) (node (lf 16308953267) (lf 837755299040804892) (lf 16308953267) (lf 16308953267)) (node (lf 133605361377491) (lf 963883576398102606) (lf 133605361377491) (lf 133605361377491)) (node (lf 1153054011731837136) (lf 891820491177246788) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 121506840682645) (lf 89620667007004) (lf 7674728331454972461094) (lf 121506840682645)) (node (lf 12953526455) (lf 92365419806760) (lf 12953526455) (lf 12953526455)) (node (lf 794709) (lf 860277698176778252) (lf 794709) (lf 794709)) (node (lf 2072701) (lf 1098999268176199772) (lf 2072701) (lf 2072701)))) (node (node (node (lf 9740061028098481635332) (lf 3293449) (lf 8707745983091911983112) (lf 9740061028098481635332)) (node (lf 127005875314855) (lf 138549404860512) (lf 7748479288848530505784) (lf 127005875314855)) (node (lf 1663171) (lf 9297978763947629002798) (lf 1663171) (lf 1663171)) (node (lf 1990885) (lf 936838888822538276) (lf 1990885) (lf 1990885))) (node (node (lf 3422724115) (lf 3375425) (lf 7305793435686459179020) (lf 3422724115)) (node (lf 59926672416781) (lf 864774699392434200) (lf 59926672416781) (lf 59926672416781)) (node (lf 59929625468997) (lf 1135009369001033786) (lf 59929625468997) (lf 59929625468997)) (node (lf 68727060930605) (lf 129755190755376) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 84626873552489231146975240) (lf 3285391) (lf 1062939679261065252) (lf 84626873552489231146975240)) (node (lf 12685090981) (lf 1080949679992700956) (lf 12685090981) (lf 12685090981)) (node (lf 6241820741) (lf 1135026961187274842) (lf 6241820741) (lf 6241820741)) (node (lf 16846315731) (lf 1062957271447494724) (lf 16846315731) (lf 16846315731))) (node (node (lf 778267) (lf 105564055535660) (lf 7231952432688632627242) (lf 778267)) (node (lf 94905178124558541550600218) (lf 9298239969427482083368) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 104576584825608357357961242) (lf 1004410478438940684) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139105067049149) (lf 6567707497755597504520) (lf 139105067049149) (lf 139105067049149)))))) (node (node (node (node (node (lf 286725) (lf 141304224522429) (lf 7674512142180183867400) (lf 286725)) (node (lf 1319055) (lf 117658683621420) (lf 7674692304856976687146) (lf 1319055)) (node (lf 138001260044443) (lf 95662612267052) (lf 138001260044443) (lf 138001260044443)) (node (lf 138003542139083) (lf 1004413776973873164) (lf 138003542139083) (lf 138003542139083))) (node (node (lf 11342520453) (lf 3293453) (lf 9002902895471056437256) (lf 11342520453)) (node (lf 8486285992611741450374) (lf 6715317487938654404632) (lf 8707746009480191049784) (lf 8486285992611741450374)) (node (lf 97926681115943859833552900) (lf 9297996778346138517550) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892547) (lf 990882084351082532) (lf 1892547) (lf 1892547))) (node (node (lf 5570453523) (lf 3522881) (lf 8707754992490189996044) (lf 5570453523)) (node (lf 90673421238059478307651596) (lf 83569326784536) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100344827939109294114947084) (lf 1080969471202000960) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 110016824881924623630434348) (lf 860290894866645042) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 6789122479188201341064) (lf 3506545) (lf 7674647265562168016932) (lf 6789122479188201341064)) (node (lf 16443187349) (lf 8043744272225569259548) (lf 16443187349) (lf 16443187349)) (node (lf 7852433429) (lf 105012756471820) (lf 7852433429) (lf 7852433429)) (node (lf 68727597867093) (lf 1004413780866187334) (lf 68727597867093) (lf 68727597867093)))) (node (node (node (lf 1597579) (lf 1007711) (lf 6272640657369000624136) (lf 1597579)) (node (lf 4362346521) (lf 95668451147822) (lf 936849882931986480) (lf 4362346521)) (node (lf 68723570745373) (lf 864793387331960876) (lf 68723570745373) (lf 68723570745373)) (node (lf 68725718605901) (lf 860280997248581652) (lf 68725718605901) (lf 68725718605901))) (node (node (lf 13624270987) (lf 3473695) (lf 6789140486433576091660) (lf 13624270987)) (node (lf 11342766245) (lf 8855193843688383250456) (lf 7674737355146901635140) (lf 11342766245)) (node (lf 8486466157489704943750) (lf 9298113871936450363438) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2007269) (lf 945860936248999974) (lf 2007269) (lf 2007269))) (node (node (lf 10182981044251920580612) (lf 3375437) (lf 828743699055116308) (lf 10182981044251920580612)) (node (lf 855780147877691534) (lf 83570937561112) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8191291231262545068174) (lf 1080969471739166784) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7449731119) (lf 882806688410271800) (lf 7449731119) (lf 7449731119))) (node (node (lf 14698127515) (lf 3416479) (lf 7453367401470543560740) (lf 14698127515)) (node (lf 65424633258007) (lf 981877083783659560) (lf 65424633258007) (lf 65424633258007)) (node (lf 990909030104334484) (lf 74773166424072) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8121147447) (lf 990902975072010314) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 10000343173) (lf 1958111) (lf 9002776794681489833992) (lf 10000343173)) (node (lf 1400995) (lf 1080966176089964602) (lf 936859778536783920) (lf 1400995)) (node (lf 532543) (lf 116553870311468) (lf 532543) (lf 532543)) (node (lf 121510733455517) (lf 1004413777510744084) (lf 121510733455517) (lf 121510733455517))) (node (node (lf 3154239499) (lf 3309867) (lf 7674611223571009454092) (lf 3154239499)) (node (lf 90067113590792198824411146) (lf 7084333434206809341976) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 99740291179273090748661770) (lf 864791190456238134) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16577781959) (lf 936842187357421610) (lf 16577781959) (lf 16577781959))) (node (node (lf 117108525670533) (lf 3391835) (lf 7748515297854340235284) (lf 117108525670533)) (node (lf 91882494649641645491191848) (lf 85769960390684) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 16107839694) (lf 119853210615884) (lf 16107839694) (lf 16107839694)) (node (lf 13577312605488510795824) (lf 909830485197799484) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 51131384569869) (lf 819744752580083736) (lf 882796790993518630) (lf 51131384569869)) (node (lf 1515577) (lf 7084387486198430908456) (lf 1515577) (lf 1515577)) (node (lf 1108007568553951382) (lf 990896930509520904) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8255135803) (lf 990907379560972370) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 10134560903) (lf 17248952513) (lf 7305739390291907379208) (lf 10134560903)) (node (lf 30239724199943) (lf 117658683703382) (lf 7748524321546269409330) (lf 30239724199943)) (node (lf 869299194305118368) (lf 131948912312364) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 106390194929471084095471648) (lf 105014366699556) (lf 106390194929471084095471648) (lf 106390194929471084095471648))) (node (node (lf 10805682313) (lf 3359031) (lf 7231952416195958210572) (lf 10805682313)) (node (lf 33538124898341) (lf 819738703118647320) (lf 33538124898341) (lf 33538124898341)) (node (lf 59928551710789) (lf 927843783054819386) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846266603) (lf 122608834625584) (lf 16846266603) (lf 16846266603))) (node (node (lf 14429642887) (lf 3162467) (lf 6789167521225479897124) (lf 14429642887)) (node (lf 8929061901273685835922) (lf 7600923335263932383260) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8929206032956583854226) (lf 981901273442500692) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 7986896979) (lf 1004413780731969604) (lf 7986896979) (lf 7986896979))) (node (node (lf 121508719730829) (lf 864780749122306076) (lf 846770192460939306) (lf 121508719730829)) (node (lf 12953526441) (lf 927833890268758056) (lf 12953526441) (lf 12953526441)) (node (lf 8120868889) (lf 105012756086796) (lf 8120868889) (lf 8120868889)) (node (lf 68727329235005) (lf 6051162634893771505672) (lf 68727329235005) (lf 68727329235005))))) (node (node (node (node (lf 286739) (lf 139104127525053) (lf 6272631650169745866760) (lf 286739)) (node (lf 1269903) (lf 131952334995500) (lf 8707746001783609655338) (lf 1269903)) (node (lf 9224227824150619963546) (lf 95663954444332) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8191345281055680184474) (lf 945832893937762316) (lf 8191345281055680184474) (lf 8191345281055680184474))) (node (node (lf 1138699) (lf 3277077) (lf 8707800026287440527368) (lf 1138699)) (node (lf 26940786663461) (lf 8043483061248158040088) (lf 8707773031077955321912) (lf 26940786663461)) (node (lf 125357547602052) (lf 864786792409727022) (lf 125357547602052) (lf 125357547602052)) (node (lf 1990851) (lf 1098968476817285156) (lf 1990851) (lf 1990851))) (node (node (lf 14161191059) (lf 3260741) (lf 8707800028486463782924) (lf 14161191059)) (node (lf 26941189349415) (lf 927825092565123096) (lf 26941189349415) (lf 26941189349415)) (node (lf 61028197556295) (lf 8855365002464456196160) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104396091621) (lf 891817741525762098) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 828750302635278472) (lf 3277173) (lf 7305739405685070168100) (lf 828750302635278472)) (node (lf 16443023509) (lf 1080949679992864796) (lf 16443023509) (lf 16443023509)) (node (lf 64327135043605) (lf 122609103093823) (lf 64327135043605) (lf 64327135043605)) (node (lf 13724936101522781798484) (lf 990900776048754758) (lf 13724936101522781798484) (lf 13724936101522781798484)))) (node (node (node (lf 1089541) (lf 2105595) (lf 7305658325498614562824) (lf 1089541)) (node (lf 1319069) (lf 95668451344430) (lf 891816085010481200) (lf 1319069)) (node (lf 11658900736126696652828) (lf 1080966172666970156) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 68725987057749) (lf 81370236190740) (lf 68725987057749) (lf 68725987057749))) (node (node (lf 1155085) (lf 3195173) (lf 7453223273088327909388) (lf 1155085)) (node (lf 101716168319113) (lf 819738698689380376) (lf 8117477227315245695044) (lf 101716168319113)) (node (lf 663623) (lf 981880384332185646) (lf 663623) (lf 663623)) (node (lf 15906676933) (lf 1098983323579875366) (lf 15906676933) (lf 15906676933))) (node (node (lf 10268876947) (lf 3359055) (lf 1098959680723877908) (lf 10268876947)) (node (lf 8781505959233624260750) (lf 1134990677303558168) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1712209) (lf 113256140750924) (lf 1712209) (lf 1712209)) (node (lf 16175194287) (lf 1004413779926663224) (lf 16175194287) (lf 16175194287))) (node (node (lf 14698111115) (lf 3359103) (lf 8707755005684329529380) (lf 14698111115)) (node (lf 101717107957927) (lf 1134999473395957800) (lf 101717107957927) (lf 101717107957927)) (node (lf 1098999269653250196) (lf 882810539452432392) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16577880247) (lf 1062972121162809418) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 11074117765) (lf 8658067577) (lf 891787497708060680) (lf 11074117765)) (node (lf 10773348923201055662114) (lf 954868679756505152) (lf 1062963868517138480) (lf 10773348923201055662114)) (node (lf 1581247) (lf 138546787221548) (lf 1581247) (lf 1581247)) (node (lf 121510666338460) (lf 945860935041040404) (lf 121510666338460) (lf 121510666338460))) (node (node (lf 5301985295) (lf 3359023) (lf 828739301008605196) (lf 5301985295)) (node (lf 102816082649227) (lf 7895990173451506008088) (lf 102816082649227) (lf 102816082649227)) (node (lf 120410416439435) (lf 100062001201206) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175112361) (lf 1004423674591936554) (lf 16175112361) (lf 16175112361))) (node (node (lf 1237015) (lf 3244381) (lf 8707800032884510294036) (lf 1237015)) (node (lf 32439284424723) (lf 8855220867485170778140) (lf 32439284424723) (lf 32439284424723)) (node (lf 102158438002440724053245970) (lf 131948912312396) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16175194349) (lf 945860937725395004) (lf 16175194349) (lf 16175194349))) (node (node (lf 85837127663780156267462668) (lf 89620398997528) (lf 6936777503711955402790) (lf 85837127663780156267462668)) (node (lf 31339772715033) (lf 864783492532666408) (lf 31339772715033) (lf 31339772715033)) (node (lf 712789) (lf 1098953083654234120) (lf 712789) (lf 712789)) (node (lf 16980598971) (lf 1062964968028889170) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 13355835527) (lf 3285391) (lf 7231970428395444469768) (lf 13355835527)) (node (lf 88859811120685952419553314) (lf 119853210615843) (lf 7748542335944778924082) (lf 88859811120685952419553314)) (node (lf 1153027620231119008) (lf 1135039055815114796) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 827459) (lf 882810541331480612) (lf 827459) (lf 827459))) (node (node (lf 87970460827784) (lf 3522871) (lf 7231970430594467725324) (lf 87970460827784)) (node (lf 59927477723179) (lf 837753101628162072) (lf 59927477723179) (lf 59927477723179)) (node (lf 59928551710733) (lf 954865383637680186) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040943787) (lf 114362027737136) (lf 16040943787) (lf 16040943787))) (node (node (lf 13745439023113) (lf 3309923) (lf 7674611236765148987428) (lf 13745439023113)) (node (lf 16443187379) (lf 864776898415689756) (lf 16443187379) (lf 16443187379)) (node (lf 7852433491) (lf 1080981565830070358) (lf 7852433491) (lf 7852433491)) (node (lf 7718199347) (lf 945863686705791044) (lf 7718199347) (lf 7718199347))) (node (node (lf 8117414157133615939724) (lf 92369915838504) (lf 936842186350526506) (lf 8117414157133615939724)) (node (lf 864792845495894168) (lf 8855401018067335692328) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 991257) (lf 860288693293219852) (lf 991257) (lf 991257)) (node (lf 114852675792889672121417788) (lf 6936606350433440595976) (lf 114852675792889672121417788) (lf 114852675792889672121417788))))) (node (node (node (node (lf 1204357) (lf 9445872513899808129212) (lf 6936714436824497684488) (lf 1204357)) (node (lf 1564823) (lf 819750800632234030) (lf 9002902914162754109482) (lf 1564823)) (node (lf 35738222026781) (lf 837769590141796396) (lf 35738222026781) (lf 35738222026781)) (node (lf 1810525) (lf 1062954524816015372) (lf 1810525) (lf 1810525))) (node (node (lf 2885902347) (lf 3277083) (lf 9003074032256896827400) (lf 2885902347)) (node (lf 26940786663433) (lf 9297861658262689251352) (lf 8117450201319434911804) (lf 26940786663433)) (node (lf 56630687883271) (lf 954858784151928878) (lf 56630687883271) (lf 56630687883271)) (node (lf 1876069) (lf 860288695038050342) (lf 1876069) (lf 1876069))) (node (node (lf 14161240211) (lf 3260743) (lf 738671705970737172) (lf 14161240211)) (node (lf 91277957943850287122169894) (lf 954846690329395224) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912858300615) (lf 963875879816708160) (lf 114912858300615) (lf 114912858300615)) (node (lf 138554573168874) (lf 945860937054306354) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 1946378251) (lf 3375481) (lf 9002839860469435924516) (lf 1946378251)) (node (lf 1098979476094877844) (lf 9298239962830412316700) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 134704470319301) (lf 666607515869544456) (lf 134704470319301) (lf 134704470319301)) (node (lf 16443662549) (lf 1098987168514957382) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 4630585349) (lf 2105535) (lf 765686706665242632) (lf 4630585349)) (node (lf 1581217) (lf 100066497855542) (lf 891820483057057840) (lf 1581217)) (node (lf 16980091067) (lf 954868679756480556) (lf 16980091067) (lf 16980091067)) (node (lf 68725987057693) (lf 860290892853379092) (lf 68725987057693) (lf 68725987057693))) (node (node (lf 9887797121270128132100) (lf 3326245) (lf 9002749775282748817420) (lf 9887797121270128132100)) (node (lf 828755251310133384) (lf 954846689523761176) (lf 9002956971651933814852) (lf 828755251310133384)) (node (lf 5436383241) (lf 1080959576134516782) (lf 5436383241) (lf 5436383241)) (node (lf 1892455) (lf 860290894329774122) (lf 1892455) (lf 1892455))) (node (node (lf 14295408787) (lf 3195219) (lf 7674647256766074994708) (lf 14295408787)) (node (lf 35737416622121) (lf 756690505747988508) (lf 35737416622121) (lf 35737416622121)) (node (lf 6510223439) (lf 116554675683404) (lf 6510223439) (lf 6510223439)) (node (lf 16040911023) (lf 990896933730746424) (lf 16040911023) (lf 16040911023))) (node (node (lf 15944730714125) (lf 3473791) (lf 8707854084876131860516) (lf 15944730714125)) (node (lf 135802102669463) (lf 7822203205952626606120) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426781003847) (lf 891787499385962504) (lf 65426781003847) (lf 65426781003847)) (node (lf 1112522164304265398) (lf 1004418179583852624) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 13221798021) (lf 8658034801) (lf 7231925392399170682888) (lf 13221798021)) (node (lf 11342749829) (lf 105564055994432) (lf 7231952437086679138354) (lf 11342749829)) (node (lf 1581121) (lf 963886874261880876) (lf 1581121) (lf 1581121)) (node (lf 1826911) (lf 1004423673115541524) (lf 1826911) (lf 1826911))) (node (node (lf 1695887) (lf 3244337) (lf 909804095509233676) (lf 1695887)) (node (lf 1053944579064422562) (lf 783709906099617816) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1053955576127045770) (lf 981884780768084022) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 15436906664) (lf 105015708942384) (lf 15436906664) (lf 15436906664))) (node (node (lf 5838921751) (lf 3318163) (lf 6789149506826970382372) (lf 5838921751)) (node (lf 11289920815357025861650) (lf 819740902141902876) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 133605092925651) (lf 1135039055815114828) (lf 133605092925651) (lf 133605092925651)) (node (lf 16175177937) (lf 1004423675799896124) (lf 16175177937) (lf 16175177937))) (node (node (lf 103914386186381) (lf 107212585238552) (lf 7453331373773036159014) (lf 103914386186381)) (node (lf 66524816023593) (lf 8855301938875533361192) (lf 66524816023593) (lf 66524816023593)) (node (lf 991319) (lf 860268902083624972) (lf 991319) (lf 991319)) (node (lf 16846250171) (lf 1062970471157170268) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 7305658333200028598407) (lf 3408135) (lf 7305793433487435923464) (lf 7305658333200028598407)) (node (lf 96218610196615) (lf 131952334995552) (lf 8117504239017405317170) (lf 96218610196615)) (node (lf 680003) (lf 7822239238048180518958) (lf 680003) (lf 680003)) (node (lf 106994141370981130044981282) (lf 909832139095752740) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 114359947870344) (lf 3522875) (lf 7748479264659274694668) (lf 114359947870344)) (node (lf 59926672416805) (lf 8043645190834743672856) (lf 59926672416805) (lf 59926672416805)) (node (lf 59929625501773) (lf 9298122885732774887482) (lf 59929625501773) (lf 59929625501773)) (node (lf 9224444023324234301610) (lf 120959097602096) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1677893641) (lf 3260781) (lf 882795691481890852) (lf 1677893641)) (node (lf 12013838485) (lf 963856087936237596) (lf 12013838485) (lf 12013838485)) (node (lf 64327135158341) (lf 1080983764853325914) (lf 64327135158341) (lf 64327135158341)) (node (lf 16443662515) (lf 990899676537126980) (lf 16443662515) (lf 16443662515))) (node (node (lf 778273) (lf 95668450738220) (lf 7231925411090868355114) (lf 778273)) (node (lf 32439015923739) (lf 92367030583336) (lf 32439015923739) (lf 32439015923739)) (node (lf 67626072694859) (lf 1004406080392364044) (lf 67626072694859) (lf 67626072694859)) (node (lf 139105067245789) (lf 6124985639985762959368) (lf 139105067245789) (lf 139105067245789))))) (node (node (node (node (lf 1335431) (lf 1056879) (lf 7674584199774221926408) (lf 1335431)) (node (lf 8191210140627507527822) (lf 927837191689322542) (lf 1062947375842476080) (lf 8191210140627507527822)) (node (lf 68723570860061) (lf 100062001020972) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332555816989) (lf 1098955282677751820) (lf 53332555816989) (lf 53332555816989))) (node (node (lf 10403029131) (lf 3522845) (lf 6936642381429482881036) (lf 10403029131)) (node (lf 31338833158153) (lf 6862945483724127797272) (lf 8707773033276978577468) (lf 31338833158153)) (node (lf 1035945575865442498) (lf 927837187193028654) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7852564549) (lf 1004410480183771174) (lf 7852564549) (lf 7852564549))) (node (node (lf 15944596496389) (lf 3244363) (lf 747678905225494548) (lf 15944596496389)) (node (lf 96218744414351) (lf 981868288093667352) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912858267791) (lf 981890279936835648) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584211023) (lf 1062954527366152242) (lf 7584211023) (lf 7584211023))) (node (node (lf 85232590957988797898440714) (lf 3187075) (lf 7674692301558441803812) (lf 85232590957988797898440714)) (node (lf 31339772796967) (lf 864783491727196200) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510330671253) (lf 860277697908342792) (lf 121510330671253) (lf 121510330671253)) (node (lf 1135041812513980628) (lf 945866985240674378) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 2483200005) (lf 2056383) (lf 7231889363602151653384) (lf 2483200005)) (node (lf 352291) (lf 927843788759089210) (lf 1062957271447273520) (lf 352291)) (node (lf 139101174472861) (lf 1080969471201902636) (lf 139101174472861) (lf 139101174472861)) (node (lf 105181121531399715726983244) (lf 891817739512496148) (lf 105181121531399715726983244) (lf 105181121531399715726983244))) (node (node (lf 10537246859) (lf 3162411) (lf 6789167508031340363788) (lf 10537246859)) (node (lf 58827026571307) (lf 83570937135128) (lf 8707854103567829532742) (lf 58827026571307)) (node (lf 50033081294923) (lf 9297996782744185028662) (lf 50033081294923) (lf 50033081294923)) (node (lf 1892551) (lf 1004411579963850794) (lf 1892551) (lf 1892551))) (node (node (lf 10268876933) (lf 3342675) (lf 7674674278363839266836) (lf 10268876933)) (node (lf 62125695672361) (lf 864776894657429532) (lf 62125695672361) (lf 62125695672361)) (node (lf 7583965261) (lf 981902372551442508) (lf 7583965261) (lf 7583965261)) (node (lf 70926084186161) (lf 882810542942093372) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 51129505521685) (lf 89620398571544) (lf 8707628905994274553894) (lf 51129505521685)) (node (lf 9076653869361651925158) (lf 7084369471799921393704) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804116164759) (lf 1004413776705437704) (lf 135804116164759) (lf 135804116164759)) (node (lf 2056315) (lf 1062963868517261392) (lf 2056315) (lf 2056315)))) (node (node (node (lf 4764803079) (lf 8657969217) (lf 8707664918298619166728) (lf 4764803079)) (node (lf 30239724216359) (lf 10939531340) (lf 7674728338052042227762) (lf 30239724216359)) (node (lf 96718788228421268288241696) (lf 116556286296108) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 778319) (lf 1098983322371915796) (lf 778319) (lf 778319))) (node (node (lf 13892968591) (lf 3227955) (lf 1062926485121531916) (lf 13892968591)) (node (lf 26941055131685) (lf 819738700165857304) (lf 26941055131685) (lf 26941055131685)) (node (lf 51132727140427) (lf 864793389479493690) (lf 51132727140427) (lf 51132727140427)) (node (lf 7315742795) (lf 107758515421232) (lf 7315742795) (lf 7315742795))) (node (node (lf 14429659287) (lf 3473761) (lf 8707610890496253411364) (lf 14429659287)) (node (lf 12550824083) (lf 8855274910680699322396) (lf 12550824083) (lf 12550824083)) (node (lf 133605361344659) (lf 981897974907617358) (lf 133605361344659) (lf 133605361344659)) (node (lf 1990771) (lf 891820484734795844) (lf 1990771) (lf 1990771))) (node (node (lf 121506840682637) (lf 783715955829489692) (lf 8707745999584586399782) (lf 121506840682637)) (node (lf 12416639145) (lf 1080956277062467624) (lf 12416639145) (lf 12416639145)) (node (lf 8120967253) (lf 738667311078342668) (lf 8120967253) (lf 8120967253)) (node (lf 68727732019261) (lf 1099000919389798492) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 10268778631) (lf 3457291) (lf 9002893888271801679880) (lf 10268778631)) (node (lf 100617059360903) (lf 138549404860536) (lf 8707709980683172020280) (lf 100617059360903)) (node (lf 1728707) (lf 7084387489496965791790) (lf 1728707) (lf 1728707)) (node (lf 1876163) (lf 945860936114782244) (lf 1876163) (lf 1876163))) (node (node (lf 5570207763) (lf 3408193) (lf 7453367388276404027404) (lf 5570207763)) (node (lf 33538124849165) (lf 9298023787849274884120) (lf 33538124849165) (lf 33538124849165)) (node (lf 51132458639373) (lf 927847081589702720) (lf 51132458639373) (lf 51132458639373)) (node (lf 62129722466349) (lf 129757338239024) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 84122774184073) (lf 3375473) (lf 1098968476816900132) (lf 84122774184073)) (node (lf 12685090965) (lf 85769960652828) (lf 12685090965) (lf 12685090965)) (node (lf 7852499029) (lf 131949449314400) (lf 7852499029) (lf 7852499029)) (node (lf 16846315699) (lf 1062972120760156228) (lf 16846315699) (lf 16846315699))) (node (node (lf 778263) (lf 105557613084716) (lf 8707691958588081111082) (lf 778263)) (node (lf 103916399648939) (lf 1134999473396580392) (lf 103916399648939) (lf 103916399648939)) (node (lf 104576584825608357357895706) (lf 891789698409218060) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141304224719085) (lf 6789068426640514777096) (lf 141304224719085) (lf 141304224719085)))))) (node (node (node (node (node (lf 90119) (lf 139104664527069) (lf 8707529810309797806088) (lf 90119)) (node (lf 1564833) (lf 119857706909740) (lf 8707709972986590625834) (lf 1564833)) (node (lf 7010609527555859234970) (lf 927837185984806956) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 121510733373595) (lf 936825694683004940) (lf 121510733373595) (lf 121510733373595))) (node (node (lf 92919001325701) (lf 3326221) (lf 7674755336560062316552) (lf 92919001325701)) (node (lf 8486322021408760414342) (lf 6862891440528599253016) (lf 7453376419664914595896) (lf 8486322021408760414342)) (node (lf 125908377182341) (lf 864786791067549742) (lf 125908377182341) (lf 125908377182341)) (node (lf 1892515) (lf 1004423674189283364) (lf 1892515) (lf 1892515))) (node (node (lf 10134659219) (lf 3547567) (lf 7674755338759085572108) (lf 10134659219)) (node (lf 90673421238057828838834188) (lf 1080947480969445400) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 100344827939109294114897932) (lf 105561169952832) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 110016824868412175078228012) (lf 882810542271004722) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 720660063086346376) (lf 3539313) (lf 8707664933691781955620) (lf 720660063086346376)) (node (lf 12684927125) (lf 963856088607408156) (lf 12684927125) (lf 12684927125)) (node (lf 64327672045637) (lf 105014501302310) (lf 64327672045637) (lf 64327672045637)) (node (lf 13724936103172250681444) (lf 936857580520210502) (lf 13724936103172250681444) (lf 13724936103172250681444)))) (node (node (node (lf 1335443) (lf 974943) (lf 747672308155727880) (lf 1335443)) (node (lf 6509830169) (lf 95663954616366) (lf 990893079265738800) (lf 6509830169)) (node (lf 11658630518499585654812) (lf 102259682132012) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 51133398229021) (lf 765693306889125908) (lf 51133398229021) (lf 51133398229021))) (node (node (lf 11476885643) (lf 3490079) (lf 6936714439023520940044) (lf 11476885643)) (node (lf 101716168335497) (lf 756688308335345688) (lf 8707755023276515573828) (lf 101716168335497)) (node (lf 5436399685) (lf 8043744282121173909550) (lf 5436399685) (lf 5436399685)) (node (lf 1876165) (lf 990896932522786854) (lf 1876165) (lf 1876165))) (node (node (lf 10182981046450943836164) (lf 3391821) (lf 882786895388868628) (lf 10182981046450943836164)) (node (lf 1071961176664260774) (lf 1134990677303361560) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8781650092566125297806) (lf 9298239982621621616704) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175194347) (lf 1004410481391730744) (lf 16175194347) (lf 16175194347))) (node (node (lf 12550627475) (lf 3473789) (lf 7674728330355460833316) (lf 12550627475)) (node (lf 93696104730989123407855638) (lf 92365419544616) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1098999269653364884) (lf 860285394489851912) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 7986798679) (lf 1004423676739420234) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 11074084997) (lf 1958079) (lf 828737101985349640) (lf 11074084997)) (node (lf 1466531) (lf 1135009371618508858) (lf 990902974870536240) (lf 1466531)) (node (lf 516155) (lf 119852807847980) (lf 516155) (lf 516155)) (node (lf 139103053766813) (lf 936853735786283028) (lf 139103053766813) (lf 139103053766813))) (node (node (lf 5301723147) (lf 3326251) (lf 8117333081340843999244) (lf 5301723147)) (node (lf 90068884532267570048622626) (lf 783709903146827800) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 99740291233316286277107722) (lf 8855301946572114755638) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16577781927) (lf 945860936517435434) (lf 16577781927) (lf 16577781927))) (node (node (lf 14295474325) (lf 3490139) (lf 8117450179329202356244) (lf 14295474325)) (node (lf 11216124826914795126824) (lf 6862972507520915324956) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1728595) (lf 1080983764853276748) (lf 1728595) (lf 1728595)) (node (lf 111225898279995991998988336) (lf 1004413780195098684) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 85835946946058649289785356) (lf 864780748853870616) (lf 936839987327270950) (lf 85835946946058649289785356)) (node (lf 35737953558569) (lf 837761896110571560) (lf 35737953558569) (lf 35737953558569)) (node (lf 1108007568553853078) (lf 990866691188293640) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980599027) (lf 990907373118521426) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 11208302727) (lf 141304157569216) (lf 8117396129536604045320) (lf 11208302727)) (node (lf 56628540203047) (lf 117660831187030) (lf 8117459203021131530290) (lf 56628540203047)) (node (lf 1153027620231151800) (lf 8053850156) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 843877) (lf 860285396368900132) (lf 843877) (lf 843877))) (node (node (lf 14026907785) (lf 3424567) (lf 7305739392490930634764) (lf 14026907785)) (node (lf 24741897609229) (lf 7084387477402337886232) (lf 24741897609229) (lf 24741897609229)) (node (lf 42336231399437) (lf 102261024456762) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726091) (lf 111063492804656) (lf 15906726091) (lf 15906726091))) (node (node (lf 14429905047) (lf 3195235) (lf 6936741473815424745508) (lf 14429905047)) (node (lf 12685090995) (lf 7822284264148849655836) (lf 12685090995) (lf 12685090995)) (node (lf 8929206034056095482002) (lf 116556286394452) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986896947) (lf 936856487451033668) (lf 7986896947) (lf 7986896947))) (node (node (lf 6936696433977169445004) (lf 1080953531236483100) (lf 882798990016774186) (lf 6936696433977169445004)) (node (lf 12953526425) (lf 7896161319033439420456) (lf 12953526425) (lf 12953526425)) (node (lf 991329) (lf 76972189679628) (lf 991329) (lf 991329)) (node (lf 68726792364093) (lf 6272523563778688778248) (lf 68726792364093) (lf 68726792364093))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9445872513900345131228) (lf 738665108900970504) (lf 77978150488493595035746308)) (node (lf 1564827) (lf 10939727916) (lf 7453376411968333201450) (lf 1564827)) (node (lf 9224227823600260169882) (lf 1080959575597105196) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956933029675162) (lf 990896930777956364) (lf 9224371956933029675162) (lf 9224371956933029675162))) (node (node (lf 2885787659) (lf 3293461) (lf 9002947931467330224136) (lf 2885787659)) (node (lf 31338833174565) (lf 702645111196188696) (lf 8707800052675719594040) (lf 31338833174565)) (node (lf 1026937276495052932) (lf 8855301942174068244526) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1990819) (lf 860280998456541222) (lf 1990819) (lf 1990819))) (node (node (lf 12013723795) (lf 3293509) (lf 8707854071681992327180) (lf 12013723795)) (node (lf 26941189316623) (lf 8855364980474223640600) (lf 26941189316623) (lf 26941189316623)) (node (lf 100949364644900102929465414) (lf 927847084408291392) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1135039063399416036) (lf 909832140035276850) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 828750302635262088) (lf 3309941) (lf 7453313358275015016484) (lf 828750302635262088)) (node (lf 846777896962130068) (lf 85769960816668) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 121510330785989) (lf 129755190755423) (lf 121510330785989) (lf 121510330785989)) (node (lf 13724936103172250566740) (lf 1004423676470984774) (lf 13724936103172250566740) (lf 13724936103172250566740)))) (node (node (node (lf 872488965) (lf 2105591) (lf 7674593206973476683784) (lf 872488965)) (node (lf 12953329821) (lf 107214061633582) (lf 909830483788398640) (lf 12953329821)) (node (lf 12953559227) (lf 102262634922028) (lf 12953559227) (lf 12953559227)) (node (lf 53332555767837) (lf 122605479002132) (lf 53332555767837) (lf 53332555767837))) (node (node (lf 24740957888523) (lf 3227941) (lf 7674584201973245181964) (lf 24740957888523)) (node (lf 12416524453) (lf 837753097467297816) (lf 8707773037675025088580) (lf 12416524453)) (node (lf 5436399625) (lf 1080959575597514798) (lf 5436399625) (lf 5436399625)) (node (lf 15906676901) (lf 105014769352746) (lf 15906676901) (lf 15906676901))) (node (node (lf 117108257235091) (lf 3408207) (lf 7231925398996240449556) (lf 117108257235091)) (node (lf 26941189365801) (lf 756690502258327580) (lf 26941189365801) (lf 26941189365801)) (node (lf 5436465229) (lf 1080977167783411788) (lf 5436465229) (lf 5436465229)) (node (lf 16040943823) (lf 936853738202202168) (lf 16040943823) (lf 16040943823))) (node (node (lf 14698373275) (lf 3383707) (lf 9002902910864219226148) (lf 14698373275)) (node (lf 101717107957911) (lf 7084333443002902364200) (lf 101717107957911) (lf 101717107957911)) (node (lf 1761367) (lf 882780300131205128) (lf 1761367) (lf 1761367)) (node (lf 16577781975) (lf 1098989367538212938) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 13221601413) (lf 8658067569) (lf 936823494652854280) (lf 13221601413)) (node (lf 88255274378863047984037892) (lf 981890282822516800) (lf 1062970465587003440) (lf 88255274378863047984037892)) (node (lf 1564859) (lf 954876376337989676) (lf 1564859) (lf 1564859)) (node (lf 1135028616763703452) (lf 945837291984273428) (lf 1135028616763703452) (lf 1135028616763703452))) (node (node (lf 1171595) (lf 3457327) (lf 846753699786522636) (lf 1171595)) (node (lf 129205167055019) (lf 8043564126041450856472) (lf 129205167055019) (lf 129205167055019)) (node (lf 129206509461643) (lf 100063611813942) (lf 129206509461643) (lf 129206509461643)) (node (lf 16108011748) (lf 1062954526829281322) (lf 16108011748) (lf 16108011748))) (node (node (lf 1677910023) (lf 3277149) (lf 9002956945263654748180) (lf 1677910023)) (node (lf 63225878470707) (lf 783712105122873372) (lf 63225878470707) (lf 63225878470707)) (node (lf 102158438020455122562727954) (lf 8053850188) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 132507192107217) (lf 1004418178241675324) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 85837127663781805736230924) (lf 107212585041944) (lf 7231925408891845099558) (lf 85837127663781805736230924)) (node (lf 66524279136297) (lf 7600923341861002149928) (lf 66524279136297) (lf 66524279136297)) (node (lf 794711) (lf 1098983321566609416) (lf 794711) (lf 794711)) (node (lf 16846315739) (lf 1062972121699680338) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 11208417415) (lf 3293443) (lf 7305757404690416893960) (lf 11208417415)) (node (lf 88859811084653856798556166) (lf 119857706958938) (lf 8117477217419641045042) (lf 88859811084653856798556166)) (node (lf 565315) (lf 138546787581996) (lf 565315) (lf 565315)) (node (lf 876647) (lf 882795693293994020) (lf 876647) (lf 876647))) (node (node (lf 936836692953890952) (lf 3359035) (lf 7305757406889440149516) (lf 936836692953890952)) (node (lf 59926403964941) (lf 864774696439644184) (lf 59926403964941) (lf 59926403964941)) (node (lf 51132727140421) (lf 9298113878533520130106) (lf 51132727140421) (lf 51132727140421)) (node (lf 16846250187) (lf 115461539381296) (lf 16846250187) (lf 16846250187))) (node (node (lf 1677910037) (lf 3342691) (lf 8707628904894762926116) (lf 1677910037)) (node (lf 12685041829) (lf 9298023790048298139676) (lf 12685041829) (lf 12685041829)) (node (lf 5704933397) (lf 117655798022230) (lf 5704933397) (lf 5704933397)) (node (lf 16577896691) (lf 945863680263340100) (lf 16577896691) (lf 16577896691))) (node (node (lf 8117414155484147122316) (lf 783718705078321192) (lf 1062942977795948586) (lf 8117414155484147122316)) (node (lf 1531963) (lf 963862687287787560) (lf 1531963) (lf 1531963)) (node (lf 12691900407449786155032) (lf 828739303625916428) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 114852565098911132447113276) (lf 7231754255613330292744) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 1335429) (lf 9335178535360133824700) (lf 7231862342004387381256) (lf 1335429)) (node (lf 1826967) (lf 837765199141748782) (lf 8707800044979138199594) (lf 1826967)) (node (lf 68723839311931) (lf 864791188308672556) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332555817045) (lf 1062926485121916940) (lf 53332555817045) (lf 53332555817045))) (node (node (lf 5033517067) (lf 3375389) (lf 6051198665889813790732) (lf 5033517067)) (node (lf 31338833174537) (lf 756688303235072024) (lf 8707746011679214305340) (lf 31338833174537)) (node (lf 98531217821735768159698950) (lf 95663954690094) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7852630117) (lf 860290894061338662) (lf 7852630117) (lf 7852630117))) (node (node (lf 14161436819) (lf 3293511) (lf 6789140490831622602772) (lf 14161436819)) (node (lf 91277957943850287122169870) (lf 954846691940007960) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 131405666967755) (lf 963875881427320896) (lf 131405666967755) (lf 131405666967755)) (node (lf 138554371817700) (lf 990896933328093234) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 3959660571) (lf 3408249) (lf 7231970443788607258660) (lf 3959660571)) (node (lf 1098981675118133396) (lf 1134992876326813724) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 117112149942421) (lf 860268901815189512) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104664461525) (lf 936859785985917002) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 1409392645) (lf 2056439) (lf 6567806576947399835656) (lf 1409392645)) (node (lf 1335331) (lf 1135007172595253302) (lf 909834881834975280) (lf 1335331)) (node (lf 139100906021021) (lf 963875879145439276) (lf 139100906021021) (lf 139100906021021)) (node (lf 68725718556749) (lf 882810540257738772) (lf 68725718556749) (lf 68725718556749))) (node (node (lf 9887797121271134789642) (lf 3162407) (lf 7453232280287582666764) (lf 9887797121271134789642)) (node (lf 1400875) (lf 963853888912719896) (lf 8707854102468317904964) (lf 1400875)) (node (lf 565257) (lf 1135002771931463726) (lf 565257) (lf 565257)) (node (lf 6912794663) (lf 882810541734133802) (lf 6912794663) (lf 6912794663))) (node (node (lf 86321931657349) (lf 3227987) (lf 7231952420594004721684) (lf 86321931657349)) (node (lf 62125695688745) (lf 8855193845887406506012) (lf 62125695688745) (lf 62125695688745)) (node (lf 7583965263) (lf 1080980466318344268) (lf 7583965263) (lf 7583965263)) (node (lf 16040714415) (lf 990893079467360312) (lf 16040714415) (lf 16040714415))) (node (node (lf 33537051025429) (lf 3506559) (lf 9003074047650059616292) (lf 33537051025429)) (node (lf 100617327796375) (lf 783718700582027304) (lf 100617327796375) (lf 100617327796375)) (node (lf 103367511432038389123694614) (lf 1004411577682149384) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 70926621122617) (lf 990906280049344592) (lf 70926621122617) (lf 70926621122617)))) (node (node (node (lf 7231862348606289805445) (lf 8658034785) (lf 7305712368694143107080) (lf 7231862348606289805445)) (node (lf 15369314469) (lf 1135012670153392192) (lf 7231970451485188653106) (lf 15369314469)) (node (lf 35738222010417) (lf 981901273039798316) (lf 35738222010417) (lf 35738222010417)) (node (lf 794719) (lf 1062954525352886292) (lf 794719) (lf 794719))) (node (node (lf 11745222795) (lf 3326257) (lf 936825693676109836) (lf 11745222795)) (node (lf 1053937981793255562) (lf 9297942723055982067736) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1053962173196812426) (lf 100063611977782) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16108011688) (lf 105015977410608) (lf 16108011688) (lf 16108011688))) (node (node (lf 10268893331) (lf 3375457) (lf 6936723459416915230756) (lf 10268893331)) (node (lf 12550856883) (lf 9297978754052024352796) (lf 12550856883) (lf 12550856883)) (node (lf 118211795902611) (lf 138546787582028) (lf 118211795902611) (lf 118211795902611)) (node (lf 141303419347153) (lf 1062954528037240892) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 121506572230797) (lf 1134996726496591896) (lf 7305793449980110340134) (lf 121506572230797)) (node (lf 66524816023577) (lf 864783495485456424) (lf 66524816023577) (lf 66524816023577)) (node (lf 712729) (lf 666609717040283660) (lf 712729) (lf 712729)) (node (lf 16846119099) (lf 1062970465587028060) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1122313) (lf 3457287) (lf 7453367386077380771848) (lf 1122313)) (node (lf 127005338443943) (lf 10939727968) (lf 7231970454783723536440) (lf 127005338443943)) (node (lf 1614019) (lf 819750796135940142) (lf 1614019) (lf 1614019)) (node (lf 1892581) (lf 909817291058266148) (lf 1892581) (lf 1892581))) (node (node (lf 114359947853960) (lf 3277117) (lf 8707709956493916209164) (lf 114359947853960)) (node (lf 33538393350157) (lf 864774697781821464) (lf 33538393350157) (lf 33538393350157)) (node (lf 51132727140365) (lf 981886979791339578) (lf 51132727140365) (lf 51132727140365)) (node (lf 1941613) (lf 120952655151152) (lf 1941613) (lf 1941613))) (node (node (lf 3825410069) (lf 3309933) (lf 891802890870849572) (lf 3825410069)) (node (lf 16443138213) (lf 981870486714155036) (lf 16443138213) (lf 16443138213)) (node (lf 46734814781461) (lf 119854821277786) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880275) (lf 1004423676336767044) (lf 16577880275) (lf 16577880275))) (node (node (lf 221207) (lf 100066497314860) (lf 8707664936990316838954) (lf 221207)) (node (lf 67623924949035) (lf 1134999473396383784) (lf 67623924949035) (lf 67623924949035)) (node (lf 104576584825608357357961290) (lf 882810539720867852) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 139105067180253) (lf 6272559592575707807752) (lf 139105067180253) (lf 139105067180253))))) (node (node (node (node (lf 1597575) (lf 1056863) (lf 8117306057544056471560) (lf 1597575)) (node (lf 2214830105) (lf 954858789453594670) (lf 846777889042399280) (lf 2214830105)) (node (lf 35738221912093) (lf 1080963973643681836) (lf 35738221912093) (lf 35738221912093)) (node (lf 51133398294605) (lf 860277698713649172) (lf 51133398294605) (lf 51133398294605))) (node (node (lf 11476770955) (lf 3359007) (lf 8707529812508821061644) (lf 11476770955)) (node (lf 31339370061833) (lf 7084306412609045069848) (lf 8707800054874742849596) (lf 31339370061833)) (node (lf 963883583311200390) (lf 927837188803641390) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7852564517) (lf 891817740720455718) (lf 7852564517) (lf 7852564517))) (node (node (lf 46731190542357) (lf 3260747) (lf 6789167512429386874900) (lf 46731190542357)) (node (lf 131403384971431) (lf 981868289704280088) (lf 131403384971431) (lf 131403384971431)) (node (lf 131405532717255) (lf 1080969471202164800) (lf 131405532717255) (lf 131405532717255)) (node (lf 7584210991) (lf 1098983324385181746) (lf 7584210991) (lf 7584210991))) (node (node (lf 10537361555) (lf 3219847) (lf 8707709969688055742500) (lf 10537361555)) (node (lf 65424767508531) (lf 92364077367336) (lf 65424767508531) (lf 65424767508531)) (node (lf 134705007206549) (lf 860278797419986952) (lf 134705007206549) (lf 134705007206549)) (node (lf 2023543) (lf 945866978798223434) (lf 2023543) (lf 2023543)))) (node (node (node (lf 4630683653) (lf 2023663) (lf 7305676339897124077576) (lf 4630683653)) (node (lf 417827) (lf 954865386523361338) (lf 1098986069003108400) (lf 417827)) (node (lf 16980091037) (lf 105561169854508) (lf 16980091037) (lf 16980091037)) (node (lf 105180088500219139439820828) (lf 1004411578487455764) (lf 105180088500219139439820828) (lf 105180088500219139439820828))) (node (node (lf 10537246853) (lf 3195179) (lf 6936741460621285212172) (lf 10537246853)) (node (lf 32438613270539) (lf 1134990677302935576) (lf 8117504252211544850506) (lf 32438613270539)) (node (lf 58829040082955) (lf 864791189114060854) (lf 58829040082955) (lf 58829040082955)) (node (lf 1892519) (lf 909832139498405930) (lf 1892519) (lf 1892519))) (node (node (lf 117108257235077) (lf 3424599) (lf 8117396136133673811988) (lf 117108257235077)) (node (lf 62126769446957) (lf 85767007600668) (lf 62126769446957) (lf 62126769446957)) (node (lf 62128917192781) (lf 117654187327564) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129722499121) (lf 882808887433527356) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 33537050976269) (lf 107212584615960) (lf 801731996492890150) (lf 33537050976269)) (node (lf 9076653869361651925142) (lf 819747496258879528) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116066455) (lf 936823495659749384) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389615723) (lf 1062972121565462608) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 4765048839) (lf 8657838145) (lf 9002812823478508863496) (lf 4765048839)) (node (lf 30239321546759) (lf 131952334995532) (lf 7748515314347014651954) (lf 30239321546759)) (node (lf 96718788228421268288176160) (lf 117654187327532) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1827035) (lf 1099000914557960212) (lf 1827035) (lf 1827035))) (node (node (lf 9597722761) (lf 3277107) (lf 1098955282677366796) (lf 9597722761)) (node (lf 33538393350187) (lf 7822239225953552613400) (lf 33538393350187) (lf 33538393350187)) (node (lf 59928820162635) (lf 8855301948771138011194) (lf 59928820162635) (lf 59928820162635)) (node (lf 7315742763) (lf 122608700391472) (lf 7315742763) (lf 7315742763))) (node (node (lf 12282159251) (lf 3490145) (lf 9002758795676143108132) (lf 12282159251)) (node (lf 16308986035) (lf 837755300651417628) (lf 16308986035) (lf 16308986035)) (node (lf 8929206034056162730178) (lf 1080977167783559246) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 8255348851) (lf 1004411581708681284) (lf 8255348851) (lf 8255348851))) (node (node (lf 103914386137229) (lf 878297595318222876) (lf 8707755006783841157158) (lf 103914386137229)) (node (lf 12416639129) (lf 92367030419496) (lf 12416639129) (lf 12416639129)) (node (lf 6510256153) (lf 860278797688422412) (lf 6510256153) (lf 6510256153)) (node (lf 70926889492541) (lf 1099008064269221996) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 11342520455) (lf 3178765) (lf 7453376393276635529224) (lf 11342520455)) (node (lf 127005875364007) (lf 6198808653873847435288) (lf 7305793459875714990136) (lf 127005875364007)) (node (lf 1613893) (lf 7822257252446690033710) (lf 1613893) (lf 1613893)) (node (lf 1876131) (lf 945846088077295652) (lf 1876131) (lf 1876131))) (node (node (lf 5570224147) (lf 3440961) (lf 7674728317161321299980) (lf 5570224147)) (node (lf 59927477723173) (lf 927825091357147160) (lf 59927477723173) (lf 59927477723173)) (node (lf 59928551661581) (lf 954868679756578880) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792233005) (lf 134153237332016) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 101715094462601) (lf 3408241) (lf 7231925407792333471780) (lf 101715094462601)) (node (lf 16443220153) (lf 1134992876326453276) (lf 16443220153) (lf 16443220153)) (node (lf 6241820693) (lf 1135039055815114848) (lf 6241820693) (lf 6241820693)) (node (lf 16309182643) (lf 1098986074036666436) (lf 16309182643) (lf 16309182643))) (node (node (lf 86441664369572614215221262) (lf 10939367468) (lf 7231970447087142141994) (lf 86441664369572614215221262)) (node (lf 103916399583387) (lf 819750793317302316) (lf 103916399583387) (lf 103916399583387)) (node (lf 104576584825607806998102042) (lf 1004411577950584844) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 141304224719069) (lf 6936642379230459625480) (lf 141304224719069) (lf 141304224719069)))))))
set_option maxRecDepth 524288 in
private def p33918 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11f42b153f388a6034c98653f18482011c9ea867704b14fbe12086bf26ea004414353ed832e07229f5c1ad019e08729f4c6a30da92276483889ca7cf08c40c253e58f9a10229f1c6bf0da94f8639487270d252ef6228815b07752a6e9f08bbd153e0f2c54d4bbd87ae0f445de53e187b20f3c1ea8adaa7bb1afc36853998d664e6295ad14b0ade4ad25afc82f106e203a2b1c77f0ac50f4e1e993dc8d0b1a145b68b5f08262d122b1c1170ac54f7e57d8aed08262af2679cd17082a33ca9e7c47b0de61a4a342d3cf187e1054617401f8d0a007c143440b889e102a664c6df011e19d4164896f118f23e446343d399920f4c1e48bc299932f5c1e68cc8a7bb2b9455383c715f54f6e0868564a7b34f449ea53d786ca00ac16681ab08194f560338286a7a7197c330855ea7a31b1c361884886a708fc1a953cf8832107c67053cd85f20c0c85153cb88fa04342b153c98f9a102a9a7c861269d11a64318468a78f11f42b1487b92aa21ea9e2c3c102b6058c04553c384861afc14153c1889a08cc21d8468881b113c20653bf889e1f3420653bd8de602ac16c432b88a60caa9ddc44d045e11929dcd3b9219242fc17190f6a1934b2416f90c8a77342ec86782ed21b94b6617b92d8a76f0c9c9dac7350e621a4a884c23d011e0b2a880d109276a4404272910ea76b44249da84e322054ed62749109a216442427d90fca76740e40ba911e9aab351c6aa861b1a994ec642787eaa75f05742e253ad89d6139c95b53ab80764e929d4c2010416061a9d3c23d012e0b2a9d2c6990909243e4aa890ea7470804105818ca74303f401e8579263a4e7e98b8124911f2554447539d87b21e2a9cdc911112323e4448539980aa0962955c6c925554e5e35186bf0f8d4e564318814a727268c4d2897ea723034c079538f887a4e36431846aa7171c7c37d8746a713214c22e5387846a11aa9a2c69700664d129c2c6970fc61c1a9c1c69b0dbe08f4047932b05924e0645e88aaa6ff1aa435191a8a6fb45d439f91a6a6f7236444444a588f2198c33084a4a6f305d42c28124a38b025c16448d9933a236207bc0f70df61bf46a840f798921be463440f181ee0814078515985360a548ac418fa2ea0a448e2418b8316080c0c75377822e159a1d3c449074d4dd63548258a6af11149ab53738d524dc60268258a6df0284269536d834a0684269536b8cc21c64015819f043923364d788cca6d3256444cc9a511314d9e0ae818c8f8f1f243e38692a5d308d406980f484b3090412c428584860a12960c0a109a94aae12192e8a20f49342729244a1ff441c95890ff2555441e88384e709ca4432883d2c109fe441a9b2c6ef09aa134401187cf0d2511b6226846ca6c71f2c3238814a6c306642fe50ff89da139487f45278cc60374293535f8142135a9aec6a30dce1c4a9adc65704524d5c33293599206257e4b0895ea6af08a4230535580964c1401553538f8a066c1fc5351889e1f549a7c72710911236029848c83e3034c11a80ec83df07bc10081f0a69b163407d8126a69708c40c65349915a21e64cf8878a68f1cb43ad534584720bfc1294251847222ac12853438f9a21229a0c1e501814cfe430880ea67b08e4128533b92e622ba99cc7e10a021c1a99bc80d0e294cd633e867709414cce3f0858b0f194cae11c803926554cc611c82e504a54cbe4858973932625ca996c7e30f194cae1808252a6531ecc0b383be9237246c4ce8908a64f246c4ce88aaa64b0094009848c830306040be821ca6471a7401f858d09094c863a9874d10914c7e2bc80fd024d4c7634f8252a6371ecc0b385c4a633049c98bc8b1111b25ec44653159236267443f5313809e1232988c72b0eb54c3e3748693004a0b62986c72d06554c2e3e5860ea6134c2417a82f31fe14c267f282fb20414c1e23d93068e131afc15483b100de0a1a382c7090cd21c12983c6f301561352982c109020e0872981c4770d5a1232293c7370a4d4c06229873706554bfe23b8515091a19e426a481988a60ca240bc817105a206297ec6630a4d245e4aa8916a5f720ac3a489ad135e25f246fc99d12350016002800311bd24a64c18928a5ef11dc97b48bd933a22f249cc4e92475244e0ae821c90db21b449c48df87e21d8c1aa48db90da237a435c86b122522e645c899f11b54be64cf88b8a3571a9435391aaa5ef1ac42d0848ea5eb11dc353848c864b114c192492188ee1232438c87112414bce45c899f117d446688c918b06fa465a978c6a90d4e42a245bc99d116d4bbe46e88c19326230238cc16102ca00aa38ac7190cf21c520afc16302be00aa0abc15902ae00aa235c44d08d54bb63e581a50c1d4bae351875aa5d301cc14352e791de26bc4d0445f888a117a972c07f010a00aa971d2e121760c048f752e185ea0bcc16e90c8a5bf428c8bd82ef22c14b76121831d05a542d68db917d05f642d296dc30105ea437a96cc2fb05c2481a6a0cb091a9e174c6a052d78342069426b528da5ae4a3427f9280a5af13b42739284a5ab081410681ec849f08e4127436384861a0c1b18288a5a720d441681a308154b4629e85410a6e34b2967c83510664b36035806f04394b2e027848e9fc74b2c7f1802f0066425a7f1d2cb1fe600e47f152cb806200dc01e8fe4a5930c0c17c82ed21754b1e17682f905fe4582962c22908b9) (ReplayFast.packedGroup 6 0x511630986110aa6194aa21c089288308c4076543f82b60efaa1ed0af218a0b7486b543b8e3e0ce4a0c89870e8d50e644c88a0a86f1fb444ec89d135550d60cd87c507f550ce0ad83c0a863019c142542f90a218c437f938ba7161992a16c6bf050950ae3568488a8531cac06a92eb274a14a2a13c1a50c21509636484a2a84708340775421833218a43e085fca83f20242d6541d86024caca0dd33b0e0d4b16115813b03d107e63e192c50e3e0ae44be88cd11de07e418b474b835e1f5c30847458e9620743a254198442505e42e845ea82b19842a992eca827034c40c541190be117a9d6c0d32759503e42f845f26b34d64332540d82b60622a05c19703954fae02193d9814203029ebd3690cc94f3644d81ca930f24144c341f983f20fea9e2c665276f257c4c253ad8e5a20629d5c73710314e9635e86d4a7431a9c244539790da24329c9d3930fd94e2e3f6806592f62562031c06300ca08729c4c86f113d4e0e35186d0a6f308cc236536583fe25a29b0c72b0a514d6e8ba869d22f94d3e4c08746a69b1cb4193496391ea258a99cc97b0fe14cce12393d68647114c1914cc9847a3322194c24306514cc622893c4a63b114c9db52b584864f628acd1452569432617b90c8831f45640c7530f80624de2962c84f27154716122930e95371a5c99949b98d3e4cb24dbc697267126d6222935a9367197c9f549b189da4eb24d7c4ff27551f263e4934e935b0bfc9e643d395360f4a4d2c243272d268e2229388933f08e49d0499d88de4e924ccc3012705264e37091c4931b21943ad49838cb24d824b0c03d2639255634f9330928f11ec9b244c9807e4d321a8c23f06a1092e11c824a88c31114230431788960c5a163c23d058d0b2e11e82ca859308f4164447388e61322332c6570cc90ea622483a884e308ec138426d847609b2137c23b04dd0c662258318898b11cc26243ab88920eaa18dc44b06350c562258314849b08e412642c5847a0b12129c23904a50d5611f8354920f1114962445d888a117222dc44508b511662228458890b11bc242454d88ea153224bc471092d152623a85488aa311d42a8454b88ea152a2fcc6590bf117f632c85fc8a23197428845f78cb217da43ec90710f92416483890491eb241c47a48ed920e23b20ffc96103fd226e4b0889a92572584495493192c224c247cc961128d003e47c800e91af23e446b48b591f222d2443c8f9110d238e47c88e290df2554437495192aa25424a0c955128122164aa88849277255449d409993060262439c98310e526064c18980919f260c46748cb9306232a49fc999127d25ee4d289a2928b26944a24927934a249a478c9a511e123264d288c892cb26bc4b24875935e21d24a1c9af128524b64d7892c91df26bc47748e5935e23920cec97b033925be4bd898c929f25ec4a748f792f623da4a6c993129924764c9891c91ab264c46a488193262202469c99f11a522964ce88a490d326744344933933a24ca415c9b5105525b64dc882a92d726c44154969936e20aa4b3c9b3105525964d6882a8ceb25ac33a48a992d219d2453c9670ce922964b28674914725bc33a489f92da19d20ffc8a703fd225645281fe90fb22a40ff4877914607fa43ac89f03fd067644a819c813321f404c406190ea0182439c87700c1003e439800e90df21bc007486990d2003a9fcc0530b3a123a1fcc44707f10fee22383fa8bff19642ff45fb8cb217ea2dbc65b0b6d143e32e850e8a27197428944c388e6130a263c473098d130623984c08a9f11d42a753f18cbe4fe2151c2a327e14fbe15293eea7cb113c9f2530b8cbe4c2a234c44d08d14f5612193d4a59711dc96553af8cc24eba9e7c245279d4f2622793c8a7b711f49ed53c187ce4f029bfc6a726fd4d5e42f9356a74f1b849d35391846a4e429b6c47b26d94dbe23d936ea6ef1dfc9bb535f88f64d7a991c46f26454cae34d932aa66b01a499a5353888e4d4a960c47b2581123623b848ca62711dc989530d88a64c32976c64725d946ae35491aa864f114c193432d88a60cb2295c6630a550b4e12282d285af091416b42d5848a0b52305c65f0c15122e23b848a891f11dc247448988ee122226cc47b09b1134e23d84d289a311ec26845258cc61492291c6630a4514a63318528877b11441de43c188a20f021e1c4510785157e23e855e881f113c2074409889e1022203c44f080d0a1e12182868507090c141428984860a2216cc24505b14b7605192dc8acf11f42b3456188fa1582140c2430501128e23c84a28b9319842e445c78cc2171a2e2c6610b890eee22883ba877f11441df4365848e0d9216dc24505b5128623c84a0893b11e424e449f88f2127a26ac47b09a9135e23d84d68acb11f42b245c18cc217022e1c6610b85119e226846688cb113423246138cbe184a307c65f0c1d183632f860c8c23197c30852d788f64b5a9e9c6af26e14ef623e93d28d2309149de401f8d22007a9c7c22f271d4c6e330931aa65311449945409809e4bd2384c2430e114bde02992f6a80f03d4a02c06b0509500e06180ad01d90ca614082870d860ca2450c8a103fd22ee4cc88ba91cf26644735401846203d29ffc22f08d54ff6447898ea7f71c2c3868692a7f306b4985432390920c8c10e53f781b6035c01551458ada16142c09144a7eb1f2c32388128ac7)) (q (ReplayFast.packedGroup 6 0xf3c5588b9d05620612ab8c3891d5a1a7474c956d80aa4bd2ab3cddf1d2e559c1568e95040e083c226956d1c46079c0df8b3d2adf115c748556d80a2086410393752ad70ac4076556786060bacab444c9987e0f2461042ad8432081c1bd838306d20e0474b8ead1d26388cab38ddf09923a649cc82ad01d913260df876301f611bc2c684c91112223446c890d06aa26bc1f895699d5655947475567855e4dcaab2c44f08a6517aab1c5852ac31d8c07d939d06a6238446c888f131204941eb878aa73b0f2c1e49560879b1d8c07d83cd06a6238446c888f13124e7409243cd879a0f3cab0c12527fa1e2aaafce971d2a3ab441e883508a2113475588110fc6332c1e78d28a7f313fc9fc8e98aabb113c22986db0dba0b6c0558ea0aab70fc436f9108a943528474c4881910222baaacc09f05a5555e01e8125262f4c5c99e54a18d4e085410394a0aaab1af425155538eda04142a6555184a61e2caa7c96f1161553675583011bbd552e1f88e8eaa93012449055478ec61e2aaa2c29b1d21528624794a100a60612aa1c77327b555060a0818885031144229806705014d862a19360aa7f111c3e18964aa7b513c127553b848a090c19347798efa1de2a9cc7c30fd954de01e824aaa6b1ac498955338f221e5c9da55318dd21c3aa97c20b0c2551d60669474aa5b33742f38ce0aa574d2499e5529835e1f5c3075525819e034401541a18342067c0cac08300fa00aa058c0b1032a072aa8ec1970f860fe295fc619097a14c495f54eb8f5205541d45463884a0ae4a314329884a1074616401f846a113406994eb003e2064192883108d611b421c83e50651539e31d92c2a86f537c06052cf916a228a032c0650fe14b0e20e9436803f4b0c11a80d329d6027ca92951d259e007c11a80d329d6027ca92951d085e11941ed809f01820044a4dc6bf050d007e961823501a653ac04f95252a3a113405f8439277611ac1ed801f03464b3e16c867927b94b0ea75809f29cd007e00f8833105a4b3c10e828729364b0aa93c15f00560d641df5525865620c4235842f28a1548e1ae840aaa431c642e35355813e09149aa551fa0d205d48a0550daa1a03dc632551d846a0f94236846529d6027c43280d310620cac13b842f05b2546e33c86cea69f088c9a754eb81a608d40f894eb07ca11b4418951985560caaa8bc5ed163954561ca834b0755544e1e881510f4a0ea2a88d511219a0bd4852551186020bec8b8550fa1d60bcc8c9550d81ee35fc37f8d4ca9370914166949b0815542e2ec85e51ac15426a848b250baa2c62a84c5d70bda35baa83cc670bda2ae2a82c5e70bb62c5aa55c7c12955540e2f485e7152553ee2f494faaa03059c2e454ff8c362a52a7ec7c1271553ee2f385cf16354b0e34082d8a55b44044d892ad09fe4b0a08ac5eb1a81044608a8111043953e637e86f918dd2e2e31886330c322e2aa7bcabf0df22aeaa78d4f10dfa2caaa7ad4f50c6218d454554f5961618cc54a54f38a561512a75d4eb10ca04faa78c6ff0df62c1aa75c23501a607c4a75846b08da10bc1f383db29e20cac03393d50d020b64009808aa9e3034c18f945129df004c00c808aa9db1bec37c8c4aa9d7206419288310e6a11b41f283db27a953a6418846ca9cf034c11a886529224c34236842f05b21a0433c94e0a9cb10ec9c6432987b60ca4a71c01100320302a70c2a90da9537e22781a3043953760d1840ca9b720b43e887d525d61a4aa6cc13b030d535e42d86fb0f82186c3f6549f85ae1cbca4f54d585ce3992a69d173219e0b9c8f2543588260ae4a1a54118572104c3e2819b28220fec47888fca9a3027ca67c6e905ad533616b80a3013e03caa57c22928214d3e0cb87c50c3a1b661fd94af03951b5e31d86f9109e088c29f9465269e4e2a09fc6d70cee1b62097c12f027e00aaa65c5530b8952ee39b94baa9931bc416c54c7844614fca3254c58f821fb2a61d4c3171e18ec6a754c38c6a18c45be54c182ce171aa5fc3a711db23b44b6538b90a24e2aa5ec8370c1d52ee06e832aa97306a410e54b7905a20c4a5ac6112967083497e54b1913a072aa57c89b11e550de0cb87c3286e072a9a7c95d10464d3aa56c44711de21d41fc814d06960efaa55c1990bf552a61068610a94f154c98d53ab81ba4eaaa39c44f28e55296031802aa947083407a54a18092122aa4fc6f325f9527644c81caa81f08a4a07549b821e00aa883d107247152668b682ff242d525e4a28958a92b117c0e5889b1205260e3e28982a9271aa436a549190ca4e1aa47c19f03424b92a46c0bf26d551860cb9460a917067c0d0802aa913069c10e548782ba171aa30c41d28c14e3611a938ca90b25144974133833e04cc0f554838e0e52064438978a8ff436c86884e321a951f615c91e4a8f7139c91e54798f562122a3bc4bd28eb1c9428854738fa2102c3bcc779109151c6117886508d551bea3784fd09d648daa37d23b09ce491aa36c22b031951ae4558252a8d3065c20a81caa8cf108c429845ea8cb18d44288664a8c7065ca30c7c307f5517e37482d4a8bb0bcc86249138cc2244aa2dc85328b3117c3f6813792f623f2095c137025600aaa2bc2b907f55156027848aa8a702240c55451864a0cac39882d8a89f22d4488544d811208c4a21944b84260612a24c7c5097a17f2a23c7d70c25) (ReplayFast.packedGroup 6 0x2034748c1e5088129361568e61007a0e7c11c8a4d1d5a1a7caa28e9112c155165268ead079a0ab4730869f2af600f445988b1111e25bcaa64a4daaf60ab4730803d149a367c47588b3111e049c09281c302e655fa475cd9f055a398447595452a6d55fe74b837f1d2929361568e61007a0e7cabf8e990d42293445982531d234cf419d8e90949b0ab473086a12af600f4447890f024e12140e184fb1d2e3aac4048a4caaff1ac4aa4557782ee0492aa6c1270f1a1f6c526541b83ca113c226880b08814c0e2c28eac9a2f06cc688c7db0881336e358957696cf1144229844d14b331c41e88ac491d70ab44758e60873f0ab4730839f11d70fd4a0d442d82e6559a1fac2ad1cc2558cab2954c873f0e7cabd82ad1cc200f408d844d07ea19ac350869f0d363a647568eab085a23ac0938889126629646888b670f36336a688c207041e07a4671c04f2605336e753844d16ce2dbc2ca8ea516d2186c2a74a59889a166c61a48eb855a39841fa869f1d5a1a8474c8695073e23ac5268ea70b361222526c1b3089e11340e184411d2d23ae1568e610d363aac34f88eb1d5910b621683f491d7201c4048ea703863a5a216c569055a39843508e990d2a12221fac2ad1cc20e7c01e844d04a622cc45888f707ea3ab43528d1711d655fc526842d1d2e10fc59e4a4d8ad20ab4730803d04a622bc4b98a4d1d2e06fc6ef92cb0b063a62526c80910163aac753954b0c721c1a475c88f2af60ab4730803d0472361c227844308a2114c2268125024e087c52c8cdb1916330c526819702a23444475951294b3223c1568e61007a55ec0938125043e08e46c3844f08861144229844d0f3634a452c8ce31996324ca89819702a223ae47581ff019203144374d178fb6345cabfc3f51d5a15a4352839f0ade3a94aafc7730f39345e1fa8ead055a39841cf803d04a622cc487888f2af604940938d172abd55f674b837f02ee3a5268bc21510861134abe85910b8a17b42eb8d16aafb113461a55778b364b2aaafc39f055a398401e8ea7038218ec6ef84852aed0fd61e682ad1cc20e7c01e8253116225bc459888f07ea1614aaf43cd8ec60f34749555f873e55ec228844d2abe32faabdc0fd01f63a949fc8e92aabf1e2c1568e61007a0494abd83d11d290fd61568e61073e00f412988b3111e0fd4aaf8e9301f61614abdc2ad1cc200f4228844d024a05ac1f682b32aeb05d46cf555f855a39841cf803d04a622c44b788ab12660f349fc8ea50af2267c07e94a18f161ede2ec854c87eb1e0c1568e61073e00f412988b112de046c74a8395079a4fe47528579133e1e340b987db1b3e1edc1fa8ddea7f3113c22892cf822e1dfc1b247b78f6e3aac35195491d3213cc2738ea31d421d544fec6e70e1d1ede27f8e990f0f1a9caa443f5855a39841cf803d07ea094c74a88b112de1e0c08d8395079a55721fac5690b1a515474c43cd889e11443ae876106ca045c752439f9c461e1c75582ad1cc20f341c58ead0d3e0fd41cf8ddf06024fe21fac38b1d5a113c22687db0fc211040f18ea6873f388c3c38eab2a960f341b88e9307163ab43b182ad1cc20df474a84111b0e20f4227883508861144229844d015a077cab184411d1e203c1748615180627f46128c17167a0fdc1fa839f039a225c61f869f04721edc1e78965049a1c8c9674787855a39843c3956528373a3c16e8e908f0f1e1c2268c3e8f0f0f341c58ead06fa1ee474a43cd855a398422784511d2e55a41e68e9306d60de40858e951d5a0d9434f875d0f0e506ca508253116225bcaaec7b90f1552861568e61005a01049818e98a837113c228810b06ca1dfc75283790ada3ab23c3c3cd1d26113c228810b06ca1dfc752875d055a39841bc8ead0d3e0dac74a8e97107a20d42268eab10221f8c665941b116225bc3c3878d07a215a42ba94a115f9506e1568e611d5a1a7c74b95692abe09329fcd54b055a398499593f92835552e36f955d1d1d0f36aa58eab1d2e55a441e8835089a0f341c28ead10221f8c620555b92e61c021e6ce91055a3984aa58eab0d363a5cab48e950532093445588bd079a552c7558e972ad20ab4730844f089a377c01c955b184a55d4747554baa963a5aabcc8810169552eab4844f089a3094ab2954aaad30ab473082ff05ca55a2abac2ad1cc21a6c995955d116622bc442897327f202ec20e8706a7f3140427f8ea71d321a9c9fc55719a4a0f44663556b8a8603d21e6c44f089a3094ab1954a855b113c22683cd009a558c74793751d220ac4156956b1c460dd41c38e931d2e0fc416f8c24855b0f3402693750562367c74882ad1d2a115c74b836f070e0e24aba8e931c463ab401895712ac155dea048e98aadf55bc74b5567889e114c2269566aad7046c1e695631d1e0ab474a8215089e081c229844d1b3e06140b9956795ce2b1415c8ab0aac7113c2299558879b558c6ef9567070e388c01b83891d5a0dbc74982ad1d2a0854103844d2aea55ac9cc93751d32011c34e8d9f030a0f340b98a9eaad70864103956aaac7558c6ef9567070e388c01b83891d5a0dbc74982ad1d2a55d4ab086971d56559474782e11d2155d61c48ead070e1614711557380aa1acc2475563aace55cc6ef83871c4600dc1c48ead06de3a4c1568e952ae2558aab9c387055a3a5410a820708a2113461f8c1707a2))) (q (q (ReplayFast.packedGroup 6 0x5ac0448125027e03e497583650d061b5244bc0e7008616343c183c527f2091c2278451089a0f4c03f83991f8a225c09280f901fa0d947d8868d09b600ac0508f9c912f16340b888969f8b16349fc844f08a24c7c0938fb101f213c427783651f963f14344867b1a23203438b48978822113c22681b30ebe34443c7475f8f064fe41a5844f08a211341e883d71972330c0cb85ab0c2a072c44b88ef07f254743af878c97d30ab4020828f267a22cc44793f91c1603f42bb957697cf3d9c020834527f2569c5f38e0b1baa37b45f4836d1c352f9e02093f92b522f9cad595ad17d212dc6e055ad86da12dc6e755ab896e36a25f3d5a901ce2f9c2598f2e97cf4fe41b6821510860acc2e285a917cd2fa6ad1933c97cf160c5f385cf17d156a625b8d9701ce12cc72355878d46561aad3c2ad051a38ac156828d1bca0ab414695a71dfe0db476a55a7855a0a3402093f92b4e094cad18eeeab4f0ab414695631d5e3b5417283671dad3d9e1a293f9055a37dc7b68e37007a3d9cad1933d2b4b0a3476d55a38ec215e407e88ab116622c4499888f12de153409285d90f153d9e01e82ad1efe0db41b98f231e7a0a3c99e88b3115e21ec46a959f1b5a039c76d8f6708ae568c1788f792b3a565c75b55a385fe1cfc1a4559f80b605cc03d555d8af24cb63b0932c868b55bc344836b06e20d146fb8f231e7a3ab475b82e52ab956761868457068555767568eb71e7a0ab4229844d1db63f46186845718050d161b582ad00820d144c888b5267a3506146828f1da90d161b5956f0eba0de49fc83451c16386c6f685752ab90d161b8836b2ade19ec344868302160de49fc834b048e56747e8959f1d5a0d146a087b91d6535066a087b91e4156861e583d715813506020868d0cf61a0c156823b12aa0b9445588bd1a820c345b389931e561b5405092e49a831ee476a4b67855a114c2268457061a2d9c0a08c8a868b01041568d411eb23b4414782e5267a22bc46a86cf0e763bfc22b830d06893ab622784531d59567e9fc83791fa255bc3ae878b00ee12cc7e04fd18b0215ac7e8559d86d655bc33d8683055a096c12482b50da93f066e780e71f81566e75b9599861a3b6aacbc44f08a61ba475655958602093a4dbc6df136d564e0108364849b093499dd33b0e05564617a82e91d5d377e6ef88aaa8230cc4a084e019bc239847004ddf91be13126d9c3c917fd350679d83791e050ab61568d411b66377a7adc1df0181377e228845327860aac6ef8f5b096236b2ac7c0fd089e11449fc83650eea3f42733c0fb01fa399c9fc8e7cab1b05e403d558b8d4656263aa87129b67114422993c30556377c25b84a91b65561e3aa86ceab030f441eb8c16aaff1a0438b557d889e114422988eb85aa23ac169557b8d021c3aabac6810e2555be227845102160d92ab4c6e72581552e35588070f394c0e4b7878a9d5b027c16d4eab811e02d2730c44f08a61bcc05582da9a831a9c7304b019156093208acd411a7e04545804ea795de2b741e58b089d4b2c2474fce9f199d094643482509a8316bc6a085d10bb22c12751c68109a93a862f98b769d3f0f2474cc3d11a0d39861568e6112413a5e34f933c9d2b197406681fe9cc3114422980110d7e0a22711c1750249377e22884531b3f1b24039828891d71a0400c828887eb1b9c9af42ad855a3a644758e23079b1a9c246439f8d5a1232156c3f51d4e0ab42718ea109fa377c27d8eab0dce13bc75192c10a2a3a7c07384ab1b3d0ab61fa8ea711d6388c1cf82ad0b0e3a92156c2ad1cc2010435088eb1c460e7c2428911121a22d44b7933d04a655a474b837d07163a5475683d5079a1e2a1fac3f51d464c0c2598e98a60723ac2458e2287eb23ac711848b1d320fd42548e9e87eb23ac711848b1d320fd403484b71b3d0fd64758e2309163a641cf83f50b023a967568385071655bc74a43f58d7a128428a8ea111d6388c1fa82ad1cc2122c74c80410d42094c459890f090a139c25b95811bbd3a4e28a93068917014c2ce848a99df014c24548eb91d633bc9814e8f8c024d7a6c3c069094533be47585690b063a64526c6b1091123aeabd82ad1cc200f45268ea711d622ac45988b111b2223c4b78127024a3a3caba8ead2afa55fcabd8a4d1d4e23ac45588d9116225bc1568e61007a22cc4478127024a3a3caba8ead19de3aacaa588af12e60fd41cf8d87089e110c229841508461c0442e95871d2a0db474983510eda1dac3b381511d4a0ea42c888e718fe1c7c4b35587aaf6293475388eb055a398401e95859166560e4479576aaff55ec5268ea711d622ac46c88b112de0ab4730803d1166223c09381251d1e55d47568cef1d56552c457897307ea0e7cabf8e97082a06fc21183551bbe1c1c7498cdb06da3a6474a84f102e63a8cac0c0e71b3d55fe1cf837f06e63a5474983c906a555d61cf8221079a1e343c5842310a60f5c74b845d1d2a23fc1b388e71d26544c1a94cef855a398401e957b149a3a9c47588b3111e049409388ab11b20e7c227880702ee3a541bf836d1d2e3a4c20a842306aa33bc3b685911d4955363ae83549d1f0ab4730803d2af6293475388eb1166223c09286950d423a64aa4957491d70fd41568e61007a094c34a86a11d32552447543f5855a3984227844d2ad20fd474b8e8f05d20b9c7558ddf2a8b) (ReplayFast.packedGroup 6 0x22bc4b988ab11b222f404c8583058a0b94ab18e24858b0b147128e612b2e3ab47208e570db619e434484e50e0e1f6c3ce42c587e2109c16382c50ce6002c1aa442792ee0ab20dbc6ab033b1b9c38b410187e223dc213822510a6118448188fb03fe259408080950f820672090c44f089a04842118bc507d22b9a062c2ad267a094c14682e5018902663508041055a262c6768099267a0a34062d5631d5d026607d846f055a08ec221845108a6113445588b3111e243c0938125090a06ec0db8b67082a330c64583a1069e099c13288a510d21b6c25f80c51d5a02646c4889496cf113c5b34ced81f61a84020844f05ca0fc412988b3111e04945b3c5ed19d9262e156844f08a6558c71283f118fe25de1868e2a91af094c272866d9166243c24245ab920a266a2bbce6d1bb612cc25b8e7901ce36721b4c35511c6228a15dc26d0ce20d4a0b8c79b088100a60b882bb1bb600a4745836d06e639a473595631cc61d7c732402982e20aec6ed80292ac6398a014c17127f20aec73e87610cda376c736857506d255bc70f844f08a20d9400a80f9004200fc014824711ae16ac74483f50be2153c49e88910aed16ae0b893f9057639f43b0866d1bb639b42ba83692ade387c227845106ca005407c80210b561e343ed844d2aba2a6c6e048d79cfa15d43b085ab0f160adc23782ad047620f44238e750dc225dc486867511ae4c8c35a86f509b6561c73c4977807e223443687b78f6e049246bc46f055a08ec486867526461ad427286930d463a222d5c03f0aea263c4478577824e06cc0604369a7f239f42ba87610d1219ec7568e630aee3a242d589770f1a2624499854f0be24d7c73a80970dc217cc1b48e830e2e203446b8e6a92ef1a2433d87db0e2d16ae9fc8e671c3e0dac1b88e691cd61a247568e631cfa15d43b088d70b561e2c5b38e6491af0b7c73245ab9322235c7568e63055a3994149959c86d322f47568e6306d20ab22bbc6891d5a398c9fc8e7d0aea1d8415686df0aee002c7338e1f06e239ac3f182ed0f1a262445e836986d20b222bbc6891d5a398c36f867b0d064fe473e85750ec215dc70f83711cd61f8c176878d12ee262c49d89730a9e16ac9c245778d124fe473e85750ec215dc4c7878d0fb639322bbc7610aed3936227844d0fc61f846e0ce6b1d223a0a4bbc9770eeb1c0439d86ce8aef15dc49d890f0a9e4c8c2d5c5f109ca4d7c73a4369861a399215dc2bb06ea19b49fc82ad04760dbc1b485ab0eea3c8c7198f311bda3c84237858d0ec203f4ab1955d1d6626244c786df12662294487854d0d6a1adc99185af1e5213c4272849d1e5e145479547758b560dbc15d837706ea19b49fc8dc11bee3cf4ab187751d6d37066e08dd51c6a558c712875f1c55370641a86f7107a20446e08e7301fa163401f8e4d1be139ce22695631ce63ad475787e308ae0be46204e7381fa1d842c6803f055a114c2268e731dae0b8c1868ebf273a300a75fc45108a62ffa739c0fd0b1a00fc726d55d2b06263a6e0ce0b1e9a558c777875f1d8d16ae1b4836f06ee386c7ac8f3b2ac616ac76842bb86ee05c415d8e4c8b571d7c77f42bb9b820aec70a83691e720dbc7ab95631d9e1d7c77d42bb8cda0aec2d583691bd9368645b826e8b570dbc6f895651bc21d7c6f242bbaaca4fe49e9837506de0da415d8e251d8e3acc01f858d01fa16ac0928173056236822d5c0fd0ec21634444888d111e24cc486898f0a9e4c8c3c685f10fb60fd438a8ebf0eaa136c76142bb8f060ab42278453089a0aec7198f210b1a3b5416f830d1812300c60085ab082e1054609864916750aee9e982bb1c6a3d3401f858d0ec203f476b8e35055a0854103845108a60c3415881851b5605ccab3939d15810aee9e9846f0ebe38ac777803f0b1a1d8407e82b11c560ab411d8215040e114422981851b46016c0b981252ace22249ce8869155a0aec5604dc19ef2559475b836f06d23cf479187759db61d7e1568453089a3702336c171055a114c226866d0d3a1a5c7368f7906de0da4ab28edb1e7a3c8c6e08eb68cdb05c49fc844f08a21d7c34c8e4d0eea0d941bb837901f239f43368e1e9c9b0ab4229844d1d163f7c1b783692aca3d6479d8eff1da2370616f8fd08cdb15dc01f86990cd619b4156823b089e11443ba836d06ca006c1bb8ddb1d1239a4acb8e632aee2224499854d0a9e16bc2f883f51cea025c434805f2aaa39ca3afce6d06ee3dfa0b8d3f9055a05c4350869f0d3637dc7b68f7f1ef20db41b983792b2e3c8c79e8e371d6e0a3c01e875f05ca54dc459888f1a8315bcabb4cb9851a37925f4c5d70a992f9e020933d1a820ab21a2c485265e1c0a0b8cf6700820d1412493f9055a113c2268be7051e05c47268dd517d239742ba8761267a22cc4588e2b121e25bc242878d0fb632e422082ad107a083c22981e52ac6183c7288e250c4a0c3416e8c0a99730f141cc4be9a7f23934156828f00820dcc99e8e35116622bc48788d50ad6121471582f12b3a389473095971c82139472b4171855a2f9c1478f6700820d14124933d116622c4447887b121e25bcacf8be902e2160c3af82ad0082225e147958526791d7e07c958e82e34fe42278451089a163499188971b8203f43b0931f024a1e2c3c6817107a20f5c3af841d1971225e073858d089e211c41a8451112e)) (q (ReplayFast.packedGroup 6 0x2642bb802901260e543508041012a1a84020856904da22cc487848502da506c728826109c606dc720416d808209b4459888f089e11340b68f03057606cc0b842bb8ad205dc094426d8d422f9a0b6c0fb008215a415688b3111e0494136839d02d909b625b84b31b52039c797416d88a217b42f48cd6812b15a41568de91baa37b407d8896812715dc04c85690052024c6f48dd50cda1d8c07d82ad19720b0a049c57704a20264014809306fe16b4227844d2a89024eab186a1008211bc2b482ad04760854421837f012638c47128e571cba0ba436f876304a622ac45988a5121e1ad435b84851c7a13c42728e471c82028428a84d329961272049c37f2ac61044350804108de15a4156823b088609b407d82bb1da236447ef82e904a622ac459888f121e049c0928485043e13ec2788fc100b605b44348093012a50e405842bb8d42010415d82bf097e094a15fd5630ece3b3a15dd5630d42010425f959104a509b635080410ad20ab411d8eb11e3a3c7c17489612b4622cc78a890f090a13ec27884e51e2e3c44787860126de14542548f0c84c3394427d8e5684a302642b4857700520ab47838df71c6e09441ce8f2304c203ec156837f1efe1d8cad282c284c33c1c1568e3704a203ec01e8f3d04c20314334866b0d363de4acb8eb705ca0fc4a9b835504ba237446082c684c33cf47838e3701f600f42b488ab116624cc4478127024a070c7b9839701f615a42c88f6d0eda2fa2128c2ad2b4a00f407d82ad057e09b204cc57701320944130426d857622ac99e866b0cce0d4c45c826c857722dc46c82ba857f558cacd42619bee558c75b80291e0e38dc07d87dd0eea09843ef889506fe3dfc34f84531442113c63f803d055a302416182c1057e097a44ad5631d6e566415642c3807a1a7c161933c8fbf558c75b82ad08a2114cacc8c748eeb558c75b8e37055a0854103845108a616143ba47ddaac63adc71b82ad042a081c22884530ec61dd67bf837f1e46062476d839d02ee0c3456042619c6e0ab410a820708a23c8c0c4839d0ee9094604c857700520ab410a820708a209446f48dd504c237b41ce81890b061dd60bb8ade84c3160c130866d86fe386a130c0291bd203ec3508041055a1d8c1618cb92679097e11d825f04c24e22128c2510af609442c18e512836160472e426584425252128d56304a23894ab18eb101f61a8402082ad04ca3acc1bf8ed10ec60b0c99e828d1d5d0b0e227844d116622c4447896f024e345c3c64265855a1144229844d073a31d46618c1b06623aba128c25104ca0b0c25b8da685873b4c1568453051a0c345da82b307290946161866d04ca094416e8efe8cdb03ec350804108de0ab411d844f08a61d8c25f8961267a1dd412f826104ba31fc15f82c1271112fe3b180fb116622c4447896f024a109e2f6878a8587094416e8e2a84a31dd4156844f08a630a4604834d05860942132c42704ca38c41568775073a0dfc71942658d420104156844f089a12fc33680fb0eea0e741bf8f39101211040d981e5024e3cd444684e3121a1212128c6a1008211bc11d825d04ca09423bac44f08a2114c65d8c750572306a3b5cdc501ce3eda336c6a100820ab4227844d1e3a2024220837f03ca3c0c78b828f09c619b499e44bf8d42010417488d68853121448888b504a5109e21386a100823c3c72080fb08523ea417482531166223c487837f024a1214795817309e236e40738f9688531a8402082ad089e1134404844106fe06cc2148f2a884f109c0db84bf1e391d9e16e8efa897f0ab422884531df60c3463a837f073a3ce2214c127051e4c5a0dbc809036d04060828100884f0ba4350804106fe094c459890f090a13ec21381e51016194a213c2ad08a2114c78b8f35073a31d41868ef482031db42a740998aee00a404c8f3d1c6a01043508f0501f6109c4598101071d109e156933d051a3b5a080c58308a21134447812502d605d41f682b31b5502662bb8029013237dc6f48dd500821a8407d812104a622ac45988b1115e22d446c888f121e23dc4b9838f072e109c1aa875d02023854355954b0f3a383c3ed81c30855040646c88bd1b0a040470084e50b061212213c0fb05b6160c09342db87e238046f080fb08de1144229844d0386107420a8e0f06a238544038ccb19260d3c16d435189ca1b7438342db855a08ec227845304ce099445188690db6023416d412185ca0bfc6f095651c2902662bb8029013204820ddd5631d6d048671b803d1e0e362c1c78397084e10a47bc869b05fe031445588b3116222bc45e88d9111e25cc0808eb71d5a19e4344879c820323dc1e280fb055a110c1f886df03760d541a882c705961f7c3ee8767074209741868313062202544b4812103fe087c0804429ab2e1aac75b82e507e23b6c07d82ad051a54dc45588d92a9a1e72213ce37055a113c103820f08a61f6c3cc84271ef2565c4038eb71ee607ac1f881c32b322d1a213c03d1b161a6c17f80c5115622c445788bd11b223dc4b981bb1d6e3ab436d86810ee906ee07d82ad08860fc436f82c705960d54214842b06a21c041898311012a1d9c3b5885d03760e849b24099872e026471882c5084e160c15684531da60c34604442780821a8406288b3121e3ac42c18e612b2e121478784e51e390b1617295631d61026602086a1018a) (q (ReplayFast.packedGroup 6 0x52820dac28b0d021a9c024801104c605dc0da839b0dd209a4848439ba06e0eb4812426996ce41420dad06720722d9c834416f80aa012434087610ad200b4808814f127a224456f816e829f15a402480550022053c2a640c9847208f481086e92019018608186890d02012402a802d002a00442a386970ed60184064823920364034808901509da0ff41b2931b029e296a064c6970db61d8423a81b5019222920dac02d0d2e1dac2b4804900aa22244558153202205be80a8367024a05dc809415386022582064c02d02061a043b08569009201540088475126615342d784a3019221a424a90190bae10aa064c091092641fa030c02d0d2e1dac36d87610ad211d411e82ef0192018445240c985de08f401686970ed6012402a88ab12c2404480a83670192404a030c08f047a22f488480610591040e36d87610ad2012402a8053005a004423a86e70de606d41a581031fe6408480680fd0d2e0bbc11e808f0ed605bc80a910905920d9c80980c900c22292064c0550092014c7f98569005a2224abb406188ea24cc434854f0a9a054c0648269092a4d4c4788060820706d41a5802d00a601242b486f30dce1b6c3b0847504721a7c1cd81b901fa040c45588b11b3236548038ff7117a22944b7830113722664884878d0f161c8c3e1884d0f4225ac47883f8836b012402981b50736041407e8ffa873715a434f8011005a01243b086e70de606e4458896f0f161e3442682390db611d445588a512661a042a7854d0cb216bc3e084a3073612fc2d8903e897f1e9c11c808f133221a4225872302a60324134849510e620aa1cdd0432106023c24a886883734cac12982e7208506d6008802d00a6015402485690de61b9c34086db0ec211d47f99021201a404407e869705de08f4047816f05920c2c0a7854d127a21b4471800f0cea0d4c134839b0512402a0a7c5af0b62053a0b7c6810db611d446288c1127621bc454854d0b5e12540a7c4a3203104060248055204612fc84a810111564caa080c933117a01240168053201203f402a9023274215a425f90950d3631d4839814f211608e46e68dd1002611d4614842b037206d40e0816f02ee41ac08084d70de641140478767133221a406481ff10fa23cc4a487691306153a080c5690be204041b3905e897f01240a7908b00aa408c11c8053201203f49d085690d4e00b400b801308ee11d42a386e709ae17c425f89330a9e19ac3ae8c750d2641cc5da9045011e1c1c43444bfa742004c024814f21161b9c26b80552046014c80480fd0d4e00b445588890dce373c6e98569024e06fc0e090732126203445c86050e1e092c14593210d764fa20a7c04900a6402407e805520464e842b486a7005a00442fa9095098e424c45c814f10fe222409381bf20e620345b388dd208a423c2708eaa829f024411c80fd08ea24cc4348707029e19ac25f414f88ea024407e823910d222f4263909312f222e46e68dd118ea094c83988b3101a2d9c4479045024e04948848993037206d40a780c903fe23cc46e8769211e13843b249798cd21b8463a904516ce41ca263c09101fa070427585f3024e222446f8933098e19cc2a747698ed21db41fc48dd8eaa1c3c44fc6812b0d12fe2a685af0b6212fa3b2c47511be24cc43484c50a9a1c1c28485b1094242122fac04900a6402407e805520464e842b486a7005a0c0434d88dd0bea1f72383c6bf0d7a40cc02f90848beb13b436e869b0602024411c8dcd1ba211d443f8887110a237c4bc88b30886131c3818707049e17cc2fa873b109e1c749d8828b0da6268435a89650eca227a63fc6bd094131d617e88dc9837306c0934c29a6324caa60dc54f126622225f4c49f20312f9e284850b094240625e2c4a320012ed63748b672a520b625c7c3fd05b12d9e406898a95bf06fc98f4a218f96182a44bc99f112e25824c5c6e90e2d25de21a82d891ef1ba438948b985ce22e4374904491bb06fc98c825291af1b9c26a48b985fa1c5c4069072915b4cac2158897915622c4499896f2941225637984d68fbf22d499547dd812213b405a47758c960694329444381221b74221476baaba06fc4c7888f263d1d9e36f82ef22110eb61d682868cdb048412744bf89464212221c4ed098910ae9cf932a85b724f4165c89102490b1e1808175133d0b163cc8810858702a4055840c857f1ecca8042bb8cf219dc28a84a100321352136c03900663fba130c03d07e203ec16588c3117a236c45583550cd6094a128c021018105b6146824e82434be445640c58c024f6a04cc7550e1d024e2bb8029013215a412880410d42024c1cb80c51bd237546f8812101f6094c45588b3115e22d446c888f12e6049c0e182db1c1e0d542c8876d1c15031606284b7096636ac0738f48818b010435080c51166223c0b695a90ad203ec09381250386098425b84b30ed5098610a88430b221714227844d0bda175c679416d8d4201042b48215108611347188f05058a031445988b1111e243c47b84850f3605b413081c3083a105478b8d290b2217142ea8d1884c338c42b48207041e049c09480fd02d63c542c881eb2a0605c62f68b8e82db3c147188569089e081c107816d024e10ac07e8f150b2207ac78b863116b505b62b48215089e210c22681c31e2e1644a968f150b8a108c07e8cf5012b175c092409384a2) (ReplayFast.packedGroup 6 0x1e941d34dc58d520ad26e0c09f013620626dcc5531b55019642d86f900ca531a6d5c1a50c1d366e11594d89b3320fc41c878127c1365e105820303d1365636084a09b23211c41f866102ca171c6c4c06d0439361613c83c09af708b4068821c9ad30ac49ba4d43855a0a441468da29397198c06a821c939327244e586929a83253449b4a6994d2174c53b4d19845208945924d139a2613ec272929a9a274a5427492929a231cbc3494cf590724bf24dac85f136933ce37d884f0e8d33b6054860709ad10a602084289367027c16c4195846226cc0ca8cdb8cbe52e224ac56f0b0a160c7c184951ee1330e0cc8cbb8446072a65cc22128d132961e583c91649324e3b18352970b198432f86330c3a34f25bac6610cbe2dd45c28619170d322e2d8955298531dcc2b3464f83ce193a5f4c6b125952f9e7558ebc978b4cf4459888f01fa35025dac5790f152d9e36d82d8964320641444b0faa9e4cf256fc03d02492a360f0864c94b7027c16b49b98be63cb24dbc6191af50da6082876d06d1267e2c884949307151472549798a8a3daa4b5c5451f3523c637482d891bb0e7474e44778b2611da439c2fb1c5d124e32f859b10e6124a460c067011522e61798ef8915b12542b58fc88c47197c311862f1a8922a671482e11c5d2296404898a9147201c3284897912e19846b185d31acd225e33085eb2a15124e66d82090422197c97b849290e7202c32548718cc2198c138482b8cee55fa40ec4e709091ede2e88d488f4f0bbc4db42cb859624423d0cd131ad20ce465244d98cbe198c05586f309b11dae21f88108ed314c429c8b068ecb2bfc29f8b0e8e47207433240cb818e032c43443f98cc2197c1fc4721808254f4242470789fa12122fad3fd0f19131e0a381ea84f709ec34940af815e131c58e86351641131e30e8629164d13163cd883b106610fc40944bf8cc2197c69e861b1a8504de09b87ea88ef198432f8476892b1dcc9de449383ce193223bc10d0ac10fe623e93768737197c33183458dce1342138c069093d09ae42887f084d31f5c0d7840c84c7214c3e0945883731b7434c8344836b51bca3f416fa13244a42739126829f01cca124101886a4f22057ca8d29fe2a3a04ac861268501561f183c0809303ec3b1812526f60d52006c2012845002e00681012742002c02a804900a63fcc07e87610ad2004c00880af2042025449d88710a9e15342f885af09ae406c22185b10a122fa204ac055009202bc810869700a63fcc07e87610ad200b44c7878b012a24f444885ed024902be02a804900a63fcc07e87610ad21a9c027802d002602bc80d84d70be2153c49e8891263e070480f86430e1e03fe3aa80f0815f015402480531fe603f43b08569005a131c80f80af202a2b7c4448933012902be3538d10812b15340a785b10d7a4062006c1012742003405780950d3e1d842b4802d1159025607f802d001a040434f93a10ad202bc63a800b0ec21a9c0248013012a1a7c459898f0f1a1f6c38b81b9171e41c204ac7610ad2223c49d809481ff00b400681010d3e4e842b480af00161d84353804900a6004c07f830105ce05bc3c58989131e24cc4478095812a15320b7c69f0ad231d43b085470b4e040c45988e1131e1e343ed816f0e2e0d540dc83ef05b105be829905d16ce40da081c88f12761eda07fc69f0ad208e43b088968193017c13740af801a040434f8761274215a40248053005a00440578253115624cc2a685af0b62555480040af85e63fe2006c1010d3e002c0248053005a004c08280fd1ff602bc006946a80c31afc1d6400d801604049d0801300a6012407e81051ff602bc6cd8d9701fe002434f82390ec215a4353802d002e11dc23a8253116225bc3c687db00c21f8c803870f0e9a1d4c3bc86930d6a003445240618ad21d8434f802d0026014c02480fd020a3fec0578253116225bc3c580610f723ff2030c053009203f408280611ff502be17e82e71ffe2e3c7fb400d8d3e15a4458896f0f1a1e2c3dc884d0f7e1ad445b8d951b321afc7fa8ff9051a0032030c3671ffd003613782710e421e94a5f400b82021d849d085690d4e012402a8053005a004423a86db0d02040c030800d001603f47f990030d3e02bc45588b111be22944b7878d0f161f6c3dc8ffd0daa0aa47fa86b7200212842848443098a401c27088dd200902be34f80ae80c34e8408081030ec215a4024805500a600b400880611fe6400c11c869f0122032445580ae81931a0436d847512662294434854d0b5e12545e240afa656094c80382e70dd23fda030d3a10202040c34086db0ec215a4353804900aa00b4008847500c208fc057901b0122053c263893d126e21b480f889111c6003c48e8adf024a0d4c80a81772026032434b9021101a237480e84e117ce1312064c6810db619d413594e1201502be08093a10ec215a4016869f115a040434f93a100c208fc3b08569112e012417382f320a20124374903480c315a40248055005a0184064816f0d3e31d40da88b5015e258483882e70dd240ea0dac16f0d3e0154024806101921b6c3b0856908ea24f44c888a30a9a1e2c24980110d0216bc251804921061ba481f82e70bb2267a057c02d02de1a7c2b480550092018406486db0ec211d444888b5263e04944b0933d03820b9c17980af001e06d433a896f10da))))) (q (q (q (ReplayFast.packedGroup 6 0x32c6294513a35246dc88d91872042457401f858d01f6016c0ba8125111621e403d40cb82ea408c80b90110b1a00fc254876301f61e2c28980cb131131b625984a91d0646ca612c3ff014e51425ecc3ff05b12eb62f38c0c8ac7027c192446d83ca16b2194c32906720d045cc4329973a0cdc601432386520c8610980ec858708d423640bb86f6015633e8679107220c419080bb00aa0be417186a91cfa46248b386a5013e204416b831f0646158c17c82e322ce19e473e809f05ae0c7c8ab829305850c8e17c873f17b246740738dc480ab20c419080bb08ce20e43548055187a0c8c22b86a51022399c8ca43239062119c61e883923121a9440891a118da31ac1eb87851576316c0a0839880ab20c405d84670cf220e402a86a50d4e20441918c410672115c609918b0e6e313427f84e5214a4b048c743238d4a1be43f18e6b2329015641880bb08ce20e441f91890d4a20441918bad18820ce46378c1307960f5c6118abf04e60152191c6a7232e1a948d091891062119c61283230df212dca76901507ae02245594c259062119c6124e6b88ae30c205dc6a501750ebe44287dc865319e433b88471d7e03b44e580d30e7102ee41c883110221aa473582f9065202ec63687e3075d02ee418938701752cbe25591ae817720e441888110d5239ac1948b2f0fc61a9c15982f90e7e310419c8c130176398e39b854481774df405bc4b72039000605d8001016d2cbe19483af8566408c25b91aa86530be44188f2918da0ca43f183af165e30f21d7cba90cfa19ec4238839108a108c19a8b43181e53740d1822d01a6398c10e840b22be0ebc087836b052a079c81180bf00c64cca794c831270e20c417c8c25175939ae3548e6a9d17004403894369d1301a463f4bd9867e1bec19e938717b139ae3539197027e0acc730c4b720292eb65d68341270e3102612c6f918620d045cf4bd18bd22a5a1dbc1a308150eb65d686f9173d0c8633e867910623ca435283ad08ce1aa48c9845706420edc16f8e7d22de027c16b831f0ac737141cc839102164b921dbd193236e0c8e3dc8c3e86433ca435283ad0d52464c22b91b71062119c41c88110cfa19e419182df1cfa45bc04f89b31cc60b5c8ae873706420a4c2b18bd48647464c8db84571062119c41c8811108a20fc61e8c41173a1f941cc8391053e0cdc14991b52042300c8ae828106ae0edc612841d167a076c0e98322875b0eb412b82b3174b40843538ba3896e46a25cdc0d306490eb641c883110223ca433e8679075a0b7c3548e7d236e45bc04f89b31cc60b5c8ae87370642158c745840306ba007c744833b108e21145ea82952042010c07294a48ac70b7c8b78e7d013e211c41c884510620cfc19e8e6127fe068c5e6930717b22f3c20591b1017e08b43f284bd043a46d45e887190c2619142b143ad907220c44088f290cfa211c42286a9236e0eb46368ba906522cbc61e83350846303c5a180d329ba08b40d18e63059a0874205915d021e0dac14a81e7204202fca524b2f88d608cc6328abb0bd631aa1d6c6a723523ca441c8831075a11541a08339165e2e6c7358bad1732103420587e50e6e46d45d0836b223616345d19307173e19148d884bd17490eb635391a91e5220c41d6915d270e3caa3a0c95d13021d02795cb9d066e0a5460190210e6e12a499a91ac875b20c49c38b9d096e0eb2794c6a9233d3c7e78e8d25066232d278ec33f0666324278acbf9067e2f5a5cdcb9d175a105c5cd4f11a1e213948764f0f81a63c3611680f49d8f3b1c8d284ed21513b1e27f84e521593b0e27390f69d7f080410680ec858719e441c88311d5a2ea45ee88111cfa0be417186b1232e459c27284f11366466c8ce88390a2e0b0c26a4ebd845a079a756cba917ba1bfc5fd4e958a2e4b02597cbad165e2e6c10081a308d639aa597c417083a2e749ff8b2e9d2301a42504e8b907220c42058201034611ac744833b1a4e10945b54e8997f610845ea4e839cf246b273ece7d05f20bdc8594e7da14e0bec8cf4e798a364cd2731c6790cee398a730c33f270e2f642128b32875b19e433b88312042019ca1883ad063e39848c3916f06524e1c1f88341184939d611680ec9ce703ec6494e6b975a2cbc2118b9c865331b46168329082e4ffc61e4e678fc631b2731c31f050a006416b4e6190721024205831f014e0b5a194cb43065231b272ece5d05f20b7c90b4e5da53e0b8c902436988ea0da2126c69b049910ae01c842a9caf20e4a6d4cc985de3322728c2972b3d31d601c8c74837313940dc4e4d8c3653f2723c85d287507e620d81f885030a0495a44298d4210a2661c61d1985390601c9594903b00f499e47078076207204ac44f0129054e11c81528d3300ec38343518d320d4271ec44b1d2938d606694769c5f066ca244de185de37826c2c86508d9058e0b18d84892b15a424a46238c72188a02ac15b00a909b6020826c9c531074a8e4e258442519a70fc22328c926be23789ae932708f44c9496184722582483c85f120d35a60238d689c371664aa14e1581aa4d82707c8632781382e32f92ec9c030f942204df1840208340794ded85e20b7490249f193e20cc419a89ec93e327c419789fa9bd3013c9ec4de1811e376e36f82c89bab180426b4dd3a8a20b4a6e7c7b32981373635c86bb109136e63228db8874f) (ReplayFast.packedGroup 6 0x377a745c30d01924bcc4c94b018d6e125a338c30d132509be33c8055027e02ec74a80e901c20aa435386a505161a54422830b0e6e2e6c2b189b31d1609bc647867120562c0483a46718082093c459890f0952421483f8581084f13944ce426f8cf204fc1548b9b1366158c39b830b01d2038435386a50516015434a88450066093c45588b3116222dc43d896f191e12dc25891d72552016c137807b0ce2178c2134f7f835e069c2b24e8b8cf20aa45cd89b3056e158c39b830b017603a407086a705161a544228e8b206241ec020824f115622dc0648c8f21053a2e33c8b9b1366158c39b80e901c21a9c4228fff191f3a2c63f40bb85520a2c33c867701761ce406a80f5280208d4237866d06723cc2336d0b3181902ee353869506161cdc2b18f7f191e02ec8409079205e010433680c8817700cc12788ab116e12dc05d4ddf808213946ef824ea16717a455550ad808200e488141218192048499e509382ce0f02580cb010191423e45a824ea117146c839c4ab220941ae020933c960322dc5804da19b4222aa833c4b72205417e01980391fe141763c28484a02f12d480b5031a0860c7c81850338e6e0c7c13a8d952065414eaad88aea08b264c45e8b00a0734ac425592ba81931adc064503789564a22819d20b242212ac8205025885e0b52811c2210846268a80fc54501e140764a288fca03720fca435019975e0ca45d4488180723aac440824ea02f1a9c9065011833252c4a62500b9ffe420c254907a9fff12dc25892a69987477466190309fa312dc94b4cc38956477a0f9d3d71985073e94780e720d107360e681f3039d3e5e01e824e858b20e441882c48e831d043324c6d88724ffa5e8c1970f863d625dccbd1174d036e31a8e1f26d2073a05dc0db0e7e41ec8ee80bb254d036e95291db20f202ee02e86b704dd020625080db0649015609f8bb90102015412b8c6d017612cc5d240bba0164dfa02ac13f177202ec04080550cf2095c03f80e701be039435286a705563f4452d8fa909663e5a7e8c67d0cf2211c4228b9b13664d547e2c3fd07293ec617191649e57069c9724bb9817602045dc8f2b10620b0a795c67701e23ec46e286a70d524c245978fff0956402c7954fb181e2398c5d74bb98176020433c8677027e371435386a917722cbc7d88a5b1fa13ec633b8b2f0d521a9c18f8fd097731aa435386791f622ee418f8fc5096a3e5a802c06f050d3f467e28f9709564012589c5d50bc22c4a78ac433018139e678a833b067a3492636ce7918d93ede7db8fd098db3ffc63684a920170bec97840bb81760acc09f50099a0a0cc464c4f979f2e46a2802d16b05c646b2800d0012351400e8d490b309ce46c2800c2fb21513ffe8558fdf85f646b2741c49100c53096021849088c7034c2318e8318492e968d982fb215d02ee04086790cee02ec3538ba50e723f7c5dcc6a70cf203c452d8fc51f522ee425a8f9785c645a25d2c055010202ec5d28f969feb34942f38d1e9f2f1a9c05bc0b7097212cc80b40b7816e469a647cc7f00223e5a5dcd37f204212d48d94baf97720cfc199833d175d2e963538677174a399c17d8b2f019603a47fa4bd5835e103a5dccc8f17aa0cc45dc4ff780e60a121d8c06f07612f8637d86fd17c13fd698484b725e13f7e28d8e669fa345bc17090b29f9746cc7d482fb136642ba2b1c0d70ac53f168108fc185c640327dbc2fb05c642827d8d1b31f520bec18f8a5b215d3ea68d982e322d93e762f49504991f0cec1978c8e81971cdc0654f978a8a03040784f7f81a61cdc7b9c22d0a8a03d2040c0811edb31ac2f38c649ecf056c9a54f598f4a05449b24f4d8e1208727a4c5d918bd3ce65558337152d364600884908197365424e801901b6032c6c84f2fa5e609ba612c847108a2e6c797808b02fe309410e4f2f908e211400c80cb00c53a0e41c884510620a0403383e1011533261868cc88197032c5cd43b187620a1a636cc6d26fd399e733901709524062733c4b1096e468a61bc17f0b8d2cbe28d80730941124604e81d50181032e1ff9450810320c406582c301961aa441f813f0d4a399c7418b2f0556144c7978737186e2ac40408c7f092130de1e58089155a0f040b385d5156d12465588c331e721244a438c369e731ee48d74f2f81122ac419c8aaa965f015435480cb027e399c741883f165e11bc7978f318bce30ea797c33907962aac5ff823102b650fc1b88184965f0ad4352873704ea31fc79787b923562cbc8114f2f957a08c40c5936702823184796c5cd18b93cae79591a89d071a9c8c9918b0e7e464474186a7231612dc8094e679cce3cb42f68c3f08de01fc1e487370bae308463f8dcf18c13cb615a85ed0e7911be2378c3e9e570ad481084ab096a46b48d9851b1e5301cc63f4e678d4e464c8c5873f2322399c741ce7909524632735cc3106723012733d19320260ad439f91910d4e462c33c86771cd61ce428d8e669cd71cdc13a8c7f1ccf12ac8c6473d987e0ce41e48c1104e63082289c089157911be19c8c108197032c1f2813e81970154354813f05160acc15483e9019608fe55e85e71571032e20883c506fa1a9c0659119096e3fca065c69508220f141bf837d06ce1a9c289873d0e7e05d46298339044a117448189310bda404411f901708de1c6c0654c538bda30fa065cc110e6e)) (q (ReplayFast.packedGroup 6 0x1cac39686790e9a1aa41a7832f154214d481b842f14fe0d3454e434f88222b2429a9037085e2a0c561834d9f9618d411187c305ea4e2a063c0c7153d0b06160832f210d0b06646833b176d097e21083d7134505ee643833b1761031e41882c3000e524483b872b0e3617a4063832f07ca04762258be317ea1974426903707b610bc59a8bc117a22f1a063c83105860f14a48872b0e5a1a5438d8cb1193a289c426865d206e0f6c1f2842f169631dc5db8c81043e065c22481510f4a1f0ca9f896712d225b444988e703fe23d4a8983a7018e518414a834f069a0b040bd811d04bd4226568833115ed2a7e83b80070e5a17a42f68d21066232c254cca9906760cbc5624a9995320cc454f446fa1120cec197846ea11317a45db908786622f4a5d0cba1210b0cec1978c9097432eec1988bd6973f2e7c5d08335180e14bc6025077991e41dc55e508394b60b5c05180eca1032eac61f8335182141fe6068335187541f63a88006a0ef323c1364c43988631442978c48988714ec621505f88462d025d0cc330a5e30c25cfcba10a5e2e7a3d4c25d0f861ea2621c53518854176a18940697a3033410f8bd0a08b0b748214351909a1e141a84fb7a5c23eda820c6370902141a81fc647284d40f61ab9328a073059c1e15037887251c2552cad3065e2a92817c3e726f13ce679c833d06662a62815c633205540b62b19450a0574f5c61e5019a032429416e90bca0330bcc1709164a02f20c439c48ed85c242a23d4c4490f5223b4a754cd987ae0f2466c4fff845a272a74ac64910253a2e0b085648a27144c57b4e6b8bd2330a6edc5e71891323e2f39506800f1a8c0034c5384160f0a61ec2230832502a607ce790bce2f4a483c6331aa51cf642f9359120d19c62f58ab0865340645d78329187a0cd4607446f8bd23232065cab115560ce455d40558922075c4094007819619fc09f867100aa001c17982dd05ea0acc2374671827e032c0448671000e20c4090873987ca0b0a090c12106660cfc562412195f20cc456940cb8cfe015400382dd05ea04fc39c873d07ca19fc02a813f000e0bd4338873905e61a5462980cb051642e47f8905f00b654ac03d40cb8cfe04fc02a80070ce21ce462986a717360bd4069873706160bc414586790cee21142b189b31bb639ac0748c8f01960482735d4011bbf2c8c2f38b289bb71ce433f8055027e001c3388c53173619e44d985630d4e0bd4069873705e20a2c4228ddb01d2323c33b80e901960c2c090c6950241323e3539071252e12ac64792989bb70cfca008af71987179c57d4c5385ea0b74154873d84921cf25d6c041090919c63388b2f8bd217b46be47398cf219dc39c867f00aa001c17982dd05ea1a9c33c8b2f14b603c47f8908b22052cbe8219017241a12ac90b851b242511be33b873704921cf4748830b05161a5435382ab08de092439e82ab17361a9403f80d30cfe19f433c8847108a03942b189b326aa4b940d3821d021e0e5239ec2b50d4e0c7c33b9043202e483490b84ab165e484a338c671027e0f942f48007067e144a090ccc31ffe41ec8418041024119c6003833f10620b0c29bc5e90a2717b4690446fa1724414856812086a318dc3f8434382260872191d33911f909be2eb8c6084db17a463340bb98a62ac2003c13f000e022405d41cfa51a43ac87284e521d102eea8385e70bd2144a003cf6d000e02ec296867f04de073c05d86790cee1ce428b851b0cfe09b4003813f0516015434a8a5b0d4e0aa4191902b20ea41dc745903c8647010412788ab117a12a4338426d800e02ec296867f04da09be39b826f203d09b633f80550d2a04fc14580bb0cf219dc39c851b0a2e09b4353902f14b6073a136c13f0552001a0e7c323046a11bc11a8f3106722eb2003c677017619fc02a8249027e0ad45978007039e0d0c33f80550d2a04fc14586a704da093c459888510620b0c33c86770e72145c73583511fde41ec3ee907686a3377c84484e71fe1073e00381cf06871cdc80f41cf8cfe015434a813f05160924353800704da093c45988850cee02ec15a8b2f0cf21ce428b84b709624a9c95187dd21f5001e33b80bb0cfe0154124813f056a2cbc35386a510620b0c14586790d2a3a540e7830b063e001c1a19077208a40f21a1c31f061619dc59786950082093c45588bd095240fc4c9907e800f0a2c019824f115622cc45788bd10f6243c46a89730686001c1a8805d00f61cf4940899323f50d4695189932411001e14584ab1ffe0d444c98ddb250e001c39e807a86a3483c90a84e506a2417462541cf8cf202ec74a86770cfe0154124813f056a2cbc35386a510620b0c296846f1cd614dc81681cf0f724252819c339181940b66ef90630f7241f26efc4e5095241fa29bc46f096e12c493f87b9255102ee33f813f0516015433c86950cee20c4078853701760b0c353902d0e72296c2849033211a410483c90370dbe147c6ef9086a06711bc35386a5096e4a0c3dc92b2a05b092415a8831058614dc185873704ea40cc6ca9037205a1b7c81c5037a0f240c62549080a05b0a2c019824f115622cc45788bd10f623541648343000e01ec39e903725051cf61eb873c8a6f14dc2a08c510e6e035460680f5067208d461d4671a07e40b4338907ea05f00cc12788ab117a12dc258920923ae19c49514ddf812e) (q (ReplayFast.packedGroup 6 0x5341e1411d83e632a419788310e3617ac7a4872b058652441f2811d17ed3d262f581f319520cbc63088310e722fca636cc6d0e722cda78ecf1d22253cb626a860a9e3b0b8c88d4ca9906208d423582c318c243a40638e9506ce17ac5128a2927c2179465090ad0bb232a2653d3e11b3242b42a385590bb252ac6534e958bd632ba630d0e903e60ccc19e88310bda2eec39c8f1c98bb1bb416a4c59818e446262bc2f505e6427a627c08b008603ca617cc2f05f20b7c8fe4c2fa3f20b8c93e4b9f85c6459a579d2d927712b3ea88950e955f02cc8154a0b85ea0b7489143b788660d7c1db49bf8c8a42f211fc6b90da507ce874823f0bf226fc0f98a0b210126fe2fc823f018e20fc55787270e5226fa00ec01d09412abe0f985f9047e43a41948a0b8112463a1f1c08902b60f8c9a549bf8bce2b3c44e8f2c8bf317e463385db18b917e62f085f8914304b40c2487d8486090415a487787be2e7a2fcc5e718b107ce0f9823e8bbf10fc40a426d886a09b21adcc33186212f461c431b989e311425e8c5684db1c9c41c835f137d08fe11f826d0bbe468487480c7063617ac632835b15e5111625e819b0f8a4d4c55785fe86b730ec606835b16821cac62880cd0cba282450593e1044a2164222883910621c6c41f8c49087e00943c993f5102630ac6318615033638bc3e2894911f225a443e87a5029a30741ee8be286b71cac62880cd1412282c9f0822507ae2164222883910621e4c55a835b183a05442fc8813082210d422e8c2b1206065c71e45f998921cac628865d1416282430a864318c6066425e88a110ee251447385f9074e2abe2a3834b1b310d6e5048a0b27c20d6c8568f48955b1e6c74a4a978ab6382a508d37104b2011c078431b8bbe468487480c70e3620fc2f58c65187628245058af318d21c9c395885907ae08949f08c510cba0c6c0128c2b082e117447d953f0f4a1e8c60e8c5f07ba059c5f1431b8cba30ec11283d710b231a460688390e362d04211845d11fe240c47d88e7119a0c6c60e81510f4a0e9c71e953f069606440cc8c2b18c6103c16b80ab0c26156455a431b819a20e438d883f07ba0d6c5f183bd029a082c12d8e3d0636065c15b840f185500960d18433004926fe01284090f5306ac16b45dfa9ca177c55e8ab910ae195c06389bf23422aec4de93e121d22aac418823508d60b0c1e2871b157e44245568ab507ca468c1b390ad152e2abc3d48ab68bbf46ac2ef94e518dd177e8d591091842319c32b80c7142246846358a0f27c243a46088831046a11ac16183c50e3621442ef8c5d07ca468c1b390ad175630bc3d48c60a357468487480c70bd6319488494e5183a1cac628865d141628249f08c0d106208d423582c3078a1c6c634884d156a0f948d18367215a047461587a918bd469e10980f4a21320c488451a5842603ca8d1c831085e0094100846a804b1c9c41c840b081a091c1af82d7004a4f828d0c73b232b031c8af518f87d242528c6c1a308660d5c205518b8486091c1de51878dda296a3b5c83910621daa8afc6b90d9d30d619c8b3a9813302419c8c34a2331b8c389510987b60b0a688c7331a2143ee1af840aa1e3421c3494ec3a53a3b0c94b4c238792308a874c72d0e6a031c36750bd8ab236aa55acab5157a178c62e4ab58bda178455a508b87ba422a859c3831021422e139908aa15b20e441f85550f2a1e0284ac1410315422e1ad83bca10f11f423c85c08993560426450858696102a83fc16707864c6c123847d0efe1a4a83ec3e50876119a7e5c9bd137e1a4a7d4ca0f14221a4a796ca0914161a4a745c3df287d3226008801918ab075c0604be386b60efa5ebc04301152e7e1ad943e97372b3c63385cf18c12b3e2f385d518bd268e4d185d51e59268e62a85e118c123d61228243173522762aa93ae869b1c4c063c0070d9a2b3c06380070e561cb444e833b06620d3244ec0070e5a2b3c47a872b018e268c197889d179d2b3e00386cd018e23d4003872b0e5a2e7a063cacf11ea031c003872d0cf21d3436686a90ea208c4a66896d15e741fc5d3496d92da3ea2567c5e711ea001c3968acf210a001c36680070e5a2b3c57983310bce2eea579c0070d9a23d42f38bd6959f001c36680070bce23d43969080953f02cc65c48f5818e07ce418902e818f001c395872d107220c454f90770d46031c57987971022203c20886150c861924644908911ea07cc1988af115de2a2457a8e3504462f8a0f9cac5158e2a0c567885f045202cc0f94af3800e41dc54f872d19123a2c19890890bb62bca745c0070e5a41dc54f8c892112176c5654c89a9ca031e0039077153e031c3968ad7065e1b345544a9f800e1b3454f4be381660664a4e892e97a3171c74585c0978f028c16b4a9f800e41dc54f872d08dd2f062f58cb6953f539454f4b358bda35da57fc5ed1a9d2b2615c80b3269d2a8671794851c692a7e06385e90bda3602513c613041617224b6c2f512d922762978bcc839322740e449a3991214bc0bd4323909a1084112832304bd25b690b82dd2365259e64d852f193d0d365d9852f1761031e83b80070e5a031c1a686cd153123d647a833115e214c457748f5959214c4563434d90620b0c1f2834c912714ec29a8afe869b031c83b80070e5a0d341a7caa3065e2b421a6c00729221044063907d20ee) (ReplayFast.packedGroup 6 0x30b66168b24919f1a8c38943a9a3fe40ec25a9204862b0ea446783148d1b1a342f685e715ed27161eb83cb138930b62f08b1497c72cbc591490192022d6c2098b408e8721743a18b93930e505a483c41f082a30b2480c41f082a30aa440cad115722c74a1a8ae884f70f748c5816721262f8c13d47a985ce2202393d3e50f524f22077c203042603ba264c901130232b4654885f099215043a344c9920e2e4a22ccca708b20f1426487270d0a52bca0b8d7c89932d5465194af083e132455e4cad920624044af8981195232ae42f86650a822cbc5944ca99afa353c42e8caa88b31164230885d195132ae29e874699532e4c20f8c6a994f2f241128221151d3296652841708462d6a652ccfb082a2e420e4c7c3032e07222fdc7c1033218a42fd41c983921fb25aacb5507922a4a1a1c34306c9258e70f896328c1328e6528cd68d1b1a3457d4ca18ca216b244ec89d21e11bae375851709a126c6321880e91d3440495689b10a0213f495748cf919e23a264fc3430055326e31d8c96822f045c2b2462582b61892580c05f16012a763a68a9c8bcb17b42f24c83907e17048438ca8944f20e441f8a269127224c586852f16092b861e58ae0950b2a241e58a8499032b9c1e58ad898db1aac3874343908e2114087834297fb06ac79542a7877e0a9c1e149b7936e2ff2630ca770bd2274a62ac24702264b925e8cbd1168d30de42c845c981f2da466e841d1a452ff6a618d80936f530c6ab94c3136d157e3cd87930abd2fee086814a97f31e6c4094bef8df24e2a5f6c0d50a492f96068807495c72b8c1e58af897973364ab8462580de18925e4c2290446089c544416382c6549a589c5c7168d17362e685d70bda178c6b145cd96262c5c2e68b1a9787272c2a24bbb9b9e2d1a5d0c6a722bd0c86101832095ff2bfc5824b4f96722d1ea7d95089673421ca904acd8406469a565caf7043e2da2535cacb14d629e2565c5e715952aa61f48aa894d7173c5354acb8baa299a554d34b04261d44a004aa58446036a4efc6c113be127254ec6a322bd29fe8e8830d23f118964238839108a20c43124a2f8dd6135229bc0d50a890cf64238845023b027404d821c80db01b42504025823a00940f9833d08aa14dc517872d1cf207cc396833f06761cdc53f807d1b2a406a29bc025145e1cb429b4a7f8baa2fb2517c11d067a07cc22a885790ae2e82450c09d18a9118e8229020867b0474450873b03e60cf4012823114fe020c5178463181d29fe450873b004a14dc517c11d03e60cf41998bbb0bce2eda514c6ed05ad118e41882c308c611aa450c8a1004a20c48178ff493bf035428d94009143047401281f310621cb481788a11741270e5fa85cf17dd259e7488c3691431cb40f988578bce0b02426c0a70439047608e91948c4b4f44144453781a614da2eec157114200aa29bce63280104f609e813901810d3e17a9206823b00943a8811c865f0744060411d81120fa4a008213269500960f990e9004a0cbc08e8f3915490cbe0f990e9004a0474197834f03e6189442b8a99292240dc21794e50a6e17745654625906207cc54c82c3292210bca72836703e62a6481b80c710ae14dc4e089c327c242b42e88acc865f2b541978aa68a6f0cbc53f8a9d21022aa208ec1f321d2009480b811d0bce422208ecad506622bea012d0e903e620c46308025065e189429b832917f208d42358c6d085e5394208821f17922fec426811d0c762f72479c20129451c9e1ab810104160efa312c1f321d217b43128537206e2e82312c5ed0e5607cc01290e91062189429bc1f3004a0cc441887390a6d1a362f48d208c4b0cbc5d08b3917ca0b0ca4894e5085e087c1ed8bfd17962f0ca31819702a238f447945e58bd2178c6b345598ab214ec29a8cfc8ab3342c2978d02888b14d45b4435f809603041a8c021029509b66f6919d05be45b212fc2e322850476a318197205623cc17d93cc804b318487480251d2a32d2012c02529ca047401290e904be40dc5a7425f823a43a465b81f3018e009464d86ff292210440598cb10c76087c42883512586320a08ec11d004b43a401285e91961009612f90e903e6031c2ac86250bd609b4209835f004a32021afc5e506bd09b664b83d7044a2164063845d120623ec47c88ef1696289451493e10d1e1a343958c9d106209b4640843f0f264fd42228caa8bcb09b45a3455983e6031c10f862510b20f5c20f845d1206226c2f585e5144a28a49f087270e5620e464b80b30ab232e41368c808ab3325c30a8627195615649f88f2c8bcb179465046258bd632321afc9dd13be4f8212fc72b21d207cc063825f196e0d7c5a78c9b12ce32c46488421044a50bc3e1802519050d7e65b8c91084208944298c9b0dfe02cc31d92c3190632c41a8ca2f145a4f843958c9f0a62393406d8cad023e0d7c65185590f2a3662191c2032349097e874825f0bd632ca12fc0c7064643a40f9884d0bd63234112842104be23f44bd83511072325c5a58a2514521bfc9f089bf19561894a62435183e610848748c9719421bfc1a84323a1d217ac10f81f3018e32345128cb31452216412f93e1120623e42f28ca1192e1bfc059863b25860c8c640878306be329a840c63528c640ac47982fb113630f2815c42528c64b9ca9c4f498032128208ed4e5023932a62aa93e097ef)))) (q (q (ReplayFast.packedGroup 6 0x1342125c839105a1d6a094c93111a1048e36586cd0f8d01ee179824b00f5000e094800302452cde35186810da12cce14d83b696632cc459b833916652fae07e80fb24bd2efe356870e94d311e45344bb7994a303a5d8c85b10a2349a53acbb714e92d9e0188e50937f1a5caae4877845250420fcc33303f11b0e7db8f2c8d730784685462590c641f21eac7ad21150ede34d8e4086871eb443b42c58f9e26fa0bdc7d1076d04b63e5903e82071ecc84940638d923fda02ac0fd0205001e02a817b000e1ae409f86d50ea219f433f806301060b14118832301e606240969524858b05ec0318083046220fc0038055108e211409f87510e5a1b0c5d88bed0d721b541628d6901be12440c0834280c720fc003817b00aa04fc3a8872d0d862ec45f686b90daa0b1421a86a70dda35a423487db29de018c1e98624879f2efc1ea83cf1a0d0f561e383d5199d0f3e1e78cbe8c4b2fac6cc922922e24884866804109fe50745b3862497d72b3c0f94bb1a6620f0402183228f331d345f543438cf61e641cc8395086a0d0a573c34106722ec2534c6c10d25272687f8f9d09e213e426f90fc80ab327c394800700aa1bb63cc86d480ab327c0bd883910622fb44088055139220fc395872912ce009439686ed18ba3cb45cd49c9993e1cb4003817b0d8632dc41f8ae7168d0cf6023825880ab05ec4238839108a20c402180df01ca018c0bf833d043a015406045d98bb229a44e945d9939227342ec8a64939317ac2e889c8a05713bc26e9236a04f2acc2f48c489e5b4b7c79692e305ce437268ecd1d0b02160c896501ba0360c041779168a037430417490a8917722ec47f4f9d9f3a138427992ae9f3b440c26d910a9abf2eec1f64d2f9f3a4b446af85351a5d405e0348d949feb45648a285830ad6453a7ced2d11abe353264cc3351931357e968853b0a5e357a361c0670d85242e31e894d12153a0e31386331ac9398e67f841f16e5322673182e505fa430212cc6af04b1018e0bd80e5108e211400380430116018c41c88311d0632244094e8382f6001c021808b01ca211c4228e8282f705ec22c8c9e996f10eca484bb7976e0cd41a08cae97a7216c9e28746978703c475f8321178529d653a8bd2996332c465b4f73a90e270a5efc35727c91d0642d8740977f2f7c5e683cb177d3ce611880ed01a6420a796d2df05d24b8a62ec83910620dec85946ed907220c43768c5d086a277c3934f2b86424d2a480c5ad0bc90636480818c9d2b0c840c34e79a82e32c64c38cb09cc745a417590a891af4fc446b4469846a10ec2344e3d82ae4f9a125d349049537b61ea83cf182d0a7614e90268d871b0c1424d99a6b61a7c350923e9afb1d8c3c64d1da47e16148934d0b8096164c5fd4251802a0942670c7610f1905ee00394e517da327c395872d0ea2461c67081f3018e4dc40bd896c97670cc45d9417b8582156429d833102f533f6828900f05d240d2670cc9f0ea232b6a048bf4993f001c09f4bf597ea320e25c84b320952fd682784b724712fce92682e923d92fb63a6800717d71ae49c14bb79a3e0cdc6464a7597e60ce45db4a5f959a23cc07a89cb00d9150653a853b0a82297a53aca5d0a7a29d24e1c9c30baa179c5f54ae787da0d9c81c4ac98e5e4d7c5f64aa39546179c2f48aa695472a8c2f68bf4955b091c64f4625a3c618948664aa982e604824efc36d10211dfe85484ab2155045e3bf81168ed71a6c99e46258dbe0bbc0479483016906365648b68800f001c3958729107e06340448e910c4a1d446564625800e1cac394818d1d2202243668b470bca320c55684c8831b001c5548007031a11663a880f0831b06343a88006831b001c3958a9d159a216441f876b29c63382003c45907d202241188a9d031a4d9c19089df231e51541f48ae70c4a0c7c8af82a5000e268c65ace67185a0ba465584a923cd329e91092230956411a616d23d248612ac8284ba5974a0bd488682f31749158e8bc830121ad11666538cfd08b21cdc39a8e9101a62a7441c8831107e30b43cd8545102210d415594510ac632b2616c45911ea20fc61687990f2632d49da4c2d99fa021422c80d3153a20e4418883f102210d41598d690556457ca28867b0042052c1ca836521261732338cc2d0ce133f622c80d30e6e20fc7b9901f0a8a538c5668ce19b2a2c4a66cc4df09e248da66bd1e705d245d2655d17705d247a222cc02510621ce454e8859106220e44078615102210d42088458994f2ab42f24c2da58e47bc172917a97934794177923296ab0bac96491ee9597329c5654af590b22042338d1e524660ba48b944598bca190c22c867095cf37148af4ac999ba106461d4ac58c3a34ca440c24104aa00aa36cc88116a919c621f8acb086a104436c8ac50ce230fa562cac50bd6341c6488d1d16da2b246704ac595de2b1457a8ae715922a2236ccd1b19ba2da46818c8d187606643e280b305721b62565cbc91595241e4838b4308262d72440c3d71509132600b8023018111662f28aad0e3620fc6538459120623ec4af88ef110232ac2648c671a9e1bf46be48598f36179222ccca708b2216422f48818bce17b444045e59f3a17946164cb984ae1c4a65bc85d08c12b761e583d715b932d684385cc996321743a34cad86462c4a556c43f107220c45564ca99f3a2bfa651d3b70e89) (ReplayFast.packedGroup 6 0x4514aa484ad097236d2085c6bd021601e42508e910bc5156e68885230a52132c10990d70d25042e0858b3519ea154c03c855b0912451625684b31eb9156e0858b3519ea156c2a9847d00f2451432b849922be132c30084890d26297453184812315457e296807922be476a904c6bd1b0e16fa085c10b19eb468c35e80790946361c2f1c011124216fe25c84b31b5d168e105821319ea184a085cb350a5a4844085883f1072147ca9785c4821714b4908849908f22cd403c86570216084c0ae92fd0b7e18143e78017139a24842d185e314c516fe2969211021616fc59a821325fa13340ae81610936126423c9215005601e40ae8655042a2124296920900f2195c367875315fe12cc90752158cae393e4e685ed14ed042e2969211166a171441b91df25fa14b4908849900f2171459a84cd099620dc8ef884308f2451432b86d52342005c53b8921242a069430388f30b460224531810b1c9d485632a8657043a08c4902c5ed1399477e10685210c252cd632e86590cae357490280d50cae196429691df0cb635ac32e8d5d242212645378a7100f24bf459a85c5105e1eac34986e71a8a14f43ad8d74966b196432b865b1ad6057459a8b1ca423170c2e08213107e14a2905c6590cae35dc32d8d6b107e4ebca8b5209a62655240774db99b721a4a8efc65d0cb2195c6ae80d5240a196432b865b1ad6477c32e8d5d0932126c537847d00f2451429692fd1a8a482434986e7099e482c6b28557005612cc90793132a9203c2907cf7b097213e46d780431bf1482e2b4848127b612242c28e38a413196432b8d770cb2195c32d8d6b0aaa17846b252058cb2195c32e8d5d00f2457e395915ea3f7178c58e51df8cae196432e8d5d0a5a47ec8ef8528a3f7195c32c865d01aa35728edc0d525f9393e8ed8f6f0b1a393a8edc57523b5477e3958780a3bb083430951db8af238e28ebc5230a4a20e4a5451b78c16183441c94b2a36b06bca2351af8aa6190c51051ab9ada469e29e8d3e944f289c29147cf8f9e1f4c34951a581aa14a2029c053091d468e32e865b0cae34fc6ad853d1c2a35b23c0cd450a7a35d2054c0a909ad052e41f851f0b91042e8d191a10e32052c2e4810b0d7a1e0434951a3802e009c0a5435180260d428d0c6bb0f561a4a8cac58f0911462e2be8f74a2b31614729514f8dce1a4a893c65d0cb2025c3708472a21b3c241b58f2480f31a9c03c50ad8982449c2b8407980f24512747d3451e7d3506993847299b7012c88646958cba19648a7467d8b264f6a2ddc593018915c632c86572315036632c865b0ec2152203cc67f0cfa19e433b86a30966362c7bd807909f2137c6fc8f6301424b049af84b9095a36bc7ae80430a4201a46c3802b0e32039466d4079896601e42568f5c811b196432d87610ae202346a08548811b196432b87e10ae218f203cc6a309663dec3548e6f0d2a02347b780d91c7215e407e854b007a24f449b8891116a247498f812502a64cf426081b31bf201e47b193eb1b5d0366259808d1ede036425c8dae81b31d843518f7b0d5239bc6c5867f0cfa196432a865b1d1201a402285bb1bf2036401580f90aa224dc48e84c11ec61484072930481b33a246c586550cae036404e818115fd1c0e050802a8b771d8432c865b265622ac499856d0a91023635184b31ef61aa47378d8b0cfe19f433b86550b7612e46d780690e0638e4022810d005602347478df9060200e4abc932a9d1f039408e470389661aa473786a31ef61c0c4b082f51db91c0e25986a31ef6161432c865711661c0c4a8918b1ee91c0e35484b31cde00f43518f7b0b0a19e434a88ab116222bc46f896f12e613047b18e8f1bf20c048ac87e31e7e1c0c85685ed0f7210ac79280fb06ce3c22381c6a9096639bc3518f7b06021a5433987030e7e3b728acc78d0ce650724cec6590cb615d43b091591339462e3f0863ca2b34e5c2a4409b8136028497e44c18cba196436e84c0a29f02442615145a28a12cc7c051458f0e12e46e85143838218fa2a5c6590cb603f42a5512d8986449e46f894aa227080c2e1510d83be4f62885c76d06a5442603e934a82db1a840b6510190b61992094c0cd02511cf6114873c912b02ac44a50ff82ba0654a0050fd8a8641f2878d2cd051143a69c08252a1af1ebc2e350bd88025322841c72d261a420c19350b38d0219e436a504d89524132856c69f2aa1415e82b84a920a93d367a6930c81af006406b82872619424e927924709da436a845c77b0eee2122844c58f2855420e06b82d8a0fb31fc35e806d00e64c32827c7710ede2122822c2a927c540fe210845e9fef35c420b8cf09f3b1a8c3674f2d87d204fa3eec7dd262a110a786c0ad03cd394621e94908ddb08b42a180d50dda03ca382c705290200026dcc02309ad1bb6728854301aa385439592fd0cc6218411680ad25d61d6c989870b07ea1af46b492d71c161f2c6c385bb1b72087404981df27ea1bb404485e49ca3150c06a8f0c8abb15747054e4183d202b404945bb8b7601c4251419d90ca1cac2a180d525d61d6c0ce92fc9a171b144244d079b9a1b3a652cca5027d30a6a9d802b27ee019c19547258b5a30a42d2431990aa1d22094c72528ea04a418c4cb782b60612652c2b5193f1afc3674c5d8d061b3a00ec6870039303e341806c97db19dcabd48d18dde)) (q (ReplayFast.packedGroup 6 0x2e1c0ce8d70810f07d41e286590cb6195c6b5808703fa335499481172635021e32b86590a5a052c1a181f5244629bc538865b1ad60f14418882f00f209ec58e815d290e4ebc24c849b1c36155c44e8189031642cc102808725fa133c015427b8cae19649118a710cb635ac41783d707b20f4468d8bf119aa219413d86810d9d0e9e11a846483fb195c32c834303ea0f2c2908d1a83eb0d0c0a586590cae137c0fa8d7910c6218468d84611ae907d61a1851f133624144ca88e5029620b432c81f503fa195c2908d1b074e30da290c14b0cb2195c432878089bf0d0c28f814b00f21e0c412865903fa207c32b878110c221946bc84df1a35147e03c8783104e207c3dd44df905a26544cb88e512f61fa41d3c4110846105c5c48cf725a646341a583a719a9118603c8783104e07d440f873f08c10d0e32c86571aed0b1633d8c5c83f7195c0fd86590a5a052c41880790ee6196c6b5868901aa4bf49af882f0a5a0c8c2e241fb80f21dcc0a5882d105e196c32b81fb0c1e36ac10582c5068617146b08b870c723f1c2b7856b1ca64bdc7ba4343829620b403c877303f6183c105882f0cb6195c2e28d3e858b1e5403c41fb80f21e540a580790ffe20b441281f5103e196c32b81fb0ca60b146b88d610f0621946b78d1502f63fdc31b89ab120a30dc1eb83cb16320d0c669432d8a46477c97e42c58cb6195c6b68d711ac21dcc33d86891a7e1dd438786f90c26485c7e692f70ade39620fdc14b00f21dcc41793af0bc9052e03c852d03f6052c3b9876f058a0cb42d185c4865b01e43b986552416483a162c07902961dcc0fd86550a5a483c28f92108297488c29681fb058a14840a5832d00f2195432b84df14c6154c2cd92110b7e4e940448e4e8a4311f423d8479144d137e6888cf50ab61f3c34984cb25fa086490a8848858b052c0fd832d00f2196432a86570a5a29c46b28a6f0b22484424c92231a221a4c16288371086341c988914f23b50b162e28213042a4bf43778848829707ec03c86590caa195c296814b14de0b1426f84990a3e483c8a7923e89bf07ec03c852d09be1dcc90844df8a5a196432b814b14e229bc0fd832d1aca488c688852904260b1403c921121ae16548a784f11a890b160a58659065a195c6b280790f2a052c26f86570cb229bc5388d110589137e32c865709be3512162c52d23b5052e0fd832d00f2195c296814b236e475c3b9855314c6476c03c872f0d4a29a20a5c0d5099607ec03c86570a5a36e40a5883710721dc43e582c5002e19fc52e89210e2e362a162c47b00f21a94349414b8caa01e40fd814b0a5a36e4265847b065a195c3a585210d261ac416284f11a6914861968657002e19fc290474b8caa01e40fd814b0a5a36e419686570d56453c00b852194c62484162414b8ee6183c105820f0296413a162c1fb00f219542a9860f0416083c0a5904f0d4a07ec2968db9099611ec32b869322be29dc27885bf27d2022490241fb865a01e432c865b0cae14b46b58a6714ca35840fd82c51ae21e443e587971a2252d426586930a421af429445218cae196c5338a65065a358403c82c51ae21e5c3c886591ad614b40fd87cb1a2252d429091a2858b195c32d82c51ada138632b865b234d0b163ed81fb065a195c32d8d6114ca299c32c8d6b00f21a942708b87058a06943a58147045a07a434080790d4a07ec32d86571a7e1c5c98984f08e971f3c34984cb0c21138603c81fb0cae196c32c8d6b09c21d2c0cec19d0cb6195c4d48f52833b06cc3ed819d088126a631d8d3e8e97195c32d80790cb235ac1968d610fb61e5435281fb14ca299ca94874b0b2a132c69f8693105613c20fdc32d0cae196c6b086591ad601e432186451ae22e1c0fd84e18822108c20e8d1519e206bc3eb840b06da119a0fdc079065a195c32d8d610cb235ac321864523561e545c38d3f1ae2166c30a8a650f0620940fd81f5103e1fac4d4889b039613cc27c84e11c2a3dec7b186bd229d46ae32d865723554a0629e8d6ca4131dc43b98daa8c6f1fac31b8d3e865b0cb42b48079149a451690491448b571af46c3432d81aa0cb2230c4610b561eea90ac8370b72477a6c7c67f0d1e1e72278d21509e1362e32a92151b16212430284f19eea13c47eb4d8b9b1613c46c7521589de13d47bd4db98e661264294432d80f2196432b832d1b7220fc90a8773275e47ea90ac83f210e01e490a86a51a2136e619680790caa14b497e8529241e126403c8569149a36e437b86590cae14b491fcd450a7a4c446ba52158cb2195c5374db988f601e490a86ab0dce36e290ac5691ef6160c2b58e5927b63f328a7c47b0d56453a196c56900f2195432b852d242a4bf4294847b09961264911848922be483c34993cf04860cb42408eb91d3628941868edca41f413c3b99280a2bf14b4294849925fa132c23d80790caa195c91f920f0d26457c940c76f042a171291fc47b0ee6297434952179ef615ac2bd8fcd0c023f5a90ad22300f214b490b8773107e421c3978733242a1a4a911c6a500f1137e03c86ab0d62137c7d584db1ef5485e41f92110b8a147c2d152158e561502907c65714b9457e3e7884925fa1eac265869289bf137c2788f62a2b3451474485be99eb1a0c34384990ab52cd60d4802a8bc715f48ac410b8b0215f42b68f750c023dba03cc0790216) (q (ReplayFast.packedGroup 6 0x20e438d8411121e2bec55e8cf30df626144be897f12be24c44bd8e1f29ae2a4c58f843115da54e4a9f86150c5a509c6d58b170976154c28785b3163520c640a8b2d004a1cb45948737162214e4418871b12722f4c37d8abc9273088c1148a9327fe2bea40ac0250e5a2ca439b8b110a721c6c4ca881512721bdc5e98229271a2bea49cc93915262654012872d16521cdc588873110624d8c58f8b0909a212f455e86fd249120564ca8939152620e441889d513a6185440a88130d5654cc9da8b172412185c58f499592722a4c0128411087a243c57d493992722af411180250e5a2ca439b8b110a721c6c5e986fd161124e63198b08921f2c9439b8b110e5a2ca429c871b1a3239e4584872d16521bf455e48e58c622c2245cc53b161122b62d68dd50b5122961558a9d0655227611681ea8ed32f2c594476581fa31d43358c1a8a671d945918b050a662c323b2c7690ec921361568d9d052a3992413c207042a061a3ddc20b0815099642981990c5209923c8c619097a1994a4b85fc8f03139449c446790ca119a3b8c7d121f51d2e05986ff06111cfe43282c28e0b10bc232c3e508c91c0e16980a310991bbe1478291208d0a7614e91c08da304148854499866a1262337c68b0cfe1c5a334c669179a321c19b8d048cd32b9c64c8bdc8ccf1a1c33f86ce8c6f18dc6268417184d18de210841319d516fe351855b0e1d168ea7c8c6b0dfe360a2adc6810cf21b422a7c6870cfe1b42294c6812a35148635393a483cf522c0f344dfa03648348d482e722050ebe1be809284f7145474440b9806e06fc05c424d8d364cec1db41bb875e22ca02dc05b1ef23b6c12682fb05c606ec6fb424d855a3b6c1268f230526016c7bc845304f614a426f8521173114a622786912ac63d842768df684f7093413d8f228a433b6c1268f230a420ab410c845108a62ffc1ce83c91e0e2aac01480ad2885148e1e48aba8a430ab4227845108a611346018c1709be0e7416a82d31e0e1a24ac9427b88a2113460c8c310796312a126c44f1db6016c7bc827b0d22558c6fb8f6109da148429485231e7a0cd419c845305aa0bec36d837b049a39b2294c5211db6016c7bc827b2ac637dc17d82ad0432081c228844d182e09745ce82b301d9148e17d8339184e105420b87048a433b6c02d8f7904f6558c6fb82fb089e1a447b084ed08a6301213dc05b1ef23b6c75b84df05c609ec79e837d04f63cf47bc837b1cda2664049427b88a6113c600844d180620f441a8411082e0fc460989df1e0d016e76d844f040e083c229844d00b61044ab28eb709be0b7c3af8c0318023c8c1f884151e0e2cec1b58f0d0051016e2908dad1db63cf4ab284df1d6e0ab410a820708a2114c02d82e105ba00a47368f07070e0dec71b81851e4605cc1ce8ac080b73b6c15685211b5a0a5402d8f3d2aca137c75b852306f639b4019837d04f6024a291c45108a63b6c79e956509be2ffc2268c03055a14846d682951732096c10a82071e460ad41e48387030a2aaa290cedb2aca137c75b82ad08a2114c2268d691cda0a3416e8b9918062ffc1598f230792022455544f18a2a135226fc2ad061a3ada267c6bd0562524a24cc3c704ba4702230c4991eee11847438d69099d1266230956d1d0d067633086630339118624c8f772812118224cc499099f13c46e4449988c2039c26744619c2612647bb85210072118426f828b0a52148c36986a31fb213fc21445238a46137a294ce130436082439d85291fb21d54079452989fe26bc0dc89111f4e221c26c8eab1d99126624c87871b91148e35f8ef9051a3aa226fc4991b92137c3c38f7689bf384c01c84610d42093c459890f0a421c1c26f8fa68a4315a42c088ad1fb9137e4d7839b1fb1126603b821b041203b2230c4df093211843558ef905e222947aa44f18cc2198c255819d1f1d133e3318fbb094e12d47c78e891b91118623084999d9a0b7477c446188c222e4709446188c23be417a8ce31fb1118604f84cf1eee118478d83fd11e2137a230c4f11fba118424c84df0b1a00f434f88f107de0d5446d88d91162262499e878d05161f6c41593e889e3133c72a8ef905e613c228fc69f161e3382278ce1309c3027c0258f5a89bf3f6417a8ef8899f3d541788ef888c303f407d846089331d8c3b084619e360fe47e443778a7e44021a1c0fd0af20cb63b0854e85931ab44fe427b811e07f20d4c1a9023107f60fe86690cce3cbc16441fd849e07f4455866f117a0b220fecda1049d07ee03180dd1e5107d61c5837f031106b61b99328833b1af424e40ef8b362932043c1ad166901e60218702801b07d40ce8657010e1974911865b1ab619646ae80790a5a154c2cd9549262603bc00694bd299507d60439158836f029426a419d949a01e20a5c3770815021e911814b105e0674843852d010e07ec4188cf5036e150434984cb23b506de296814b105e0674843808719ea07ec418882d00f2195c0db8553065a4ebc2658e4f0d250676911865b0cae07ec0a580791a7e067494081b790c21e720cec65b0cae052c2708d6d10c2052c32d86571a7e07d4043852d296e20b403c819d045a06946d581470b2a07ac0db84f0833b488c03c814b0cb6195c69f81f5010e14b4a5b84cb09c235b40ce95290b2a1c5c27841f580f2166c8a2419d8cae052c4328bb70cb6) (ReplayFast.packedGroup 6 0x17940c084b120ad031611d81fd09fe13e4005925d0a024984276925b112a192c8fa86df047a1d643ff854524c6142428a869724b21adc02f82bb24be0b1406242bba4b211c43b082c6847b002c27f84ed24b622548fa86df0a0249840fe864d03c6192c27c925d0dd608ec02d8f0b047a497c23a82bb10921fd446892630a12145434b876124b21adc02f82c7914e16c44358496857713fc00586f7106e20441c6921b22fe0c344cc423da1160312004c4ff001607f427c925d00b63c2c280926109da496c35f800924be180406286eb0cf6422c3ac86ce801313b427f800b24b614049308f0b00b60aec11e82c7001216bc0a785b124b10d2630381d30c990b1e35f82c709fe0d2436a42c789fe0b1c1a4c56d0d210b1e35f86cf051613fc00582a522fe0edc457897311aa22ac45e84ed24b614049308f0b00b613e492e921b06020aa492a86bf048611ec39d87590ea20d2422a845724ae078c1638693209e15b493142c789fe002c8bf83010d3613b492d86db0de61c048fa87db0ece0fbc220423d89fe002c35f81fd09da496c37b80ad0ce619ac3ae87610d22498c9e7838d09be45fc36a86cf0f3a0a2c39d87db20a60eda004c00b09fe4154017823d05160a94154917f2436495459988ab116624cc43d854d0012563211ed3e3001613fc11e905485771afc155832d0a9219e467641fd89fe13e4005925d00b63c2c280926109da496c2b4859f0b26498c92f86970ec20aec82a827b24b216c427881fd0cf233b490d82c7239e0aac2a4c045286223040698180858f1adc16344f1801613fc276925b09f2497413d92590d6a1afc8e7921b058f11d427684ff0016496c1638509260e33248fa41fd801613fc28092610b26497c276925b09f2497415d905504f649642d8859f24c61d842b481fd0a120cb48e782c724350cb615586d4858f13b427f800b24b61adc02f849712322454463886d090615248fa85f1112907f600584ff09da496c27c925d04f6496498391f505de486c36a808f05160aac15891cf22fe017c186803903f90aee27f800b0a0249842c9925f0b3e498c3b0856909f24974276925b0962496474985150d7a47d463f8f29093a00648e785af09a617c42a4893d2436231c241423d89fe002c27c925d09da496c15d84b124b1002e00582c7096208f2163c3cd0f0e3fea11ec00b09f213b4280823d058e003c93a848b22690b1e898848b24cd08f6937848b2265003e15d8515124200440098ea30941002e005801325e9002e9d084f909da140416386810016003c2c7926f24ea1e4c196400f858e1a0427684f1001e49b411e92650f271e4c97f423d8962002a007c00b058e19e434093a109da14040078921002212c411e84a10a2a49bc2cd9270847b499c2cd9268801f002c0ba80fd058e4e842b4803709da1d8421587c72ada460c8c086f322c608f4047800e8f8f19e4340956d1242460c3c9c0110a2a1282278c00b274215a427c927301fa05d4215956d2309003e23a805d0b62003c49e854c80174e8428082c70cf213c42c7859b2a924164005892089e3552482d42c7a742140435382c72a9213c482d858f20b113c616393a109e2163c28084ed09f21e4c93684d50a2a12c493244f18a0213b427c82c70f2649bc26a851506590b1e35384f909da1404163926f24ea1354aa4851520b60cb6258926685b70b6c19642c7a742166c07e86a70ad213e4ab6892100160b1c8c2817508550b1e9d0859b2ada1a9c490800b096213b43e382c724e213c493447c7a30613c48c04793a4ea49ac6ea92728e6f1dcc34cc6010ac91a4635286a724c51846139832a8b670f2419c8cb08397065c20e81ca897718a48084483861a378204cc6a301310eae2c3869883ef180470d40db8b66036c25d845313aa274c4308abd003e2bec19d8aa727e64eb413b81f70f9a0b3c3668693060f2d1c135c66128f107de55e801f15f64fcc19d8aa7275a3464592827701a6036c43089d513a62bb40fb826b0e161c348e28b0913661f1c3c988130c2a0c1c45280f0860f217c29685430cca2c444ab8959128622642e78e2f153e2c6c58f8a97152509ae0fb801f15f62af419d8aa701b621844ea89d302462bd20fbc01f15f62af49d68aed27be2c9442f8d1901b6218421f8a9303ee4d1c2968aaf161107de3488aed056e2af440687f911e22c2405380b30c224d3c58f41938d0619ec36a40db964a2c2429d8b09165a2c94472801f15f6064c06d86ff1579064e2108abc81b7036c5498b25003e2bec68c8b2d1c9a2c7c0d280d3045a114c32f821d029a12ec195825b10a219949c5895b10421ef43e188e715da2af419d8aa704e62b941d584332109036e25d80d310320adc00f8afb1a322c9459686350846243c0fb828b0a5a387c5848abd12b202cc37f88991192249c06d850719760c1c82084830326555a0fbcb2d003e2bec5928d19121e22e457d8423106203c405684bb01a60cac1398ae50c6a206415b825b10a21cf470f80db157a0f144ad89590236239c44c88c912f632ec0fb87370fda0c1c135882104921e0ca8a490f803e2bec553833b157920c625d881581a6546239bc6ff16111c6e3bc83648b672ca400f8afb067e2af225dc4bb1649143e35587128977205459684bb11ca20c225dc815165a00943968b290e6e2c4429c885b0cba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17b45164201848e09142178407040211ac20441af835e22ba40dc247048a10d49f242a78492035422881670f660a9c4e58c55013a03ca3f8c8530676116a3f7c7f110361fba469c249011238f221ec43d2729234635f82ab27a92316205840711831bc452d48bb81aa55aa09bc853026e116a45cc8bb117212cc81848bf917e40ac92384db247522fe922924b09c648e245dc8b920ea12b483c48b9896212e425b92a4915f091c12287d7081d1d960df8764914f435491b84ff249121ee351870e90e31d54616429d8dde0a72437c83710252086689929d252e138c95047f78a62140a3e6d0190e911eee8f1917105d248a23a4d1e322e20b9c866472381124f9a390c41d27d909261248a6a8e03217419c8748849309242f485ed14f1092612489d50bce273a364c6a120d50d5608283f106aa4bbc9d346c58346101a2a8c65b0cb21542348c6a10e4117de019869b2676093a289c2a5050d14461ab83bd077620dc3dd45038c322a821ecc61f1c6a12f4497892d07b225144ab85030cca15ac40d85f688fb0ecc14344798df654e2235c82d08d50f664928929125a257439185108543082c10181ea849311e423e822f82ba170a0fdc22b027207aa0cfc19f026207aa06ec22f087207aa05dc53f0df22f4a005c47910e202ec09f869101a6208436493f325561f3455180bb10421b143fb813f0d223ca406e82a108a621c4955870100162124290875903f611e436487cd049221eca83424984922e9417982f50966440a150c13f0d221fdc0fd8f290176114c43892ab0e02002c424886510c2208436480dd04b601dc23c87cd0cda08b4150833b0a26179c43742a190f62ae46338b41187631a41ec902311760a8243dcc8f10df17a406d48319e6230fa005c6910d921bc400548199d8e400a3fbc0bb29763a22005c6910d922084a9d845310e211e400546c9a69a07ec40c400b83f61b2495581670fee0b6472b840500151b1605d813f0d2221c49f486810d8a1b24841809510550376a5d92ab27560374410887100d211e43e68bd69043053ca5d82708fef21c423c94ef0f9b059c3e6931a8feb52ec6ca832a8fb320043fb88488f9b114c1188083043a04440538c288f8f219481747938eb61af49f447378e020f021e1c35707851c0636287b31b0d0f861f08bbc8dd7179c608466d81aa150c07944cf82ba550205dc06908f204fc35e8e8921664fa43488d870daa035411e8543099e19fc975883510ca02ec5eb90ff26bd02ee06a80f3046253bca4f8fb7177202ec19a866c8dc718d4111938a8d6f1fcc38746918e56405a326c6e30dca2122194c3290c97009415d46058f6641fa2f8c31d291223c22d7d48b045a087407980bd02bd15be37186e9282515362f58b6c864f52ec51783268a9306943ec4327a60e0c9a28cc7730ac913c62ab85a889bf0e242364497a29615f48a343478dd20d1a241c09101690d661ac932888f710e49dd41b781aa06da238cdc101810ede3b9914e80ab15bc02a434987e230021a3c8f105aa028c19542c78dce32e2162c80718d90aee069832a847b0354395854325f908ee35f81a883fb1bf429f863317a507ce37489b28353056c802418188224ee48648b5481f3104407c82f11cf903e64d6917b05fa4372062c7b320710296300811680bb494486f82ef23e1011e2c88736801703ac10e4009801613fc276925b09f2497406291cf03fa496428092610012029435f912f24360bec02e8047003202ac14281f31031011e27f800b018a473c276925b09f249740fe9259008e019c0c0404789fe002c004912f018a473c276925b09f249740fe9259243601742809261014a1afc121803708f6016c78580ad050a0a1c07c86010c0e497c15f80470e1206a410e802b01d6015c03dc6a927c5011e90d8243225e11ec02d8f0b24aa01ec075821d02be011c8bf869b05322f1203dc32127ce2d1a02ec03705160aac15282a920aa45fc92a805d00f507f628a8f2880f705cc03d40f9912a4eac26940a5848611ec056820d042601ac05282bb0c020464015806b0d7e034c0718285054a015a062c00b09fe0024897803709f24974280926109da496c11d80c5014a146415d84d5260e180434091f517d6497c036808f08ea496402f886f118a07f2062c4ff0016096c11e80c523ea13b492d86f301564c0416b40c589fe13e4005925d09da496c11e85170a12031492c805f0d6e11c411d8009225e00dc02d8f0b0a02498404782c70eb2486c24188c5122e21bc24b80f917d616bc30082c4858f13fc00580c524b2486c241830d117e4be4064828b027d0b168458566847b13fc00580c524b2002c27f84ed24b64c1c8fa808f00be11c411d8009225e00dc28092612436120c18688c5117e21bc97c8beb0192180414590b309a1031600584ff09f24974276925b0a2a1af411e40098012031215dc0a50a32134a0fec483243506062589054818b13fc005850124c213b492d91cf018a180492f860503fa0d2427c925d00b63c2c0c08dcd047a142428a85190996133492c86b700be16c424b8919118e22d415d813f1a0e0a2c35483b722fd0aee00584ff239e4c3490d848305ae47d211ec4ff09f2002c92e84ed24b64c1c2a291f50e760bbc90d830d090622fc469834705160a3436a86a922fd060602d8f0b0eb2151428a851924b2) (ReplayFast.packedGroup 6 0x25c1238245000a4f9410080230d1627e450686ed1412280426a89ff025a08ca11bc9f9141228044ff82338a06281a0ffca45147614fc521419194a6292429f8a5082a342ec17290a2829b27141308a34812f05341238245000a4f941008243046608dc4fc89db1412065c11181ff0322470c1fb8313062205444fb8097271a27ea0a8c20106220c4c32b844b04ba0e8c4f6885f02a107fe1238245000a4f9420a89fb1c1e06ba04bc6570402112c123824310be52bc48188fb03fe025c4b24237829a091c122800527ca080415c89e3046e107ca728a38846f13243c84233829a08cc16f82dd082d08ce10080050482090c504938d13e20f840d7c68f0cfe1a2c34389bd0bd63ea20a8c62513f50536002938d029a05441238245000a4f9410089fb13e206ba0a6c151141205441198657048e091400293e50402112c12189fb13b61054114885f032e46ec8f991e5061e05340ff890308ba0f141ce83a113ed08ce0a88247048a00149f289f882a3091c122800527ca05442a7823714710546122824102a210648b3823309921fa2119c24502a210648f24151800a080411989e70e3e0ccc133841313ca383c23483e507b626ec4f483c513b2278412e81510f4a0c52133c2010466279c199824523c908ce1238245000a4f9410094910466279211bc247048a00149f2820104670cc40d7c41523c90016100800504660ae40d782450cde08dc9034233846600142a782010482091451c83310cde19c211bc245048200140d782010572459c17a86f70ce108ce11b823284cb481c17a8670846f091c122840703461322119c1af0f2200120d7c1af000a153c12382450842109423586c513c906be002854f048e091452b81af0826107c52386c513d506be00282010a9e295c1988245035e27cc119825d146e1764a3e8a4684670014100854f14ae0cc411941af835e0fa413241af8402001422d82b9057a09041238391071e291c0d78e1b0bb228dc2a78a57040208dc1218a7d1b1e0f2c2d092532312474493d927704ce1a841b4445b8a9e295c1238243048a46ec8f991f9073a28dc5de8a7d07ae275a130c3c90796274a002c261000a1a3c33f868b0d0e116c1f48fca88b717b45074261893226f45098261048e090450783d708b60e3c1c884231b1e051c4ed4499800a090c12080890569105e10082410486091420b917288b70804121824514fe487a20bd167061a455a132c9d70bda29f2130c54f13f506461008247048609148f99219061a473209bc00d1e9500162a789fb040227b419a80050a9e1a3c12382410cfe1a2c1218687048a284c4fc813710a6470c76c917323ca0974189828f13ee116c06288fb140a54fc3d18fa8826f105c4fd40978f3e2fda002c54f0402091c12281af0812101c2ec87bd0322068c09b8a5713e628dc53989eb066a0f1c00280970bfa189c5304097929224149ab8a7a800b04dc4f985d9146e0fbc100825d0a9e295c19a82470482090c12284992386454c8dc91bf274e1b8404b8261118622f488e88db11560e1400291ca826f091c1228407034604dc4ed4005800a255209bc54f026e108c4fd41378402099409b825d13d909962ec89f6826f090c1209157048e09148dd8407034610243de81af07de153c10089f113f627b450389db078e18a41108265026e098c01c869f21d21d9a2a7c4652922153a2ecc247048609142048407106e314a232c23508c9080647a82008743091c12180c50d1e19fc3458687177a17620a6c247048605341d089f707ba0eea1d1c3f707420e8c9b241fb887e07ea393c635281d105e20b89f8882b1c9c4ed841513f11c9e209841f13c511ae4fd8a57083628e21a7ca0d14a6104c52242018402289219dc43f099108064fa820114320cec515833f14360d3c3c2846b0a7e2774a078631087e28c219dca2506761c9c50d878504022864011868b281e18cc3188619115e277219dc33b14360d3c4fa8241048a3edc337880d144a1cf44ee80b30c66431c16e90b08e7b27d4120824506763edc1a7843f0cdd0cee393834f0f0a27d41008a190482090c12284c9144a2354a07873d06760f144f782b5087e039c337896c91ab13245128a1b00461a2c3188619115f28c451186ed09aa04b2393ca1b0a7628921a7c78513ea090412287910e4e19c445782dd069d22be120824510ab2e7c8cf4791848209143c887e91037429c17091668fd30b7417990be8f23090412294d28e4f19fc34587270e251e164fa82011432104c2108a17103628c2393c2011432091c011868b0f0a277450d866f0e4e1bb450b8a25143a135442f82290a6204b4511819b0f8a1e423c2c1b3099111ae29f8633281d0f8604483e9056908ce12191c28403080423589c08403091c121820107c22852100c3e711ce27741008a171c1e28c43e18a2d046636145158855115e1e14120867f0d16090c4fa87110df61fa44d088ef1c5223548ae839d232523564578a2d04660f9c6c28a2b10aa1e141008a171c1e28c43e189f50df61fa44d088ef0cfe1a2c38888e711ca2352473c247048204e421c838e91cb27d41008a17048627747149461073a0b748e448d5848a47f416e9228915f080450b89f508361064518938f13b91e163c294e5146111e642784788f0b1e0c1238241145a1e1450f846b138205041f3839488d7)) (q (ReplayFast.packedGroup 6 0x162c69d431b8cbe0e6c2b383891d020c6c2c48be91ee10c6e32f866306360bd4779443d804e197c331936f0736185441d8fa10ae634cc6228d351a6e186c69d843d19fe0cfc77543f38c2a20ec419871507e6204c21f84f68acf17cc2b98d3289ef12941f986150cc2197c12885670b4e009a26ec53916f618746a340278736197c01384dd0c5e2b1226ecb770c2e2dca252c6890cf61c4a1f9c7150cbe1854330820904221aac404871303d61a0434486e904a2538c2b384a50c2a082410881eb0cbe198c9b7839b07e6137471f8f431f16070c75044dd8c2a082410881eb09ea142c26e44f58736197c3318d2b1a5a18745b844dd8cc6260c30a8209042207ac27a84dd10c513d61cd865f1a8a2de42f981c31e9d137633185b10a8a3ed21f9c83b0422103430a820903d60e6c32a86631b1a39147a38ec11f423e140e18b7516b22de459f8b7116f616d41f9885b05be14e438e92fa87370e6c311866309ea1374271897909ee0e6c27a86230cc6151427584dd11b513de440839b8cbe198c1cd861f09a113d6311866309ea3d94277896a89eb188c331854509ea3e6c67184f71c0921c635687128c47230c331865f115e1344311940910e23d947d684ef0eaa3e6a311c6231c0a1d5427b8f9a9187198c32f88af09a2137427584e909c6230c3aa862328123df2461c845106623943ad48af915e230c46a84dd09d6138c472cf6b11b7338c70448d5915e1b9c4618f9b09ee38142778ce31ec9230e3aa88af8c3e2206311940910e23eb42718f7c90e313ec2748f6489eb21c427a84e91f3521c67d684dd1f7d188e3118e1909d63eb2311c50109d2381230fc6790cbe198c9b784d3264a187c7be85011bf5187e27d84fd1c31009e32f802717062de430f8b88804f197c31180271a69218e5c28b74835b0dfc0d6414b8712052a42fc73f07a51dae455876a862f0c5c411945681771c7c05d48518a0248f2426c5530b85083e10782071c811fde0388d888fe3218c3cd843b10251f3e21794908f7b02ac37982d68f3f068c21b889c8f230f7ca064785883e503a18ec40f043a0c74a0247678dce1ab435e89210022004c25184d70e321cf499086ce83770bcc01981bb16651a1e343867f0da91b06025832e8a9b2a242a68b68865f027419741fd844607f205dc631017516be3608d0a849309242d74079849201e239ec2490f9d1c6612491a0810f092404341e78492079a380c24918511bbe124948c8ddb0924a4541238492048a370c2491c791b661248aac8d8b0924440469384922ff2347c249291d058e12481628bbb09242ee4195849206520d0c249034118e6124952482570924095412f849204ba313c24926a9186612493b48c23092472b45fd84924fea2ecc24927c1153e124931c8a7f09244d2453184924daa0afc24902bd055e12481568a07092438c449984924b92015c249005511e6124869288d711ac16e945c88d745b417090ae88b7116c85a445d85e60bd4881445b85e60bd4888441b883611e222ac4210fe1112638f8700882f0a3437744158f9626c20b6c04102d90fde6a1884c87c31cb430843ab8d3a0eaa1edc15922110f6642f8bb0874710d45ef43a193e208021c7c09f21790dde0068e4886d300347b4434f801a36fa18ac00d1f710c4e0068f1286230034762430f801a39ea15ec00d1c0d099e0068fbc84cb00347cc4261801a3eca123c00d1f8508de0068f8684670924185820127ed08a62248f58839310740e441ff959246920c8c4550db1025e428908080cb18c403240278c723a0a011cbf322f100760a381e8800b0804122801d032207fc15c91e5040206440ff8027012e0014011868b06624e3c52886ed14921354525812d0fee293a0ffc027012e00143768005012e1a2c01184d5025a00741008243048a27fc5008a07097a480c8ea830d245d009e0ff8097141a08cc00e854f13f62824a57890312be08a4002867f0d161c4c4ff83770c5618645018a07282a009a0ffc01d048a08040c882b90482459c33f868b0e260992013c097000a1a3c0138e0b0c8e06949e388170b3222720c8c247048a00149f2819103fe091c122800527ca290c1008247048a00149f28191148a153c51c83390e3e28ec00e82291cf21bf44fc4191848e091400293e51476007404b820100461a2c3768e511486135413089f9147204b41988a410c32503a00ec097048e091400293e5003a08dc0c8841303fe1bb413041918a9e025c002801d0322294452486ed0a62292a130ca43147a14c451d423793fe025c002801d141214fc2988a0d0dda2802119c097000a080419c938f13f5007633f801d0e761a1c367401d812e091c122800527ca008c345801d0466099c3768e51046e13540968261147208a452142678402090433f868b048a291438982b9293108de1198097000a007415e80ad048e09149f2820100461a2c3768e5109aa04b41308a43147a28ec52080cd257e0f64133401d812e0af41238245000a4f9410080230d16039c9c7834f0dda13540968237003a19fc00b89210402090412292c704c228e41988870857b091c122800527ca08cc15e938d069d0af604b8247048a00149f28201048219fc011868b002e1bb4728892109aa32240968261147228ec1988481036a099e3248a3e84c308042098a4914a2292c2818a4e8467) (ReplayFast.packedGroup 6 0x212209cc027043904a601387f7094104965c5843c80b30ff41ab8b20804f01642598059095206743318e891f12009c02c8663033a3a240928dff0076151439d87551dca3e4c17d84ff135e06e44888f85110e13645f3412581ce0672013c05908fe009c23083f90ad6086a030c067055650b202fc25d0251016602c8787033901660ce805900be018409288d11d3a0acc331866104e23d7c2568f6b1f0620ec4198221027e39c43aa837b1efa20447a087e30335049633083df168d018610b8661041255045a3405f80b20fe433081391ace173c6b14059804e118410b82090cbe0d5402c8dfb00be01840c4859f151901861aa819d00be060c71d8495070639c40b5802708c2267c7b880fd15be222449986631d123d7c645836d1e15017e3308b4680b319845a3802708c2267c1aa8f7103ea167c71d80fd006e15a40de8475042e08240b58189024a0e0c4448e71126608e443480590ad2009c230899f06aa3dc40ce86631d123d7c645805f00c107d60138461133e0d547b8819d042e1984420866303ea38ec7448f5f0b6217341bc818306360efc7858f2711c2234449d8e9d19160e742ed8cd283eb0d54330802708c2046c05682170412084432f85cd07f607d41f98f7c87f70d5424a802708c2267c7b880fd0236085c33082090b9a225c0c4842b070639c20dec091011e06f21f9c8070c9d086e4cf8f8a833b0fcc0ce821b1b61067623f84a903390fe60138461092a0fe47c18e5f0ad611dc7e943f9892a009c23085810ada38ec23b8f708437086c10483ca87e7086c10484b1033a0f2ea0480ec87371dc423c40619e16018474e419d833a36dc25b8f5e83f71aac0fd4061855201821aac0270926118218dcf27042e21041df8f0b11a223743684155a646242446c80fb0ec639cc34e932302aa24341e8930285971afc28942218cc212c46d882b313860a3476f41fb8dd2202438841c38d3e35f20decf6509b23aea0cdc19b0cc235cc2e78d808337179c33085d51ae106665d6944f0d910556991803f059504ee36486a1289e2eb2080c76d020104e633085e70baa3582080c2e506a9037619c8e78804f0e6c30a883b0422197c09c813b1892351406e83f9004e070c2088155020213143f8819919ce2de4681819b03f6353a0cdcd4f0442197c6a287c5186e23ec477943507f6325c15b93ac82ab04ec1cd81c3004e03741fc85470cbe35143318d2d1892198469f8655097e35440a3843908661f046818ce710a6066c0de8b051a9e1e8c0fd83f307d20f7c5ed8ccd08aa055447f890311f624fc47c953f0b6e14342ff41fb842e21041e283cb077e33320e1c0270c2a082410881c3098e12fa0e1c83b10662fe2013c6150422009c0fd81c281bb185441d88330422037418d88130f36009c0fdc1fb09ed0c6e06e813b073610fc013831b028206f4582431b81ba185421f80270f36169a06ec13b0736197c6a28615042e082410888410cc612fc0e1814701ba07ac0f48d0326de169c1b9837f1a9e0efc66683cb13723cca0ccc19903362de421b8ce6837b19842eb8d3e827713dc1cd86150422197c0de831b037a18541048211027607ac9628139042e159c6cd88451066039c3ad8787283d1376680861b1a110fce10b820903110c6e0fd831a837b0fcc2e78b84827306f409c81b3004e050409c81b3097e009c27a839b0c2a20ec419853918923534582871d043e157c681833f083e1e6c26e880e8abf04e40d984bf0ae6009a29cc13903660e6c32f88630c3a188a0e1c39b0cbe0c6c6a28d510c4234d209cc1c3037a04e427bc39b0cc2045226ec6f70e850c6e18d862d0c2e352a18dcd3b0c3634ca0e1c1bd0736009c0e181411515070e1cd8b790ba62dd20dec6150412084418d81e9037a070c1f9c39b10c617445be41c38c2a0844104831b03d206f4431865f073618743db41bd8c2a0844104831b03d212fc1f984f5073631246a68b790e3a070c0de81c11bea137437b843b1a060cfc3a144dd8c2a0844104831b03d212fc2da8026897f0e6c32f843d1aa235143148b78887b157c5bf861b16ed0fce30a821104120c6c0f484f50736197c33183f309ba260a1f9c31b1bb20e6c62483f30d461c4c37488a887e721cc72d431b87e60c6c21e86150cc2197c128802728121c9221ec83b106618542ef431b87e60c6c72d839b042e197c3318d552a1a12fc21e855f0df6352c6988b7f0c2e14e469d8e4b01ce366c2e98b0a86370fcc32f839b0c2a084418d84f71aaa1624a868d51189235143148b7901ba340c19f8efc8b1318541f9831b09ee159e1cd84bf0ba2159c30d8d568acf197c6a4455f8c3a18d46a544f7907620cc330865f0abe203a18dc3f30cbe198c9b78615107620cc18d85671f5a162432f866326de0e6c10b950d1aaa10f437d8d4b1a62187429c8b7f1f36039c6cd84f71b79159e1f9831b0ace0e6c10b86610cbe198c2f98d3d1a8e35146958c470a72187c6a586350df62ddc7df80e71b36188e2e98b028c3f18542dac83b106616222b3c615107620cc7e785670b131e6c4074573907618543f845678736085c32f86632a1a355421e86fb1a9634c429c8fb50c3a039c5bf8d9b1b8613de0ba8b0a887b311c30d8c4c86370fcc1cd86150412084432f802703d610f42b38fcf06363f3c1cd8615107620cc4078fd30fc2))) (q (q (ReplayFast.packedGroup 6 0x11e4138828121f243d438b87db0a7e06e440987ad11a23fb4019829b0a3e15d42bc90ed09164272196c6a30d7e0cb2331c26b0bf9019e06980e500ce2f5c9ea8701034e056a1a6c34d06551986313826c8c531ff4138426d85ba0bc405193ab0fd2338c8ff8629269a3ca49008755094e09b2314c6290145197e2b787128c5315bc1a69412853f084423c86bb012a1c5a051c65f2922028a13ccc7f0ece04a2051c62905f20a7c05182791cfa0b7c8b78a5b0d0219e436a82b30cab408425b9409235118a60518279053e39f48cf82e322ce296c34086790daa0acc37b4363a812465a14fc65f014609e43aa829f29a2338c136865506c60b7c33086288c23001430846618566002c253916a86c7028c14f8ce329a2195432f875504da0d8c25a901486c7028c14f94d119c6195432f875504da09e4159800b0cc10a7e32f80a30e36533c3748363178e0a7c00980190cc5197e3e287b70d46197a3e2c0a31cfa1f1416f82f90f8245ba3e2c0a31cfa467c17191670f8314a452d47b784f22ebc15980a30f8a0b7c3db94d119c61f0480647c584f22ebc15980a3202a1edca688ce30f8312dc32a47b781461de635188f70e351dc6804833f0666321a3b4c27108f11d9e0d194e28e4b0b7c17c916e8e37206c16f82f7214119568cb82df22d1028e13c82f105ba0bd417980a30ca91b46a04929681471a8c05194910cbf4e345f686ce81470b7417882790146534467191ff0da20acc32f46d185e2028ca6882dd19c647fc5d78755096609b2051c6a305e21fa4a6786e906c6004c00c80a30cc60a7c38946638e3603fc5d74655a40e43dc52d86810cf21b54159850b8da241c214fc74d299e1ba41a380a7053d0ec61d882850436538a149c23501e509e6285866304f20a4c37b450b8526198c1d386550e4a39f2149c6550f7a09e4331919b074e0a4c3b3918714b6039c8ed8681233a3a4428591988ecf195433183a71cfa533c37480130032028c05382d50d461c6c3a187128cc7195413c82f50cc61d9ca68907129a21b423b3c66305e60bd41d3865504f243dc392c0f106c61d5415a8bae8cc70bd41d386550f7a09e4149872529a2461c52d80e7253a476c340929f1d224a64285c50b06ba198a392c2f305ea0e9c32a827921ee533c37480130032028c05382d50e361c943a1c74d053d1c9617a827905e643dc31386548e372ebc04587550e0708c407946f7a02a502425b91968da350247e843638d7e0014a6786e90d46006405382d508f20d8c3e8840a86c3010c03383608cc72ecc5e7436194b6027c340836105a5195632a827922ce0b8485382e3233e338c8cb8e6104f219548b382e1214e039c8ce82e3233e338c25991968cc3129c8cc465584f20b7417a87e9240e338c8ff86550cbf12dc81d465584f20b743f482f5240e039c1368ce3096647fa327c15b04b91846308840c84f30bc416f82f905ee09e48b790a119c645a432780e7096e4032327cce322d212cc8b6464d8d4655d4367462f83ea0a22314c4b5201909e631482790dd20b54a6780a7004a0014351871710c2025410886bb0bf918a613c86278dd2233a310cc910666349214fc0050d961a8c3a9821108f109e614f80f9013e0b4c52d8681230e188417882f90f7a0e9c1ae82b5204209e40278ba284f30be417891b101f2115c1b080d104f201cc037852b235a189c10d80c08c4f03a411891b30a16343c66083d115e10d86002802b0512069c1b088c486bb027c1698005008601fc34988c506ba00aa311c011009632dc14446218c420bc416f82f905ee45948c994d121490a7e1d388568527188414c8293053e455c03090148c43462416e82f505e647e493e94d121c506460c88b648c3f45f496d92508c3b1a6c180955701fa43622b1cba50ac6493230dc7f90441185ea438b9a8bff081c10c80f2829b053452a89c707a228ca2f8c73f027d177e0c8854c8bb72f2c57187688baf343c1e48cd08ba70f0435d86ce8ba332ac92145b7959e16da2e7c69f103916dea8892288b6b140c2e144838072120a126d115213244ac89483010dba09322d8d0b305ad11be2378a988b5f4644912828d23a51626149829922b5008e4b6802288d750f4056846b22f20b9c8f6401d803a1102202c40505b115ce22b8cca8acf06ac0d3802a8abf1a8c4fe45478b2a293229cc3c907ae333a289c23929c51436a04878701e113de88384db99b2492426d923c89eb150c988412b845601f40d08139019e037c09581e889b30814a25415b88a2056c09c44c78462034c09c44c589961f4c8ee852a897f1a9c36a44ad8d422eb2035c06f00d604e2153c0d5054e313a24ac6bf11a21d4c30884790f5a05aa249c44d046a1cfc069831b275a52441ff80a708ef42cc16c416387ba058a230c0e9042d115622a817902ea445a22ad01302ee3fca18ecc5d0f39009e013831c887b009c3fb4437804e16ba215c0270ecd0fee01385f087f3009c32643f3804e1f62124c02704910f7e01387028707009c38d4355804e341a18dc0271e990476013811c8503009c8454271804e413a12ec02721e108e60138d7a8443009c6e64095804e025210ec0270ef1086e01394de842f009c3134111804e0442108c02728e5082601387c883eb009c9e841bd804e0a020dcc0272641067601393508337009c982416b804e) (ReplayFast.packedGroup 6 0x16fc5d741dd803600cc35781dd041b1d5450841dd803600cc35786d30d7e0d3200dc2570d9600cc157846703ba0a946b493f300362bcc28580f10f7a150cab6820d0caa0b1c26a84ab07521274036810328861f641cd8e99197d08360198d69003655b40ee82f905ee419c7f8401b84ae00cc15293f30d960abc23381dd1ad2095400d820d185e1b4417185dd2812038407485430d8e12ac3e2812904161b041fd872304be0e6a106c25700660a949f980250d960abc6b48255000a558c04f8a5b05a61a24378851108ca2b3447985130ded06461e88af68037095c01286cb00660abc23381dd054a35a416f82f9032230bc76791bd2086115c3e4820d0eb203a42a18129093a31fc13c820b0d82040c00d872322460e0c0b991f7073a2b6a106c467159a23cc3ad8a5f0cc220bc430822d04620f04106419185f2095c01982a527e6009436582af08ce07746b48255000a558c04f87bd14b60b4c11e86890de214442328acd11e61d6c31086f710c20dd411c87232812149c834908d08ae0642293c2f90a4e115c2ae914d0a9a05cc2e9c42515f915762eb84b50a3e452421281731511149e94284b5251d11963ac80e101d205ac06087b50a06086a1b1c4ab075105ee398861902f60b6212bc1dd00660abc1528d6904ae1194293855d0a160c842e983630db22bca1b1c32105f20bdc22b90b91fe20d8c1ba90e1073a331c1998c708abb149c0ee80331ad2157434086bd14b61f243e286d10956502436347c9806635a416f82f92426410c255940924190b8e75a82e31ead0fee08e8139018222843db882084bf05cc12f83fa8f8b1f2490045dd806635a43688e5d096a1f122aec03304ae1b3a293c033054a192a1d4d29905f643ba163d29705f643b2136c5270faa0ea425a82e121e507761638033055e0a946b4825504ae0014078832108ca1d5497a85d322320aec13681dd0d7a2f942ae906124ee12ac93c41dd84da0b1c0198d6901e21d54152825722320aec12a92f51d7e077429384b70fa909b623282c7006635a40788755054a095c88c82bb055e0c842e9825525ea001417b826d0d7a2f941fa855d853e08c4a2180cf0bb90fd67f590e50956439a136c033054a095c1638d6901e21d5488c82bb04aa1f4c2328ebf03ba09b2163cce3006635a400282c70eaa1b2c56688f30fe2144c1fa823d0fed0fd612a825701421b9c1fa93d90d8a11e42ae8716858f00cc12b87e900660b1c6718d6904ae2b3447987f10a26446465c91db0d021fde25088b88fe3081c10c80f48fd3227c38946d9806655b436c87708fb30cc4ad0844598f20f2456a41918bae147c21284450321175e6908afb0a6a175a3ead0ed05c247fa3e9cebf000a39d439a8ebc8def027c37b47c985c64a623e2d56d0d8d1ede28a936c8ef316a42f2429f853e04823b3d445168d17d62fa8126841b1a1428f820d084a2d4a2dfd38d0b7d1cd6098863883bb533c0ee83468def296c37886f68e4b0fe41f987168e373afc75e41dd85a2077237bc6c52a460b4a36cc7bd11ee1352368d07105c640ea363d1ff05c64a5a136c26d0cc310343ea81dc8cab41c417d8fec8c43027c46282d28a4f40ec1708fec84db09b419f89068a3f332c1e88afc88fb1b1c23e450b8a160be417b90ea8a17438c17d927c89ab3b0c17d8f108833028426a80c10d024db417843fba07605cc890429f8bb60cfc14f439b95de0cc4563436385f20bdc8758baf213e1c8c554426d84da0ccc1b1426d84da2daa1b1cc7d08322d2214fc62106660a7a178c25b055a04e40af825c853f0f44638426d884a106469393bf19bd08361e88a85083232020eec00504ae0e6a051c2870dda057c09c403385e2028c073803303ba1bda102caef067e2c1a0eec2f10146039c0ee803305f21952051c0a3041a081417881dd0a16027c06993f3205a0cac0638735053e1b4a106c1dd0a16028c18f82f1040a010c04f86bf0556019c23b420583ba0bc4019820505f240548ce84b506c5081681084b92365077605181dd27e60d320eec1dd0eaa09b20f5c20d040a07aa0eec2f1014607741fd93ad01ca0cba1fdc1dd05e2028c62c8dc100861c0422980e5282607cc1fd81a7021e4f2438a41dd85e2338c01980b683af07740eb81388a1700cc392885488573c3c060434d81a615bc1a6421181d20842197c72d1b82010c3808453000a0fec0af88d085e300cc73e871b0dd21a8cac482f105ee00cc73e80a308a60014857850b21521e1c7f2832f095e42ac83e842b0a4d142e01982f105ee42bc28584b51fc9142e01982f105ee42bc73e80a3065a52ec74484a721550cbe01987791cf90bc60198e7d0e361ba435195890066028c19794bb233a142c17890148a173a243c39199094e465a197c0331cfa09b419690150eaa0bc601984b9233909b63518c9e8067028c17882dd05ea0bcc01990f7240e027c069826d27e60cac6e980c7047e142c14fc839000a010c072807f0d261b64205426d85ea0bc401982f321ee1b4413680e705564a7c00584a7253109b625b90708423012c230832f00d500ce051800504da1ba4330872d006607cc351875304224c34106829e84231d543a986a303e61cb43748453000a1afc24a847911e60842115c22b122500ce051866127e6028c330872d04da1ba417982f108a6001435187530d7e)) (q (ReplayFast.packedGroup 6 0x9402c8755010a030404d8e910496210c10a85c684970874042802d00b24f64264802505560aeca68801b0922037c072875328121b34365813904961bdc09186628497006c29c84350372103ca2285bd06e219442d285e4843b01643aa802d28121b2c3f8824b043a009415482bb29a21d5447987f1159a144ca0486cd003613241b38723024610dc45c424b80b21d543f8802d2812096401286cb003621f415a81f3043b08b452f88b883e71d5447987f1159a144c3a986cd0d96092c10e81f30dee504c29f870b0c5e0cf40dc421d8a7210d44c5872306ae0872125c7530d9a1b2c12586f70a7e198a125c53906c606e202cc02d04b2009436686cb00b20aac159807f010a039407380df05761d6c125882f075202f41538330875300942648251018201e404f86f5168e1eac30287ac80b300b4a048259004a006c02c83a9168e17941fa81e503be0dfc2d643f585520aecaac9409015a1b3426486f706fe0df40918861082a024c27a816b07df4dbc37a8718875300b412c86cb003621f415a825b055a0ea411680bf017a075445d806b18fe2d1c116825b055a373c29880d305110ea65a3802d29c6006c02c86f710c200943ad80e110fa048c12c82b504b60ab40b582510d9609ac3d9836505124eb4230839b90b20e521b1c7190f660a2416793ac80b300b4a048259004a006c21a843300b20aa41b3837f06fa0aec1b1838f07521ef448087670ca10d8e1708ca10bc9016600d80250d9a1b2c15a8b470866538c264844f207a0a2406993ad08e20b3c02c838f00961c6423c839502d61dcc3ac8acd0b890cc63d78b4f048a1eaa153ce890b560a9ca4f87ad0f5502de05b82f5066241ec259908c866312dc25c92b084b300b400d8259070e01341c48241168e0cc4a0480250d9a1b2c060809f014217942d685a90aa61554328847902461bd2198c02d2812006c1c382df89be179212ccd690eaa23cc56687f119c6013436588b914be08b49ec823d039f144c63f402d804a1b34365801b0a9a03c419087310eaa1d6401680d3275a4fcc87e83e1054a09d415493090bca0bec024c921091a004c00a82e3217a0e540b5876f0b2a170c3da402d8a9a03c42a187550d9a073c984802d18fe004449084b705bd00b62a680f10eb20094398801b0eaa073c7db87b102d617942b493091d7e0c8436682fb1242004c246802d05a609641f783fd02ea2d1c25885c3109a16542c7845b16be198402486d124cd0bee16f84ab0d8e0b7c255877f05ea44120e7c54d01e2150c3ac87550e623afc19080250d96006c152956d05f631fc24e801904720e241c381cf0f7a1ec4169816b086a16e4a2286510b523fd44748c95066233fa0e7c01b06f6040cab687ad06c60e6c2f281cf0b52154c26942fb8a9a03c4ab6801b06f61d543d783f505f64a1483484ab2515153603f802505560aec6b4854d1f6e1ef411e8c7f05662b3c3d7cbbb0f5915363aa8323004a0aac15d82b31ad21b342a68e890e6e08f43de87ad0f9915363aa85ff1ad2006c3c382dd048a1ec437481b90e322d1a16ec2dd0a9a129c23541dda99e0774ab280cf027110de430843702d51eb63ec8e6b03211bbe05e866f0ddd1b4609286d10f5a1ebc198863b16d11f4605e86ee812f2a445758ad31646025c59547b18de21ec23e4cb2f1bbd1f1602180a100f2140c08885c48d27040c5a342f38d26140c09c42e18fae2f5216ec2e105ba0bcc86147ab8f5647f416e91928f570bd47d846c586de103c0d581a70d8917f608e80c0886f10dc25187ab0bf915362a682dd05e643023d8c40105a91ebe6818331192d1eb6691833119651cc6103821901d91c8e37b882b0a72103a37bc4411c021cfa36cc3eb03151b460928b4b192e18ec65941f5871e0ffc0fa41b18caa04740d846c785e63f7a330c22d03d107d60fa825c88c7118c17a8fc087a31fec1e8465581d2038409c45dd9cea10cc96e4201aafa3afc73a822d178e1a0412e41bd90c208043fc81bc84031cb4185820108a61c2c430870d0ff20cf40b542a387da0f4c56782a327e5175e22083fd1d1516fea7780ec8aff4f5407583b90271157611e88ad0bc91536476916885c342ac170916a8a731b94293c7d108f1147e217801a8a1709ac3d7847885c7016417144d5912614e42ac44678a3e34a222ec37d0035064666281911a41115e2d685a90ca2154c5a343fb82f205dc80343d1900a05aa1e0c53907a232fa1d4c3ff03aa11021b1c363276605d41708fea8707160c2c2857f25710d8e84d82e1223d0d3621b84a0867b1ec43d6847885f30c2c1008453059a0ffc0ab813885ef282c78e42e385b21a241b242df88ba4002163c6ef13661a243da426d8616080422982cf07fe11e412fc13904d605a212ccc57212e0bec88d425780b24b3c2d4421d82d6103c10e87b480f70c2c100845305b2140c03d41dd87fe029c478407b87fe04e2019c7f9100605aa00dc0330036077403d86a926ea4dc400985b115e501ee0ee803300364e643548d6926ea4dc4008807b297631fc12b82c706c6195212bc03300361aa49b881dd00f64dd400894bb18fe35a49cc82f905ee440c8398ff083bb00cc00d939927a6096419e801303ba533c12b875504da006c01982570eaa09640ee8013299e0cf49e9939905be0bdc7f390c1096a431212bc1dd0036) (q (ReplayFast.packedGroup 6 0x9e36686cb106e048c02c84408037175c1f4825d0569002e005802d027d002e013802d0036031c22980d311ea4fcc396800b0d461d542b7939101e203cc24a81bd045a1102005c0c727e61afc9d680d308a6009c016801b001608c4a2081a92166020c26382f9014e0b62005c0c7004e00b424981dd0546002c5dd41dd804e031c9f986bf005a1b5435486a701e24c2487e82fa832310cc1ef40c7804e00b400d80c70d461d5407883231422002c3c381910462077416e4191805a009c078800b142253bc2d882dc82af155c2e1412b86f635a41c384d92881031e013802d0036009406382312166064c095875902ae35a40718fb70f620b541ff844f02d60884489815b0f69055e1188027003603b45e38fb706f60e1c26c412b804e03c43818d6907c5031e013802d003642cc23785f1046a0dec7db82d7178e16fa051c1570ca9009e051802707ce031a05bc49100964ea2013c0a30462031c016801b016e2ebc22980250ab60ca4a0989b30d7e1c241c783ff07fa009a05bc0a30462031c016801b016e114c06993ad0636027c1ff8476816f00b442b40a3803600b409580b7014600942ad94131b8225da05bc12b003e028c09580c7005a006c229802506520fb4a0983b3071e219c0b540a3825623d422980c7005a006c9d693f30e5a0e3c04f80a30d4615bc3aa81b911e2125419e92e907d9028e00d802d0256114c06988f527e64eb404f86bf018e1c2405b822d03aa02fc11c80a2816f031c00d802d0256114c39693ad071e4fcca71847d02d61d6404f80c1009e010c9b980b6825700b409f8191089a04ac3a9802d012e006a0c8c12b018e006c1be819082570bdc00d84390256150ca718c7f005a4dcc073940904b104ae17b80251319031e063802d0be1031e09580d308a600b41d0801b047e083c11680bd03aa02fc143832b27e6031a143c6bf00d6028a11fc0d30d461e649f1832a841f04ac069802d26e6006c10780c70656504c35f86d30cf21a9c6e082d908e2538c1fe8043050e4ca42518258818f031c11f420f88a64eb49f9872d071e027c35f847129c6010c143820f0eb205ac1dc90b317b21952107d347159a20bc4308362825700b45d782f700364dcc1d0940902560b043a687530eaa50249b980ad0f264fa404b86bb055a15dc1468f72825702f40f281df017e083c370815702550b060169409175e4dcca71942d0582039c2a18c7f04b10b0601682f7175e4dcc01290b30eb6296c41782c10f5625b4a19853b079d0bde016846e83e330944794191805a2ebc3a99373015a006ca048093012f1a8c85986d50c361c5a016c02d08ba025a016c02d046a3614012819103e2025c226801b0a52019400d83870751064604b802d00360e1c17b808907d60ad435f801f03210bde00d809706fa00b411a8d85012e006c00f8371070e0094226852900ca296c5a3932905ee027412e82b501ce25b404d8d2e85ef00b411a8d850cce006c22682c3105e025c00f838703360ad400d837100962d1c99482f68337037c0cd849885ef367c59c4097805a0f9417b802d08d21c54012809703e2006c29483331ad20ea68128fb6866708d42268bc283e320540f842f7805a0bd64328738812f00b404b80890db1025e01683e5005a007c04b429f8706454204bc02d046a3614226829f00fe037c5a386670fa200b411a8d85053e14a452d8d690036113403282f705ea1eac161884b08d202b40bb809685eb147c016429f805a11a411a8d85003621f421b82b50d7e0bd405e81d5086202fc38a955905e20a7c07080d50a6625b217ac437005a0b0c4258469046a3614056801b0e2a0bd42178097812e0ea41998ad115ae2b0c11186350df64b0a21bc01b005a1aa421c804d046a361421b80e1004a1b3c35e80c10a8a02842954437803600b421c804d046a113456685fc8753025c1998a82805b00b41f4802d0752092a1f1cbc71f6d0ea601683e9005a08c4044801b07520e1c15a825b055a0f8c13a80d3042e0094a0943e3805a022400d83a9070e0ad435f81908753514c016425d8d7e097219fc3e904970224795421d856a096c31182ad0922193a104c4790f6a082402c86f6840b09c414085a883230f8c118808926964e8c15a821504b9048648987b481b70e1c0c540658d463e745f688030ff20d52016c0650d4600b432f83a880cb0ea403282ab0c95019609083a901a639d4016821d2612009415d82a904e62b3c2ef85db067e06442ed833f003610440bc820501b602cc37e86330f72443c22d80651016119a10ecd69054a52ec80f412184960aac325824b005a1dc409080e705660aac6b480251e3e0874294810314b616ac3d58023234a0f5c21b424b8752009415d941301a6114c1258211055209dc152802d003614a436789b30d4a3f12125c3a9004a0aec152824a85eb115417a83fb2a3d0ea601683a9024110de297853d1a190ef652d8022875317b478f4363877e0d5c220433187760ef40af8837067a028437a431f813e3c54aac42a7863e0ad214fc4630f5605cc17b411986ce0df408c42599cce0bd4805424b805a009415d82770d9e1a9c05b421d805a009429482bb14b60a7c3d5419d8d7a435a02cc44f02d60674293402d968e092c12c802d2812006c0ef81e5041e087406f80e500fe016421f86ee84972d1c365821d005a) (ReplayFast.packedGroup 6 0x9a004c027011206443658027011208c400e8009275a03841f4821c804f00740a6800b195a0074a04816f070e00243a88759029a0904026837b0d9a0dbc3aa854301c203a4152833103ea0b7c1bd873f0482538c37b80270d8907d624886cb0d9a002c091843f29c609449ec84a10dea11e412f8da300b612ac77041f399c606d20b7c14d02de06420dac00b17e905be0b7801d00122d1c2f283e50369073e0058cd6836b06d43ac94090ea2150c3aa837d06fe0d9c23686cb0d9a3804264802705c20fbc02c41b58ea21d5421f843507e905be0a6816f0323002c2868bf482df053415a887d0e7e1b2c366801d00124eb43aa854301c203a43a88759168e05bc01380bd03aa02fc178416f84b60ab40b587190f661bd43178011083105366b482b300124eb40308693003a05343a6875305661cfc36586cd01ce002c0b787170dce08f40c88ed500923bb20c8c7170dca1a243378085003a124467180df01ca01fc004816b02721ed437785bd0e460dc41b9877882df05343a68753003a338c36586cd01ce002c3fc833b0e1611e41838eed0966016a0a6c2b300124eb4030801d01be039c072808500fe01ec011873f168e040c0a680490e5613d404d88350a62030203dc00b0f75007600e807b011203fa03dc01d01fe35a403d40af80163abca6a8de480f7007400493ad00160acc030873f0e920174159873f0d96561c19185ff0e9a1d4c3668e15047a19b42d587370dce08b40a6823f08f1017600582b30e921b2cac3846b1d122eec024c55911260f241eb81770a5e334200ec04901e2150c00486c3275a1b34365875106f60a943ac873f0d860e1ca26801b01e214b43988ebf064210441b78389077605dc00e86c32ada002c02e894702d6103c5a385e500f616e42d4407b80162d1c2f282590f72213456a8aed15f62c9443b8b1e80bb1ee40b74049801235a4361401d8016017200dc00b23c648a417790cc8013006c00494d127e6007413b872d048a561c78781f2803b5344069809f0dd2022404280e500f62d1a00dc00901fe0acc00486e92aca091436686cb2b0e1d4c3a6847901e2092c15582bb0f620c1a004c00927e60aa400493f300360aac13a80d308a6007411882170315007600493f301a60f849f786cd00360aac04f8277048a00749a38f0f10c21bdc16783fd08f210ac02583950f2a179200ec01b071e027c00493f304ea09dc06983e10e5a114c12280e90eb205ac00e8433058d00763ac800908a6006c9f9827501a6118407486cd07c24fbc1c7809f04ee1cb4128826d05c60e6c37b401b80124fcc154873f0012034ca2193f304ea09dc1f0872d08a6006c07883211cea150c87e930700161b349f787590b6e179402485df02ee229c05990dd09ca434200dc00905564fca004c2f5001200741f4809f048a006c1c3804d11a5006eaac8433086a0ffc52d86790d02558c1188089056a006c41781f4803b0cfc004c0092ab20ffc52d8689230e027cab1801d05661ef411e87b1048a02bc566875b039e09aa092d179033248e2057c6cb0eb2502432a816b076a1ed423285bd00960dfc3bc4009803a0acc39887b108b203c43ac837b0bca14b475f83210d9a0f143de823d048a002c5a3837d06fe0d9c0c88fe300122484008801318fe0b4c2e1884d086a163c0929093136e17b4057412595fe04940da40098016187c0b58b470f6617942b4828b0b5a08146cc86150fb606d440c933d116225bc0e190cb001248720dacaff136a17a457741779d4a0a1c56e8aee82df06d40b7861502ee0974592401d803a13843de823d04021e1c15583870b6e08243ac875101c603ac1c385e50ad208f43c38e890516002c5a38bbb05ba0e2c0a3861f1b32177c37b87b90fb61e3c4c888b51d4a206405986c921a108262db8323049a0dc41dd42018d9a00741c384e10b6e1b2c3de823d0f620914208800b056a03c475f873108b20954144852d0eb208044758019091a10d416b86890412511432881b5050e02bc179428787823a7a0cdc0e50335095615a8f29177509364e484d50ac500763de823d050e1e1c744825508221cec145800b054616dc2f28b47177615a4160852d0eb21d4407180eb05ba0b5416986890042029c1b283950f361bdc00e81b30c2a164412681770006223445882f310321b2430e923c85e7097457f424d82de093216ec0850d961b34122844f00b20bcc16887188583002c4e48563049a05dc44942a3810a0914ab1809f2ab2039406f82f3168d0a1e12a86cb0d9a0ad43de823d1e52002c13581f5064216dc2ee85e504b22d1c5dd884d051223ac0088435124219440da8ea683eb55f412291872ab20ffc3ad805901d219541dc81f484d720bc3ac8acd162509561528d690f7a08f43d8841107120dbc12a8861000e4cfc21a875b0c2a5564169852d06421cc400c956d07760d340058ca70016096412e8af715c22c9212ed40f198509660bb81791ff109561b78389054a35a43de87b1048a095407883211d7e1cc422c8759077655b40c882058016347410281b50b5a34e42f38d34832308b40c842058d961b343298651040a5114104425584aa0c7a11fc02704d5083e10a820701260dec6b48184824342cc0c98bc7024207760538bd881b70dec06d41bd85b2420c35f80d681b735a406d40c78e7a184c016c5b902d5))))) (q (q (q (ReplayFast.packedGroup 6 0x2a2095c48d030d04a6138879c824b05840ab40b78106244c3e380b6824345e48e3828f2449025e04b80c780461a8c00490b30e2d025e21d843f00461d543a98009018e1fc404b40c7818e008c3aa81f109920944a71880d015a1d4c004800b01ca037c3c38079117e2f5c0ad8097079e0ebc76a40c780461d542ff87530012025a05bc07d0342159c220408b8cee1a0c3ce4049898e4172021c44106ce0b82011c0090092022c9b98043016e002c01180a7095e12d42e8852100cd02de021800901164dcc02480230f0e12cc033c00b016d010e00490b301160124005809f14b626cc39693f30d7e4f8c3538bf50086019a045c125009203c46b480270d8617fc1918df1001242cc09093f304fe09f42638b4727c612fc04594ef0d4a011416c83fd0aba031a092c04901e235a4361800911a2048e9f9812181e242cc16b8bc70e0653ba075cc7f1b2204a202fc4bd00bd036e0058de51df60c0473240c7818a3ca46e74059828233ba024c0590092002435490b326ea4dcc9f186d500260c849f986bb05ae031c1bd812b06de006c1df885e818f06040058bc92771028e05e80bf03aa028a05bc1cf2479029e0058cfc80b30164024854300121d64a0480a7275a02dc81b94e318fe03aa05bc0f9001619c406d843329c650b405b8b47018e059c3d983c281f3002c7578efb05d2399206dc0db001619c405bc0b72812038407486551226056424f80eb801632d206dc00b0ce22d1c2f280c702ce06b422880e90caa07541288441082a06c2063c3d307da01ea053c00921660384074956314b626cc9f993e304221a940538399072e100c18d40a783ba0ff418d839480b31b0c024800921663ce402c87cf09260b5202cc0090eb2012439886c3004e016420082210daa1a943a8816b07fa42cc2a185e5018e0b5c053801918fd031e361802707fa00249f982cd018e0ecc1f640c78d8609142db839507a6052409a827d0055029e00490b30d86012419082d7003250b46af85b707760f4a02cc00921661b0c02483211d7e1cc402c82d5037a131c5dd40499ad20122036c0a705b20b5c0d3872d0e01012607380270d860124227840107fe03ac071813900121d643a890b3044205ac2bf93f305ae53bc0be87910241012607386c30012038c0758049004d01662a190fd00d9012685981dd05aa0b64229908329de08ec09c40098092002407c800b2ada2fd2004c75501f2049402c80e901c2012402685431e5255b406d80092922002c36582af0ea21d6463f849d02ca01c4a718103036a195410d946d0f6e22840d28123018e052c924924f09c648f20a5c00b05da1e048f540c7801618dc0bb8d0309ba489a02cc3211d7e1cc402c406d85aa0b4c3408f4880b3150c06d8181260e3ca487e80492ada0024a48800500161b3436587510eb231fc036849d003208e40638dd305ae016437885b90296102c40883750ca234742d488e91cc5049602481252ada036c004800b0d960abc1528165033248f417691e68333002402481250d960abc152816501b603e4ab68198836b002c75782ed1df5048e36586cd000a048c40886f50ed106660058c2d05da40d425591e882cb4fcc3a8804d000a558c04f8a5b2ab21a24378851108c9049607c804901b655b40b2800b0249059600581651fd212ac869416580160c0c6164125a1a20c0c91e40db81b60124004800b01f203c4092922b0d664c4a092c0db01f200240059049096a48c207ccd690091036e0058009009255b491585431dae524436582af054a0ac43aa921f2466036c250806d093a00440b2810301f2538c32a946d0f6e2284689817681f3433ca2184ff02ed036e00580f8809304943aa80db036a0aa49f994d10012012467181b903ea002c64141258d9a036c98981f3036a0aa49f98009001619c43de84f70516012406d820111e61884005836b06da366468e81250332403c25a91748333002c17f8199247908069189049096a502491541f3836a0aa49f98009001619c43de823d01b65564ab186cb009203a4a04827902a106d606d8049036a1d540f941b9801648c41009048836b012436680db03724c4c0da4201896a48aa0dcc04901b6502415a85431e52002c004815181f2002c61682ff201e45dc255917481f348b482484ab2455036e004804901b603c202ec32f06c1012602e80df01ca03e4042807f01120024a48800500161b3436582b305564fcc0a894d119c601242288249020605bc2fe85ab041618440dc81f504021a1444983d70ab106e69188191245501260a8805d05564fcca6882b30d9a03e403f8009037207d41008049040b002c75782e51cc90126a4880890d9a01fc002816f00910806005917105ca478a0fac00b22f20b948f641b999c6001400592311dae48ac0b78e890323129c916416f81be039470a823d03221f142d5415185564fcc02e800900160d74338405d856601720a6c00b029a054417e82eb22c10546005815080bb03e42ff8009004e001402e882d10721b9497586cb08f209c43be839080bb0024013805d01a6229202ec16f01f200242ff80270112524400286cd037201740c8ce15047a16ac373871882df002407c8df1004e1ba43a1945e815f5594057414d8016534a07cc00901ce036e3aa8027801603e48b990cf060248ca00ec7f90dca1c5a004c00901b6) (ReplayFast.packedGroup 6 0x74e0ed81d30271093635d83f2805b19f4301802d05024f2a125c82f0495045e13481170812101c3bd8f7e849720dc41f80188493261c3a2423f906e20fc4218018847b1cf4309423b8016433203ec07d0476348c2128b688477108420f8b9084731bfc3c6420d847208345444239883e174a10ecabf1846310210dcc3107923062104c209157108362108a94841330ec1e48c1c835b43348f182eb243d020e0d6808320c50816829824e8403201c38a41fd804a2fd20fac3ad175107cea078c30814f088423c4067814e12dc03341f1950e07e454141e7a08e12dc91041af835e2c1a0eec06906c9073e3c7866b0f1106f6005903e83731c5491441b786964ca20d7c6fb161506b625b84a920c902765f08eac812f025c04e41ab9682065c61541a78dfa02cc08e410f825641da05dc227017501a60878068834306841378abc834317542f68ab683331aac1fc86b6832b1a2426841939baa1a2434c419183224344428923a8323064427d84fd21b9064692784ff21b505660ac88a6831f035414941898c0215820c3c80918d9060e411945a830300249ae415982b251ec86e415989ca06020abc15902ae0d04598418189da43420aace2b1da616340aa417f989a1f9c4da415982b22daa023c5c70b820584023417d8016409a0b7c7bd0d8505b60048165966e233a0adc6190655056659883351699055e59883371691053600487148293002409f4033800e00ca06bc22501ad04f600281e6825f002c0fe40a9884a02a2095c00b0ce104960058cf2824323d42a7411d80160c12089c00b061103fe39784c481c7002c0b640218c02163c33c84d7004219ec2b240d78e3e16ca05bc03d0ec902a6005874a814704d461f40978af6025a04ec383092d025e2c0829e812b342431a8b62810712c493f406d98c217b42f389cc80d3044c09c40639df613fc6f24061800a18e202fc5e11a9d0146318863316dd01262f494f48013025c11880090249008e79486bd0206127200cc50b02d500460968c628013025c008800907d22eac2f38ba680230a2c04b823100460064028806300921afc0088cb700be1b0475f405f835208c403584c70509012601180190516025c028873f001201247b380688093017c8b89013052a455200cc023012e08c4145806104b61afc38482ad00220ecc9f1819321664fa435280190eb21d440b58049275a034c18d8f39013e1012024c25b055a1afc118942d01a201aca2083b129c605642a4401984b60ab411888f300910046011809704620a2ca4d93c30022006406893ad2882030406b93e280c3025c1188023051601849b983811d29018604b823100460a2c00483f70d0e0184036949101520384051808329c6082c04e80948153002404b823100460a2c343832101da033c0688095830e04bc2fc406d80c2008c04b8231001201b4070808304161b040c3408387ee244c5cd406d80124fcc04b8231004622ec4188095066a0a2c859806d064203b406881b718fe020a04ac6eb1819020e0a480830d4e04aa041cc2d114e1394276818f1fdd018604b82310046018203ec0ff187501b604b823100461d54030c0f107ee2b3408e813d030d01469b993750642014202fc29d082e0a6c14c902880a301449f34023812e08c4145807d010601846b480090046113422882ad00d205f4011809700fa08c41458009030605bc02f4023812a001c04b807d004602dc63f809504620024054828b21661a1c43085f91736185c036815d045e20dc35281890b264cfa054c023016e35a4004875518860482011c097051601f4118816f004620fc39481648047025c03e828b046205bc63f817f078a1a1c3c393f31ad2025443080830012056c3ad80e701c604e40ca828b0d0e42cc054886118fe056c3ad852d1736185c0368dcf106e1a9499f86150f8e0a2c0a48819004605341468157097a47848ec84ff216d008e01188a7136a0d6a0adc28b21661a1c43086a300db2e6c30b88370a15018603090b329364eb4069806d02b50596004816482fb3b541468e68812b025c04a8231024b00242fc84cf173502de04b828b00fa08c40b740958012025c0c1828b046201f40b7805f18fe05fc8598687032635a404185f91736185c0928dcf0e3218e401586a5027202dc04a416f8d0e035411e8e150a8619b42d59429105e20d43e2416592ce2e6a090c5af0b1204820acc01100d62284248881682af30e419a8c0a829b30cc19a8c06829702f405f802a8293376c62540c5818a2ac20a0c1af1411035e33b867901ae401410d82d8826b2d142118c6e82472afc3188ab281ff417c63440c78262050c01540c5957e108c5404097801241da04ac39703560d92031c2ad00c60a5c1478d9c80d337b461f83c71841018e1568da9052239a202fc843104e3a2430b405d818a018c15f4023989230345d38c1d18a2017c63140098012008c02e86af04190176011800b01fe0174671875517e9017601180c70e1a218407f80972922002400580e700ba338c091820503ea1d340348e152ad24fa435d8725117e1564209809519ce14d4672412381fe008c6718755012e002c76b922b24620644034c0230d4603fc04b80051d1201a40b7405d81fe039404b802329a201749f940ff804603fc0118097029a00243aa832d0245011600281ed03de011437640a9810e)) (q (ReplayFast.packedGroup 6 0x1454ab441578d462a74367824d17d904ee95b909109564af2071cad1164e2ba40fc8ab881af3bfc2ba8eee80f30854421807901121ae42e28b468137022435c4079815a5024014805b040a08c404d8577008201e477f8ed31dea161c74b813b1162138c4b78ee70386336c3f28ed680f301e40569409013615dc06b81df0012114c2268157055a096c1be81fc81af558c156940900b6038c45588bd00163b24186899319b63e8a03cc20500f250240048f51015a00a478b8fdb106a20f440995630e2a3b247ea87e3048501e60048453089a015ca04805b00f213ec277844d08a6002411880ad013615dc41a8205107a204c044800b08a2092c319862b0f42051c1438b5716a22dbc06b8b9480f3502402d8231015a026c005857b00f1092e31686310d21090e156844f08a6092a04dc2432ac602b4a048029040a0ab441e844f106a114c1c083871026026c76a8f3b1e423acc78187e504970c341f88c848137558c156844f08a2026c77f8ed31d5e3b5c1ce83f10fca32f204dd563055a1144226824b073a026c1868ed11d6a1f942b9424b9e0a1d7c758409b81121144229844d18f631c463b86310135090eab18ec91dea0e041c38f350ebe3d42118c28b029108161c68149070a0ab412d81fd80ca0ad2093c03f024e4e6c24240a78d56029c12c40618e363afc190806083b7076c10a801883eb1b9c43841ed8ec22ed20cec24b0b81063e15293dc8103059c04041778c0222520b4c7c3083a1b8a0b0c69b0409041e0838654825730ec68180b316d104a631d863318d1040e4038128814f218435287f30e161d3431480a681f3040c07c410f8ec603ec2fa41038bda2d1207cc08915010396373850e81930ce45c98448813731cc1e48ac680f701ec19c8db280f702240048523183d01ce03980cb023e08c203cc05b0d2215da032c787001214a40a482ab00fe0ac414588cf00ca01e418594bb01a60aec3fa8d2f004a49049269179238e48e40648041116e1daa03cc065001214a446787870cce02240a482ab00fe0ac404282b30486002c0ac8d2f01aa043c361807b025603e4072849102722d1c0b0809b00f2136a04dc1030a0605dca74809a821f035404487bd021e09b44e485b7031e040c0bb4159877a158a032c0090a52233c3c3808902920aac15880e70a8a52ec146806502b205bc83b406581120524155800901ce14a446782b1056605a481385b702ee040c0324169851a052415580090a8a52ec0738529119e1e1c15882b305160e9c234816921ba48f48bd86a10f5240948f74169801254340b485e9035d05a62f38c4a82870f5c62041318d4a0c72090c2b30291046601c824e822b1d5432640e98b822d1a060c32101da034c1ef409d813a07d2033c27d20590196044811480870024326804280c308b40f6813102860182021c043070201941be811880cb0024326804300ce0e0407480050096048411680c1013e0192090c04b159a03d439a85fc80cf0024326804301d20aa41c0806681d30df4021c0090c9a03a402182af0233009c121410f81aa52ec0b440e9801214a4467940900860aa4157806701d2296c0fe82ba81d302240048529119e0abc0874067811200242a28291021d0196095824280af002c61d903318c9010e15482af0086001c21a82bb00ae0024294806505aa1b0c1214057855e0aa40219409000e0aec21a955900120194033824280870aa415780890012199c294887b00863afc19080e900ae046473a829e823302240698bc70c721b0c08c8ab50aae0682074c0090a5202245d086a725ea0aec3678013033a0b5c36181a080870f9415480890012502407482910bca010c2d640e9a81203a44798acd0a2603ae63f88b881d3502429680e901d6048420880890012002c0128ab5057616b406581e50bda0a5214fc4570bc9010e0f28042853b18840d1955882d3027ca4f4135826a34a42128b6c80e301c40b4429b8b46355c37d8d52835f022400494f1011200240d74295982230fc6258c6b168a168c7234293801234ba146c00b0487022483b42318016090c59e40cb8016022400480ca83a702242f24073801601ca030c1e300c2074a044c00901120a340c5823107b60a5467793670526002c4d141559daa055477f429980121512121cc35168501ce6048c5a8057090c039802a852f1c642e44295801202241469094852755540904291a9761f02044c089027d0a3e004828f01e1066641b882d033104d609a8421083e2e5a0abc1570cd218cc53a428f8a6e03b2146c0091e590a260e086408247048c55c404380861942094c6ab025108f632b865b0cba356a0e4c63b0391022e045955f04790a1ea7a8a8e82f709140bd41bd80121c4a0adc8f502b5036e42981bc815f02bc06d428580122742140c009141903ae35e80ea836303a40d84211aafa08420bdc17b145109fe2228c9084f31c7464e4277971a2d2c0fc8b5a835b002c0d6426f8dda07b2016c593005909b697e85250e66128a135c039211d021e043823c84d32bfc2f385e9161102060408d9e8243048425b904c8243412c258923481034eac0908f290cee020212fc5912abd097607094f284b31fcc3fe8354805b0a040164095a19e48ac273922e80a3014404a4121a7563ca40908c0f0649095638f896884a320bc437423f91ae0d120edc23f0b89) (q (ReplayFast.packedGroup 6 0x3e4413d84b71b95045628085708217145408581950b75015e2c08246805b05f476e4011856604540fe8011048e0b04351802d00ae1a742c082a71c22138c3aa8119096e12b46c98d691bb9046632c86571212243446f894f224e0abc31e405785821a8c32c86571bf238e47ba84eb0afa1a54491891f116a253c31f863d038a1f6c79f83871cde1a7c3aa95310e223ae42ad82e705160462016c247002207f415982c1030200b414082cf1bf212c46d787551ad24cdc31380571cdd0b3e254828085830af4160836885033d741608dfc805b0b5435182d3056604540fe8011048e197432c82d7005a0b3c6fc8f6f012215b406c8937123a11cc36d8280859f091c15982c1059d0b5e71c82c11bad0b563ab88010e290b4e3a79118859f0044166c4b7058f01946c942c18d3a160415342b383fa06047b18065096e36ea08ac1fd0302004408a824685030a0476e426b8cb2195c2759142822b045413542af9bc61f6ca98426b857a09941b4869d0b1a0a9a0fec1810022091c32c86ad03fa09ac08a8265055e0c54844942b2ada09842b48009061e02dc99b813684d7045415e41fd83fa0e7c6eb41fd8d5a197432c956d091a0ddc7218e210eaa562c0fe80910d3e23dc36d828b1c4e11cc173826b12450ac60be8e2c855f196432b84eb0d2a247c436894f055e0ddc2c59142855f014c2cb856901b20982156c6590cae0eac27e858712150a06012800b0cb6195c38987170e761d5c14082a90f96006462f42a98cb2195c63142a789ce1a5448d8706853f12a47c642958ada3dba148c75d0b75015e01c805680e722d44a940579d723d8c79f829512a90046004935d0422002438a8ce30112015c76e800b004a0044148941306be38e4a7280728523196432d865718be46bc63140578522039c10880090e2a195c14c93ab053e015c234804302910a7e25b8da48523338c13283690112091c14885870aea163418a82610d720dda148c2110622449c48f894f00121c543ed829102ae0c52148c6590cae138c31e40118cb2195c0084247848e0a447f0875505223f8478082110cae1c54012941329ca015a14ad327224d0a4614882470cba01946e8829f1f0250240078e1d1f5e00bc14a8f00853f019425b8dd0852b002c3ee42919f2a0a5474686a9052238749898f81095635a46e842919f2a0a5474682911ba212acab68f80852b0a7c7c084b705290a8e27284c0853f0a7ca048e1c853f0a5414f84b11f290a7e14a8247001e3ebc0dd8f00852b374414a8e1d05231e1c7c084ff05210a560738246852305f4780428780161e1213ec065008509ce42794e684e300240328043027d09be00586fb17a5096e91e84b700ca41420adc0d304e60f541ee82bb064a056c03286a9054d041e4048005014d00a6014810683bb00a40ee425580523ffa053c029014d0186014806082af00a40ab41038052040a0cec0290339010e0148042818300a4060402d805200b20ebc02903ad01a60148068833300a40cc4033805200ca00cc029003108ae01483d0836300a40d842218052195210cc0290c510856014822a80d700a4035420f805209c2103c02904410446014811083b300a4298416b805205aa09cc0290271072e01481d1018e076421e41b58c6a088c70f93690395064e155818a830b41440b9912a82fb02240be417186064e120aac0090401049e1cb82590725035e06b84b1095241b206bd291096e41ba065c06501e102be004864c8127112c12a407b801648a417691e280f3540c031c171151d00a603280290432081c1e5405b80ca03d2014c05b00f609f476b80ad00f200a40498f0504b2018c790407b855a096c227884701960d1c03d802901ae002c057826f04f9035e01482ad042a113c10384511d5e3794769807907e2024c71582591ad23b540c28da3073a05cc56c40cb889e114c13e80ad00f255640148093036a02be156844f08a209640658eaf015e3b4a065c25901963ac40318eb281970ab422784530ebe0c341a48f02815f0fc476a839d1829016e143805b012601ee056827c80b709f412c805b050e02b40148d6900f638cc0318e3080f7113422980cb00f605cc0318da680f7113422980cb02ea36a2031c44d08a6032c00582ad08a20e7403d8c1680b70a1c02d8e2b007e02bc0318de50052024cab18ed3071209647578eff1ad2083c76a869d0b1a55842168da280c7016c05684f300c63bb43aa8290815f0a1c7158295015a02bc02d844f089a4fe41b98eef01ae3bfc07e869d264624344b781271a2e3382057ce2b00b6055473280af032610a20aac15500b50a5602d8029012605561c4825902a90a4602d84fd09ce3bd4773880d0abd0a1e03c827d80ca1cc2137c0790125093e276824e84b30abc0a44253855e524a127c3030dba02449c294810171093607e82da8327160c02d4073801201ca092c1250df6213c9c9403d8d2e00f40a940218042163c2478013002a064a11cc69b127a24cc45a89890472094a125c69b04a5090e04f934084731bfc67041098ffe194a083c109020d07b634b87610af20d0c49e8933116a262411c896080ab163ca2a403d916225bc459803d0ec201540f641af835e022400494f6833701e40cd421780f2085a108c0090c4d08360708210840b001413740c5841a03120c7c6a9031d07f63aa81648387) (ReplayFast.packedGroup 6 0x163c70880531c06003c6fe84b10f0e364a036c02100aa01b46eb82470022385c32c80731bba07b4046c17d1bcd01ceab6803480db0f3401a4055a81200d2029c4e9215900d601a805300aa01cc017801100d901ce01082c680a7014c25b8e3900e600447bd8247006a3dd43f08697011a263c4c88941116a026c04b8f248137196c32b87b902f217ba04bc0111ef6091c12c837d1d1e39ba046c78d039e1d8c3dc910c80e700d425b918b048d01b60738da500da05f2029c11b006a004432b80970b5a014c0ba8d3500aa0194036cdc709f6372a02ac02f0042015c6fc40538112195c58a4035805e091c32c865b0cae00d4029805500da38e42c2808901ce36bc0ba8b15163a154c58c406d80aa026c01a4055848e00440298f7b0d2e3dbc14a80d91266262402a932d1e7d015601a805300da38e40258247052a3dbc06c8937123a01541218eb9224e4f647b1406d848e014c14a8f6f01b224f44488035005e03f4987805781ce36ba02ac2470022014c7bd803503ca3cfc3f182810cb2195c631864718d1014e029802f00aa12dc6dd84a9059e36d202ac4b70022372c272817d1b49014e01a80e7005d00d601780210022091c70b8df9006a375c01f858d0076380c027c4b7009e364a01dc2a31236109a01ac021006a3774010803b008312dc6c9403b8042091c2c0803b1c1a004470b8697024237bc3dc80411212243446f896f05461e2c1488e028083008412380410b02004470b802f084e380c027c4a904f637f201dc0410042004470b82470aea00ea01ac021006a3834010804f070e37ca027c2470aea036449989890042004470b8697265900d60108593070e013c01a8e02809f00846f985930cb2195c3008177014a378c08b8deb07e233da01ac0210022385c32b84e500ae34d2017c247006a00bc2c08368806b00d401082bd0022099c123803d06d2013c029826101b224dc499891d131251542ce8377137e04dc12181e50622449c6f4826480a700d401082bd007a01541b4403b81b208e44ce4035848e0044133869700420af418a8181005e0da427d808d0ae209844a5894f11be24341518485095a4c8c1328035061e0ddc050834f0482043424c8148805f0084a0482bc804300bc123801104ce00ec1308021062a1f84156836900e60ddc2cb806d061e1acc02940738b16046413287e10a02195c144894f12ea1e9c18880ab0de625444c781c1006e1a5c54d810f0ce60c4c0b88b8f026d01b62be8072804300bc123801104ce00841b4803d896e01941a7402180760984010858f04ca0624ab9830e807700ec1b4806d062a03fc2ce8377007a55b418740ff80760da42b680d9127a22d4ab9932b061d01b6280808c807700ec159402f848e00bc036803b09fe26741358247005e042c036803b0d2e13fc242890d129e045407f8247005e042c036869709fe0a9c0a9817d1dd1054e32c86570c02351207fc065096e371a039c1150fbe254a036c247005e042c12781fd2ada01b415780ff00e6054c0078f8d0f0e12c46e3415382160b5401740739cee3e94721811500e6054a07fc59719dd01b60fe824f021600bc123806d1f3e036449e8937116a253408a8fa5091655b472181531ced01b60fe802f0cb6195c00782a927420a64266806d1a7e03fc1e685a681ff196c32b864305b101b614c80ff274208bc036819d090e16d2154c6590cb6195c6b5800f0507196432b8d77045e545a0fec24f0216091c01786970cb2196c32b8f6305520b4c7b784750ec2036449e893510da231c43582990a2a3d740fe8e9b059622545368d6b1d720afc36f8de10cea0c2c35a82a505050b2e1278f63048e00bc1698f6f053214547ae810b01b224dc4a681151eea24d443582a90cb6195c30382d70c860b2c6b042d78cb6195c16b8d3f05b335c437c80091ad90b5e7ae8f6f01b224d443582cb857e444c0fe8e9b00d60b2a169c10b005e0b4c7ba82d58a02195c1608d34847b197432b823d0aa63562169c24f1ec600bc32c86570c0205dc75c82ef18c50b3e28a82988553091c737802f0216093c7b1802d059e3dbc2808f750602180415442cf807208e406c424f8216091c01784ed049e00b2160c6590cb6195c69f85531a89093e32e8443123e21b406c8923116a093c995956d1cfe0abe2c793a0849f13b432e8443123e253c2b8886d01b225bc34b8fc703123a14ab985971ca6093c7a9836f04b23c6479b87b92a8d062632e82ce8217091c2b48181021616042f18cef1ee9042e2b4802f048e0abc2c082c1091604341698f630b76042c0c48777290e1792169c65d0dba13b422188df12e20b3c737838702e23cfa167c4430fbe248a160c5690b0216149d08e38855f0abc2c08294856713fc4ce42af8ad24e82140c00b1db909ae0be8ef0849b196c32b8d3e83fb197432d8b00832b13b427f8f62830315f412341198122197432c84eb225a09aa017c01102323dec0c0801102323dec0ca802f09623e420cac011048e16142be8e5909163f5a017c01102323dec0078fab005e06066e586a700220464aa48f7a805f024400881191ef6091c32e86590d4e00bc261891f10da253c06c8fcd0302065472c402f80221a9c01782470cb213ac244848d1fae39642c78175049a3f320cac26b232a3f5a0c0c59700a5046600882470d3a16041538fab0952)))) (q (q (ReplayFast.packedGroup 6 0x7408d818b07d21b52010c6bd00ee007408d802104a6062a010c00d0002004402682410d7a1a9400e817506d2197432c865b0cae2c645868b1d0a2a126c04385530bc900760008011003a0084a9a8e38804300740448001004202f4000809f0142012c0088351005216841bc838d07163dbc7b18eb91e1239bc0808f3e8043004401692f70022000402580291ede0de41c28f0900423c92014c59917f500861b480210002012c082876d006a24f44718353073a00a40158e9a805b008400081df000a072a010c013007e004200ec4b700ca002400980111b6a006635286bd0d9d005e08387148027003400984a906d1004e00980e70001004e00684a9096236ba006c0110d624c4c000c0010cb2195c006803b0cb2195c0068d650cb2195c0068001005e351427e80130032005a009c0130cb2195c32e800d1aba145432d8d6b0002004414f859105050066006801d0022196432b8d451146008200bc6590cae197400680531ab9003632e8657005a34b432d8d3f02fa006400b8615003a004c0088783001a20a4412881f007a00e428d8047236a339c02786431aa210743f589a71302353c18c80091a99013e32b802d00be34d2023c5910c0616e4084816a8073195c0168017002200e42c88054807300b401c403d8cae00b432e8d2d002e004c30085150073195c32d8d3f045e2bfa016c00900260a64017800109fe005c0098011005a132c28a82c5007900b6017800109fe139c00881551f55006600e86570112018a00bc0090cba195c00b8d2d0cae00e400b8d4d003a2de40088047003234d4160860b1442066407b802c8033195c00e8089160a2de40058019023e38b2023c657002e004c00e808916f20044265851501ca00b4a868ca90cb6195c69f8a5d00220b043cb930b04160a5a00bc0110042039400b4039803a03e40448039003200bc023804f02fa3bdc0e08e2c809f0004017801109fa008400b8f530996061a01cc01d00320004017865d0cae2e046968b0d007213f408f8e52808f006401781bf038a394a01cc019000211fc32e8657047a16946ac402d803200bc72c81c11fad007601c80190cb2195c0168d97003a005c6a281a504a9007600c802d03de004432c86570d56202438b801d0dce509c027402d8022055401c80130002014c0d28645005a011c0be806d1dc6147410a8ca880db12a4000404780260004023802e80a7004c000802f0cb2195c6a2804789ce13fc7d5851500790066029801900da0084008802f0002139c27f8fab100e1dd43298047100e1aac0f18005011501b6029865700ab34d432b805e80a7011c00c80110cb6195c2cf85990042182c30688370416532c69f40478032004432c8657008e167c027c0211a89011e32c86571aca000401dc4811a890086000802f09ce13f47d240198076006400b865d0cae34b400985150076006400b80210022011c70d84cb1952195c52e824d0022521c3528718808f004c28a803b0032005c12680210cb2195c2e085c3045e20dc105860f23f63592010c03b0032005c00980110cb2195c2cc824d004214542e085c3106e082c3078d44804300ec00c80170041006600c800900221b9c636879b0021006600880130dce013c35580470ee64f2c70d838b0c12001400c85d92231011e00880130dce011c027c6ab0ffa1d5c38740478002004c008803b008e145c01686e70d56013c40487f3000a0062027c0130dce0262023c6e70d5608fc38b403d89523e4201dc0110b3e000401680130072145428b801103ee167c000802f008e08bc41788370716040c002803b09fe32a201dc0130a2e000400886590cae3f34352856b03b6132c6b240398532004a016c65b0cae34fc2408d608043197432b8d2c802f000401784ff09fa3f5a009c03d0003002401692f5002e004c00886b10a8e55b400080210cb6195c36785290d7a1afc0ce832702de317a010d2f50012005c05382c880030044016802f007200841328ee900023eac3aa88090a522efa000c01125ee390c0778fa50382002c32c86570a021e1c6dd8001110622144a788b30c7e2ccc2b495731ced008600892f7004238b4077804f1ca50086008865d007603bc01085690b2a04647e3854b126e247422191271fae3b2c3aa81fa8077004452680110ad2166c08c83148073004401686b125ee00bc077956d0912151c2b480390076046427582b0807719647218f451cee02dc7cf40398cb23a147298f53016e3f1a016c0110d4a00e47ba8369005e014c01685011ef61d5401d4053805e00e476e8f751ec6013e275817c8073004401c8f7b04020da401c87551ef500e601c829906d100e6017803906d214547ae84b100ca36ba01ccf63032a013c737801100720e2479f404f8cba110c49188870602120a01cc65d1ec6110c49188b5110e02440ca8011060602e471c838d1cde00e412540418a0205f201fd2f71eb900ee37389fd058a1fcc40487fd000a081c1db914f047e145c10c402f802200bc6eb82cd25ee37e201ac76d020a1542017c02f1c0600d46fc804f057900be01a8df9007e00bc2b480110076385c02081551c21010601a8df909c6023201ac02f0ad200442ca86b11c1a03f42a5893d112255246c980311c4500be0328021008237e2010ca4d002300d49d0802100aa004470b8035005e091c2b4806d1c1a) (ReplayFast.packedGroup 6 0x224565852d00a2328c332400d800600442f4800c8023022400485e9165500362968089001203145488b230e4e2be2002c009002e54342f5804c80070014044800d002208c4032847b029a005400d8025000600d4017828d0246493a017c00d08f60224008814d002a009405e803500ca08c400d8003004e00e4104821d043600bc31881cb027500e605e80bf00220534032815f04421b041fd403580123db40448011002e409ca7c86f90285000e05e80bf01c200247b68089002207840eb850302be087400180170df2086a001c089041200440a682310366009c032802f051a2adc828923d2256172c001402f80ca0fea012c06504620224008814d002a006c0048f6d08f608b42968e7500c23afc06980cf01a203542088433007a18541468025005e03dc020402fa81e2ac460180bb188100960f98c48803721f44f640038012000c445888d10f222c45b386c92392063c8bd40158022002400a950d002e17ac14d40158016009c12d400d802a0094005801b001a00e403d402588f6015c146803900123db400880270a5a48a4910950d001a00940bf8c30804b1be427d89b51881003600880392452005c0329047243e077c0064015848a08b40328089002a00c43de84330346018414e822101c202fc460918714b601a41ab802f00e2013a00ac011042208c4032800901a60a3473a9229017a02740ad8015057637140bd4015817e09141168025041a09d400a803480af08b4032828e8083010402b822501c5015e02b82791cf1010661d8d23191a07e466e400580ca05240028042806b08cc3768138802f02240d78268801f0104637400d82ea003a002c0091e5a009c12c86a5001a1af4090837f002e00143cd805b156900161bf8009027e0f9401386a5001a001401a405b8016054201ac6bd024200d406b40058012004409886a5001a1af435d8121208a0e141bf801100b60a840f580750009016e12f80e880a7014c2fd85f304c5005e004801680b3107c03c4017802e09f40b6405380a6389202bc71f01b9015604480090f9101362d1804c80a74074a104035818a17b401a404f80120972026c29b1895012e0c18e78808f18c45f74045884a088c31a86fb04de208c371403b8df209ca01cc009007500ae46688ef0055006e01c823b0036002c0d687cd244e0e1c00781c1008a55b491084fd0e2a004401440458eaa006a01cc039003501062f58abe807f213c37c81c8802b011400a92f511a2020c0a784f103a50096004814905561c240238045008200fc03782130d7e1b3c35381e7001600941cc81a1156a0e540b38256808f0a940a440458d4a1afc006404182920f34155806f0e12084c1018041042e020c040814e80830aac190403f807e1c2435f81a905560574037955500b2020a01fc7090d7e064c0d44027801200fc3539409001202bc00686bb0d7a04fc13884892ada55242a385c1231e0dfc01381a0807f55b43539549194900f606381e8805b0324016403b80221c5201ac1350145003e01a91410076445c892803d226e00fc7fe9409001e426a01fc03d0f0e44da01dc03d2ada44da01ac035007e44f401cc75502ad00d68928035213644fc01f913d007645043aa803902fa13ac0fa913a8073019401c8ffc8077449401a909b008244fa01ad409226e44fc01f913d006a44940be84e32276070c01d4035a27e502489b914109f600d201fc4b900ca3ff201ec0651ffa11fc01c403b895244e201cc4b7226d00d60be9124801f06ec258913b2272003c0be84f9227900c6aac80c0805f1a2410582130a060774168840c800b08b40998005029607bc0a28204805b09fcad08a588057065c15c8316805300a42f68b7c8053022454540018002024a010c00125f50076000822880330004a564013800221d2008c009045a004c00c80bf017a038400e843f000a00443cf80210052205c0938251073212940ee816327a5008600c801301ce008402180298f36074a010c01d087e08b40cf8011113a06943cf8019000a052c00980e101124e3c1f6806700421e6c1b6851900ba1732010c009003a10fc0104011803210fc00e801301ce00240088385008600860b288168023006405e843f000a004c0e8822d003a067c0a5806b0396051c07380890012052415a8dc5071a205c12884a5002204b45e8401d802600640f28649017a02fc00280e103ae140c04485cc8033007400c81e300ca018200cc021003239d2010c22d029201fc21f8044803b08b41478149010a01fc21f813c8027004c0654019887e4b52009c019017e004c06f80d125ea03aa00cc22d00b5004e009822d0112002406a814901ea0064345867f048223d438981590281004e116800900260a4c06a814901ea150400cc01d03aa079403f80d5017a02fc116849903b20444136930b0031007603f80d5017a02fc116800503361a3c0ec889d04da191c00cd35f03fe1a046c3401381e6035414940118dce06f2000c0010d7a0044352800d80121b3a000c013000208dc00680e71b69003625b80130002004400695351eb90036000800d06d2015c00680211cde00740ba80290d7a0044352803106d20064ac386d50e761d643a88f7b05160a1476e820f0d36002c23c8f970db622ac45985f702c224cc44787db0f3a15a4001854b0c763dbc2c88f7480531af400886a500ee)) (q (ReplayFast.packedGroup 5 0xc0448005159614b4346802d00a9001631280018292000c0048005046a0f9416183a70e0a212c208800f002a00447b680f9001a1b5c613852d1c3e25644bd889912ae23bc4af863504460194223816912c606d43e181970e4238a4056808f276200dc07d80ed016a030c43f8013117a23646f08c93074a0002008c015001e00141f283a70822019411a8705003e00c40018089002e004454a8b5100322d82008c235003e1c1400883e5003a006c642871f025e33aa00ec08915ae1c7c097826880372f0400cc2b900ca40d40bc91e2802f14b40448009002e006c548801915d5006e2968009044e006c5ae87c3285e00a200dc0650a5a002400c801b01661bfc38a8aa50372046c0c24019803205a200dc00919d1006670f8959113218d461e82ef12c5005e2968089008a07c411380171046011c01440178a5a089c2f594c304dd0056004800507ca019411a8705003e00c400780030586212c00a83a70822006400d8cf90df606e438a80168037000c002823507ca007c382806500620e9c208800f0586212c00a8019000614b4004801b195e2d2c37d874512fe25ec64d841a803714b4044800903f22f8a00cc0650a5a02240048b9119662c9c6bf8d8119f61c7c18c821f032e0ae44c2897d206a478c44d802b02e6500c0e34017800614b4004827700ca41448f78089002e05e457440178112002415c8caf15a2325c10f8016802b14b40048f6d01f230ac6068c690e3e005200bc173007d00563e1844718ce0c64010897d0f461e944778c5f183a06dc714400f800a0f941d38411058620bc42582350e0a007c00180890012002c7b680f9001e06ac6158c0d157231a463387c30e3e087c00a8c51019a007460e80191342002c634950d02fa04a4a9c4015846a019406a80ed02fa02b401d400f8a5a00141f28003001603e4111817d0c6600247b683a70822003437c804710461d02006c089001d0016146828b000602245658005001a01f400a80091eda35fc5c68d1f0532036c48188f900a623f4464892b113614b400485091a9a02cc31d80a928b602c428285070d921efc6a040158006003403e800501122b2c145852d0532142400a8b691876348c0958d03109e12ec31d80170e8e04944c2897f0f7e226c49588c912f602c40e6850502261fbc6a085ce802f213c411871f0fda32344d393ab11960adc08e40158a5a2174124845e801b000c002800d002a0224565852d002e006c0128c4d0c662f4c4da871f043a056c60940258a5a02240248286803714b40018089159600140068015002e17a454a4017802e03e401484210c62012a00bc6350846012a00ac00907b2) (q (ReplayFast.packedGroup 2 0x23f446481a704d100060038001004e019404490770bca002c3cd804303cd001e00280010006022483b80070746002402c868c800f022483b80050006001c0c685e70d09001e00583c50002000c013808900122eec5a385e5004614541ac87b302ce529c0d88269012a001c019822b0321002600080072826) (ReplayFast.packedGroup 1 0x19409051a01940008bf480070194078800182920014001808900020adc83b868d00aa01e4005841f2832)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33918 : (runProg 6 (evenMask 217) (s33918,get4 s33918 0) p33918).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [44, 47] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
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
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  intro h36 h44 h72 h86 h88 h90 h100 h102 h108 h112 h116 h124
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33918 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3217,Z6739,(R u1 Z4 1)⟩,⟨(R u79 Z742 79),(R Z4282 u86 86),Z7435,(R u79 Z742 79)⟩,⟨Z1482,(R Z5315 u86 86),Z1482,Z1482⟩,⟨Z2326,Z6070,Z2326,Z2326⟩⟩,⟨⟨Z175,Z3375,Z6849,Z175⟩,⟨Z964,(R Z4905 u86 86),Z7644,Z964⟩,⟨(R u36 Z1723 36),(R Z5450 u112 112),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u113 Z2530 113),Z6212,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R u1 Z423 1),Z3617,Z6997,(R u1 Z423 1)⟩,⟨Z1095,(R Z5023 u102 102),Z1095,Z1095⟩,⟨Z1944,(R Z5720 u102 102),Z1944,Z1944⟩,⟨Z2775,(R Z6399 u88 88),Z2775,Z2775⟩⟩,⟨⟨Z602,Z3829,Z7218,Z602⟩,⟨(R u90 Z1328 90),(R Z5168 u112 112),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u44 Z2150 44),(R (R Z5871 u112 112) u124 124),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2961,Z6567,Z2961,Z2961⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u63 Z3237 63),Z6762,(R u65 Z28 65)⟩,⟨(R u15 Z761 15),Z4343,(R Z7502 u88 88),(R u15 Z761 15)⟩,⟨Z1515,(R (R Z5350 u86 86) u124 124),Z1515,Z1515⟩,⟨Z2354,Z6103,Z2354,Z2354⟩⟩,⟨⟨(R u65 Z227 65),Z3462,Z6902,(R u65 Z227 65)⟩,⟨(R Z994 u52 52),Z4929,Z7728,(R Z994 u52 52)⟩,⟨(R Z1814 u100 100),(R Z5490 u112 112),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2551 49),Z6262,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R Z480 u26 26),Z3668,Z7071,(R Z480 u26 26)⟩,⟨Z1171,Z5050,Z1171,Z1171⟩,⟨Z2016,(R (R Z5748 u112 112) u124 124),Z2016,Z2016⟩,⟨(R u63 Z2821 63),Z6450,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u79 Z646 79),Z3873,Z7247,(R u79 Z646 79)⟩,⟨Z1355,(R Z5200 u86 86),Z1355,Z1355⟩,⟨Z2182,Z5970,Z2182,Z2182⟩,⟨(R u63 Z3023 63),Z6608,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u127 Z3258 127),Z6786,(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4494,(R Z7532 u88 88),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1550 u86 86),(R Z5372 u86 86),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2374,Z6138,Z2374,Z2374⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3521,Z6936,(R (R Z298 u86 86) u102 102)⟩,⟨Z1032,Z4953,Z7801,Z1032⟩,⟨Z1892,Z5600,Z1892,Z1892⟩,⟨(R u113 Z2632 113),Z6320,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u90 Z501 90),Z3730,Z7116,(R u90 Z501 90)⟩,⟨Z1200,(R (R Z5084 u86 86) u112 112),Z1200,Z1200⟩,⟨(R u36 Z2047 36),(R (R Z5805 u102 102) u124 124),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R Z2880 u52 52),Z6496,(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨Z689,Z4062,(R Z7308 u88 88),Z689⟩,⟨Z1392,(R Z5243 u112 112),Z1392,Z1392⟩,⟨(R Z2236 u108 108),Z6006,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3127 63),Z6650,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨Z113,(R u127 Z3292 127),Z6818,Z113⟩,⟨Z926,(R Z4618 u102 102),Z7593,Z926⟩,⟨Z1631,(R (R Z5406 u86 86) u124 124),Z1631,Z1631⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6170,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩⟩,⟨⟨(R u72 Z383 72),Z3560,Z6969,(R u72 Z383 72)⟩,⟨Z1079,(R Z4987 u112 112),Z1079,Z1079⟩,⟨Z1928,(R Z5661 u124 124),Z1928,Z1928⟩,⟨(R u49 Z2719 49),(R Z6366 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u79 Z551 79),Z3763,(R Z7188 u88 88),(R u79 Z551 79)⟩,⟨Z1273,Z5137,Z1273,Z1273⟩,⟨Z2131,(R Z5839 u112 112),Z2131,Z2131⟩,⟨(R u49 Z2920 49),Z6538,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z715,Z4138,Z7375,Z715⟩,⟨Z1426,(R Z5284 u102 102),Z1426,Z1426⟩,⟨(R u44 (R u36 Z2256 36) 44),Z6042,(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,⟨Z3194,Z6711,Z3194,Z3194⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3221,Z6747,(R u1 Z9 1)⟩,⟨(R u79 Z746 79),(R (R Z4298 u86 86) u112 112),Z7444,(R u79 Z746 79)⟩,⟨Z1495,(R Z5320 u86 86),Z1495,Z1495⟩,⟨Z2338,Z6076,Z2338,Z2338⟩⟩,⟨⟨(R u72 Z184 72),Z3412,Z6861,(R u72 Z184 72)⟩,⟨Z969,Z4910,Z7653,Z969⟩,⟨(R (R Z1759 u100 100) u102 102),Z5456,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2534 113),Z6226,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3632,Z7012,(R u65 Z437 65)⟩,⟨Z1102,(R (R Z5027 u102 102) u124 124),Z1102,Z1102⟩,⟨Z1977,(R Z5724 u102 102),Z1977,Z1977⟩,⟨Z2779,Z6411,Z2779,Z2779⟩⟩,⟨⟨(R Z614 u108 108),Z3842,Z7227,(R Z614 u108 108)⟩,⟨(R u90 Z1332 90),(R Z5183 u112 112),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨Z2154,Z5895,Z2154,Z2154⟩,⟨(R Z2988 u26 26),Z6576,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u63 Z3244 63),Z6767,(R u65 Z32 65)⟩,⟨(R u15 Z768 15),(R Z4356 u112 112),(R Z7510 u88 88),(R u15 Z768 15)⟩,⟨(R Z1522 u26 26),(R Z5356 u86 86),(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨Z2358,Z6112,Z2358,Z2358⟩⟩,⟨⟨(R u65 Z238 65),Z3467,Z6907,(R u65 Z238 65)⟩,⟨(R u116 Z1005 116),Z4936,Z7740,(R u116 Z1005 116)⟩,⟨(R u44 (R u36 Z1820 36) 44),(R Z5495 u112 112),(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R u116 (R u113 Z2571 113) 116),Z6280,(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩⟩,⟨⟨(R Z485 u26 26),Z3675,(R Z7087 u88 88),(R Z485 u26 26)⟩,⟨(R Z1179 u88 88),(R Z5054 u124 124),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2028,(R Z5752 u124 124),Z2028,Z2028⟩,⟨(R u127 Z2837 127),Z6458,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z657 79),Z3878,Z7255,(R u79 Z657 79)⟩,⟨Z1366,(R Z5205 u86 86),Z1366,Z1366⟩,⟨(R Z2186 u108 108),Z5982,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u63 Z3037 63),Z6622,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u127 Z3263 127),(R Z6795 u88 88),(R u65 Z65 65)⟩,⟨Z864,(R Z4518 u102 102),(R Z7544 u88 88),Z864⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5386 u86 86) u102 102) u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2393,Z6143,Z2393,Z2393⟩⟩,⟨⟨(R u15 Z317 15),Z3528,Z6944,(R u15 Z317 15)⟩,⟨Z1046,Z4958,Z1046,Z1046⟩,⟨Z1897,(R Z5606 u124 124),Z1897,Z1897⟩,⟨(R u113 Z2636 113),Z6334,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u90 Z505 90),Z3741,Z7135,(R u90 Z505 90)⟩,⟨(R Z1208 u8 8),Z5091,(R Z1208 u8 8),(R Z1208 u8 8)⟩,⟨Z2104,(R (R Z5809 u102 102) u124 124),Z2104,Z2104⟩,⟨(R Z2884 u52 52),Z6506,(R Z2884 u52 52),(R Z2884 u52 52)⟩⟩,⟨⟨Z694,Z4098,(R Z7318 u88 88),Z694⟩,⟨Z1400,Z5255,Z1400,Z1400⟩,⟨Z2241,Z6016,Z2241,Z2241⟩,⟨(R u127 Z3152 127),Z6660,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3317,Z6827,(R u65 Z118 65)⟩,⟨Z936,(R Z4686 u124 124),Z7604,Z936⟩,⟨Z1655,(R (R Z5414 u86 86) u112 112),Z1655,Z1655⟩,⟨(R u49 Z2510 49),Z6186,(R u49 Z2510 49),(R u49 Z2510 49)⟩⟩,⟨⟨(R u72 Z394 72),Z3577,Z6974,(R u72 Z394 72)⟩,⟨Z1083,(R Z4998 u112 112),Z1083,Z1083⟩,⟨Z1932,(R Z5677 u102 102),Z1932,Z1932⟩,⟨(R u113 Z2733 113),(R Z6371 u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z562,Z3769,Z7192,Z562⟩,⟨(R u90 Z1316 90),(R Z5144 u112 112),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2136,Z5851,Z2136,Z2136⟩,⟨(R u49 Z2929 49),Z6543,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z719,(R Z4182 u124 124),(R Z7402 u88 88),Z719⟩,⟨(R u90 Z1434 90),(R Z5294 u112 112),(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨(R u44 (R u36 Z2260 36) 44),Z6050,(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,⟨Z3199,(R Z6717 u88 88),Z3199,Z3199⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3225,Z6751,(R u65 Z19 65)⟩,⟨(R u79 Z750 79),(R (R Z4308 u86 86) u124 124),Z7454,(R u79 Z750 79)⟩,⟨Z1500,(R (R Z5325 u86 86) u124 124),Z1500,Z1500⟩,⟨Z2345,Z6087,Z2345,Z2345⟩⟩,⟨⟨(R u1 Z201 1),Z3420,Z6879,(R u1 Z201 1)⟩,⟨Z973,Z4918,Z7688,Z973⟩,⟨(R u36 Z1770 36),(R Z5462 u124 124),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2539 113),(R Z6238 u88 88),(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3641,Z7036,(R u65 Z447 65)⟩,⟨Z1141,(R Z5034 u124 124),Z1141,Z1141⟩,⟨Z2001,(R Z5736 u124 124),Z2001,Z2001⟩,⟨(R Z2801 u86 86),Z6422,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z618,Z3849,Z7231,Z618⟩,⟨(R u90 Z1336 90),(R Z5189 u112 112),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2168,Z5951,Z2168,Z2168⟩,⟨Z2997,Z6595,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u127 Z3250 127),Z6777,(R u1 Z37 1)⟩,⟨(R u79 (R u72 Z789 72) 79),Z4366,(R Z7515 u88 88),(R u79 (R u72 Z789 72) 79)⟩,⟨Z1529,(R (R Z5364 u86 86) u102 102),Z1529,Z1529⟩,⟨Z2362,Z6118,Z2362,Z2362⟩⟩,⟨⟨Z256,Z3493,Z6913,Z256⟩,⟨(R u116 Z1012 116),(R Z4941 u86 86),Z7752,(R u116 Z1012 116)⟩,⟨(R u44 (R u36 Z1827 36) 44),(R (R Z5504 u112 112) u124 124),(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R u113 Z2575 113),Z6298,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u90 Z491 90),Z3686,Z7098,(R u90 Z491 90)⟩,⟨Z1184,Z5058,Z1184,Z1184⟩,⟨Z2032,(R Z5795 u102 102),Z2032,Z2032⟩,⟨(R u127 Z2847 127),Z6470,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z669,Z3882,Z7270,Z669⟩,⟨Z1375,(R Z5213 u102 102),Z1375,Z1375⟩,⟨(R u44 Z2191 44),Z5992,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3062 127),Z6630,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u63 Z3267 63),(R Z6804 u88 88),(R u65 Z69 65)⟩,⟨(R Z888 u26 26),(R Z4538 u112 112),(R Z7566 u88 88),(R Z888 u26 26)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5393 u86 86) u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2398 u102 102) u112 112),Z6154,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩⟩,⟨⟨(R u79 (R u72 Z331 72) 79),Z3542,(R Z6949 u88 88),(R u79 (R u72 Z331 72) 79)⟩,⟨Z1069,(R Z4962 u112 112),Z1069,Z1069⟩,⟨(R Z1918 u102 102),(R Z5630 u124 124),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R u116 Z2695 116) u124 124),Z6346,(R (R u116 Z2695 116) u124 124),(R (R u116 Z2695 116) u124 124)⟩⟩,⟨⟨(R u15 Z518 15),Z3747,Z7169,(R u15 Z518 15)⟩,⟨(R Z1256 u26 26),Z5101,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2109,(R (R Z5813 u102 102) u112 112),Z2109,Z2109⟩,⟨(R u116 Z2891 116),Z6518,(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨Z702,Z4110,Z7332,Z702⟩,⟨Z1404,Z5263,Z1404,Z1404⟩,⟨(R u44 Z2248 44),Z6027,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3163 127),Z6670,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3326,Z6837,(R u65 Z129 65)⟩,⟨Z941,(R Z4696 u112 112),Z7611,Z941⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5432,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2515 49),Z6196,(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z3591,Z6984,(R (R u72 Z402 72) u88 88)⟩,⟨Z1087,Z5004,Z1087,Z1087⟩,⟨Z1936,(R Z5694 u112 112),Z1936,Z1936⟩,⟨(R u113 Z2744 113),(R Z6379 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z577,Z3810,(R Z7203 u88 88),Z577⟩,⟨(R u90 Z1320 90),(R Z5157 u102 102),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2142,(R Z5859 u112 112),Z2142,Z2142⟩,⟨(R u113 Z2943 113),Z6548,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z723,Z4210,(R Z7410 u88 88),Z723⟩,⟨Z1452,(R Z5303 u112 112),Z1452,Z1452⟩,⟨Z2295,Z6058,Z2295,Z2295⟩,⟨Z3203,Z6729,Z3203,Z3203⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3229,Z6755,(R u65 Z24 65)⟩,⟨(R u79 Z754 79),Z4326,(R Z7490 u88 88),(R u79 Z754 79)⟩,⟨Z1508,(R (R Z5343 u86 86) u102 102),Z1508,Z1508⟩,⟨Z2350,Z6096,Z2350,Z2350⟩⟩,⟨⟨Z218,Z3452,(R Z6887 u88 88),Z218⟩,⟨Z981,Z4922,Z7703,Z981⟩,⟨Z1808,(R Z5478 u102 102),Z1808,Z1808⟩,⟨(R u49 Z2547 49),Z6254,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨Z455,Z3651,Z7043,Z455⟩,⟨Z1154,(R Z5043 u112 112),Z1154,Z1154⟩,⟨Z2007,Z5742,Z2007,Z2007⟩,⟨(R (R Z2805 u86 86) u102 102),Z6435,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u15 Z622 15),Z3861,Z7239,(R u15 Z622 15)⟩,⟨(R u90 Z1340 90),(R Z5193 u86 86),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2172,Z5959,Z2172,Z2172⟩,⟨(R u90 Z3009 90),Z6603,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u127 Z3254 127),Z6781,(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4470,(R Z7524 u88 88),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u90 Z1538 90),(R Z5368 u86 86),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨Z2366,Z6131,Z2366,Z2366⟩⟩,⟨⟨Z272,Z3500,Z6930,Z272⟩,⟨Z1025,(R (R Z4948 u86 86) u112 112),Z7765,Z1025⟩,⟨(R u44 (R u36 Z1836 36) 44),Z5587,(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6311,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩⟩,⟨⟨(R u90 Z497 90),Z3703,Z7109,(R u90 Z497 90)⟩,⟨Z1191,(R Z5071 u124 124),Z1191,Z1191⟩,⟨Z2038,(R (R Z5800 u102 102) u124 124),Z2038,Z2038⟩,⟨Z2855,Z6486,Z2855,Z2855⟩⟩,⟨⟨Z682,Z3886,(R Z7293 u88 88),Z682⟩,⟨Z1387,Z5219,Z1387,Z1387⟩,⟨Z2229,Z5998,Z2229,Z2229⟩,⟨(R u44 Z3087 44),Z6639,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩⟩,⟨⟨⟨Z88,(R u63 Z3271 63),Z6812,Z88⟩,⟨(R Z913 u86 86),Z4551,Z7588,(R Z913 u86 86)⟩,⟨Z1627,(R (R Z5399 u86 86) u112 112),Z1627,Z1627⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6163,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩⟩,⟨⟨(R u79 Z341 79),Z3553,(R Z6953 u88 88),(R u79 Z341 79)⟩,⟨(R Z1074 u86 86),Z4979,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1923,(R Z5650 u124 124),Z1923,Z1923⟩,⟨(R (R u116 (R Z2699 u100 100) 116) u124 124),(R Z6359 u88 88),(R (R u116 (R Z2699 u100 100) 116) u124 124),(R (R u116 (R Z2699 u100 100) 116) u124 124)⟩⟩,⟨⟨(R u79 Z543 79),Z3759,Z7178,(R u79 Z543 79)⟩,⟨(R u90 Z1264 90),(R Z5129 u102 102),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2115,(R Z5819 u112 112),Z2115,Z2115⟩,⟨(R u116 Z2902 116),Z6530,(R u116 Z2902 116),(R u116 Z2902 116)⟩⟩,⟨⟨Z708,Z4122,Z7354,Z708⟩,⟨Z1414,Z5267,Z1414,Z1414⟩,⟨(R u44 Z2252 44),Z6032,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3175,Z6696,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3352,Z6841,(R u36 Z161 36)⟩,⟨Z951,(R (R Z4716 u112 112) u124 124),Z7634,Z951⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5441 u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2526 113),Z6206,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨Z406,Z3613,Z6991,Z406⟩,⟨Z1091,Z5009,Z1091,Z1091⟩,⟨Z1940,(R Z5702 u112 112),Z1940,Z1940⟩,⟨Z2767,(R Z6388 u88 88),Z2767,Z2767⟩⟩,⟨⟨(R u44 Z585 44),Z3817,(R Z7208 u88 88),(R u44 Z585 44)⟩,⟨(R u90 Z1324 90),(R (R Z5161 u102 102) u112 112),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2146,(R Z5865 u112 112),Z2146,Z2146⟩,⟨(R u113 Z2953 113),Z6562,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4266 u86 86),Z7423,(R u15 Z732 15)⟩,⟨Z1470,(R Z5310 u124 124),Z1470,Z1470⟩,⟨Z2317,Z6063,Z2317,Z2317⟩,⟨Z3212,(R Z6734 u88 88),Z3212,Z3212⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3218,Z6740,(R u1 Z5 1)⟩,⟨(R u79 Z743 79),(R Z4286 u86 86),Z7436,(R u79 Z743 79)⟩,⟨Z1490,(R Z5316 u86 86),Z1490,Z1490⟩,⟨Z2327,Z6071,Z2327,Z2327⟩⟩,⟨⟨(R u72 Z178 72),Z3376,Z6854,(R u72 Z178 72)⟩,⟨Z965,Z4906,Z7645,Z965⟩,⟨(R u36 Z1724 36),(R Z5452 u124 124),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u113 Z2531 113),Z6218,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u1 Z424 1),Z3618,Z6999,(R u1 Z424 1)⟩,⟨Z1096,(R Z5024 u102 102),Z1096,Z1096⟩,⟨Z1946,(R (R Z5721 u102 102) u112 112),Z1946,Z1946⟩,⟨Z2776,Z6402,Z2776,Z2776⟩⟩,⟨⟨Z605,Z3830,Z7219,Z605⟩,⟨(R u90 Z1329 90),(R Z5174 u112 112),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨(R u44 Z2151 44),(R Z5872 u124 124),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2965,Z6568,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u63 Z3238 63),Z6763,(R u65 Z29 65)⟩,⟨(R u15 Z762 15),Z4350,(R Z7503 u88 88),(R u15 Z762 15)⟩,⟨Z1516,(R Z5351 u86 86),Z1516,Z1516⟩,⟨Z2355,Z6106,Z2355,Z2355⟩⟩,⟨⟨(R u65 Z232 65),Z3463,(R Z6903 u88 88),(R u65 Z232 65)⟩,⟨Z999,(R Z4933 u112 112),Z7733,Z999⟩,⟨(R Z1815 u100 100),(R Z5492 u124 124),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u116 (R u113 Z2568 113) 116),Z6266,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩⟩,⟨⟨(R Z482 u26 26),Z3670,Z7080,(R Z482 u26 26)⟩,⟨Z1174,(R Z5051 u112 112),Z1174,Z1174⟩,⟨Z2024,(R Z5749 u112 112),Z2024,Z2024⟩,⟨(R u63 Z2824 63),Z6454,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u79 Z647 79),Z3874,Z7248,(R u79 Z647 79)⟩,⟨Z1356,(R Z5201 u86 86),Z1356,Z1356⟩,⟨(R Z2183 u108 108),(R Z5974 u88 88),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u63 Z3024 63),Z6614,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u127 Z3259 127),Z6791,(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4498 u112 112),(R Z7537 u88 88),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1553,(R (R Z5382 u86 86) u102 102),Z1553,Z1553⟩,⟨Z2380,Z6139,Z2380,Z2380⟩⟩,⟨⟨Z300,Z3522,Z6937,Z300⟩,⟨Z1037,Z4954,Z7813,Z1037⟩,⟨Z1893,Z5601,Z1893,Z1893⟩,⟨(R u113 Z2633 113),Z6322,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u90 Z502 90),Z3733,Z7126,(R u90 Z502 90)⟩,⟨(R Z1203 u8 8),(R Z5085 u86 86),(R Z1203 u8 8),(R Z1203 u8 8)⟩,⟨(R u72 Z2066 72),(R Z5806 u102 102),(R u72 Z2066 72),(R u72 Z2066 72)⟩,⟨(R Z2881 u52 52),Z6500,(R Z2881 u52 52),(R Z2881 u52 52)⟩⟩,⟨⟨Z690,Z4064,(R Z7309 u88 88),Z690⟩,⟨Z1393,(R Z5245 u124 124),Z1393,Z1393⟩,⟨(R Z2237 u108 108),Z6008,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3128 63),Z6651,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u127 Z3294 127),Z6819,(R u65 Z115 65)⟩,⟨Z927,(R Z4658 u112 112),Z7596,Z927⟩,⟨Z1644,(R (R Z5408 u86 86) u112 112),Z1644,Z1644⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6174,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩⟩,⟨⟨(R u72 Z386 72),Z3561,Z6971,(R u72 Z386 72)⟩,⟨Z1080,Z4988,Z1080,Z1080⟩,⟨Z1929,Z5662,Z1929,Z1929⟩,⟨(R u113 Z2727 113),(R Z6367 u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u79 Z555 79),Z3764,Z7189,(R u79 Z555 79)⟩,⟨Z1274,(R Z5139 u102 102),Z1274,Z1274⟩,⟨Z2133,(R Z5841 u124 124),Z2133,Z2133⟩,⟨(R u49 Z2921 49),Z6539,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z716,Z4142,(R Z7399 u88 88),Z716⟩,⟨Z1428,(R Z5288 u112 112),Z1428,Z1428⟩,⟨(R u44 (R u36 Z2257 36) 44),Z6043,(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,⟨Z3195,Z6713,Z3195,Z3195⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3222,Z6748,(R u1 Z12 1)⟩,⟨(R u79 Z747 79),(R (R Z4300 u86 86) u112 112),Z7446,(R u79 Z747 79)⟩,⟨Z1496,(R Z5322 u86 86),Z1496,Z1496⟩,⟨Z2342,Z6078,Z2342,Z2342⟩⟩,⟨⟨(R Z191 u100 100),Z3413,Z6862,(R Z191 u100 100)⟩,⟨Z970,(R Z4912 u102 102),Z7658,Z970⟩,⟨(R (R Z1760 u100 100) u102 102),Z5457,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2536 113),Z6230,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3635,Z7014,(R u65 Z440 65)⟩,⟨Z1129,(R Z5028 u102 102),Z1129,Z1129⟩,⟨Z1978,(R Z5728 u112 112),Z1978,Z1978⟩,⟨Z2781,Z6412,Z2781,Z2781⟩⟩,⟨⟨(R Z615 u108 108),Z3845,Z7228,(R Z615 u108 108)⟩,⟨(R u90 Z1333 90),Z5186,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2155,Z5915,Z2155,Z2155⟩,⟨(R Z2989 u26 26),Z6580,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u63 Z3247 63),Z6769,(R u65 Z34 65)⟩,⟨(R u79 Z785 79),Z4358,(R Z7512 u88 88),(R u79 Z785 79)⟩,⟨(R Z1525 u26 26),(R (R Z5359 u86 86) u112 112),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨Z2359,(R Z6114 u88 88),Z2359,Z2359⟩⟩,⟨⟨(R u65 Z239 65),Z3488,Z6908,(R u65 Z239 65)⟩,⟨(R u116 Z1006 116),(R Z4937 u86 86),Z7741,(R u116 Z1006 116)⟩,⟨(R u36 Z1822 36),(R Z5499 u112 112),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2572 113),Z6286,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨Z486,Z3677,(R Z7093 u88 88),Z486⟩,⟨(R Z1180 u88 88),Z5055,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2029,(R Z5791 u102 102),Z2029,Z2029⟩,⟨(R u127 Z2840 127),Z6462,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z658 79),Z3879,Z7256,(R u79 Z658 79)⟩,⟨Z1367,(R (R Z5206 u86 86) u124 124),Z1367,Z1367⟩,⟨Z2187,Z5986,Z2187,Z2187⟩,⟨(R u127 Z3056 127),Z6623,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3264,(R Z6796 u88 88),(R u65 Z66 65)⟩,⟨(R Z885 u26 26),Z4522,(R Z7548 u88 88),(R Z885 u26 26)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5388 u86 86) u102 102) u124 124),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2395 u102 102) u112 112),Z6144,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩⟩,⟨⟨(R u15 Z318 15),Z3531,(R Z6946 u88 88),(R u15 Z318 15)⟩,⟨Z1048,Z4959,Z1048,Z1048⟩,⟨Z1911,Z5607,Z1911,Z1911⟩,⟨(R u116 Z2680 116),Z6335,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨Z507,Z3742,Z7136,Z507⟩,⟨Z1235,(R Z5098 u112 112),Z1235,Z1235⟩,⟨Z2105,(R Z5810 u102 102),Z2105,Z2105⟩,⟨(R Z2885 u52 52),Z6507,(R Z2885 u52 52),(R Z2885 u52 52)⟩⟩,⟨⟨Z695,Z4100,(R Z7319 u88 88),Z695⟩,⟨Z1401,(R Z5256 u124 124),Z1401,Z1401⟩,⟨(R u44 Z2243 44),Z6023,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u127 Z3153 127),Z6666,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3320,Z6828,(R u65 Z126 65)⟩,⟨Z937,(R Z4688 u124 124),Z7605,Z937⟩,⟨(R Z1656 u88 88),(R (R Z5415 u86 86) u124 124),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2511 49),Z6190,(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨(R u72 Z397 72),Z3578,Z6980,(R u72 Z397 72)⟩,⟨Z1084,Z4999,Z1084,Z1084⟩,⟨Z1933,(R Z5679 u102 102),Z1933,Z1933⟩,⟨(R u113 Z2738 113),(R Z6372 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z565,Z3771,Z7193,Z565⟩,⟨(R u90 Z1317 90),Z5145,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u44 Z2138 44),(R Z5853 u112 112),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u49 Z2930 49),Z6544,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z720,Z4186,(R Z7403 u88 88),Z720⟩,⟨Z1437,(R Z5299 u112 112),Z1437,Z1437⟩,⟨(R u44 Z2261 44),Z6051,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3200,Z6719,Z3200,Z3200⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3226,Z6752,(R u65 Z20 65)⟩,⟨(R u79 Z751 79),(R Z4310 u86 86),Z7459,(R u79 Z751 79)⟩,⟨Z1502,(R Z5326 u86 86),Z1502,Z1502⟩,⟨Z2347,Z6088,Z2347,Z2347⟩⟩,⟨⟨(R u1 Z206 1),Z3432,Z6880,(R u1 Z206 1)⟩,⟨Z975,(R Z4919 u124 124),Z7689,Z975⟩,⟨(R u36 Z1773 36),Z5463,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u113 Z2540 113),Z6242,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3644,Z7038,(R u65 Z449 65)⟩,⟨Z1142,Z5036,Z1142,Z1142⟩,⟨Z2002,Z5737,Z2002,Z2002⟩,⟨(R (R Z2802 u86 86) u102 102),Z6423,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u15 Z619 15),Z3854,Z7236,(R u15 Z619 15)⟩,⟨(R u90 Z1337 90),(R Z5190 u124 124),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2169,Z5955,Z2169,Z2169⟩,⟨(R u90 Z2998 90),Z6596,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u127 Z3251 127),Z6778,(R u1 Z38 1)⟩,⟨(R u79 Z790 79),Z4426,(R Z7520 u88 88),(R u79 Z790 79)⟩,⟨(R u90 Z1532 90),(R Z5365 u86 86),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2363,Z6122,Z2363,Z2363⟩⟩,⟨⟨Z267,Z3495,Z6915,Z267⟩,⟨(R u116 Z1016 116),(R (R Z4943 u86 86) u102 102),Z7753,(R u116 Z1016 116)⟩,⟨(R u44 (R u36 Z1829 36) 44),(R Z5505 u112 112),(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨(R u113 Z2577 113),Z6302,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨Z492,Z3697,Z7099,Z492⟩,⟨Z1186,Z5062,Z1186,Z1186⟩,⟨Z2033,(R Z5797 u102 102),Z2033,Z2033⟩,⟨(R u127 Z2849 127),Z6472,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z671,Z3883,Z7276,Z671⟩,⟨Z1376,Z5214,Z1376,Z1376⟩,⟨(R u44 Z2197 44),Z5994,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u127 Z3063 127),Z6631,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u63 Z3268 63),Z6807,(R u65 Z70 65)⟩,⟨(R Z889 u26 26),Z4542,Z7567,(R Z889 u26 26)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5395 u86 86) u124 124),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2400 u102 102) u112 112),Z6155,(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩⟩,⟨⟨(R u79 (R u72 Z334 72) 79),Z3546,(R Z6950 u88 88),(R u79 (R u72 Z334 72) 79)⟩,⟨(R Z1070 u86 86),Z4963,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z1919 u102 102),(R Z5639 u112 112),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u116 (R Z2696 u100 100) 116),(R Z6350 u88 88),(R u116 (R Z2696 u100 100) 116),(R u116 (R Z2696 u100 100) 116)⟩⟩,⟨⟨(R u15 Z530 15),Z3749,(R Z7174 u88 88),(R u15 Z530 15)⟩,⟨(R Z1259 u26 26),Z5116,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2110,(R (R Z5814 u102 102) u124 124),Z2110,Z2110⟩,⟨(R u116 Z2896 116),Z6519,(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨Z704,(R Z4114 u124 124),Z7336,Z704⟩,⟨Z1411,(R Z5264 u112 112),Z1411,Z1411⟩,⟨(R u44 Z2249 44),Z6028,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u127 Z3164 127),Z6672,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3327,Z6838,(R u65 Z130 65)⟩,⟨Z948,Z4706,Z7612,Z948⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5434 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2518 49),Z6198,(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R (R u72 Z403 72) u88 88),Z3595,Z6985,(R (R u72 Z403 72) u88 88)⟩,⟨Z1088,Z5005,Z1088,Z1088⟩,⟨Z1937,(R Z5696 u124 124),Z1937,Z1937⟩,⟨(R u113 Z2745 113),(R Z6380 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z579,Z3813,(R Z7204 u88 88),Z579⟩,⟨(R u90 Z1321 90),(R Z5158 u102 102),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2143,(R Z5862 u124 124),Z2143,Z2143⟩,⟨(R u113 Z2946 113),Z6554,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z726 15),Z4250,Z7412,(R u15 Z726 15)⟩,⟨Z1456,(R Z5307 u112 112),Z1456,Z1456⟩,⟨Z2300,Z6059,Z2300,Z2300⟩,⟨Z3208,Z6731,Z3208,Z3208⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u63 Z3232 63),Z6756,(R u65 Z25 65)⟩,⟨(R u79 Z755 79),(R Z4334 u102 102),(R Z7491 u88 88),(R u79 Z755 79)⟩,⟨Z1509,(R Z5345 u86 86),Z1509,Z1509⟩,⟨Z2351,Z6098,Z2351,Z2351⟩⟩,⟨⟨(R u65 Z221 65),Z3456,Z6889,(R u65 Z221 65)⟩,⟨Z982,Z4924,Z7708,Z982⟩,⟨Z1809,(R (R Z5479 u102 102) u124 124),Z1809,Z1809⟩,⟨(R u49 Z2548 49),Z6255,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨Z459,Z3661,Z7051,Z459⟩,⟨Z1155,(R Z5045 u124 124),Z1155,Z1155⟩,⟨Z2009,(R Z5743 u112 112),Z2009,Z2009⟩,⟨Z2806,Z6436,Z2806,Z2806⟩⟩,⟨⟨(R u15 Z634 15),Z3864,Z7240,(R u15 Z634 15)⟩,⟨Z1341,(R Z5196 u86 86),Z1341,Z1341⟩,⟨Z2179,Z5960,Z2179,Z2179⟩,⟨(R u90 Z3010 90),Z6604,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u127 Z3255 127),Z6782,(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4478 u102 102),(R Z7527 u88 88),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u90 Z1539 90),(R (R Z5369 u86 86) u112 112),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2368,Z6132,Z2368,Z2368⟩⟩,⟨⟨(R Z273 u8 8),Z3510,(R Z6932 u88 88),(R Z273 u8 8)⟩,⟨Z1026,(R Z4949 u86 86),Z7780,Z1026⟩,⟨Z1871,Z5591,Z1871,Z1871⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6312,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩⟩,⟨⟨Z498,Z3704,Z7110,Z498⟩,⟨Z1193,(R Z5073 u86 86),Z1193,Z1193⟩,⟨(R u36 Z2041 36),(R Z5801 u102 102),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z2859,Z6490,Z2859,Z2859⟩⟩,⟨⟨Z683,Z4050,Z7296,Z683⟩,⟨Z1388,(R Z5220 u124 124),Z1388,Z1388⟩,⟨Z2230,Z5999,Z2230,Z2230⟩,⟨(R Z3093 u52 52),Z6640,(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u63 Z3272 63),Z6814,(R u1 Z91 1)⟩,⟨Z917,(R Z4597 u102 102),Z7589,Z917⟩,⟨Z1628,(R Z5400 u86 86),Z1628,Z1628⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6164,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩⟩,⟨⟨(R u79 Z343 79),Z3555,(R Z6955 u88 88),(R u79 Z343 79)⟩,⟨Z1075,Z4980,Z1075,Z1075⟩,⟨Z1925,Z5656,Z1925,Z1925⟩,⟨Z2700,(R Z6362 u88 88),Z2700,Z2700⟩⟩,⟨⟨(R u79 Z544 79),Z3760,Z7181,(R u79 Z544 79)⟩,⟨(R u90 Z1265 90),(R Z5134 u112 112),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2121,(R Z5824 u112 112),Z2121,Z2121⟩,⟨(R Z2909 u88 88),Z6534,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨Z710,(R Z4126 u86 86),Z7355,Z710⟩,⟨(R u90 Z1421 90),(R (R Z5281 u102 102) u112 112),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u44 (R u36 Z2253 36) 44),Z6034,(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,⟨Z3177,Z6698,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3357,Z6846,(R Z162 u8 8)⟩,⟨Z952,(R Z4718 u112 112),Z7637,Z952⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5442,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2527 113),Z6207,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3614,Z6992,(R u1 Z414 1)⟩,⟨Z1092,(R Z5010 u124 124),Z1092,Z1092⟩,⟨Z1941,(R Z5704 u112 112),Z1941,Z1941⟩,⟨Z2768,(R Z6394 u88 88),Z2768,Z2768⟩⟩,⟨⟨Z586,Z3823,(R Z7213 u88 88),Z586⟩,⟨(R u90 Z1325 90),(R Z5162 u102 102),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨(R u44 Z2147 44),(R Z5868 u124 124),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u113 Z2955 113),Z6563,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4270 u86 86),Z7424,(R u15 Z734 15)⟩,⟨Z1471,Z5311,Z1471,Z1471⟩,⟨Z2318,Z6064,Z2318,Z2318⟩,⟨Z3213,Z6735,Z3213,Z3213⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3219,Z6741,(R u1 Z6 1)⟩,⟨(R u79 Z744 79),(R Z4290 u86 86),Z7437,(R u79 Z744 79)⟩,⟨Z1493,(R (R Z5318 u86 86) u102 102),Z1493,Z1493⟩,⟨Z2329,Z6072,Z2329,Z2329⟩⟩,⟨⟨(R u72 Z179 72),Z3378,Z6855,(R u72 Z179 72)⟩,⟨Z966,Z4908,Z7650,Z966⟩,⟨Z1737,Z5453,Z1737,Z1737⟩,⟨(R u113 Z2532 113),Z6219,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3619,Z7007,(R u1 Z426 1)⟩,⟨Z1100,(R (R Z5025 u102 102) u112 112),Z1100,Z1100⟩,⟨Z1948,(R Z5722 u102 102),Z1948,Z1948⟩,⟨Z2777,Z6406,Z2777,Z2777⟩⟩,⟨⟨Z612,Z3831,Z7220,Z612⟩,⟨(R u90 Z1330 90),Z5178,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u44 Z2152 44),Z5879,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2977,Z6572,Z2977,Z2977⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u63 Z3239 63),Z6764,(R u65 Z30 65)⟩,⟨(R u15 Z764 15),(R Z4354 u112 112),(R Z7505 u88 88),(R u15 Z764 15)⟩,⟨Z1520,(R Z5352 u86 86),Z1520,Z1520⟩,⟨Z2356,Z6110,Z2356,Z2356⟩⟩,⟨⟨(R u65 Z233 65),Z3464,Z6905,(R u65 Z233 65)⟩,⟨(R u116 Z1000 116),Z4934,Z7734,(R u116 Z1000 116)⟩,⟨Z1817,Z5493,Z1817,Z1817⟩,⟨(R u116 (R u113 Z2569 113) 116),Z6270,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩⟩,⟨⟨(R Z483 u26 26),Z3671,(R Z7083 u88 88),(R Z483 u26 26)⟩,⟨(R Z1176 u88 88),(R (R Z5052 u112 112) u124 124),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2025,(R Z5750 u124 124),Z2025,Z2025⟩,⟨(R u63 Z2826 63),Z6455,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z648 79),Z3875,Z7249,(R u79 Z648 79)⟩,⟨Z1357,(R Z5203 u86 86),Z1357,Z1357⟩,⟨(R Z2184 u108 108),(R Z5975 u88 88),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u63 Z3025 63),Z6615,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u127 Z3260 127),Z6792,(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4502,(R Z7539 u88 88),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5383 u86 86) u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2381,Z6140,Z2381,Z2381⟩⟩,⟨⟨(R u15 Z314 15),Z3524,Z6939,(R u15 Z314 15)⟩,⟨Z1044,Z4955,Z1044,Z1044⟩,⟨Z1894,(R Z5604 u112 112),Z1894,Z1894⟩,⟨(R u113 Z2634 113),Z6323,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z503,Z3735,Z7131,Z503⟩,⟨Z1204,(R (R Z5086 u86 86) u124 124),Z1204,Z1204⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R Z5807 u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,⟨(R Z2882 u52 52),Z6503,(R Z2882 u52 52),(R Z2882 u52 52)⟩⟩,⟨⟨Z691,Z4070,(R Z7310 u88 88),Z691⟩,⟨Z1394,Z5247,Z1394,Z1394⟩,⟨(R Z2238 u108 108),Z6014,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3140 63),Z6658,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u127 Z3299 127),Z6820,(R u65 Z116 65)⟩,⟨Z934,(R Z4678 u112 112),Z7599,Z934⟩,⟨(R Z1653 u88 88),(R (R Z5412 u86 86) u112 112),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2478,(R Z6178 u88 88),Z2478,Z2478⟩⟩,⟨⟨(R u72 Z390 72),Z3572,Z6972,(R u72 Z390 72)⟩,⟨Z1081,(R Z4989 u124 124),Z1081,Z1081⟩,⟨Z1930,(R Z5672 u102 102),Z1930,Z1930⟩,⟨(R u113 Z2731 113),(R Z6368 u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u79 Z556 79),Z3765,Z7190,(R u79 Z556 79)⟩,⟨Z1287,Z5140,Z1287,Z1287⟩,⟨Z2134,(R Z5843 u112 112),Z2134,Z2134⟩,⟨(R u49 Z2926 49),Z6540,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z717,Z4146,(R Z7400 u88 88),Z717⟩,⟨(R u90 Z1431 90),(R Z5290 u124 124),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R u44 Z2258 44),(R Z6046 u88 88),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3196,Z6714,Z3196,Z3196⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3223,Z6749,(R u1 Z15 1)⟩,⟨(R u79 Z748 79),(R Z4302 u86 86),Z7451,(R u79 Z748 79)⟩,⟨Z1497,(R (R Z5323 u86 86) u112 112),Z1497,Z1497⟩,⟨Z2343,Z6079,Z2343,Z2343⟩⟩,⟨⟨Z194,Z3417,Z6867,Z194⟩,⟨Z971,Z4916,Z7665,Z971⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5460 u112 112),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2537 113),Z6231,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3637,Z7020,(R u65 Z441 65)⟩,⟨Z1130,(R Z5032 u112 112),Z1130,Z1130⟩,⟨Z1989,Z5729,Z1989,Z1989⟩,⟨Z2790,Z6414,Z2790,Z2790⟩⟩,⟨⟨(R Z616 u108 108),Z3847,Z7229,(R Z616 u108 108)⟩,⟨(R u90 Z1334 90),(R Z5187 u112 112),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2156,Z5922,Z2156,Z2156⟩,⟨(R Z2990 u26 26),Z6587,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩⟩,⟨⟨⟨Z35,(R u127 Z3248 127),Z6770,Z35⟩,⟨(R u79 (R u72 Z786 72) 79),(R Z4362 u124 124),(R Z7513 u88 88),(R u79 (R u72 Z786 72) 79)⟩,⟨(R Z1526 u26 26),(R Z5360 u86 86),(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨Z2360,(R Z6115 u88 88),Z2360,Z2360⟩⟩,⟨⟨Z247,Z3489,Z6909,Z247⟩,⟨Z1010,(R Z4939 u86 86),Z7744,Z1010⟩,⟨(R u44 (R u36 Z1823 36) 44),(R Z5501 u124 124),(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R u113 Z2573 113),Z6290,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u90 Z488 90),Z3680,(R Z7094 u88 88),(R u90 Z488 90)⟩,⟨Z1181,(R Z5056 u124 124),Z1181,Z1181⟩,⟨Z2030,(R (R Z5792 u102 102) u112 112),Z2030,Z2030⟩,⟨(R u127 Z2841 127),Z6464,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z659 79),Z3880,Z7263,(R u79 Z659 79)⟩,⟨Z1369,(R Z5207 u86 86),Z1369,Z1369⟩,⟨(R Z2188 u108 108),Z5990,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u127 Z3057 127),Z6624,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u63 Z3265 63),(R Z6797 u88 88),(R u65 Z67 65)⟩,⟨(R Z886 u26 26),Z4527,(R Z7550 u88 88),(R Z886 u26 26)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5389 u86 86) u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R Z2396 u102 102) u112 112),Z6146,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩⟩,⟨⟨(R u15 Z320 15),Z3536,(R Z6947 u88 88),(R u15 Z320 15)⟩,⟨Z1063,Z4960,Z1063,Z1063⟩,⟨Z1912,(R (R Z5621 u102 102) u112 112),Z1912,Z1912⟩,⟨(R u116 Z2686 116),Z6336,(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨Z512,Z3745,Z7156,Z512⟩,⟨Z1247,Z5099,Z1247,Z1247⟩,⟨Z2107,(R (R Z5811 u102 102) u112 112),Z2107,Z2107⟩,⟨(R u116 Z2886 116),Z6510,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨Z696,(R Z4106 u112 112),Z7321,Z696⟩,⟨Z1402,(R Z5259 u102 102),Z1402,Z1402⟩,⟨(R u44 (R u36 Z2244 36) 44),Z6025,(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨(R u127 Z3154 127),Z6667,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3324,Z6829,(R u65 Z127 65)⟩,⟨Z939,(R Z4693 u112 112),Z7606,Z939⟩,⟨(R Z1657 u88 88),(R Z5416 u86 86),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2512 49),Z6194,(R u49 Z2512 49),(R u49 Z2512 49)⟩⟩,⟨⟨(R (R u72 Z400 72) u88 88),Z3579,Z6982,(R (R u72 Z400 72) u88 88)⟩,⟨Z1085,(R Z5000 u124 124),Z1085,Z1085⟩,⟨Z1934,(R Z5691 u124 124),Z1934,Z1934⟩,⟨(R u113 Z2739 113),(R Z6374 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z567,Z3773,Z7195,Z567⟩,⟨(R u90 Z1318 90),(R Z5146 u124 124),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u44 Z2139 44),(R Z5857 u112 112),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u49 Z2932 49),Z6546,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z721,(R Z4190 u86 86),(R Z7404 u88 88),Z721⟩,⟨(R Z1445 u124 124),Z5300,(R Z1445 u124 124),(R Z1445 u124 124)⟩,⟨(R u44 (R u36 Z2262 36) 44),Z6054,(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,⟨Z3201,Z6720,Z3201,Z3201⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3227,Z6753,(R u65 Z21 65)⟩,⟨(R u79 Z752 79),Z4318,Z7460,(R u79 Z752 79)⟩,⟨Z1503,(R Z5340 u86 86),Z1503,Z1503⟩,⟨Z2348,Z6094,Z2348,Z2348⟩⟩,⟨⟨(R u1 Z211 1),Z3446,Z6883,(R u1 Z211 1)⟩,⟨Z976,Z4920,Z7693,Z976⟩,⟨Z1785,(R Z5474 u102 102),Z1785,Z1785⟩,⟨Z2541,Z6246,Z2541,Z2541⟩⟩,⟨⟨(R u65 Z450 65),Z3647,(R Z7039 u88 88),(R u65 Z450 65)⟩,⟨Z1151,(R Z5038 u112 112),Z1151,Z1151⟩,⟨Z2004,(R Z5739 u112 112),Z2004,Z2004⟩,⟨(R (R Z2803 u86 86) u102 102),Z6426,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u15 Z620 15),Z3858,Z7237,(R u15 Z620 15)⟩,⟨(R u90 Z1338 90),Z5191,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2170,Z5957,Z2170,Z2170⟩,⟨(R u90 Z3001 90),Z6599,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u127 Z3252 127),(R Z6779 u88 88),(R u1 Z39 1)⟩,⟨(R u79 (R u72 Z792 72) 79),(R Z4462 u124 124),(R Z7522 u88 88),(R u79 (R u72 Z792 72) 79)⟩,⟨(R u90 Z1533 90),(R Z5366 u86 86),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2364,Z6126,Z2364,Z2364⟩⟩,⟨⟨(R Z270 u8 8),Z3496,Z6916,(R Z270 u8 8)⟩,⟨(R Z1017 u88 88),(R Z4945 u86 86),Z7758,(R Z1017 u88 88)⟩,⟨(R u36 Z1831 36),(R Z5506 u124 124),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2594,Z6306,Z2594,Z2594⟩⟩,⟨⟨(R u90 Z495 90),Z3699,Z7100,(R u90 Z495 90)⟩,⟨Z1187,(R Z5069 u112 112),Z1187,Z1187⟩,⟨(R u36 Z2035 36),(R (R Z5798 u102 102) u112 112),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u127 Z2850 127),Z6478,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z676,Z3884,Z7288,Z676⟩,⟨Z1377,Z5215,Z1377,Z1377⟩,⟨Z2203,Z5995,Z2203,Z2203⟩,⟨(R Z3068 u124 124),Z6632,(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u63 Z3269 63),Z6808,(R u65 Z71 65)⟩,⟨(R u90 Z904 90),(R Z4546 u124 124),Z7568,(R u90 Z904 90)⟩,⟨Z1606,(R Z5397 u86 86),Z1606,Z1606⟩,⟨Z2401,Z6156,Z2401,Z2401⟩⟩,⟨⟨(R u79 (R u72 Z335 72) 79),Z3547,(R Z6951 u88 88),(R u79 (R u72 Z335 72) 79)⟩,⟨(R Z1071 u86 86),(R Z4964 u124 124),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z1920 u102 102),(R Z5643 u112 112),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R u116 (R Z2697 u100 100) 116) u124 124),(R Z6354 u88 88),(R (R u116 (R Z2697 u100 100) 116) u124 124),(R (R u116 (R Z2697 u100 100) 116) u124 124)⟩⟩,⟨⟨(R u15 Z531 15),Z3756,Z7176,(R u15 Z531 15)⟩,⟨(R Z1260 u26 26),(R Z5125 u124 124),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2112,(R Z5815 u102 102),Z2112,Z2112⟩,⟨(R u116 Z2897 116),Z6520,(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨Z705,(R Z4116 u124 124),Z7345,Z705⟩,⟨Z1412,Z5265,Z1412,Z1412⟩,⟨(R u44 (R u36 Z2250 36) 44),Z6030,(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,⟨(R u127 Z3165 127),Z6694,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨Z139,Z3342,Z6839,Z139⟩,⟨Z949,(R Z4710 u112 112),Z7614,Z949⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5436,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2524 49),Z6202,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R (R u72 Z404 72) u88 88),Z3596,Z6986,(R (R u72 Z404 72) u88 88)⟩,⟨Z1089,Z5007,Z1089,Z1089⟩,⟨Z1938,Z5697,Z1938,Z1938⟩,⟨Z2750,(R Z6386 u88 88),Z2750,Z2750⟩⟩,⟨⟨(R u44 Z580 44),Z3814,(R Z7205 u88 88),(R u44 Z580 44)⟩,⟨(R u90 Z1322 90),(R Z5159 u102 102),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2144,(R Z5863 u112 112),Z2144,Z2144⟩,⟨(R u113 Z2947 113),Z6555,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4254 u86 86),Z7413,(R u15 Z730 15)⟩,⟨Z1464,(R (R Z5308 u112 112) u124 124),Z1464,Z1464⟩,⟨Z2312,Z6060,Z2312,Z2312⟩,⟨Z3209,Z6732,Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u63 Z3234 63),Z6757,(R u65 Z26 65)⟩,⟨(R u79 Z757 79),Z4338,(R Z7499 u88 88),(R u79 Z757 79)⟩,⟨Z1510,(R (R Z5348 u86 86) u112 112),Z1510,Z1510⟩,⟨Z2352,Z6099,Z2352,Z2352⟩⟩,⟨⟨(R u65 Z225 65),Z3458,Z6890,(R u65 Z225 65)⟩,⟨Z984,Z4925,Z7710,Z984⟩,⟨(R Z1812 u100 100),(R Z5484 u112 112),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2549 49),Z6256,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨Z470,Z3665,(R Z7054 u88 88),Z470⟩,⟨Z1167,(R Z5047 u112 112),Z1167,Z1167⟩,⟨Z2010,(R Z5745 u124 124),Z2010,Z2010⟩,⟨(R u63 Z2814 63),Z6442,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z643,Z3866,Z7241,Z643⟩,⟨Z1343,(R Z5197 u86 86),Z1343,Z1343⟩,⟨Z2180,Z5962,Z2180,Z2180⟩,⟨(R Z3012 u124 124),Z6606,(R Z3012 u124 124),(R Z3012 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u127 Z3256 127),Z6783,(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4482,(R Z7529 u88 88),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1542,(R Z5370 u86 86),Z1542,Z1542⟩,⟨Z2369,Z6134,Z2369,Z2369⟩⟩,⟨⟨(R u72 Z275 72),Z3517,Z6934,(R u72 Z275 72)⟩,⟨Z1027,(R (R Z4950 u86 86) u124 124),Z7792,Z1027⟩,⟨Z1873,Z5597,Z1873,Z1873⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6316,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩⟩,⟨⟨(R u90 Z499 90),Z3706,Z7111,(R u90 Z499 90)⟩,⟨Z1195,(R Z5077 u86 86),Z1195,Z1195⟩,⟨(R u36 Z2042 36),(R Z5802 u102 102),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z2874,Z6494,Z2874,Z2874⟩⟩,⟨⟨Z684,(R Z4058 u86 86),Z7305,Z684⟩,⟨Z1389,Z5236,Z1389,Z1389⟩,⟨Z2231,Z6000,Z2231,Z2231⟩,⟨Z3124,Z6647,Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u63 Z3273 63),Z6816,(R u1 Z92 1)⟩,⟨Z922,(R (R Z4606 u102 102) u112 112),Z7590,Z922⟩,⟨Z1629,(R (R Z5401 u86 86) u124 124),Z1629,Z1629⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6166,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩⟩,⟨⟨(R u79 Z346 79),Z3557,(R Z6957 u88 88),(R u79 Z346 79)⟩,⟨Z1077,(R Z4982 u102 102),Z1077,Z1077⟩,⟨Z1926,(R Z5659 u112 112),Z1926,Z1926⟩,⟨(R u49 Z2706 49),(R Z6363 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u79 Z545 79),Z3761,Z7186,(R u79 Z545 79)⟩,⟨(R u90 Z1267 90),Z5135,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2128,(R Z5828 u112 112),Z2128,Z2128⟩,⟨Z2912,Z6535,Z2912,Z2912⟩⟩,⟨⟨Z712,Z4130,Z7360,Z712⟩,⟨(R u90 Z1422 90),(R Z5282 u102 102),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u44 Z2254 44),Z6035,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3186,Z6700,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3366,Z6847,(R u72 Z172 72)⟩,⟨Z960,(R Z4730 u124 124),Z7641,Z960⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5443,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2528 113),Z6210,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3615,Z6993,(R u1 Z415 1)⟩,⟨Z1093,Z5011,Z1093,Z1093⟩,⟨Z1942,(R Z5717 u102 102),Z1942,Z1942⟩,⟨Z2769,(R Z6396 u88 88),Z2769,Z2769⟩⟩,⟨⟨Z593,Z3826,(R Z7214 u88 88),Z593⟩,⟨(R u90 Z1326 90),(R (R Z5163 u102 102) u124 124),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R u44 Z2148 44),(R (R Z5869 u112 112) u124 124),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u113 Z2956 113),Z6564,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4271 u86 86),Z7432,(R u15 Z737 15)⟩,⟨Z1478,(R Z5312 u124 124),Z1478,Z1478⟩,⟨Z2319,Z6067,Z2319,Z2319⟩,⟨Z3214,Z6736,Z3214,Z3214⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3220,Z6746,(R u1 Z8 1)⟩,⟨(R u79 Z745 79),(R Z4294 u86 86),Z7442,(R u79 Z745 79)⟩,⟨Z1494,(R Z5319 u86 86),Z1494,Z1494⟩,⟨Z2330,Z6075,Z2330,Z2330⟩⟩,⟨⟨Z181,Z3380,Z6856,Z181⟩,⟨Z967,Z4909,Z7652,Z967⟩,⟨Z1758,(R Z5455 u102 102),Z1758,Z1758⟩,⟨(R u113 Z2533 113),Z6220,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3620,Z7009,(R u65 Z434 65)⟩,⟨Z1101,(R Z5026 u102 102),Z1101,Z1101⟩,⟨Z1950,(R (R Z5723 u102 102) u124 124),Z1950,Z1950⟩,⟨Z2778,Z6410,Z2778,Z2778⟩⟩,⟨⟨(R Z613 u108 108),Z3832,Z7225,(R Z613 u108 108)⟩,⟨(R u90 Z1331 90),(R Z5179 u112 112),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2153,Z5891,Z2153,Z2153⟩,⟨(R Z2987 u26 26),Z6575,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u63 Z3242 63),(R Z6765 u88 88),(R u65 Z31 65)⟩,⟨(R u15 Z765 15),(R Z4355 u112 112),(R Z7508 u88 88),(R u15 Z765 15)⟩,⟨(R Z1521 u26 26),(R (R Z5354 u86 86) u102 102),(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨Z2357,Z6111,Z2357,Z2357⟩⟩,⟨⟨(R u65 Z237 65),Z3465,Z6906,(R u65 Z237 65)⟩,⟨Z1004,(R Z4935 u124 124),Z7739,Z1004⟩,⟨(R u36 Z1819 36),Z5494,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u116 (R u113 Z2570 113) 116),Z6278,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩⟩,⟨⟨(R Z484 u26 26),Z3672,(R Z7085 u88 88),(R Z484 u26 26)⟩,⟨(R Z1177 u88 88),(R Z5053 u112 112),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2027,Z5751,Z2027,Z2027⟩,⟨(R u127 Z2834 127),Z6456,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z656 79),Z3877,Z7250,(R u79 Z656 79)⟩,⟨Z1364,(R (R Z5204 u86 86) u112 112),Z1364,Z1364⟩,⟨(R Z2185 u108 108),Z5978,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u63 Z3035 63),Z6616,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u127 Z3261 127),(R Z6794 u88 88),(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4510,(R Z7542 u88 88),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5385 u86 86) u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2384,Z6142,Z2384,Z2384⟩⟩,⟨⟨(R u15 Z315 15),Z3525,Z6942,(R u15 Z315 15)⟩,⟨Z1045,(R Z4957 u102 102),Z1045,Z1045⟩,⟨Z1896,Z5605,Z1896,Z1896⟩,⟨(R u113 Z2635 113),Z6326,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u90 Z504 90),Z3739,Z7133,(R u90 Z504 90)⟩,⟨(R Z1205 u8 8),Z5090,(R Z1205 u8 8),(R Z1205 u8 8)⟩,⟨Z2083,(R Z5808 u102 102),Z2083,Z2083⟩,⟨Z2883,Z6504,Z2883,Z2883⟩⟩,⟨⟨Z692,Z4078,(R Z7313 u88 88),Z692⟩,⟨Z1399,(R Z5254 u112 112),Z1399,Z1399⟩,⟨(R Z2240 u108 108),Z6015,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3151 127),Z6659,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z3316 u112 112) u124 124),Z6825,(R u65 Z117 65)⟩,⟨Z935,(R Z4680 u112 112),Z7601,Z935⟩,⟨(R Z1654 u88 88),(R (R (R Z5413 u86 86) u112 112) u124 124),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2509 49),Z6182,(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨(R u72 Z392 72),Z3575,Z6973,(R u72 Z392 72)⟩,⟨Z1082,Z4991,Z1082,Z1082⟩,⟨Z1931,(R (R Z5676 u102 102) u112 112),Z1931,Z1931⟩,⟨(R u113 Z2732 113),(R Z6370 u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u79 Z557 79),Z3767,Z7191,(R u79 Z557 79)⟩,⟨(R u90 Z1315 90),Z5141,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2135,(R (R Z5848 u112 112) u124 124),Z2135,Z2135⟩,⟨(R u49 Z2927 49),Z6542,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z718,Z4178,(R Z7401 u88 88),Z718⟩,⟨(R u90 Z1432 90),Z5292,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u44 (R u36 Z2259 36) 44),(R Z6047 u88 88),(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,⟨Z3197,Z6716,Z3197,Z3197⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3224,(R Z6750 u88 88),(R u1 Z18 1)⟩,⟨(R u79 Z749 79),(R (R Z4306 u86 86) u124 124),Z7453,(R u79 Z749 79)⟩,⟨Z1499,(R Z5324 u86 86),Z1499,Z1499⟩,⟨Z2344,Z6086,Z2344,Z2344⟩⟩,⟨⟨(R u1 Z200 1),Z3418,Z6868,(R u1 Z200 1)⟩,⟨Z972,(R Z4917 u112 112),Z7671,Z972⟩,⟨(R Z1763 u102 102),Z5461,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2538 113),Z6234,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3639,Z7032,(R u65 Z446 65)⟩,⟨Z1135,Z5033,Z1135,Z1135⟩,⟨Z1998,(R Z5730 u124 124),Z1998,Z1998⟩,⟨(R Z2800 u102 102),Z6418,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R Z617 u108 108),Z3848,Z7230,(R Z617 u108 108)⟩,⟨(R u90 Z1335 90),(R (R Z5188 u112 112) u124 124),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2167,Z5947,Z2167,Z2167⟩,⟨(R Z2991 u26 26),Z6588,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u127 Z3249 127),Z6772,(R u1 Z36 1)⟩,⟨(R u79 Z787 79),(R Z4364 u124 124),(R Z7514 u88 88),(R u79 Z787 79)⟩,⟨(R u90 Z1527 90),(R (R Z5361 u86 86) u124 124),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2361,(R Z6116 u88 88),Z2361,Z2361⟩⟩,⟨⟨Z255,Z3491,Z6910,Z255⟩,⟨(R u116 Z1011 116),(R Z4940 u86 86),Z7746,(R u116 Z1011 116)⟩,⟨(R u36 Z1825 36),(R Z5503 u112 112),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u113 Z2574 113),(R Z6294 u88 88),(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨Z489,Z3682,Z7097,Z489⟩,⟨Z1183,(R Z5057 u86 86),Z1183,Z1183⟩,⟨(R u36 Z2031 36),(R Z5793 u102 102),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u127 Z2846 127),Z6466,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z660 79),Z3881,Z7264,(R u79 Z660 79)⟩,⟨Z1370,Z5211,Z1370,Z1370⟩,⟨Z2189,Z5991,Z2189,Z2189⟩,⟨(R u127 Z3061 127),Z6627,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u63 Z3266 63),(R Z6799 u88 88),(R u65 Z68 65)⟩,⟨Z887,Z4534,(R Z7562 u88 88),Z887⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5390 u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2397 u112 112),Z6147,(R Z2397 u112 112),(R Z2397 u112 112)⟩⟩,⟨⟨(R u79 (R u72 Z328 72) 79),Z3540,(R Z6948 u88 88),(R u79 (R u72 Z328 72) 79)⟩,⟨Z1064,Z4961,Z1064,Z1064⟩,⟨Z1913,(R (R Z5623 u102 102) u124 124),Z1913,Z1913⟩,⟨(R (R u116 (R Z2694 u100 100) 116) u124 124),Z6342,(R (R u116 (R Z2694 u100 100) 116) u124 124),(R (R u116 (R Z2694 u100 100) 116) u124 124)⟩⟩,⟨⟨(R u15 Z517 15),Z3746,Z7162,(R u15 Z517 15)⟩,⟨Z1248,(R Z5100 u124 124),Z1248,Z1248⟩,⟨Z2108,(R (R (R Z5812 u102 102) u112 112) u124 124),Z2108,Z2108⟩,⟨Z2888,Z6512,Z2888,Z2888⟩⟩,⟨⟨Z697,(R Z4108 u112 112),Z7322,Z697⟩,⟨Z1403,Z5260,Z1403,Z1403⟩,⟨(R u44 (R u36 Z2247 36) 44),Z6026,(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨(R u127 Z3162 127),Z6668,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3325,Z6830,(R u65 Z128 65)⟩,⟨Z940,(R Z4694 u112 112),Z7608,Z940⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5417 u86 86) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2514 49),Z6195,(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨(R u72 Z401 72),Z3589,Z6983,(R u72 Z401 72)⟩,⟨Z1086,(R Z5003 u102 102),Z1086,Z1086⟩,⟨Z1935,Z5692,Z1935,Z1935⟩,⟨(R u113 Z2743 113),(R Z6378 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u44 Z569 44),Z3774,Z7200,(R u44 Z569 44)⟩,⟨(R u90 Z1319 90),Z5147,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R u44 Z2140 44),(R (R Z5858 u112 112) u124 124),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u113 Z2940 113),Z6547,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z722,Z4194,(R Z7409 u88 88),Z722⟩,⟨Z1447,(R Z5301 u124 124),Z1447,Z1447⟩,⟨(R u44 Z2265 44),Z6055,(R u44 Z2265 44),(R u44 Z2265 44)⟩,⟨Z3202,Z6721,Z3202,Z3202⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3228,Z6754,(R u65 Z22 65)⟩,⟨(R u79 Z753 79),Z4322,Z7472,(R u79 Z753 79)⟩,⟨Z1504,(R Z5341 u86 86),Z1504,Z1504⟩,⟨Z2349,Z6095,Z2349,Z2349⟩⟩,⟨⟨(R u1 Z213 1),Z3451,Z6884,(R u1 Z213 1)⟩,⟨Z978,(R Z4921 u86 86),Z7695,Z978⟩,⟨Z1791,(R (R Z5477 u102 102) u112 112),Z1791,Z1791⟩,⟨(R u49 Z2546 49),Z6250,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3649,Z7041,(R u65 Z452 65)⟩,⟨Z1153,(R Z5040 u124 124),Z1153,Z1153⟩,⟨Z2006,(R Z5741 u124 124),Z2006,Z2006⟩,⟨(R (R Z2804 u86 86) u102 102),Z6434,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u15 Z621 15),Z3859,Z7238,(R u15 Z621 15)⟩,⟨(R u90 Z1339 90),(R Z5192 u124 124),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2171,Z5958,Z2171,Z2171⟩,⟨Z3008,Z6602,Z3008,Z3008⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u127 Z3253 127),Z6780,(R u1 Z40 1)⟩,⟨Z811,Z4466,(R Z7523 u88 88),Z811⟩,⟨Z1536,(R Z5367 u86 86),Z1536,Z1536⟩,⟨Z2365,Z6130,Z2365,Z2365⟩⟩,⟨⟨(R Z271 u8 8),Z3498,Z6924,(R Z271 u8 8)⟩,⟨Z1023,(R Z4946 u86 86),Z7764,Z1023⟩,⟨(R u44 (R u36 Z1833 36) 44),(R Z5508 u124 124),(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨(R u49 Z2610 49),Z6310,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z496,Z3701,Z7108,Z496⟩,⟨Z1189,Z5070,Z1189,Z1189⟩,⟨(R u36 Z2036 36),(R Z5799 u102 102),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u127 Z2852 127),Z6479,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z677,Z3885,Z7292,Z677⟩,⟨Z1381,(R Z5218 u112 112),Z1381,Z1381⟩,⟨Z2215,Z5996,Z2215,Z2215⟩,⟨Z3084,Z6638,Z3084,Z3084⟩⟩⟩,⟨⟨⟨Z87,(R u63 Z3270 63),Z6809,Z87⟩,⟨(R u90 Z905 90),Z4550,Z7578,(R u90 Z905 90)⟩,⟨Z1617,(R Z5398 u86 86),Z1617,Z1617⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6162,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩⟩,⟨⟨(R u79 Z340 79),Z3551,(R Z6952 u88 88),(R u79 Z340 79)⟩,⟨(R Z1072 u86 86),Z4965,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z1922 u102 102),(R (R Z5648 u112 112) u124 124),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R u116 (R Z2698 u100 100) 116) u124 124),(R Z6358 u88 88),(R (R u116 (R Z2698 u100 100) 116) u124 124),(R (R u116 (R Z2698 u100 100) 116) u124 124)⟩⟩,⟨⟨(R u79 Z539 79),Z3758,Z7177,(R u79 Z539 79)⟩,⟨(R u90 Z1262 90),Z5126,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2113,(R (R Z5816 u102 102) u124 124),Z2113,Z2113⟩,⟨Z2899,Z6526,Z2899,Z2899⟩⟩,⟨⟨Z706,Z4118,Z7353,Z706⟩,⟨Z1413,(R Z5266 u124 124),Z1413,Z1413⟩,⟨(R u44 (R u36 Z2251 36) 44),Z6031,(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨(R u127 Z3166 127),Z6695,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨Z141,Z3345,Z6840,Z141⟩,⟨Z950,(R (R Z4714 u112 112) u124 124),Z7633,Z950⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5439 u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2525 113),Z6203,(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R (R u72 Z405 72) u88 88),Z3602,Z6990,(R (R u72 Z405 72) u88 88)⟩,⟨Z1090,(R Z5008 u112 112),Z1090,Z1090⟩,⟨Z1939,(R Z5698 u112 112),Z1939,Z1939⟩,⟨Z2753,(R Z6387 u88 88),Z2753,Z2753⟩⟩,⟨⟨(R u44 Z581 44),Z3816,(R Z7206 u88 88),(R u44 Z581 44)⟩,⟨(R u90 Z1323 90),(R Z5160 u102 102),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2145,(R (R Z5864 u112 112) u124 124),Z2145,Z2145⟩,⟨(R u113 Z2952 113),Z6556,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4262 u86 86),Z7421,(R u15 Z731 15)⟩,⟨Z1465,(R Z5309 u112 112),Z1465,Z1465⟩,⟨Z2316,Z6062,Z2316,Z2316⟩,⟨Z3211,Z6733,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u63 Z3235 63),Z6760,(R u65 Z27 65)⟩,⟨(R u15 Z759 15),Z4342,(R Z7501 u88 88),(R u15 Z759 15)⟩,⟨Z1514,(R Z5349 u86 86),Z1514,Z1514⟩,⟨Z2353,Z6102,Z2353,Z2353⟩⟩,⟨⟨(R u65 Z226 65),Z3460,Z6899,(R u65 Z226 65)⟩,⟨Z987,Z4926,Z7716,Z987⟩,⟨(R Z1813 u100 100),(R Z5486 u124 124),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2550 49),Z6258,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨Z472,Z3666,Z7070,Z472⟩,⟨Z1168,(R Z5049 u124 124),Z1168,Z1168⟩,⟨Z2015,(R Z5747 u112 112),Z2015,Z2015⟩,⟨(R u63 Z2815 63),Z6446,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z645 79),Z3868,Z7246,(R u79 Z645 79)⟩,⟨Z1345,(R (R Z5199 u86 86) u102 102),Z1345,Z1345⟩,⟨Z2181,Z5966,Z2181,Z2181⟩,⟨Z3018,Z6607,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u127 Z3257 127),Z6784,(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4486,(R Z7530 u88 88),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u90 Z1545 90),(R (R Z5371 u86 86) u124 124),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2370,Z6136,Z2370,Z2370⟩⟩,⟨⟨(R u72 Z284 72),Z3519,Z6935,(R u72 Z284 72)⟩,⟨Z1031,(R Z4951 u86 86),Z7799,Z1031⟩,⟨Z1881,(R Z5599 u102 102),Z1881,Z1881⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6318,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩⟩,⟨⟨Z500,Z3719,Z7114,Z500⟩,⟨Z1197,(R (R Z5079 u86 86) u102 102),Z1197,Z1197⟩,⟨Z2044,(R (R Z5803 u102 102) u112 112),Z2044,Z2044⟩,⟨Z2875,Z6495,Z2875,Z2875⟩⟩,⟨⟨Z688,(R Z4060 u86 86),(R Z7307 u88 88),Z688⟩,⟨Z1390,(R Z5238 u102 102),Z1390,Z1390⟩,⟨Z2235,Z6003,Z2235,Z2235⟩,⟨(R u63 Z3126 63),Z6648,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u63 Z3274 63),Z6817,(R u1 Z104 1)⟩,⟨Z925,(R Z4610 u102 102),Z7591,Z925⟩,⟨Z1630,(R (R Z5404 u86 86) u112 112),Z1630,Z1630⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6168,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩⟩,⟨⟨(R u72 Z380 72),Z3559,(R Z6958 u88 88),(R u72 Z380 72)⟩,⟨Z1078,Z4984,Z1078,Z1078⟩,⟨Z1927,Z5660,Z1927,Z1927⟩,⟨(R u49 Z2707 49),(R Z6364 u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u79 Z550 79),Z3762,Z7187,(R u79 Z550 79)⟩,⟨(R u90 Z1268 90),(R Z5136 u124 124),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2130,(R Z5832 u112 112),Z2130,Z2130⟩,⟨(R u49 Z2917 49),Z6536,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z714,Z4132,Z7368,Z714⟩,⟨(R u90 Z1423 90),(R (R Z5283 u102 102) u124 124),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u44 Z2255 44),Z6038,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3192,Z6710,Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3372,Z6848,(R u72 Z173 72)⟩,⟨Z961,Z4904,Z7643,Z961⟩,⟨Z1712,Z5447,Z1712,Z1712⟩,⟨(R u113 Z2529 113),Z6211,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R u1 Z421 1),Z3616,Z6994,(R u1 Z421 1)⟩,⟨Z1094,(R Z5021 u102 102),Z1094,Z1094⟩,⟨Z1943,(R Z5718 u102 102),Z1943,Z1943⟩,⟨Z2773,(R Z6398 u88 88),Z2773,Z2773⟩⟩,⟨⟨Z599,Z3827,Z7217,Z599⟩,⟨(R u90 Z1327 90),(R Z5164 u102 102),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R u44 Z2149 44),(R Z5870 u112 112),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u113 Z2958 113),Z6566,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4278 u86 86) u102 102),Z7434,(R u15 Z741 15)⟩,⟨Z1481,(R Z5314 u86 86),Z1481,Z1481⟩,⟨Z2321,Z6068,Z2321,Z2321⟩,⟨Z3215,Z6737,Z3215,Z3215⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33918 ok33918)
