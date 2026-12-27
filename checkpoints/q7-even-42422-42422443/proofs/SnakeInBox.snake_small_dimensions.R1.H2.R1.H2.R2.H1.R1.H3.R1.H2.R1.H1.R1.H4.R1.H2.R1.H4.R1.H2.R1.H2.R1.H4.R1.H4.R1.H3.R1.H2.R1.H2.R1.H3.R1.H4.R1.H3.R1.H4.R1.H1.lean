import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1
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
private def s28196 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342709) (lf 57349) (lf 57349)) (node (lf 303139) (lf 963856087936040988) (lf 303139) (lf 303139)) (node (lf 61028197556295) (lf 122609505796164) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577880243) (lf 945846087204765732) (lf 16577880243) (lf 16577880243))) (node (node (lf 10268844169) (lf 107212853116956) (lf 10268844169) (lf 10268844169)) (node (lf 7315365933) (lf 9298086850338686091310) (lf 7315365933) (lf 7315365933)) (node (lf 999917328870719638) (lf 666607517547266056) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16846250171) (lf 990885382684606506) (lf 16846250171) (lf 16846250171))) (node (node (lf 5570207763) (lf 1008913531397734458) (lf 5570207763) (lf 5570207763)) (node (lf 101717107957911) (lf 909801897895477256) (lf 101717107957911) (lf 101717107957911)) (node (lf 106390194929471084095537184) (lf 9002776796880513089548) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2105593) (lf 990895278289256508) (lf 2105593) (lf 2105593))) (node (node (lf 84122707067016) (lf 1080943082922737680) (lf 84122707067016) (lf 84122707067016)) (node (lf 581699) (lf 1004411579561197604) (lf 581699) (lf 581699)) (node (lf 7315742795) (lf 846758099712180244) (lf 7315742795) (lf 7315742795)) (lf 3547567))) (node (node (node (lf 1335435) (lf 3359103) (lf 1335435) (lf 1335435)) (node (lf 1368103) (lf 123151745187884) (lf 1368103) (lf 1368103)) (node (lf 1513262256791076880) (lf 122608834773062) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 139104933028069) (lf 8707800041680603316260) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 13624500363) (lf 113262784528428) (lf 13624500363) (lf 13624500363)) (node (lf 130853629116558) (lf 1008919572671742004) (lf 130853629116558) (lf 130853629116558)) (node (lf 104576584825608357357961242) (lf 747672310840082440) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139105067245757) (lf 945853783786160178) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 29139004465171) (lf 1080983770423492698) (lf 29139004465171) (lf 29139004465171)) (node (lf 8120639541) (lf 1004396184787566604) (lf 8120639541) (lf 8120639541)) (node (lf 1925349) (lf 9002857861673805905932) (lf 1925349) (lf 1925349)) (node (lf 3326221) (lf 9002956972751445442630) (lf 3326221) (lf 3326221))) (node (node (lf 12550627467) (lf 702645107706527768) (lf 12550627467) (lf 12550627467)) (node (lf 12027664488512300269574) (lf 1004411579695415334) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13429788193594314408036) (lf 6272640672762163413028) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3293515))) (node (node (node (lf 10000343173) (lf 878301992559493136) (lf 10000343173) (lf 10000343173)) (node (lf 319497) (lf 1117005965339246636) (lf 319497) (lf 319497)) (node (lf 1728595) (lf 114355585351760) (lf 1728595) (lf 1728595)) (node (lf 16577781975) (lf 801731999043043366) (lf 16577781975) (lf 16577781975))) (node (node (lf 3154255887) (lf 107214061076526) (lf 3154255887) (lf 3154255887)) (node (lf 102816619585683) (lf 8265105228598277226574) (lf 102816619585683) (lf 102816619585683)) (node (lf 1567305453124927516) (lf 9002902895471056437256) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 1056891) (lf 8117414170323392626744) (lf 1056891) (lf 1056891))) (node (node (lf 702645114753925252) (lf 8855121781696298680336) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 102816351084699) (lf 1062926485121916940) (lf 102816351084699) (lf 102816351084699)) (node (lf 7852630117) (lf 7674584206371291693076) (lf 7852630117) (lf 7852630117)) (lf 3440925)) (node (node (lf 86322065875085) (lf 963853888912785432) (lf 86322065875085) (lf 86322065875085)) (node (lf 12175328519692063694914) (lf 1062972119015325738) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7449731119) (lf 7748398213060121411620) (lf 7449731119) (lf 7449731119)) (lf 3277145))) (node (node (node (lf 11208351879) (lf 878301993096364056) (lf 11208351879) (lf 11208351879)) (node (lf 1053944579064422562) (lf 819750793317351470) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 16443482261) (lf 134148203995224) (lf 16443482261) (lf 16443482261)) (node (lf 17249018101) (lf 9002812842170206535722) (lf 17249018101) (lf 17249018101))) (node (node (lf 1140957193) (lf 107214597963828) (lf 1140957193) (lf 1140957193)) (node (lf 31339638464533) (lf 122606552866852) (lf 31339638464533) (lf 31339638464533)) (node (lf 16980353181) (lf 7674584201973245181964) (lf 16980353181) (lf 16980353181)) (node (lf 2023647) (lf 1098979471933505592) (lf 2023647) (lf 2023647))) (node (node (lf 31338296188949) (lf 1080943082922672144) (lf 31338296188949) (lf 31338296188949)) (node (lf 12685107357) (lf 1004418175557320724) (lf 12685107357) (lf 12685107357)) (node (lf 1958119) (lf 8707628896098669903892) (lf 1958119) (lf 1958119)) (lf 3162419)) (node (node (lf 778267) (lf 85765396987932) (lf 778267) (lf 778267)) (node (lf 14027415693) (lf 1004413779926663224) (lf 14027415693) (lf 14027415693)) (node (lf 16175194321) (lf 7748461263454904713252) (lf 16175194321) (lf 16175194321)) (lf 3514795)))) (node (node (node (node (lf 155655) (lf 3408249) (lf 155655) (lf 155655)) (node (lf 1351843) (lf 95661001654316) (lf 1351843) (lf 1351843)) (node (lf 114912858300615) (lf 120952655151172) (lf 114912858300615) (lf 114912858300615)) (node (lf 9224480056519836713138) (lf 7453376408669798318116) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5033271307) (lf 981891931620196380) (lf 5033271307) (lf 5033271307)) (node (lf 59926403915789) (lf 8265123225404600696878) (lf 59926403915789) (lf 59926403915789)) (node (lf 66526963769431) (lf 6272631650169745866760) (lf 66526963769431) (lf 66526963769431)) (node (lf 68727732084845) (lf 6936804531906789441586) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 82814444134824463330082835) (lf 1008919579315667022) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1107986675685277862) (lf 122604674023432) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 140752589668572) (lf 7748434228663000907788) (lf 140752589668572) (lf 140752589668572)) (node (lf 3162371) (lf 945864778902454340) (lf 3162371) (lf 3162371))) (node (node (lf 1269787) (lf 8855364976076177129488) (lf 1269787) (lf 1269787)) (node (lf 1663171) (lf 1004418176631062564) (lf 1663171) (lf 1663171)) (node (lf 7181262891) (lf 891794094777991188) (lf 7181262891) (lf 7181262891)) (lf 3260741))) (node (node (node (lf 7158066364012550996100) (lf 3506559) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88859811120685952352403462) (lf 963870381587218476) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16174948559) (lf 1098987168514957382) (lf 16174948559) (lf 16174948559)) (node (lf 2023543) (lf 9002956954059747770404) (lf 2023543) (lf 2023543))) (node (node (lf 9887652997286160605194) (lf 119859854393388) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 385041) (lf 1080981565829988404) (lf 385041) (lf 385041)) (node (lf 120410684874907) (lf 6936741458422261956616) (lf 120410684874907) (lf 120410684874907)) (node (lf 141304224719037) (lf 9002902918560800620594) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10182728842672787832836) (lf 1117015863829921888) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16711622839) (lf 122604942295052) (lf 16711622839) (lf 16711622839)) (node (lf 1925351) (lf 9002902897670079692812) (lf 1925351) (lf 1925351)) (node (lf 3227925) (lf 1098989367538155594) (lf 3227925) (lf 3227925))) (node (node (lf 1286173) (lf 83566373732376) (lf 1286173) (lf 1286173)) (node (lf 14430101703) (lf 122606687289382) (lf 14430101703) (lf 14430101703)) (node (lf 13429788193594314358828) (lf 747687702660694052) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3539279))) (node (node (node (lf 11074183301) (lf 981891930814890000) (lf 11074183301) (lf 11074183301)) (node (lf 3825508361) (lf 1117010363385823276) (lf 3825508361) (lf 3825508361)) (node (lf 12470512453668770955282) (lf 1062963868517261392) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 2039929) (lf 8707709970787567370278) (lf 2039929) (lf 2039929))) (node (node (lf 9731956871) (lf 927837191689322542) (lf 9731956871) (lf 9731956871)) (node (lf 837769598262853778) (lf 9150566958536455831630) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 16980353243) (lf 6051198665889813790732) (lf 16980353243) (lf 16980353243)) (node (lf 1007711) (lf 945857082321043512) (lf 1007711) (lf 1007711))) (node (node (lf 5838921751) (lf 6420169578360718196752) (lf 5838921751) (lf 5838921751)) (node (lf 1126003273486385306) (lf 1004392886789505044) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 7852564517) (lf 9002749779680795328532) (lf 7852564517) (lf 7852564517)) (lf 3408159)) (node (node (lf 121506572181645) (lf 1116976278525083672) (lf 121506572181645) (lf 121506572181645)) (node (lf 99740291233317385788735498) (lf 122607492431922) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194287) (lf 9002776810074652622884) (lf 16175194287) (lf 16175194287)) (lf 3440987))) (node (node (node (lf 13356032135) (lf 963877532842246168) (lf 13356032135) (lf 13356032135)) (node (lf 4094009387) (lf 1008901980485484590) (lf 4094009387) (lf 4094009387)) (node (lf 16376283284) (lf 1099000919389798492) (lf 16376283284) (lf 16376283284)) (node (lf 1153058410315284664) (lf 8707691958588081111082) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 82209907356971112272592904) (lf 119859854393396) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 64325524299813) (lf 630578720997998600) (lf 64325524299813) (lf 64325524299813)) (node (lf 778331) (lf 8707601870102859120652) (lf 778331) (lf 778331)) (node (lf 8658067577) (lf 945859281344299068) (lf 8658067577) (lf 8658067577))) (node (node (lf 48930482233353) (lf 6715398548333900709904) (lf 48930482233353) (lf 48930482233353)) (node (lf 138551150198940) (lf 1062930883168428052) (lf 138551150198940) (lf 138551150198940)) (node (lf 16040911047) (lf 7305712375291212873748) (lf 16040911047) (lf 16040911047)) (lf 3424565)) (node (node (lf 1269903) (lf 963856087935975452) (lf 1269903) (lf 1269903)) (node (lf 15906611409) (lf 1099000916973879352) (lf 15906611409) (lf 15906611409)) (node (lf 1990771) (lf 9002839860469435924516) (lf 1990771) (lf 1990771)) (lf 3178861)))) (node (node (node (node (lf 1138821) (lf 3187075) (lf 1138821) (lf 1138821)) (node (lf 1351717) (lf 981880382318559276) (lf 1351717) (lf 1351717)) (node (lf 8781650092566125265038) (lf 134148203995204) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 66528306044981) (lf 8707755005684329529380) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 9597722763) (lf 1135014318951071772) (lf 9597722763) (lf 9597722763)) (node (lf 91277957943849737030778894) (lf 9150593962542034059310) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1549304248956297302) (lf 7674584199774221926408) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 68727329366077) (lf 7748461271151486107698) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14161191059) (lf 1008923975214694486) (lf 14161191059) (lf 14161191059)) (node (lf 1515577) (lf 1062972116733624328) (lf 1515577) (lf 1515577)) (node (lf 876645) (lf 8707691942095406694412) (lf 876645) (lf 876645)) (node (lf 3252619) (lf 111056580591684) (lf 3252619) (lf 3252619))) (node (node (lf 6107389979) (lf 8855401004873196158992) (lf 6107389979) (lf 6107389979)) (node (lf 1459221259480481796) (lf 1004423674189283364) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15906726059) (lf 7748542319452104507412) (lf 15906726059) (lf 15906726059)) (lf 3211591))) (node (node (node (lf 4630585349) (lf 878287698908119056) (lf 4630585349) (lf 4630585349)) (node (lf 1035927981531652258) (lf 1116992771199516716) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1974481) (lf 1004418179181199434) (lf 1974481) (lf 1974481)) (node (lf 7986667575) (lf 8707854084876131860516) (lf 7986667575) (lf 7986667575))) (node (node (lf 9731940491) (lf 131952334995500) (lf 9731940491) (lf 9731940491)) (node (lf 925741) (lf 1117015860944044084) (lf 925741) (lf 925741)) (node (lf 9224371956933029609626) (lf 9002812823478508863496) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139104664395965) (lf 9002947954557074407474) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10182836931263069331460) (lf 1135039060579942512) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1531963) (lf 1004413776973873164) (lf 1531963) (lf 1531963)) (node (lf 1990891) (lf 8707854071681992327180) (lf 1990891) (lf 1990891)) (lf 3375385)) (node (node (lf 51129237020685) (lf 1008889885857513496) (lf 51129237020685) (lf 51129237020685)) (node (lf 8486466157489704943750) (lf 1004400584847409194) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175177957) (lf 8707610890496253411364) (lf 16175177957) (lf 16175177957)) (lf 3293521))) (node (node (node (lf 4764803079) (lf 1116999919636250640) (lf 4764803079) (lf 4764803079)) (node (lf 32438613270539) (lf 1117012562409111596) (lf 32438613270539) (lf 32438613270539)) (node (lf 16309248211) (lf 122609640079442) (lf 16309248211) (lf 16309248211)) (node (lf 13872528070710259515448) (lf 7674755353052736733222) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 13892706443) (lf 981891932828155950) (lf 13892706443) (lf 13892706443)) (node (lf 31339638579237) (lf 9298239990318203011150) (lf 31339638579237) (lf 31339638579237)) (node (lf 1843421) (lf 8707529812508821061644) (lf 1843421) (lf 1843421)) (node (lf 2105595) (lf 9002902921859335503928) (lf 2105595) (lf 2105595))) (node (node (lf 14429659287) (lf 783705503087034384) (lf 14429659287) (lf 14429659287)) (node (lf 68723570860085) (lf 1004406080929234964) (lf 68723570860085) (lf 68723570860085)) (node (lf 1876133) (lf 7674593213570546450452) (lf 1876133) (lf 1876133)) (lf 3178789)) (node (node (lf 990878240020267148) (lf 8265069170114444247064) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15772377291) (lf 1004417078058942514) (lf 15772377291) (lf 15772377291)) (node (lf 16040911023) (lf 7305712384087305895972) (lf 16040911023) (lf 16040911023)) (lf 3244381))) (node (node (node (lf 1677860873) (lf 1080971123154092056) (lf 1677860873) (lf 1677860873)) (node (lf 24741897609229) (lf 7600878309163263246382) (lf 24741897609229) (lf 24741897609229)) (node (lf 48934106587207) (lf 6567671468958578475016) (lf 48934106587207) (lf 48934106587207)) (node (lf 8255135803) (lf 7453331375972059414570) (lf 8255135803) (lf 8255135803))) (node (node (lf 79724123619464) (lf 136352529055796) (lf 79724123619464) (lf 79724123619464)) (node (lf 93091568025198314593337380) (lf 1004392885984198664) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1827035) (lf 8707610877302113878028) (lf 1827035) (lf 1827035)) (node (lf 8658034785) (lf 7748524327043827548220) (lf 8658034785) (lf 8658034785))) (node (node (lf 84628054252196339615170568) (lf 8043564121643404345360) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 17248526521) (lf 1004393987374891044) (lf 17248526521) (lf 17248526521)) (node (lf 1974503) (lf 9002812830075578630164) (lf 1974503) (lf 1974503)) (lf 3506487)) (node (node (lf 1826959) (lf 1116978477548273692) (lf 1826959) (lf 1826959)) (node (lf 129757137731786) (lf 1004423675799896124) (lf 129757137731786) (lf 129757137731786)) (node (lf 8255332435) (lf 7674692301558441803812) (lf 8255332435) (lf 8255332435)) (lf 3309933)))) (node (node (node (node (lf 1138823) (lf 3416479) (lf 1138823) (lf 1138823)) (node (lf 11074289796) (lf 1135002771930857516) (lf 11074289796) (lf 11074289796)) (node (lf 53331750412305) (lf 936857580520210502) (lf 53331750412305) (lf 53331750412305)) (node (lf 13724936103172250566708) (lf 8707773020082839044132) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 11476787339) (lf 13086654508) (lf 11476787339) (lf 11476787339)) (node (lf 131403384938639) (lf 9298276001523035996206) (lf 131403384938639) (lf 131403384938639)) (node (lf 1794139) (lf 9002749773083725561864) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672658288700) (lf 846774592386596914) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14161240211) (lf 1117010368419266646) (lf 14161240211) (lf 14161240211)) (node (lf 3825655833) (lf 666609717040283660) (lf 3825655833) (lf 3825655833)) (node (lf 942187) (lf 7674692288364302270476) (lf 942187) (lf 942187)) (node (lf 3326211) (lf 120952453791812) (lf 3326211) (lf 3326211))) (node (node (lf 12550643867) (lf 8855446040869469945872) (lf 12550643867) (lf 12550643867)) (node (lf 56630687948871) (lf 1099000915631702052) (lf 56630687948871) (lf 56630687948871)) (node (lf 16846250155) (lf 990873288056700948) (lf 16846250155) (lf 16846250155)) (lf 3162443))) (node (node (node (lf 2483200005) (lf 107212047745040) (lf 2483200005) (lf 2483200005)) (node (lf 319525) (lf 963883575726948396) (lf 319525) (lf 319525)) (node (lf 16174948497) (lf 1062960569982378058) (lf 16174948497) (lf 16174948497)) (node (lf 16712130775) (lf 7674611237864660615206) (lf 16712130775) (lf 16712130775))) (node (node (lf 10537279629) (lf 136352529055788) (lf 10537279629) (lf 10537279629)) (node (lf 32439284441139) (lf 8265069186607118663734) (lf 32439284441139) (lf 32439284441139)) (node (lf 53332555816989) (lf 8707691939896383438856) (lf 53332555816989) (lf 53332555816989)) (node (lf 9445872513900345000124) (lf 1098976173398622258) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 86321931657349) (lf 6420151563962208682000) (lf 86321931657349) (lf 86321931657349)) (node (lf 103916399648923) (lf 1004418175020449804) (lf 103916399648923) (lf 103916399648923)) (node (lf 1990819) (lf 6567779561946705330196) (lf 1990819) (lf 1990819)) (lf 3490073)) (node (node (lf 85837127663781805736280084) (lf 8264925054926368129048) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1712265) (lf 936842187357421610) (lf 1712265) (lf 1712265)) (node (lf 1957999) (lf 6936741473815424745508) (lf 1957999) (lf 1957999)) (lf 3277139))) (node (node (node (lf 9597689991) (lf 107212584615960) (lf 9597689991) (lf 9597689991)) (node (lf 90068884532266470469812234) (lf 1135030259721961516) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8929206034056095482002) (lf 1098993765584617535) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13872528070710125068344) (lf 1098969576328855590) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 7600842263877932630150) (lf 1116988376039227438) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 29140480991253) (lf 9150666042126304673878) (lf 29140480991253) (lf 29140480991253)) (node (lf 15101304989) (lf 6789140486433576091660) (lf 15101304989) (lf 15101304989)) (node (lf 2056439) (lf 9002947957855609290808) (lf 2056439) (lf 2056439))) (node (node (lf 14429642887) (lf 927820693310373904) (lf 14429642887) (lf 14429642887)) (node (lf 33538661785629) (lf 1004411578487455764) (lf 33538661785629) (lf 33538661785629)) (node (lf 1892455) (lf 6567806583544469602324) (lf 1892455) (lf 1892455)) (lf 3309863)) (node (node (lf 270359) (lf 8265123213309972791320) (lf 270359) (lf 270359)) (node (lf 129207314768011) (lf 1062972119552196658) (lf 129207314768011) (lf 129207314768011)) (node (lf 7584194641) (lf 8707664933691781955620) (lf 7584194641) (lf 7584194641)) (lf 3408225))) (node (node (node (lf 10268778631) (lf 89620667007004) (lf 10268778631) (lf 10268778631)) (node (lf 4094009381) (lf 9297978763947629002798) (lf 4094009381) (lf 4094009381)) (node (lf 48934106488855) (lf 6051198663690790535176) (lf 48934106488855) (lf 48934106488855)) (node (lf 16980598971) (lf 93464394498090) (lf 16980598971) (lf 16980598971))) (node (node (lf 114358941221000) (lf 1080971125167358006) (lf 114358941221000) (lf 114358941221000)) (node (lf 93696104730989123407855654) (lf 74773166587912) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332555800657) (lf 7674611223571009454092) (lf 53332555800657) (lf 53332555800657)) (node (lf 17249050849) (lf 7748569363040101335100) (lf 17249050849) (lf 17249050849))) (node (node (lf 101715094462613) (lf 9297942718657935556624) (lf 101715094462613) (lf 101715094462613)) (node (lf 2097340) (lf 1004406082002976804) (lf 2097340) (lf 2097340)) (node (lf 2040049) (lf 828743701202665492) (lf 2040049) (lf 2040049)) (lf 3440955)) (node (node (lf 6509830173) (lf 7600842270470639566876) (lf 6509830173) (lf 6509830173)) (node (lf 129757137731724) (lf 122608834625604) (lf 129757137731724) (lf 129757137731724)) (node (lf 16846332147) (lf 8707709969688055742500) (lf 16846332147) (lf 16846332147)) (lf 3178869))))) (node (node (node (node (node (lf 90117) (lf 3252619) (lf 90117) (lf 90117)) (node (lf 319523) (lf 1116978477548339228) (lf 319523) (lf 319523)) (node (lf 43435743043599) (lf 115454224400447) (lf 43435743043599) (lf 43435743043599)) (node (lf 16846315731) (lf 90165859614756) (lf 16846315731) (lf 16846315731))) (node (node (lf 684626317392527492) (lf 878301993364799516) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 7315234829) (lf 8265105211006091182126) (lf 7315234829) (lf 7315234829)) (node (lf 1108007568553951382) (lf 8707529810309797806088) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16846119099) (lf 1062942977796276266) (lf 16846119099) (lf 16846119099))) (node (node (lf 5570224147) (lf 1116999922454822970) (lf 5570224147) (lf 5570224147)) (node (lf 101717107859607) (lf 936823495659749384) (lf 101717107859607) (lf 101717107859607)) (node (lf 106390194929471084095471648) (lf 6789203536828359393292) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 17248952545) (lf 1098981670956761148) (lf 17248952545) (lf 17248952545))) (node (node (lf 101165338640532) (lf 1116971880478572560) (lf 101165338640532) (lf 101165338640532)) (node (lf 614467) (lf 1004413778584485924) (lf 614467) (lf 614467)) (node (lf 7315742763) (lf 8117414150532183326740) (lf 7315742763) (lf 7315742763)) (lf 3178821))) (node (node (node (lf 1597579) (lf 3383707) (lf 1597579) (lf 1597579)) (node (lf 3691372583) (lf 131948911951916) (lf 3691372583) (lf 3691372583)) (node (lf 1513271052884099088) (lf 1004423676470984774) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16980582645) (lf 9002947946860493013028) (lf 16980582645) (lf 16980582645))) (node (node (lf 1155085) (lf 117658683621420) (lf 1155085) (lf 1155085)) (node (lf 385069) (lf 1080977167783411764) (lf 385069) (lf 385069)) (node (lf 104576584825608357357895706) (lf 8117315064743311228936) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105067180221) (lf 97862441009202) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 29139004497941) (lf 1117012567442522202) (lf 29139004497941) (lf 29139004497941)) (node (lf 66524279119897) (lf 801717705861644300) (lf 66524279119897) (lf 66524279119897)) (node (lf 1990885) (lf 891789696731480076) (lf 1990885) (lf 1990885)) (node (lf 3457297) (lf 1098987168514900038) (lf 3457297) (lf 3457297))) (node (node (lf 14698111115) (lf 7895909108658213191704) (lf 14698111115) (lf 14698111115)) (node (lf 12027736546106338197510) (lf 1004413778718703654) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13429734148749317144620) (lf 6567788577942053109796) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3359055))) (node (node (node (lf 11074084997) (lf 878304191582781456) (lf 11074084997) (lf 11074084997)) (node (lf 3825524745) (lf 1135020364117164076) (lf 3825524745) (lf 3825524745)) (node (lf 12470512453668972421186) (lf 122609505861712) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16577781943) (lf 9002812839971183280166) (lf 16577781943) (lf 16577781943))) (node (node (lf 5301739535) (lf 819750800632234030) (lf 5301739535) (lf 5301739535)) (node (lf 133603213631667) (lf 8855401038958056620110) (lf 133603213631667) (lf 133603213631667)) (node (lf 1567320846287716380) (lf 9002920909869565952008) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 1056887) (lf 8707709980683172020280) (lf 1056887) (lf 1056887))) (node (node (lf 1237015) (lf 9150269686876188377104) (lf 1237015) (lf 1237015)) (node (lf 846779546229620890) (lf 1062972117002059788) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 7315693637) (lf 7748371182666264117268) (lf 7315693637) (lf 7315693637)) (lf 3490077)) (node (node (lf 103914386186389) (lf 981868287690702872) (lf 103914386186389) (lf 103914386186389)) (node (lf 12175256455500754599946) (lf 1099000916034355242) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175194347) (lf 765702102512386084) (lf 16175194347) (lf 16175194347)) (lf 3293529))) (node (node (node (lf 13355835527) (lf 878304192119652376) (lf 13355835527) (lf 13355835527)) (node (lf 1053937981793255562) (lf 837765192095268910) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 16376365266) (lf 134155384815704) (lf 16376365266) (lf 16376365266)) (node (lf 141303956283577) (lf 7305739408983605051434) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 44531361882121) (lf 107214866432052) (lf 44531361882121) (lf 44531361882121)) (node (lf 64325255864357) (lf 122606687084582) (lf 64325255864357) (lf 64325255864357)) (node (lf 16980353181) (lf 7748371178268217606156) (lf 16980353181) (lf 16980353181)) (node (lf 1958111) (lf 9003002001051137835064) (lf 1958111) (lf 1958111))) (node (node (lf 31337759285257) (lf 1116971880478507024) (lf 31337759285257) (lf 31337759285257)) (node (lf 16980091067) (lf 122605479329812) (lf 16980091067) (lf 16980091067)) (node (lf 2023655) (lf 9002776801278559600660) (lf 2023655) (lf 2023655)) (lf 3309875)) (node (node (lf 778263) (lf 819740897712635932) (lf 778263) (lf 778263)) (node (lf 15906611403) (lf 1004418177973239864) (lf 15906611403) (lf 15906611403)) (node (lf 17248952557) (lf 828752497295687716) (lf 17248952557) (lf 17248952557)) (lf 3539297)))) (node (node (node (node (lf 155659) (lf 3424633) (lf 155659) (lf 155659)) (node (lf 1368227) (lf 819750793317302316) (lf 1368227) (lf 1368227)) (node (lf 8781650092566125297862) (lf 122610311200836) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2007157) (lf 7674737337554715590692) (lf 2007157) (lf 2007157))) (node (node (lf 2885804043) (lf 1008913529384468508) (lf 2885804043) (lf 2885804043)) (node (lf 59927477723149) (lf 8855419035764380090414) (lf 59927477723149) (lf 59927477723149)) (node (lf 53332287348761) (lf 6567779555349635563528) (lf 53332287348761) (lf 53332287348761)) (node (lf 68727732084797) (lf 828760192534904882) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 10134659219) (lf 1080977173353726030) (lf 10134659219) (lf 10134659219)) (node (lf 1107986675685277846) (lf 990866691188293640) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1153045214564942032) (lf 9002812825677532119052) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3187075) (lf 108857557303364) (lf 3187075) (lf 3187075))) (node (node (lf 1946378259) (lf 9150512881256066826256) (lf 1946378259) (lf 1946378259)) (node (lf 1728707) (lf 90165859573796) (lf 1728707) (lf 1728707)) (node (lf 16040960235) (lf 945837291111743508) (lf 16040960235) (lf 16040960235)) (lf 3293509))) (node (node (node (lf 872488965) (lf 3539327) (lf 872488965) (lf 872488965)) (node (lf 100617059360903) (lf 981884780365135916) (lf 100617059360903) (lf 100617059360903)) (node (lf 14027448465) (lf 1099000917913403462) (lf 14027448465) (lf 14027448465)) (node (lf 8121147479) (lf 990882084149723172) (lf 8121147479) (lf 8121147479))) (node (node (lf 9887652997285959254020) (lf 123156241842220) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 925743) (lf 1117010363385823284) (lf 925743) (lf 925743)) (node (lf 9224371956933029675210) (lf 8707628889501600137224) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141304224653501) (lf 909824987169898546) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10182836931263069331474) (lf 1117015865977405536) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 136901614297241) (lf 891789698409218060) (lf 136901614297241) (lf 136901614297241)) (node (lf 1990887) (lf 8707800028486463782924) (lf 1990887) (lf 1990887)) (node (lf 3277077) (lf 1098993765584666706) (lf 3277077) (lf 3277077))) (node (node (lf 33537051025421) (lf 927825091356885016) (lf 33537051025421) (lf 33537051025421)) (node (lf 15503843527) (lf 1004423674323501094) (lf 15503843527) (lf 15503843527)) (node (lf 139104396091627) (lf 7674593222366639472676) (lf 139104396091627) (lf 139104396091627)) (lf 3178833))) (node (node (node (lf 738671712145571973) (lf 1008913528579162128) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 466953) (lf 1135024762163740716) (lf 466953) (lf 466953)) (node (lf 14698602707) (lf 1062972121565462608) (lf 14698602707) (lf 14698602707)) (node (lf 66528440393817) (lf 9002857875967457067046) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 11745239183) (lf 963865988708352046) (lf 11745239183) (lf 11745239183)) (node (lf 1089973376620322978) (lf 9150593980134220103758) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 14832853149) (lf 6272559594774731063308) (lf 14832853149) (lf 14832853149)) (node (lf 1007679) (lf 101160975892536) (lf 1007679) (lf 1007679))) (node (node (lf 10268893331) (lf 7600761199080276983824) (lf 10268893331) (lf 10268893331)) (node (lf 1126002723126591642) (lf 1004393986301149204) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6778560549) (lf 6272640663966070390804) (lf 6778560549) (lf 6778560549)) (lf 3440927)) (node (node (lf 121508719730837) (lf 1134990677303001112) (lf 121508719730837) (lf 121508719730837)) (node (lf 14698537163) (lf 1004411580500721714) (lf 14698537163) (lf 14698537163)) (node (lf 16040943823) (lf 6789203550022498926628) (lf 16040943823) (lf 16040943823)) (lf 3490139))) (node (node (node (lf 1122313) (lf 981891931351760920) (lf 1122313) (lf 1122313)) (node (lf 3020251149) (lf 1080959575597154350) (lf 3020251149) (lf 3020251149)) (node (lf 134155184259220) (lf 1099008066416705644) (lf 134155184259220) (lf 134155184259220)) (node (lf 2056315) (lf 9002839863767970807850) (lf 2056315) (lf 2056315))) (node (node (lf 79724190736521) (lf 123158389325876) (lf 79724190736521) (lf 79724190736521)) (node (lf 64325524299797) (lf 666607518017028104) (lf 64325524299797) (lf 64325524299797)) (node (lf 778327) (lf 9002749775282748817420) (lf 778327) (lf 778327)) (node (lf 8658067569) (lf 103359999148092) (lf 8658067569) (lf 8658067569))) (node (node (lf 48932092846089) (lf 6862972500923845558288) (lf 48932092846089) (lf 48932092846089)) (node (lf 516155) (lf 1062972117538930708) (lf 516155) (lf 516155)) (node (lf 16040911015) (lf 7674647256766074994708) (lf 16040911015) (lf 16040911015)) (lf 3359031)) (node (node (lf 1826971) (lf 981870486713892892) (lf 1826971) (lf 1826971)) (node (lf 14832771213) (lf 103360468910140) (lf 14832771213) (lf 14832771213)) (node (lf 7852679251) (lf 846766894463025188) (lf 7852679251) (lf 7852679251)) (lf 3195245)))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 1204357) (lf 1204357)) (node (lf 3557138469) (lf 1008901980485435436) (lf 3557138469) (lf 3557138469)) (node (lf 8781650092016033906830) (lf 134155384815684) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13724936103172250681444) (lf 9002902910864219226148) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10403029131) (lf 95668450738220) (lf 10403029131) (lf 10403029131)) (node (lf 96218744414351) (lf 9298167915131978907694) (lf 96218744414351) (lf 96218744414351)) (node (lf 1549291054346977304) (lf 738665111585325064) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 68727329235005) (lf 828760193877082162) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12013723795) (lf 1008923977362178134) (lf 12013723795) (lf 12013723795)) (node (lf 3825655861) (lf 1098953083654234120) (lf 3825655861) (lf 3825655861)) (node (lf 942181) (lf 9002839847275296391180) (lf 942181) (lf 942181)) (node (lf 3285391) (lf 114355115524164) (lf 3285391) (lf 3285391))) (node (node (lf 85232590957988797898440714) (lf 9150548910053085855760) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1459221259480481796) (lf 1062939679261450276) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040943819) (lf 909808494495481876) (lf 16040943819) (lf 16040943819)) (lf 3227975))) (node (node (node (lf 1409392645) (lf 79167790276624) (lf 1409392645) (lf 1409392645)) (node (lf 1035923583015338118) (lf 1008908577555300396) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1712273) (lf 122609103208522) (lf 1712273) (lf 1712273)) (node (lf 113038991888536552793096246) (lf 9003001990056021557284) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 10537246859) (lf 131948912074796) (lf 10537246859) (lf 10537246859)) (node (lf 7583670289) (lf 1135030259721961524) (lf 7583670289) (lf 7583670289)) (node (lf 9224371956382669815962) (lf 6936804508817045258248) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139104127525053) (lf 945853784188928050) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 86321931657363) (lf 1135043458626453624) (lf 86321931657363) (lf 86321931657363)) (node (lf 94905178124558541550665754) (lf 936825694683004940) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1925315) (lf 9003074034455920082956) (lf 1925315) (lf 1925315)) (lf 3408153)) (node (node (lf 51131384569877) (lf 1080947480969183256) (lf 51131384569877) (lf 51131384569877)) (node (lf 1712327) (lf 93464864260138) (lf 1712327) (lf 1712327)) (node (lf 16980517101) (lf 9002758795676143108132) (lf 16980517101) (lf 16980517101)) (lf 3342673))) (node (node (node (lf 2617368583) (lf 1135014318145765392) (lf 2617368583) (lf 2617368583)) (node (lf 58827831877675) (lf 1135026961187029036) (lf 58827831877675) (lf 58827831877675)) (node (lf 14698569875) (lf 1004423677276291154) (lf 14698569875) (lf 14698569875)) (node (lf 113643749955258445950812216) (lf 8117504232420335550502) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 11745222791) (lf 1008901984982138926) (lf 11745222791) (lf 11745222791)) (node (lf 33538661834789) (lf 8265123247394833252438) (lf 33538661834789) (lf 33538661834789)) (node (lf 16980386013) (lf 6125057699778824273932) (lf 16980386013) (lf 16980386013)) (node (lf 2105591) (lf 7748542339243313807416) (lf 2105591) (lf 2105591))) (node (node (lf 12282159251) (lf 79168327221264) (lf 12282159251) (lf 12282159251)) (node (lf 33539064438813) (lf 81370236354580) (lf 33539064438813) (lf 33539064438813)) (node (lf 16443613413) (lf 747678907909849108) (lf 16443613413) (lf 16443613413)) (lf 3260709)) (node (node (lf 990895282651873428) (lf 9150512885654113337368) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 14698504331) (lf 1004418177570586674) (lf 14698504331) (lf 14698504331)) (node (lf 16040714415) (lf 7674647265562168016932) (lf 16040714415) (lf 16040714415)) (lf 3277149))) (node (node (node (lf 9739988966106397196292) (lf 1116982327987077144) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 59926403964965) (lf 8043600166933097791534) (lf 59926403964965) (lf 59926403964965)) (node (lf 65426915254355) (lf 6936606350433440595976) (lf 65426915254355) (lf 65426915254355)) (node (lf 16980599027) (lf 7674692304856976687146) (lf 16980599027) (lf 16980599027))) (node (node (lf 936828446616682632) (lf 138551552344116) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 93091568025198314593222676) (lf 1004393985495842824) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1827031) (lf 6936741460621285212172) (lf 1827031) (lf 1827031)) (node (lf 8657969249) (lf 9002902924058358759484) (lf 8657969249) (lf 8657969249))) (node (node (lf 84628054252200188107210760) (lf 8264925050528321617936) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1540280) (lf 1004396186398179364) (lf 1540280) (lf 1540280)) (node (lf 2040039) (lf 7305739396888977145876) (lf 2040039) (lf 2040039)) (lf 3522871)) (node (node (lf 122056126677134) (lf 1134992876326191132) (lf 122056126677134) (lf 122056126677134)) (node (lf 120960239353996) (lf 1062972120223285308) (lf 120960239353996) (lf 120960239353996)) (node (lf 8255332403) (lf 7748479277853414228004) (lf 8255332403) (lf 8255332403)) (lf 3285391)))) (node (node (node (node (lf 1204359) (lf 3441021) (lf 1204359) (lf 1204359)) (node (lf 15302172834) (lf 100059182432300) (lf 15302172834) (lf 15302172834)) (node (lf 62127843434513) (lf 1004417079401119814) (lf 62127843434513) (lf 62127843434513)) (node (lf 139104933028083) (lf 7748569349845961801764) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13624270987) (lf 107214597963820) (lf 13624270987) (lf 13624270987)) (node (lf 96218677297294) (lf 963870381587218484) (lf 96218677297294) (lf 96218677297294)) (node (lf 51133398278219) (lf 6567788562548890320904) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672121417788) (lf 8707709977384637136946) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14161436819) (lf 1135024766928781398) (lf 14161436819) (lf 14161436819)) (node (lf 8120639543) (lf 738667311078342668) (lf 8120639543) (lf 8120639543)) (node (lf 876579) (lf 7748479264659274694668) (lf 876579) (lf 876579)) (node (lf 3211529) (lf 134148203937860) (lf 3211529) (lf 3211529))) (node (node (lf 14698127515) (lf 9150593946049359642640) (lf 14698127515) (lf 14698127515)) (node (lf 47834057990151) (lf 1004400584578973734) (lf 47834057990151) (lf 47834057990151)) (node (lf 15772246187) (lf 1062930883168370708) (lf 15772246187) (lf 15772246187)) (lf 3195211))) (node (node (node (lf 4630683653) (lf 783715955024183312) (lf 4630683653) (lf 4630683653)) (node (lf 3825524773) (lf 981897974504865836) (lf 3825524773) (lf 3825524773)) (node (lf 16175079633) (lf 1099000918181838922) (lf 16175079633) (lf 16175079633)) (node (lf 16712130743) (lf 8707628905994274553894) (lf 16712130743) (lf 16712130743))) (node (node (lf 10537246853) (lf 138549404860460) (lf 10537246853) (lf 10537246853)) (node (lf 92487031319406406334308386) (lf 9150666024534118629430) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 68725718605853) (lf 9002839845076273135624) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445872513899808129212) (lf 9003001997752602951730) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10537345173) (lf 7895891089861657165840) (lf 10537345173) (lf 10537345173)) (node (lf 138001394393267) (lf 76972190007308) (lf 138001394393267) (lf 138001394393267)) (node (lf 1597603) (lf 6789140490831622602772) (lf 1597603) (lf 1597603)) (lf 3244315)) (node (node (lf 85837127663781805736280076) (lf 8855220865286147522584) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 13960265864) (lf 1004418177033715754) (lf 13960265864) (lf 13960265864)) (node (lf 7584211023) (lf 765702101170208804) (lf 7584211023) (lf 7584211023)) (lf 3359063))) (node (node (node (lf 10134560903) (lf 783715955561054232) (lf 10134560903) (lf 10134560903)) (node (lf 102816082649227) (lf 1117024657037197356) (lf 102816082649227) (lf 102816082649227)) (node (lf 16443482323) (lf 1099000918718709842) (lf 16443482323) (lf 16443482323)) (node (lf 16712130805) (lf 8707854085975643488294) (lf 16712130805) (lf 16712130805))) (node (node (lf 1187857) (lf 1116999921649516590) (lf 1187857) (lf 1187857)) (node (lf 64324987412517) (lf 9150593986731289870426) (lf 64324987412517) (lf 64324987412517)) (node (lf 139103322218653) (lf 6936714439023520940044) (lf 139103322218653) (lf 139103322218653)) (node (lf 2056431) (lf 945857082723811384) (lf 2056431) (lf 2056431))) (node (node (lf 14429905047) (lf 963849490866208784) (lf 14429905047) (lf 14429905047)) (node (lf 68723570810925) (lf 1004413777510744084) (lf 68723570810925) (lf 68723570810925)) (node (lf 7449927751) (lf 7305676346494193844244) (lf 7449927751) (lf 7449927751)) (lf 3162411)) (node (node (lf 778273) (lf 8855446045267516456984) (lf 778273) (lf 778273)) (node (lf 8634058124478159274122) (lf 1099000916571226162) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13577380161132323242064) (lf 9002812838871671652388) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3440993))) (node (node (node (lf 84122371432581) (lf 107212853051420) (lf 84122371432581) (lf 84122371432581)) (node (lf 3020201997) (lf 8264979110216524578862) (lf 3020201997) (lf 3020201997)) (node (lf 47834326425623) (lf 6124985639985762959368) (lf 47834326425623) (lf 47834326425623)) (node (lf 16846315739) (lf 9002902914162754109482) (lf 16846315739) (lf 16846315739))) (node (node (lf 1204243) (lf 1116999922186387510) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407855638) (lf 122604673859592) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 70925010280529) (lf 7748398199865981878284) (lf 70925010280529) (lf 70925010280529)) (node (lf 2105597) (lf 945859281747066940) (lf 2105597) (lf 2105597))) (node (node (lf 101715094462601) (lf 927820693310439440) (lf 101715094462601) (lf 101715094462601)) (node (lf 2097336) (lf 90166329376804) (lf 2097336) (lf 2097336)) (node (lf 136355549855972) (lf 8707691946493453205524) (lf 136355549855972) (lf 136355549855972)) (lf 3506491)) (node (node (lf 2214797329) (lf 8264925057125391384604) (lf 2214797329) (lf 2214797329)) (node (lf 1695823) (lf 111057050353732) (lf 1695823) (lf 1695823)) (node (lf 16443662547) (lf 9002857874867945439268) (lf 16443662547) (lf 16443662547)) (lf 3195253))))) (node (node (node (node (node (lf 155653) (lf 3277175) (lf 155653) (lf 155653)) (node (lf 352291) (lf 8265069172313467502620) (lf 352291) (lf 352291)) (node (lf 100949364644900102929465358) (lf 122609640030276) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846315699) (lf 1062939679261229092) (lf 16846315699) (lf 16846315699))) (node (node (lf 1138699) (lf 927848736091652124) (lf 1138699) (lf 1138699)) (node (lf 33538124849165) (lf 8855401021365870575662) (lf 33538124849165) (lf 33538124849165)) (node (lf 1108007568553853078) (lf 9002677715489687502856) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9298289549712696230074) (lf 1098971775352111146) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5570256915) (lf 963883583041880142) (lf 5570256915) (lf 5570256915)) (node (lf 135802102669479) (lf 945830694914506760) (lf 135802102669479) (lf 135802102669479)) (node (lf 106390194929471083827036192) (lf 6936777489418304241676) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 2105585) (lf 9003074060844199149628) (lf 2105585) (lf 2105585))) (node (node (lf 101165338640520) (lf 8855274904083629555728) (lf 101165338640520) (lf 101165338640520)) (node (lf 680003) (lf 936838888822538276) (lf 680003) (lf 680003)) (node (lf 7449960523) (lf 8707709960891962720276) (lf 7449960523) (lf 7449960523)) (lf 3195205))) (node (node (node (lf 1335443) (lf 3408255) (lf 1335443) (lf 1335443)) (node (lf 3691307015) (lf 136347495333932) (lf 3691307015) (lf 3691307015)) (node (lf 1712335) (lf 1062958370959122502) (lf 1712335) (lf 1712335)) (node (lf 16980549861) (lf 945846087607533604) (lf 16980549861) (lf 16980549861))) (node (node (lf 24740957921293) (lf 117660831105068) (lf 24740957921293) (lf 24740957921293)) (node (lf 3154485265) (lf 981902372551442484) (lf 3154485265) (lf 3154485265)) (node (lf 121510733439179) (lf 8707610875103090622472) (lf 121510733439179) (lf 121510733439179)) (node (lf 139105067049149) (lf 1098976173398458418) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 29138736029701) (lf 1135026965952036954) (lf 29138736029701) (lf 29138736029701)) (node (lf 8120639513) (lf 1004400582834143244) (lf 8120639513) (lf 8120639513)) (node (lf 1876163) (lf 945832893065232396) (lf 1876163) (lf 1876163)) (node (lf 3391763) (lf 9002956974950468698186) (lf 3391763) (lf 3391763))) (node (node (lf 14698373275) (lf 8855139800492854706200) (lf 14698373275) (lf 14698373275)) (node (lf 12027736550504384708614) (lf 1004417077253636134) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13429788193594314407980) (lf 6789149506826970382372) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3457359))) (node (node (node (lf 10000375941) (lf 927848735286345744) (lf 10000375941) (lf 10000375941)) (node (lf 466981) (lf 1008923970718318636) (lf 466981) (lf 466981)) (node (lf 12470404365078690807826) (lf 990906273606893648) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16577650871) (lf 7674674288259443916838) (lf 16577650871) (lf 16577650871))) (node (node (lf 5301985295) (lf 878301994572759086) (lf 5301985295) (lf 5301985295)) (node (lf 133602945163411) (lf 9150548944137946316878) (lf 133602945163411) (lf 133602945163411)) (node (lf 15101305051) (lf 9002947931467330224136) (lf 15101305051) (lf 15101305051)) (node (lf 1056863) (lf 891813885987291192) (lf 1056863) (lf 1056863))) (node (node (lf 3691192343) (lf 9297843639466133225488) (lf 3691192343) (lf 3691192343)) (node (lf 1126003273486450858) (lf 1098955282677751820) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 7315693605) (lf 738671708655091732) (lf 7315693605) (lf 7315693605)) (lf 3522845)) (node (node (lf 103914386186381) (lf 1008889885857579032) (lf 103914386186381) (lf 103914386186381)) (node (lf 12175328513094792527882) (lf 1004406082942500914) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175194343) (lf 8117333094534983532580) (lf 16175194343) (lf 16175194343)) (lf 3359067))) (node (node (node (lf 11208417415) (lf 927848735823216664) (lf 11208417415) (lf 11208417415)) (node (lf 1053944578863022218) (lf 927837185984856110) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 14765670548) (lf 1062970465587028060) (lf 14765670548) (lf 14765670548)) (node (lf 16712114361) (lf 7748461266753439596586) (lf 16712114361) (lf 16712114361))) (node (node (lf 5435957261) (lf 113262784528436) (lf 5435957261) (lf 5435957261)) (node (lf 64325255864341) (lf 122607492390962) (lf 64325255864341) (lf 64325255864341)) (node (lf 1826911) (lf 738667310608580620) (lf 1826911) (lf 1826911)) (node (lf 1153058960071049438) (lf 9003074058645175894072) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 48929945329673) (lf 1134986279256424464) (lf 48929945329673) (lf 48929945329673)) (node (lf 139100906021021) (lf 990873288258060308) (lf 139100906021021) (lf 139100906021021)) (node (lf 1892551) (lf 6789203541226405904404) (lf 1892551) (lf 1892551)) (lf 3375413)) (node (node (lf 86441664369572614215221262) (lf 837755296490553372) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 14832722061) (lf 122607895248952) (lf 14832722061) (lf 14832722061)) (node (lf 16175177937) (lf 8117396144929766834212) (lf 16175177937) (lf 16175177937)) (lf 3162467)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3449251) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400995) (lf 927837185984806956) (lf 1400995) (lf 1400995)) (node (lf 8191291231262545068174) (lf 129749620613188) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 66528306159669) (lf 7748524313849688014884) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 5033385995) (lf 1080971123422527516) (lf 5033385995) (lf 5033385995)) (node (lf 1433647) (lf 9298140893534214635566) (lf 1433647) (lf 1433647)) (node (lf 66526426882073) (lf 6789140484234552836104) (lf 66526426882073) (lf 66526426882073)) (node (lf 70926889558125) (lf 7305739413381651562546) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10403094675) (lf 1117005970372755534) (lf 10403094675) (lf 10403094675)) (node (lf 1107986675685179542) (lf 1004423672310235144) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 140752589668560) (lf 7305739392490930634764) (lf 140752589668560) (lf 140752589668560)) (node (lf 3219847) (lf 1098987168514752580) (lf 3219847) (lf 3219847))) (node (node (lf 3959660571) (lf 8043744265628499492880) (lf 3959660571) (lf 3959660571)) (node (lf 178127595151426) (lf 122606553071652) (lf 178127595151426) (lf 178127595151426)) (node (lf 16846266603) (lf 81369766592532) (lf 16846266603) (lf 16846266603)) (lf 3342661))) (node (node (node (lf 1409359877) (lf 95668450910254) (lf 1409359877) (lf 1409359877)) (node (lf 127005875364007) (lf 1008906378532012076) (lf 127005875364007) (lf 127005875364007)) (node (lf 123709085573265) (lf 936859779543466058) (lf 123709085573265) (lf 123709085573265)) (node (lf 8121147447) (lf 1062939679261392932) (lf 8121147447) (lf 8121147447))) (node (node (lf 9887652997286160605188) (lf 123158389325868) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 7583686673) (lf 1135024762163740724) (lf 7583686673) (lf 7583686673)) (node (lf 8191345281055680184474) (lf 6789203534629336137736) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141304224522429) (lf 8117477217419641045042) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10182836929063844724740) (lf 1135030264486920288) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 16711622809) (lf 1004411577950584844) (lf 16711622809) (lf 16711622809)) (node (lf 1892547) (lf 9002956940865608237068) (lf 1892547) (lf 1892547)) (lf 3293461)) (node (node (lf 51129237069837) (lf 963853888912719896) (lf 51129237069837) (lf 51129237069837)) (node (lf 15503909063) (lf 1062972118746890278) (lf 15503909063) (lf 15503909063)) (node (lf 16175177963) (lf 747687704002871332) (lf 16175177963) (lf 16175177963)) (lf 3211601))) (node (node (node (lf 1105927) (lf 1080953530431176720) (lf 1105927) (lf 1105927)) (node (lf 1400875) (lf 1008926169741606956) (lf 1400875) (lf 1400875)) (node (lf 16309215443) (lf 1098992666073096272) (lf 16309215443) (lf 16309215443)) (node (lf 70926621122649) (lf 936839987327434790) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 13892722831) (lf 963877534318641198) (lf 13892722831) (lf 13892722831)) (node (lf 1089971177395601554) (lf 9298167932724164952142) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 16980353243) (lf 7305577262904345001996) (lf 16980353243) (lf 16980353243)) (node (lf 974959) (lf 7453376419664914595896) (lf 974959) (lf 974959))) (node (node (lf 10268893319) (lf 8264843985735028801552) (lf 10268893319) (lf 10268893319)) (node (lf 1548349) (lf 1004396185324437524) (lf 1548349) (lf 1548349)) (node (lf 1941733) (lf 6567788569145960087572) (lf 1941733) (lf 1941733)) (lf 3490079)) (node (node (lf 121508719730829) (lf 8855256894083166552088) (lf 121508719730829) (lf 121508719730829)) (node (lf 15772278987) (lf 1004413779524010034) (lf 15772278987) (lf 15772278987)) (node (lf 16040943791) (lf 6936777502612443775012) (lf 16040943791) (lf 16040943791)) (lf 3539291))) (node (node (node (lf 13745036271623) (lf 1008895936929988632) (lf 13745036271623) (lf 13745036271623)) (node (lf 7315234859) (lf 1116988373152989230) (lf 7315234859) (lf 7315234859)) (node (lf 16376365204) (lf 6051162634893771505672) (lf 16376365204) (lf 16376365204)) (node (lf 8389615707) (lf 846770192997908522) (lf 8389615707) (lf 8389615707))) (node (node (lf 114908697059469) (lf 131954482479156) (lf 114908697059469) (lf 114908697059469)) (node (lf 64324987297813) (lf 1004384089891045384) (lf 64324987297813) (lf 64324987297813)) (node (lf 778319) (lf 6936723446222775697420) (lf 778319) (lf 778319)) (node (lf 8658067553) (lf 1062952873400762428) (lf 8658067553) (lf 8658067553))) (node (node (lf 84626873552489231146975240) (lf 7600842263873569800208) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 516151) (lf 1098959680724262932) (lf 516151) (lf 516151)) (node (lf 16577781927) (lf 7748434233061047418900) (lf 16577781927) (lf 16577781927)) (lf 3408183)) (node (node (lf 1237135) (lf 1008892084880769052) (lf 1237135) (lf 1237135)) (node (lf 15906513037) (lf 891816085010505788) (lf 15906513037) (lf 15906513037)) (node (lf 7852679219) (lf 7305757420083579682852) (lf 7852679219) (lf 7852679219)) (lf 3244397)))) (node (node (node (node (lf 1335429) (lf 3375485) (lf 1335429) (lf 1335429)) (node (lf 3557072901) (lf 1080959575597105196) (lf 3557072901) (lf 3557072901)) (node (lf 1712209) (lf 909835982755938374) (lf 1712209) (lf 1712209)) (node (lf 13724918087124272316468) (lf 7748542328248197529636) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 11476770955) (lf 107214061027372) (lf 11476770955) (lf 11476770955)) (node (lf 131403384971431) (lf 9150666020136072118318) (lf 131403384971431) (lf 131403384971431)) (node (lf 1549304248486510616) (lf 8117306057544056471560) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 68726792364093) (lf 8707691962986127622194) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14161207443) (lf 1080981571400237142) (lf 14161207443) (lf 14161207443)) (node (lf 31339772813337) (lf 1098953083654496264) (lf 31339772813337) (lf 31339772813337)) (node (lf 876647) (lf 7305757406889440149516) (lf 876647) (lf 876647)) (node (lf 3293443) (lf 115454627168324) (lf 3293443) (lf 3293443))) (node (node (lf 10537361555) (lf 8265123208911926280208) (lf 10537361555) (lf 10537361555)) (node (lf 1459221259480481796) (lf 1062972118612672548) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040943787) (lf 9002947938064399990804) (lf 16040943787) (lf 16040943787)) (lf 3260743))) (node (node (node (lf 2483134469) (lf 89619861700624) (lf 2483134469) (lf 2483134469)) (node (lf 1035927981061849222) (lf 1080966172666970156) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16175079633) (lf 990902975072010314) (lf 16175079633) (lf 16175079633)) (node (lf 16712130803) (lf 9003074047650059616292) (lf 16712130803) (lf 16712130803))) (node (node (lf 86321394720901) (lf 131954482479148) (lf 86321394720901) (lf 86321394720901)) (node (lf 925713) (lf 1117024657037197364) (lf 925713) (lf 925713)) (node (lf 1810525) (lf 7674674271766769500168) (lf 1810525) (lf 1810525)) (node (lf 9445872513900345131228) (lf 9002956961756329164850) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10268876947) (lf 5756068777307456864272) (lf 10268876947) (lf 10268876947)) (node (lf 94905178124558541550600218) (lf 1004417075508805644) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1925283) (lf 6125057704176870785044) (lf 1925283) (lf 1925283)) (lf 3424537)) (node (node (lf 51131384569869) (lf 1116976278525018136) (lf 51131384569869) (lf 51131384569869)) (node (lf 14027382921) (lf 122606955561002) (lf 14027382921) (lf 14027382921)) (node (lf 16980484325) (lf 6567806592340562624548) (lf 16980484325) (lf 16980484325)) (lf 3162451))) (node (node (node (lf 4764917767) (lf 878287699444989976) (lf 4764917767) (lf 4764917767)) (node (lf 90068884532267570048622626) (lf 1080987063388209196) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 16309182611) (lf 1062964968028889170) (lf 16309182611) (lf 16309182611)) (node (lf 13872496543863466033208) (lf 8707800042780114944038) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 13892706439) (lf 1008913530592428078) (lf 13892706439) (lf 13892706439)) (node (lf 33538661834773) (lf 8855446079352376918102) (lf 33538661834773) (lf 33538661834773)) (node (lf 15101304989) (lf 6272631652368769122316) (lf 15101304989) (lf 15101304989)) (node (lf 2105583) (lf 909828285704781880) (lf 2105583) (lf 2105583))) (node (node (lf 14429642899) (lf 819734300642869264) (lf 14429642899) (lf 14429642899)) (node (lf 68723570860077) (lf 122605479165972) (lf 68723570860077) (lf 68723570860077)) (node (lf 15906676901) (lf 8117315071340380995604) (lf 15906676901) (lf 15906676901)) (lf 3309861)) (node (node (lf 990895282651873420) (lf 8265105198911463276568) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 129207314800843) (lf 122607492595762) (lf 129207314800843) (lf 129207314800843)) (node (lf 8855513644349823500462) (lf 7748434241857140441124) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3318163))) (node (node (node (lf 84122371432583) (lf 1116999920173121560) (lf 84122371432583) (lf 84122371432583)) (node (lf 59927477723179) (lf 8264961095818015064110) (lf 59927477723179) (lf 59927477723179)) (node (lf 48934106587159) (lf 8707493781512778776584) (lf 48934106587159) (lf 48934106587159)) (node (lf 16980599019) (lf 846770194340085802) (lf 16980599019) (lf 16980599019))) (node (node (lf 114358941237388) (lf 963877534855512118) (lf 114358941237388) (lf 114358941237388)) (node (lf 1499191) (lf 1004400582565707784) (lf 1499191) (lf 1499191)) (node (lf 1827023) (lf 765688907030675468) (lf 1827023) (lf 1827023)) (node (lf 17249050873) (lf 7748542341442337062972) (lf 17249050873) (lf 17249050873))) (node (node (lf 84628054252200188107194376) (lf 8855220860888101011472) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 17181409464) (lf 1004400584444756004) (lf 17181409464) (lf 17181409464)) (node (lf 1974501) (lf 7674674278363839266836) (lf 1974501) (lf 1974501)) (lf 3359035)) (node (node (lf 2214830105) (lf 783712100559470620) (lf 2214830105) (lf 2214830105)) (node (lf 129756332376204) (lf 1099000917242314812) (lf 129756332376204) (lf 129756332376204)) (node (lf 7718199347) (lf 846766895805202468) (lf 7718199347) (lf 7718199347)) (lf 3457393)))) (node (node (node (node (lf 1597575) (lf 3506557) (lf 1597575) (lf 1597575)) (node (lf 125355399856260) (lf 113254932578348) (lf 125355399856260) (lf 125355399856260)) (node (lf 62128917192721) (lf 1004418178912763974) (lf 62128917192721) (lf 62128917192721)) (node (lf 16712114419) (lf 936838888352776228) (lf 16712114419) (lf 16712114419))) (node (node (lf 11476885643) (lf 102265520603180) (lf 11476885643) (lf 11476885643)) (node (lf 130853629149350) (lf 1080963973643681844) (lf 130853629149350) (lf 130853629149350)) (node (lf 67626072694859) (lf 6789149491433807593480) (lf 67626072694859) (lf 67626072694859)) (node (lf 114852675792886373586534460) (lf 9002857882564526833714) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 7748434236364146507923) (lf 1008926174237950042) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524279136281) (lf 1004392886252634124) (lf 66524279136281) (lf 66524279136281)) (node (lf 106994141370981130044981282) (lf 846753701665669132) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326217) (lf 1099008059235991620) (lf 3326217) (lf 3326217))) (node (node (lf 12550627475) (lf 9150666003643397701648) (lf 12550627475) (lf 12550627475)) (node (lf 56630151012359) (lf 1004403883113906214) (lf 56630151012359) (lf 56630151012359)) (node (lf 1941613) (lf 1098959680724205588) (lf 1941613) (lf 1941613)) (lf 3244363))) (node (node (node (lf 4630814725) (lf 878297594512916496) (lf 4630814725) (lf 4630814725)) (node (lf 2617548809) (lf 1008919572671741996) (lf 2617548809) (lf 2617548809)) (node (lf 16174948497) (lf 945870277333106768) (lf 16174948497) (lf 16174948497)) (node (lf 16577880279) (lf 6789203551122010554406) (lf 16577880279) (lf 16577880279))) (node (node (lf 702640716170477700) (lf 138551552344108) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 92487031301390908245950482) (lf 8265069188806141919290) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 68725987057693) (lf 8707709954294892953608) (lf 68725987057693) (lf 68725987057693)) (node (lf 9335178535360133824700) (lf 9003074055346641010738) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10268876933) (lf 8043465042451602014224) (lf 10268876933) (lf 10268876933)) (node (lf 103916399583387) (lf 990868890211549196) (lf 103916399583387) (lf 103916399583387)) (node (lf 8929278100447367282850) (lf 6936714443421567451156) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3375389)) (node (node (lf 85837127663780156267462668) (lf 9150368770466037219352) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1663051) (lf 122606955724842) (lf 1663051) (lf 1663051)) (node (lf 7584210991) (lf 7305676355290286866468) (lf 7584210991) (lf 7584210991)) (lf 3178841))) (node (node (node (lf 11208302727) (lf 878297595049787416) (lf 11208302727) (lf 11208302727)) (node (lf 129205167055019) (lf 1135039055815114796) (lf 129205167055019) (lf 129205167055019)) (node (lf 14832787605) (lf 122610311200856) (lf 14832787605) (lf 14832787605)) (node (lf 136905775554745) (lf 9003074048749571244070) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1140973581) (lf 1135002774548742190) (lf 1140973581) (lf 1140973581)) (node (lf 64324987412501) (lf 9150666047623862812768) (lf 64324987412501) (lf 64324987412501)) (node (lf 2072797) (lf 738667309266403340) (lf 2072797) (lf 2072797)) (node (lf 2056415) (lf 990893079266000952) (lf 2056415) (lf 2056415))) (node (node (lf 7896026202252887867526) (lf 981863889644126224) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 68723570810909) (lf 936830092729516052) (lf 68723570810909) (lf 68723570810909)) (node (lf 7986798663) (lf 7748398204264028389396) (lf 7986798663) (lf 7986798663)) (lf 3309867)) (node (node (lf 221207) (lf 9150666008041444212760) (lf 221207) (lf 221207)) (node (lf 14832771275) (lf 122607895085112) (lf 14832771275) (lf 14832771275)) (node (lf 16175194349) (lf 6936804524210208047140) (lf 16175194349) (lf 16175194349)) (lf 3473761))) (node (node (node (lf 9731907717) (lf 783715955829489692) (lf 9731907717) (lf 9731907717)) (node (lf 7315234853) (lf 8855274920576303972398) (lf 7315234853) (lf 7315234853)) (node (lf 103367511432038939215052822) (lf 6567707497755597504520) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16846315707) (lf 8707800044979138199594) (lf 16846315707) (lf 16846315707))) (node (node (lf 1812111379) (lf 1135014320695902262) (lf 1812111379) (lf 1812111379)) (node (lf 93696104730989123407757334) (lf 891787499385962504) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 106390194929471084095537232) (lf 765688908372852748) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 17249018097) (lf 8707809062073997606972) (lf 17249018097) (lf 17249018097))) (node (node (lf 101715094446217) (lf 963849490866274320) (lf 101715094446217) (lf 101715094446217)) (node (lf 1597507) (lf 122606552907812) (lf 1597507) (lf 1597507)) (node (lf 1925227) (lf 9002839851673342902292) (lf 1925227) (lf 1925227)) (lf 3522875)) (node (node (lf 6509830169) (lf 8855220867485170778140) (lf 6509830169) (lf 6509830169)) (node (lf 44535523139655) (lf 122609103093828) (lf 44535523139655) (lf 44535523139655)) (node (lf 16443662515) (lf 891802890871013412) (lf 16443662515) (lf 16443662515)) (lf 3277173))))) (node (node (node (node (node (lf 90119) (lf 3375481) (lf 90119) (lf 90119)) (node (lf 417827) (lf 8855446047466539712540) (lf 417827) (lf 417827)) (node (lf 100949364644900102929432590) (lf 14965997636) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16309182643) (lf 1098968476817063972) (lf 16309182643) (lf 16309182643))) (node (node (lf 2885787659) (lf 963877533110681628) (lf 2885787659) (lf 2885787659)) (node (lf 59927477723173) (lf 9150548926545760272430) (lf 59927477723173) (lf 59927477723173)) (node (lf 9076798001593970114710) (lf 6125057697579801018376) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2072701) (lf 9003074050948594499626) (lf 2072701) (lf 2072701))) (node (node (lf 5570453523) (lf 1008919577168183374) (lf 5570453523) (lf 5570453523)) (node (lf 828762948696850582) (lf 1004418174752014344) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 123709958095056) (lf 7305712370893166362636) (lf 123709958095056) (lf 123709958095056)) (node (lf 2105569) (lf 909835981346619460) (lf 2105569) (lf 2105569))) (node (node (lf 101165338624136) (lf 7896134284241535614992) (lf 101165338624136) (lf 101165338624136)) (node (lf 1630403) (lf 1004417077119418404) (lf 1630403) (lf 1630403)) (node (lf 8255266891) (lf 9002857866071852417044) (lf 8255266891) (lf 8255266891)) (lf 3227973))) (node (node (node (lf 1597587) (lf 3441023) (lf 1597587) (lf 1597587)) (node (lf 6912663591) (lf 138546787024940) (lf 6912663591) (lf 6912663591)) (node (lf 14027448465) (lf 1062972120894373958) (lf 14027448465) (lf 14027448465)) (node (lf 1135043461982863588) (lf 8707809048879858073636) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 9887652990688889487364) (lf 119857706909740) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7583686701) (lf 1008923970718318644) (lf 7583686701) (lf 7583686701)) (node (lf 138003407855819) (lf 9002758780282980319240) (lf 138003407855819) (lf 138003407855819)) (node (lf 141304224719085) (lf 8117459203021131530290) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 29139004465157) (lf 1080987068958376032) (lf 29139004465157) (lf 29139004465157)) (node (lf 12416639129) (lf 76972189843468) (lf 12416639129) (lf 12416639129)) (node (lf 1876131) (lf 7748524300655548481548) (lf 1876131) (lf 1876131)) (node (lf 3178773) (lf 990902974870650954) (lf 3178773) (lf 3178773))) (node (node (lf 8043618171440365453450) (lf 783709901133545496) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 98531217821735768159698950) (lf 1004418176765280294) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13429788191944845590572) (lf 6936723459416915230756) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3490127))) (node (node (node (lf 11074117765) (lf 963877532305375248) (lf 11074117765) (lf 11074117765)) (node (lf 303113) (lf 1080981565829988396) (lf 303113) (lf 303113)) (node (lf 12470512451469747699730) (lf 1004423677142073424) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 9150697582724241866934) (lf 828753596807315494) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 9731956875) (lf 837765199141748782) (lf 9731956875) (lf 9731956875)) (node (lf 133603213598867) (lf 8265123242996786741326) (lf 133603213598867) (lf 133603213598867)) (node (lf 1810651) (lf 1062924286098604040) (lf 1810651) (lf 1810651)) (node (lf 1007735) (lf 936849882932084792) (lf 1007735) (lf 1007735))) (node (node (lf 5838675991) (lf 702640709660016656) (lf 5838675991) (lf 5838675991)) (node (lf 1126003273486450842) (lf 1099000914021089292) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 7852564549) (lf 8707601874500905631764) (lf 7852564549) (lf 7852564549)) (lf 3359007)) (node (node (lf 103914386137229) (lf 1080947480969248792) (lf 103914386137229) (lf 103914386137229)) (node (lf 12175328519691862294538) (lf 97862910771250) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175194319) (lf 8707628904894762926116) (lf 16175194319) (lf 16175194319)) (lf 3391835))) (node (node (node (lf 13355901063) (lf 963859940656201752) (lf 13355901063) (lf 13355901063)) (node (lf 3020251173) (lf 963865983540690990) (lf 3020251173) (lf 3020251173)) (node (lf 134155184259220) (lf 1062972122370768988) (lf 134155184259220) (lf 134155184259220)) (node (lf 17249018041) (lf 828755795830571050) (lf 17249018041) (lf 17249018041))) (node (node (lf 5435957257) (lf 117660831105076) (lf 5435957257) (lf 5435957257)) (node (lf 33538661720085) (lf 14965833791) (lf 33538661720085) (lf 33538661720085)) (node (lf 794719) (lf 8117306059743079727116) (lf 794719) (lf 794719)) (node (lf 2105473) (lf 891816085010546748) (lf 2105473) (lf 2105473))) (node (node (lf 48932092846101) (lf 783705503489703952) (lf 48932092846101) (lf 48932092846101)) (node (lf 16980091037) (lf 1004423673115541524) (lf 16980091037) (lf 16980091037)) (node (lf 1892519) (lf 6936777493816350752788) (lf 1892519) (lf 1892519)) (lf 3391797)) (node (node (lf 1269911) (lf 927827290380140572) (lf 1269911) (lf 1269911)) (node (lf 15906463885) (lf 1004423675531460664) (lf 15906463885) (lf 15906463885)) (node (lf 1153054011731837136) (lf 8707691955289546227748) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 3309923)))) (node (node (node (node (lf 1106053) (lf 3506553) (lf 1106053) (lf 1106053)) (node (lf 1466531) (lf 963865983540641836) (lf 1466531) (lf 1466531)) (node (lf 8781650092566125297806) (lf 129757338239044) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 68727597867061) (lf 891802892078989348) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5033517067) (lf 1116999920441557020) (lf 5033517067) (lf 5033517067)) (node (lf 3154468903) (lf 8855446057362144362542) (lf 3154468903) (lf 3154468903)) (node (lf 66526963769369) (lf 6936714436824497684488) (lf 66526963769369) (lf 66526963769369)) (node (lf 68727329366109) (lf 7674674294856513683506) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12013707411) (lf 981902379597906006) (lf 12013707411) (lf 12013707411)) (node (lf 1107986125593821334) (lf 1062924286098661384) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 843877) (lf 7748461250260765179916) (lf 843877) (lf 843877)) (node (lf 3227907) (lf 945866977925742660) (lf 3227907) (lf 3227907))) (node (node (lf 6107144219) (lf 8265105194513416765456) (lf 6107144219) (lf 6107144219)) (node (lf 178125514752004) (lf 990882084351082532) (lf 178125514752004) (lf 178125514752004)) (node (lf 15906726091) (lf 7453376399873705295892) (lf 15906726091) (lf 15906726091)) (lf 3162439))) (node (node (node (lf 2483101701) (lf 878285499884830736) (lf 2483101701) (lf 2483101701)) (node (lf 819750800901554310) (lf 1080963973643681836) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1843409) (lf 1004417079669555274) (lf 1843409) (lf 1843409)) (node (lf 7986798647) (lf 1098968476817227812) (lf 7986798647) (lf 7986798647))) (node (node (lf 86321394720907) (lf 131948911886371) (lf 86321394720907) (lf 86321394720907)) (node (lf 368657) (lf 1080987063388209204) (lf 368657) (lf 368657)) (node (lf 9224371956933029675162) (lf 7748434226463977652232) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139104664527037) (lf 9002920932959310135346) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10182836931262867980292) (lf 1117024662070427760) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 136351858475160) (lf 909804096918732812) (lf 136351858475160) (lf 136351858475160)) (node (lf 1892515) (lf 1062926485121859596) (lf 1892515) (lf 1892515)) (lf 3326229)) (node (node (lf 33537050976269) (lf 981868287690637336) (lf 33537050976269) (lf 33537050976269)) (node (lf 14430036103) (lf 1099000915765919782) (lf 14430036103) (lf 14430036103)) (node (lf 139104396091621) (lf 8117315080136474017828) (lf 139104396091621) (lf 139104396091621)) (lf 3244369))) (node (node (node (lf 2617319431) (lf 1080971122617221136) (lf 2617319431) (lf 2617319431)) (node (lf 32438747504683) (lf 1080983764853276716) (lf 32438747504683) (lf 32438747504683)) (node (lf 14430134419) (lf 1099000918584492112) (lf 14430134419) (lf 14430134419)) (node (lf 66528305946681) (lf 91265371242534) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 11745222795) (lf 981880387217866798) (lf 11745222795) (lf 11745222795)) (node (lf 1089973376418857106) (lf 9150666037728258162766) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 14832853149) (lf 7748299120674179547148) (lf 14832853149) (lf 14832853149)) (node (lf 115457138689183988937637950) (lf 891813887195267128) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12282175639) (lf 8855139796094808195088) (lf 12282175639) (lf 12282175639)) (node (lf 33539064504349) (lf 1004400583371014164) (lf 33539064504349) (lf 33539064504349)) (node (lf 2007269) (lf 7453232284685629177876) (lf 2007269) (lf 2007269)) (lf 3522847)) (node (node (lf 846763051944411276) (lf 7896134288639582126104) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 13893197963) (lf 936846585403932722) (lf 13893197963) (lf 13893197963)) (node (lf 16040911055) (lf 801730898189238308) (lf 16040911055) (lf 16040911055)) (lf 3178845))) (node (node (node (lf 1677795333) (lf 1008913529116033048) (lf 1677795333) (lf 1677795333)) (node (lf 33538124898341) (lf 1135002771930906670) (lf 33538124898341) (lf 33538124898341)) (node (lf 1761367) (lf 6272523563778688778248) (lf 1761367) (lf 1761367)) (node (lf 8389615675) (lf 7305757423382114566186) (lf 8389615675) (lf 8389615675))) (node (node (lf 114908697043081) (lf 136350381572148) (lf 114908697043081) (lf 114908697043081)) (node (lf 93089501971846011145191444) (lf 738665112055087112) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1843423) (lf 7674593209172499939340) (lf 1843423) (lf 1843423)) (node (lf 8658034801) (lf 7453376421863937851452) (lf 8658034801) (lf 8658034801))) (node (node (lf 84628054252200188107210772) (lf 7895990169053459496976) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 516143) (lf 1099000914557960212) (lf 516143) (lf 516143)) (node (lf 15503777959) (lf 801722103438393364) (lf 15503777959) (lf 15503777959)) (lf 3424567)) (node (node (lf 1826967) (lf 1080949679992438812) (lf 1826967) (lf 1826967)) (node (lf 15906611341) (lf 936852082962071612) (lf 15906611341) (lf 15906611341)) (node (lf 7986896979) (lf 7453331372673524531236) (lf 7986896979) (lf 7986896979)) (lf 3260781)))) (node (node (node (node (lf 1597573) (lf 3391869) (lf 1597573) (lf 1597573)) (node (lf 88255274414894044026257412) (lf 1116988373152940076) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 62128917192783) (lf 1004413780866187334) (lf 62128917192783) (lf 62128917192783)) (node (lf 13724936101522781798452) (lf 909817290588504100) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 13624254603) (lf 10939170860) (lf 13624254603) (lf 13624254603)) (node (lf 131403384971407) (lf 9298239972726016966702) (lf 131403384971407) (lf 131403384971407)) (node (lf 1549304248956297240) (lf 8707601867903835865096) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 114852675792889672658419772) (lf 9002839868166017318962) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12013756563) (lf 1117010366271782998) (lf 12013756563) (lf 12013756563)) (node (lf 66524279136309) (lf 1099000913752653832) (lf 66524279136309) (lf 66524279136309)) (node (lf 942183) (lf 7453331359479384997900) (lf 942183) (lf 942183)) (node (lf 3318163) (lf 1098993765584617540) (lf 3318163) (lf 3318163))) (node (node (lf 10537361547) (lf 9150566924451595370512) (lf 10537361547) (lf 10537361547)) (node (lf 1630279) (lf 1098968476817285156) (lf 1630279) (lf 1630279)) (node (lf 16846250187) (lf 945837291514511380) (lf 16846250187) (lf 16846250187)) (lf 3342663))) (node (node (node (lf 4630618117) (lf 79169333854224) (lf 4630618117) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 1116994970222805036) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15101206673) (lf 1004423676739420234) (lf 15101206673) (lf 15101206673)) (node (lf 16712130791) (lf 6936741474914936373286) (lf 16712130791) (lf 16712130791))) (node (node (lf 9731940485) (lf 136350381572140) (lf 9731940485) (lf 9731940485)) (node (lf 1466419) (lf 1135043453861691444) (lf 1466419) (lf 1466419)) (node (lf 68725987057755) (lf 828737104132898824) (lf 68725987057755) (lf 68725987057755)) (node (lf 9445872513900345131196) (lf 990889780731117618) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10537312403) (lf 684626311150501904) (lf 10537312403) (lf 10537312403)) (node (lf 103916399648939) (lf 945832893937762316) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990851) (lf 6272631656766815633428) (lf 1990851) (lf 1990851)) (lf 3473689)) (node (node (lf 85835946946058649289785356) (lf 1134990677302935576) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1630345) (lf 891806191083634730) (lf 1630345) (lf 1630345)) (node (lf 1135039063399416036) (lf 6789167521225479897124) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3227987))) (node (node (node (lf 4765048839) (lf 89620398571544) (lf 4765048839) (lf 4765048839)) (node (lf 90068884478223274941366282) (lf 1117015860944044076) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 133605361377491) (lf 1062972121699680338) (lf 133605361377491) (lf 133605361377491)) (node (lf 13872528070710259286072) (lf 9002947947960004640806) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 13892968591) (lf 1080959579020197934) (lf 13892968591) (lf 13892968591)) (node (lf 64325524299827) (lf 9298167937122211463254) (lf 64325524299827) (lf 64325524299827)) (node (lf 16980386013) (lf 6567779557548658819084) (lf 16980386013) (lf 16980386013)) (node (lf 2105567) (lf 936849883469054008) (lf 2105567) (lf 2105567))) (node (node (lf 12282159239) (lf 837748699420786704) (lf 12282159239) (lf 12282159239)) (node (lf 68723570860061) (lf 891794096455729172) (lf 68723570860061) (lf 68723570860061)) (node (lf 16443547813) (lf 9002758786880050085908) (lf 16443547813) (lf 16443547813)) (lf 3326245)) (node (node (lf 270363) (lf 8855401009271242670104) (lf 270363) (lf 270363)) (node (lf 120410416439435) (lf 1004423675128807474) (lf 120410416439435) (lf 120410416439435)) (node (lf 1974385) (lf 801730899531415588) (lf 1974385) (lf 1974385)) (lf 3375457))) (node (node (node (lf 9731907719) (lf 1135014318682636312) (lf 9731907719) (lf 9731907719)) (node (lf 59926403964941) (lf 8855256906177794457646) (lf 59926403964941) (lf 59926403964941)) (node (lf 65426915254343) (lf 9002641686692668473352) (lf 65426915254343) (lf 65426915254343)) (node (lf 16980599003) (lf 8707709972986590625834) (lf 16980599003) (lf 16980599003))) (node (node (lf 114358941237384) (lf 1008913531129298998) (lf 114358941237384) (lf 114358941237384)) (node (lf 93694038668630720082395158) (lf 1004403881100640264) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1843297) (lf 7305676342096147333132) (lf 1843297) (lf 1843297)) (node (lf 17249050865) (lf 909830484728037436) (lf 17249050865) (lf 17249050865))) (node (node (lf 84122774184073) (lf 9150368766067990708240) (lf 84122774184073) (lf 84122774184073)) (node (lf 17181409464) (lf 1004403882979688484) (lf 17181409464) (lf 17181409464)) (node (lf 2040037) (lf 7748461254658811691028) (lf 2040037) (lf 2040037)) (lf 3391803)) (node (node (lf 2214830097) (lf 6715398554930970476572) (lf 2214830097) (lf 2214830097)) (node (lf 129757137682572) (lf 108858027065412) (lf 129757137682572) (lf 129757137682572)) (node (lf 16577896691) (lf 8117414159328276348964) (lf 16577896691) (lf 16577896691)) (lf 3482023)))) (node (node (node (node (lf 1204363) (lf 3539325) (lf 1204363) (lf 1204363)) (node (lf 125355399856260) (lf 117653515960364) (lf 125355399856260) (lf 125355399856260)) (node (lf 1513271053890756686) (lf 108858027212870) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16980549875) (lf 8117504231320823922724) (lf 16980549875) (lf 16980549875))) (node (node (lf 13624369291) (lf 107214866432044) (lf 13624369291) (lf 13624369291)) (node (lf 130853629149326) (lf 963883575726948404) (lf 130853629149326) (lf 130853629149326)) (node (lf 50033349713947) (lf 7674593206973476683784) (lf 50033349713947) (lf 50033349713947)) (node (lf 139105067245805) (lf 891810587452407858) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1220629) (lf 1008926176385433690) (lf 1220629) (lf 1220629)) (node (lf 3825639449) (lf 747674510333100044) (lf 3825639449) (lf 3825639449)) (node (lf 1892581) (lf 8707709956493916209164) (lf 1892581) (lf 1892581)) (node (lf 3293453) (lf 9002920943954426413126) (lf 3293453) (lf 3293453))) (node (node (lf 14698111123) (lf 9298239956233342550032) (lf 14698111123) (lf 14698111123)) (node (lf 12027736550504854511682) (lf 122606687125542) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 68727060930605) (lf 9003074038853966594068) (lf 68727060930605) (lf 68727060930605)) (lf 3260747))) (node (node (node (lf 9463472261) (lf 107212047810576) (lf 9463472261) (lf 9463472261)) (node (lf 466983) (lf 1080977167783411756) (lf 466983) (lf 466983)) (node (lf 132506252353681) (lf 1004418179583852624) (lf 132506252353681) (lf 132506252353681)) (node (lf 16577880247) (lf 7674647266661679644710) (lf 16577880247) (lf 16577880247))) (node (node (lf 1171471) (lf 95668450787374) (lf 1171471) (lf 1171471)) (node (lf 92487031319405306755432466) (lf 8043744299713359953998) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1567320846489067610) (lf 9002857859474782650376) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 9445872510601273245884) (lf 846777890921480248) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 10537312389) (lf 8264825971336519286800) (lf 10537312389) (lf 10537312389)) (node (lf 138001394393259) (lf 1004423672578670604) (lf 138001394393259) (lf 138001394393259)) (node (lf 1876069) (lf 7305649324896429572116) (lf 1876069) (lf 1876069)) (lf 3391773)) (node (node (lf 85837127663781805736230924) (lf 927825091356950552) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 50033081278475) (lf 1004423674591936554) (lf 50033081278475) (lf 50033081278475)) (node (lf 7449927727) (lf 7674611236765148987428) (lf 7449927727) (lf 7449927727)) (lf 3211609))) (node (node (node (lf 13355786375) (lf 107212584681496) (lf 13355786375) (lf 13355786375)) (node (lf 837765199679471754) (lf 1135043453861691436) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 16443400341) (lf 129757338239064) (lf 16443400341) (lf 16443400341)) (node (lf 16712130745) (lf 6789203553321033809962) (lf 16712130745) (lf 16712130745))) (node (node (lf 1140973577) (lf 1135014320159031342) (lf 1140973577) (lf 1140973577)) (node (lf 33538930286629) (lf 122604673818632) (lf 33538930286629) (lf 33538930286629)) (node (lf 1810589) (lf 7305649320498383061004) (lf 1810589) (lf 1810589)) (node (lf 2023663) (lf 1062950674377670712) (lf 2023663) (lf 2023663))) (node (node (lf 1253401) (lf 1008885487811002384) (lf 1253401) (lf 1253401)) (node (lf 68723570745373) (lf 1004417076045676564) (lf 68723570745373) (lf 68723570745373)) (node (lf 6912794663) (lf 765693306419363860) (lf 6912794663) (lf 6912794663)) (lf 3359023)) (node (node (lf 221199) (lf 783712100156801052) (lf 221199) (lf 221199)) (node (lf 15906513099) (lf 1004411580903374904) (lf 15906513099) (lf 15906513099)) (node (lf 132507192107217) (lf 7674674287159932289060) (lf 132507192107217) (lf 132507192107217)) (lf 3490145))) (node (node (node (lf 10268778629) (lf 878297595318222876) (lf 10268778629) (lf 10268778629)) (node (lf 4094009357) (lf 8265069182209072152622) (lf 4094009357) (lf 4094009357)) (node (lf 1108007568553951430) (lf 6789068426640514777096) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16846250203) (lf 9002956957358282653738) (lf 16846250203) (lf 16846250203))) (node (node (lf 3422724115) (lf 963877535123947578) (lf 3422724115) (lf 3422724115)) (node (lf 101717107957927) (lf 1004411577682149384) (lf 101717107957927) (lf 101717107957927)) (node (lf 106389051217826615441096736) (lf 8707628891700623392780) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 17249018081) (lf 9002956967253887303740) (lf 17249018081) (lf 17249018081))) (node (node (lf 828746454143238280) (lf 1008885487811067920) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 565315) (lf 891802892548751396) (lf 565315) (lf 565315)) (node (lf 8255283307) (lf 7305757411287486660628) (lf 8255283307) (lf 8255283307)) (lf 3350935)) (node (node (lf 6509830161) (lf 9150368772665060474908) (lf 6509830161) (lf 6509830161)) (node (lf 61028331806795) (lf 114355585286212) (lf 61028331806795) (lf 61028331806795)) (node (lf 16577880275) (lf 936838887815807012) (lf 16577880275) (lf 16577880275)) (lf 3309941))))))
set_option maxRecDepth 524288 in
private def p28196 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13d42084235841608d2118c20b046108de105823684cb083413242c9841e0b22166c20f059911661c58458890f13cc243448589e61212241c4f309050b2e10782ca859f083c16743b1870e0ec223fc4f308fd120627984808a1313bc28444b389e212ca257c4f1095d12b627884ac896313c4258450789de141a285c4ef0a1540e61c39038a0630cac818500f8aaa011a7fec20d1ff914ee29d900ea0e3155c10e4f6d89e63db27c0c20f1f01169610585a4a0c713bc831506f930641b61578a24a0d7153c313506981723f6a833c0f720cb0184119506389a21422830c16f20bf1f6c39ac80d0e69417615182af056229b44c18ab5087a3ec2117c22f046a15ac14f505b8ace08d282cc13b0301415e2e4829ea0ab10cc07c505383e21b92828c43d01f1413e14d80d30196020a3a4c74903c941362e4829ca09704041c950498a9e15ec29586268ec31d8440887f90c291dbe406876ea08f01840f950458c2a0e54821c78b0ffd410607f8392a07f1cb43ff503d80c240dc119503b8b5616bc29e42998dca0a640f9503980d215bc1d8503781a6033c0145035802e14947a350338a5a007411950318c7640be0a7830aa05b134c284502b882e2902814c0cb1ec1409e0fc87e303721d163c08744a04b19e41a2450589ce1412811c5c50b8614f2810c14f060d407e3ed880b901a202a80ec5670af5406e02e80410105406678e878287270dfc01d812d1fca0e4a80bc38b08d140562798641075a1212809c4f31e7e401c32084849f2f1bdc7cb90050a7940461c4859b0a79403e296801d0469403600b801d0105402e8029006a013006c041500780ba08d2802c56d0ad61b9215ec2070579400e33c83469f2f1bdc7cb50018df60dda7ffc20b0ace08c27fec59b014209927fdc6e90c1e1a6210fc2090aae087a7fcc29d1fef17442e6853c892b11c424a450d840a021c12c443b88761c0c2864f7f84ee3dfa7fac70706f53fce37586989fe305442414f49870616247a48fec872300dc1c84fef83ce06027f6c205011e09627f5c5fb08c93dfe2a1858306fe081404380371efd1e2e3ea878a9ed33da4096472d8faa1cb27f4c3250c293f9e2a986af0c4d3f963c6872f8efe1cba79fc56f1e7d3f8e2a685670ce53f8638383769fbf1bec35d4fdd8e0e0de27edc0cb01e93f661b38fd78df60de27eac4e70de610742814fd386fe0e462a183909fa33d3c3a84fcf8aa215347024fcd8bb237fa7e5c6730dea1b927e4c38709ea13cc1d84fc78e0e16a27e2c65f0cce1b927e1c08f04ad3c764088760843b0824024821c9c0f381c2a485451e39381e70285411c0d36a612382411b513f0608d845885f70db417d471180620e4403987110f093efe01883909f7b0e1c03180d707613eee0148153058a0c2a7dcc551008f011c7a34fb789e6055c7dac029032a07ca3afc8230ebd3ece3ec873f90321cfa33ac48f1ebd19ce33a86730a793ec606580f69f5f164c2ea4233841608ca79fc20b1e7d3eb6380832906f53eae2a786650af53ea61c380f700c603341d84fa7831e128a207c4f501ae103a7d2c67b08a212ba3efc7e10fbd3e8e022810b00513e860a7832703093e7e338819106653e763408f978b861b927c9c4ef09aa14227c1c4f10d061b927c0c60702360b323f6c0cb01e11d6e28e8f970b4d1c6e16e80ff025d1c5e2af805707491c46409871a8e1717242f342558a46149c29f85510a9a153c6f18edf1d963b84100803d0e2e3e7475f8f81042e3e4c16d8f831d261e0c3c382cf0e161c4419883370eb61fb4733858304aa0aac2d14f818aa2378c2a68f809f3b08047cdc2e9050e085a38bc7550e2e1e2c7c1cecb0aa20dfc6f1803d1f053e663c78782871b0dfc1c64f978fd220443f24f95840200d414482169f27080410b8f6f05b635e40878e92872b0dfc1ca4f918b0609dc2d14f8f838e042c07580bc838302f40e081f29f1b016c02c8f8b867a07ca7c4c7871f0f200c3f64f8584ce399a7c1c53f07253dee7bd875a9f0309f476f47138e261ff430b4f7f84b21d6c385878307293df6322815b06151e663cc8f7b90221e0a7bcc17703e53dde2a3803b07293dd62f185dd0dc93dce3028683059d3dc6080812e9edf152417682169edb19140ad84829ed707e40f285010e8e208c3eb4f698ea61cae3f9872a8cb7196c33086e49ecf051c31581731ecb195c7b1c7390fc2203a7b0c5c905413d7e1b681450c5a0bf432b8f5d8ed6208c4034f5b8cee12ba7acc551043531d67ac827d04f631d27accc6d0506325a7abc095017916a6277850c8b4b159c1818065046904362d485110b49042e086810b03e508661048218881f174c20746bf89ea174c20946bd8d7a1b4435f4f35841e3cd27aac15703e53d4e27a840e9ea320443cc478f8e161e3a7a7c8110eb53d36386879a9e9705440f947b9893611c455f47918e261ee2386c70d0f213d261e2875d0f431c5c3d04f478412087a7a2c7dd0e471fdc3914159816a07420abc15502b200a20a9c15702a600a27a1c14d029600a27a0c54d0bcd3cfe03482349e7b0d841bc4f3b821e0b3267fc27d04f6099c67f4f399c5a0a0c6724f379c6a0a0c6754f35821e17f41664f2f8332065c7974f339a0a336c16d8d209e631b440cc83469e5f043c0148537059d3cb636b806100ca07ca1c7c37f071d) (q (ReplayFast.packedGroup 6 0x416a87dc2a104560cba87cd03705410f4e1e9844b0db212ba256c38b071212b287bc0d7054143d631882fa87a7112c256848307a6055a879c40f1ffa41f2878c7d70a0543be00d8140a1d30f2c874507fa0fe06da3d4c73b0f5143b60cf81f2a1d71d0c0dc50e98da21b5425890e783d23d4a872c98303751dee3a1877aa1c71cd439250e1898e12c286fc045017943760f484b0a1b7436c4ce82b112c5436e15a82af14b52ac6558834aa0fb035c83e418b8242062a86cd0a90821435e1f185e6a1ab010402d8028a1a705f402090d180b6020a867d0450a0143360f480f6a1970f2c1f9477f8efe063c33681e508ea1282864c73f0375431e0a78182a18b010c2aa8f46a1873d0c0a9832ea1831f1c3ec50bfa0ba0e5285ec59d07e942ee0ca8197005142e60ce81f2a16f04dc0e9505f8a0a417c0ba50b58c7a1b92859c67d068e180630086e4a1631c141bc50af889612bc36c8482a15b07dc85585bf86ae16fa855c4bd0dda140a853c18d0cde0cd267cc27b19f13d2e2798f4a84331c0c10c46f9827204cc01444db8df210bc26d50a18e0e142284fc50520be05ca83ac0bb027e0742837c29b05421734132506d8df2428282ec7570f193d260f6817e9e5f0314203480d8df22032317c6830965062e0c581b88b7f19bc0c6836b097a1bb40fc84e70fae1f643ba873f0fe60cd419981b903761a6c34c8f2f010e160c2f680ff0b461fa47a78f1d0a3a095c15e862f0b7e1d2a62ec42f1f8d2ade12e829c858f19f41634ab5819203da163c19d058e0d2a558cf81095d2aae39f874893071d1440f48ef956a23bc37b906d20ea260a536c4df08c528960c884a2940707b40c0430d829e0c324e4c7051fb60fbc38548f180ba08ca477cab7214e41bc55a8705213e2ac447888ef06f628947a482a320ba29b42b885a5010201dc03e83b70b92032c7ed870b053e08d44e480b10b5a0fbc1828029090a2aac245906904ca067450181f3097a3172854c3b701ed429e2188ab4a0b7416c28150a58e0610d485050a38ace08ca26dc4db0a15428626b850aa13f10ec55a509d8aaa086a84dc59d07f1426621784d90a0d425e0f480f2a12b19b42514f5b88963d6a840c6af08d93f560fc8fd4956b420455a5093834a1a0c2585091810203da847c59d07ed423621980f4a117032c14f50898862179a843c0431e8d18962da86250d693f567ea90859f6606ea841c0cb20ad41d684090750b662ad283ad081156a10f4385907514d942061588a24a0ff1cfc399507d8ba60a7a83dc567200d41e63c88788a0ef19b4250507585462892839c0c30e31416e34d90458fe61f6281ec4331fb540b605c81d084331364285404980920862809c7190fad016e02c805b03e51c5638a8746a01715947f1c54d0af53f0e0f2874e9f7f00640414fa78a8e41127cbc4b508d93e3e1d484848fab19b43ea4f6f8dda3dae25e85009ecf17442bd4f5f808608627a4c2a305620abc5368ab52052260a08dc11b0c0e0b3a797c6990a821a6a415c20b1f2d070602281c09053139c7b54827808a3e3a117c20b045d2096105905a9047082c805471186fe1c42410c48d1ecd2066105903c902f082c8094813863a3d7a33ac31d0ce920461078f2e901b13bc8164805811e3d22401c20b1fc51ff61bf8fbe8fef16247e147e18e0a179a3eac4e91f4d1f2e01c8f6e8e3700ec38d4259840a096212bc20504ad0f261c183c88a07139c281439f87020e7a1d2c38107490bf61b682fc8453080c11443c587060f1217cc36d05f10bde1b682f685230dbc14842178402085a15fc207057d0aee10382ba8f0300ec1c74447870a111a1d0c38107410e8e1c083a2874f0e041d34443870a110a222c3850889128e27484a2880b13b4202473b8f021cea3bec7810ef91dce3c0877283cb1f840f247438fc21d0a3d3c7e10f4d1dfe3f087ca8e731f8439c400d8efe00323abc77f0ead1c863bf87208e3b1dfc38e47158faa1c523e1c7d50f851ec63ea87b08e3f1f5438f47f58fee1fd23d2c7f70f491da640687688213206408447f39032205a3e3c8190f8d1dde40c87768ecf20643b3474b90461d2a38cc8230e311f1641187c48f77208c3dd47a390461e8a3bac8230ee91dae411876a8c671fcc31947e78fe61ff23e9c7f30fa51f063f987c08327200c0c947d190061f423d7c8030f5d1e76401879c8f7f204c3df47ad90261eb228ec8110a391c2640887088f6b20443da46cf90561b3a3f2c8250d9d1d3e41486ce8e9b209c367474b90421b3a319c8050c6514763f2851c8e8f1f9c28e41e58e9a079239dc74f03c91c963a581e48e331d1c0f241938e76064a084c7250211003638c800c8e2b1c54006470f8e1e0032384c70900193e6e10085411f350cce1b58332866b0dac19a44a189d2128223ec4eb08f9101e276840687870e0c1e143c787060f1a1e0c383078111261c284488a03139c28044fd89ce13f227fc4e709fd3d6e2788f5a887713bc21d50078416401a7f8c4f31fe1404610690109fab07fc7ea4fed8b123fb27e0c6071f813dde1bf8f769f2b15147ca4f73841e3dca7cfc36b1f3d3d661048f588e2f0e0438b4fa589e23e9210dc2090435104e27a841284bf083412f4263841a098a130c20d04c112ae27884aa87b70e241ed4f3b841e3cea206c4f50819102e27a840a8823) (ReplayFast.packedGroup 6 0x25486f522d8a4a189a915c10101fe2f4a365c4a10d961c6222cc5fb08b148a62fe8626a44f09cc59050a7a14e44ea3ddc7bb100d42163789084a44b122c094522380020e527e8c2010f963f443fb5221866e0a7a8fcc4f309ea47e28fac4f309ea47d290fc1c721bd468608091a0a3833c74103851d057e15f48e0521d88b211a290cc4f309ea486290dcf870b4148665e590391735485e27984f515fe40e45795215812a098a8e1c4ef09e6271690a91c313894856244848f1381484e27884f5012e0f6a908c78f0e2d1a566358c690d2a2fd2907c2cd06954836157899ea41703948c752098d1e184a903d07118d52f061448271178148160be8140a407043c0a0520187fa2b12128c34f04a147fe0be8082a3fb164413251fb8b1214728fccb7120722e028fbc79907291ea63d48404a3eb2e7c81c8bf8a10f421c5be51f389e613d45d790391855471e27984f1238d47c62c885b6a29b126c8d847158a961c52853c80b0e992b5e28c83c6958b015c2af83a28f93123c562477da03e195a2f9c48f09ba2b5a029c5ed0e5e151c1bf82dd0e3603fc30b861503ea063c2f982bf057a12ec2508357028a1f243e6876f0efa1cec8a68053214d462e27784f309e212348c551ef828e07f424586ed20c214028f6c325104147ae3cc8fd2a3d316043db87910f3a1e241e380031fa5479e2a1838ca3cb0b741c947138e261e228f1c6870c4d478627884f523bf02842cd83daa3bb043c8edc5fd059d476639591d78f120e3a8eac4410c16474e08f8468a3a3100c2008fc2a39f1cac3c48780a39b155c02349c389de13c44e151cb89e613c47c44fe59fca04a28e4c4930f7e1e123bbc6710eee442a8e3c11108b1471624791c3891a2a9a7e0cb39164a3e261c58fc08aab155410e44358b02150c7c44219886a08622f9c5f30cde0afa4c9c32d06f510a62148410931f263c4c951c1866209928dfc567236546f614487ca98fb31f416d82dd18f131f663e82ed1915085e1748285042d46ee33b84aaa373066c25951b7866e0b3a8dac0890b020f12286c58304ee14328d9c2ff04693da67b48f94a28b19148a24715807a085a129d079072909461ab8616844b094c1288203044a089c38a51b1820e17d422451afa3121d3a8d6c54b235700f41ca45a78b06169a045c7e70fdd014e101808b00a600328d4cf1d0579460e15e91830ec5469e2c185a29f130e547c485a2a34b0e5483c8446a3471e2c7bb51a182ce04b28cfc43301ed46767a683c4a3370404096519982be0e4a8cbcf4f04b146560a3913b23273d8c0b751918a62189a8c7c087014d46362c483c4a317123c569499b8f221e524c7c48d091e263a4c9c9931286122c4cd518989da03140f251878a9640fe01e903ea17f023c2c483c6a07f42fc10b472d8bda03fc81f82bd0ec63c7439687f91fd33fa4096503f86320c6c096903f0c2946162f68616a3071e2c1ca518180a20e924e5c5f5020e111a4e1c9c5138612dc4e5517fa2fe085a3a9c7e70ea545fe3a987e70c29087e021821ea2fb0dac337874aa2f70834105829c8c03181430051798c5a0ae418b82f8a2ef19bc34d51759aea3b641768ddea2e71c0c21f850aa2e3407c32c516f82a20602880c4b70cda1bb40fc90ab06ba44020eac0b903a945b631581470de207f47b2cf6502dd45ae0d28683095d45a637a86230cd1440e3769102a2cf1bfc3345165818e032401444d589aa01ee37f850880eb01ec03a8028a2c706343378332a2c3190c187515f8dda12dc2814f2d8daa3cb4150515d8c62052417e515b854241bc36a8f3ca2b312f40dd51578ede1de265ecdf9048e32f23bbc7770fc945562a58394a2a71c041bd477b831a0d5c3bd90a68d9b1f6c3ee880b0fea195c36685daa2a31dcc3f14fa3812a08347d1514f8c5a0c74328508583f2063c25c90850a01046618e8118a29b0c740a2862d05f93366141827d19b13446688827b1bcd452e8a58a53097227ca8a5c4b7097a27aa79cc59f20b534be79c827d04f634ba8a4c5bb0e95451e2cf869ca28b056c243509f83fa427a8a1c1fd02e544ee3158652945305140a38a288233051489d4115823204540f95141828e44ea89fc2831c6144f6225847e940f27b41588a06a2771bc40fe848f213d44e62198fb0a26f06640f9513583320d227a0c4df01760fe2564c6d10cfa1a047a0853c932f2b2420c8996a267137c83a819500512b3e379859f0cda12dc34d498b93162b744ce8419159d262e4c5841d08362b2a4c5c99b082e262a898c5d301ae1042821d0430c2543d60a490f4816702cc1e783f2a25f0254896c59104c544ae1318099012a03d2894c1910eea0cd2512c6711449449e0cc90028ef71dec0dd5125829218c40f2877105f508ae069822b0541448e09a813d0051448601f80bc8e4b112c24140df89ce122c0a390130a0903760c6836b03ee037c0db80dd01c21c9439a816c81bf1d0439e87350e32037c0b6511f8aa6189a88ec45308c943de2e990f6a23716641325119824607d40dc51178cda1a6a88ac2e505ba0bea889c7390ee144463bd81b8a21f0a6c12d8152a21b0b0481b47a58f4a1f720cac195026e0742885c2b91f3d43fe0a490fea213043c164510782b61212882c1510909440e2809101a08a1a6287fc4eb06d618c415c82fb21fb1dcc367505b8dda))) (q (q (ReplayFast.packedGroup 6 0x7cc886830ea55307f4247862d028a1bc495452c7898e112c23152a98a0a1f6c8c1c7350ede202c8c1529b8ba61b8c1d88fbd00324b528c1d25f02de0b7432950ff891e4212827c6db0daa4a6a037c06f255d411e87f8a468aff1ba4307865280df15fc03785510dbe15dc52d854f07720edc7e38a551f9e38bc9558a229f9f123c24489b3259e291a7e6c48f14a90166371803f010601648274db38c5a05147e14b8b8b4a07ca2bfc06f0aa249ec511857714b62e2c4d98327252e26cc2a786db0daa25841548a150ba628fc27680c31b660ecc7e692a90afd3f36517836d06221b6c37186d50dbe08842d29047090a06040c48a47038605248ae89ef0ee207dc0f24db392c24aac64c80e71c4534d667080e119212e2e2a7929712c201c49558c98906f1bc40fe848f0a0901be03792ae8d1326c424489ac80df154493d854f0aee01bc1dc83b71f8e1a24040807d00ee0cbc17a91071a6a176470e92e105562e2c290853f0a3e032c7ed92a71a8220dc7e6803b1c46374c16e91829a6b0cbc17a8fc71c5a0aac970876d17174b642478a128edb148429f851f01963f6c953876d106f46cc93e8337248d1db66a38e351bb20b7496346899f8e14fc36d86e30daa4ad43b685d91f9a382c70e8689064e05f44118d411b5600ec1ca87830f1e1c5c2448833856a257a3b6d2b51f8e14fc36d86e30daa3f3c7168e111c421a24193817d1046351c6d8803b072a1e0c3c78717158a122420d895e8d134ad4960832f091e12348838a4480df4a5c037457f8a9e32641208db285e7123c2468a4480df15dc2a785230db61b5495a86ef25a6176403783270afe0ecc96e85d3056a254c4aa89590c5a13b41798241256e3262179c32712aa254c18882f303da16940bc92bf1b6634d416e8da285e70db41a685b90dbe0604242811f12b645743b6876f0ece1d3417982ef0d120ae493f836312ad15fe648824125ca36aa037c577256a1bbc2a783110a7e16e4960832f25c60ecc96e91070ba60ad44a98833106e256c4ac84eb091a18ac5c58c931c5e380c707865700de18341cc8807072a1d2c3c1857f0a394b8e2ec86db0daa388c15a92e2a5a7153c7e78c971c6a00c4969815f064e4b9c1d98e1104be01443c6871d056a01ca973cc97048236c4972cf3f07754b4e2a78e350aee4ad4960832f25a64b9471052d387664b4c71652e58db61b5407392e3a56e254a970c9b514ae122c52452d3a20e123496952df838a02f296ec5210a3e175421592db85560ad44a85293808a4a4a96cc2ab134d4b5e1558a08a5ab019c8378f8b05354b4e15a895aa5a30c0c11a52cf82f61212966c76f22b94b2e0ad89aca5931e0c3c783a4a543148428f92a0a33f02048cf51839f9a388c8c18dd2a58f381471a8d471bb200ec8c1c5ed01fe460a962c33d013a41ba961c33d04c94ab636d86d525594b0615a8936a57f1b8c16682cb0672044c0f952bd812a0a6a95dd0610a094ae61b182cea56f183c312927ea56b0ad44b152b382de4ac60ee81b6a55f1b541bd52ad8c1e4a6c52e529d8db61b5437486f125394aae36d86d52553183c3128a5ca54f1b8c0e392a582160502948c2cb059a0d8494852a383da03c2950cfb101ee4a7e06685d4a53b297452a929b89a61ad294cc60f1dc94a5e290851f227217540669295884e03da949c1c702824a4600f80bca51f137435a528d8efa1412945c2b5128d02b63168656815302b400180a8a5133e643fe5287883228fa942c0b901e14a0e511860f14b54a060918a22a4ff0ad44b2527d81960a6a93dc6d506f11f763ee87f50bb5468e19882bf23461d8a93cc1e901e149de21385d4a4eb49d4140827f19d149d666d82831bf149c6290851f24e149ce07f9238a4e30a54119801904c549be36d86d50c493da601a8f688e5b0b943965195891a4652892c4eb2249417e0fe905e95931b6c56440df83fa037a87dc0d321f53eee29b8fba904f007c41352098a8248228a3c6eb228d45660fc9158a4cf0aa493352578ac2495a434c1f910d146f610091bca4db00dc1ca518986de4622796c0d31e5941d626f90748c4b137431246758de219d27c6c2771f1949ae382837a8853171c214516386ae458a855c1f921550e461bf83908fef08143fb47cb84021f2a934c1e901e939ce13c82671ce5499e1518834a4cb005400b90229f1b021c2c1825684bf151c1ca4059812a016402e8f8d20de097a931c3cf01a21032883c645220d49862b085630dc9497e31682faa4bb0254048829e8f4b140c3d28406a4b7066c25744578cf6066c22b84cf095d49662c983daa4af162c2a6853c80c7018c0f95255a4aa35bc1698d44a4ab0b9c16a8dd6a4a703240f95251a4a20b641768eb0a4a3365416d8d6aa08f401411a814d208d493e30082cea49b13d406681f290d312e4280486790ce21a429e523b891248ea494c49b229a130c3e887b6922f245c2458928a497172c29e5249887241a2923c09504c9491636a86db0d693e7e0c6834f0de207e425c85010fb61f5c3ec880b0eea1cfc32c8f9f05ba06e2876c4f121d9264e3808992a48710fc07a5241930e105c4c8523f83f206e291ec1f9037548ee378913a978730ec8f08bc2a47317b415e523785da0b745ba4ac388e22b0a91ac03d234948ce3da8446a46311c44e5522f8dba07ac1a3834b038e) (ReplayFast.packedGroup 6 0x16a606185b90dbe203c40390190f4e1dac07282fd22ba101c0a18ce9148d03764b08abb0ba628fc56e8a550daa0de41a684ed03ee26cc0918fcf14b60cbc82786e914ba0d8c51a80dd028e16a2827c8210b5316a452350458c164ab22d4c6d50b513f3e091834d03ee0ca4517814502da03743988733146a1dac3f9836305fa0bdc52e86c30d8e0b6c87e869895bb1b541bc81f7018613b42dc86df08322b744d98993064e296c51786f106da18b48228a5d06c628d40c682b922f244943b88a470f4e054472ec40719d30e5c2424add82462b74517832914b61bc4247905e95bb07dc1b6814502da1cc439b87350ed61c6439187db05fa03a436181ad0a050be655d85d3147e13b411c82450daa16e479e8fd9146a29744c0836b0cde0be44d98993064e296c51786e91f9d0be636a8f9312c207ec2e98a3f14aa106437685771cba296a0bacabb0ba61b540ba837b0a9e0ad4158823912b2254c56c82450daa2b744c98327256a25541bc86ef0c5a0d34827895f05f233a432842f9901e201c3a1876b05f20bf416c81d903ba06e487ec4b52141413e31686ef0db61b540fc8417208a49fc1b186b512ae12d48bc91510a05411630790ab203e194256ec2b5056208e44a98ad9048e091436a92c103ea4114827895506522b7495a86ef1042256c2d4c5a90766441a827c34d03ea048c0a2816d0e621ccc3b587f305ee457417e82db0572256c363895706c649fc7f984b509762574225916aa08b2b6415892c103ea0ad44a9812312b21b6c36a8fdd0d6e257c56e927f082e42ac19487db12aa1cd40a2816c82eb0ac455d85d3056a256427682390daa16e479e8fd912ae49fc1bd89530cde1bac0ba836b13260c9c95a89551f9f18b487e917882eb0ac415a86d5048a4b047c98fce82e305d40ec81709f9f3f6493f86eb12a62aec2e9895912be07f420b8577256a3976307848f22e214126dbc1dd037133a6307904f24fd016636a805906f5329e176918680b301bc2a7805898f71b6c37186d50dbe4b4414c4059848e08e455d927b19d20d3418880a3042231ec4c08213194e27bc6db8a5b253a4aac02c8327145e18b480c865080b301644d98123190936de4b081f706220ca41968a2f00b226cc0a2812302da321439882db0ed60bda653cce90a461b5436f81c5039a36dc86d92ab194e00fc97885091cb20edc7e78a549b6f07141b08329065a0b2c02c8c7d194d31ee123823924f60d3418880a31576084429186db0daa0ac415a89531cba2b6463d92b50dde36dc19389550c5a406495b8650a033203c40387430ed60be417e82d903b24ac26dbc2b1256a2b6415a895319d20c442e9805925822b74091904f190a183c93f4c7b92a633a41968db700b24b040918c8518f631f419c92e69cbb254c55d8ce904220d9c1b081c524fe36dc95a860f194e00fc02c92f1064e355c72e82cb05b217641dc8eb0994f4b9c6534db792ae254c6748329065a25541658059057231f46584da5897a42ac822914699d31b8c94981c721be05e4067809303e5321e25e90ab1f6606fa56ecad905620ad496092b512a6257c4ac81230dde123c20b905e9303288c157898095b30ac49454abb92ea4b6c4b082a91429277656e89dd09162b62557caa3130210645574a9d8c4a0da24e6c26d1b6d01be03792ae904f209c4778a9d063a271a413c82706460c5c4e6482795760c544ee476d848236923acc065046908a6125823f190d01be037927b25361db411483b9260508a67af840524e24bd43718975051a0edc2bb92f7052e02342af805703e6434c0bd832f05ea08a43ac878b25fd10162028ce88edb49ec94d854f1ebe01bc29285210a3e1b8c01f83b7077215dc8f280eb010201dc3b685d5081a025c0148827022a11a23b6c5250a420cbc95382f50eda40649389247011a443280cc26d0a3e49f469b8dc92366406416e8db4a3cb4a6c93d806f007e153c7af85250a46148429f897525f60164978829b25da057c193817d206e4a4407d930504da34dc6da91e51b914c166ec8d4723ca38d280cc26d24e24bb469b8db51b923ddc07f901924714c0e290851f253f3f6c94f80f4a6030b7469b52ffa5fe0a0c66e878119914bfe70287811a8d4bb69768e04a5fb024c96f52fba48e0d847ab52f9832e06841b452f799be0a0c70852f59b620a0c6694059807e4bc402c4975856225d2979d107065d4bc636d86e30daa208c02e832701054bbe710828319c14a6e94b929aa5db09b46dd44cd899a1ad2974c06904654b4603292d0a53701bc15782b1253631744cc52e78db61b8c36a86df0b4a0a6294dd27b00de154415782b112ea15dc4ce86df25ce4bac247894125361224974529b811a149428f929b075e3d2c8b780cf22454bae64982411b594b9e36f85a524e24b9c24292e3132312244c852e9a20a2642973d2711e7e4b8c19392e5891e2502971ce2d04da370a96ed2df03e533a66e3826b19d14b561368dc8a57b033c95e52d3992e4b161368c88880b0a0c1368cd4832731f464c41259c4209b46df40fd8c1e4402046c1e9258a0a6a036c60f0dd2030c27681fb0ca6203c40387390f4e07948be874b02de05cc20280fd011a19b4091812500da064c38752cf834a066c1b44975855e0a8c4ba42a593020a94535510f861e0cba886d10d03da443a886c6e30dbe)) (q (ReplayFast.packedGroup 6 0x32c2e9817510b226ac4d489b11fee105c7b383290c3a40f4652865505f2374c303846885f30ee4640846882eb443436a8379069a0dec18885c90ba2016436f8f6706521954361904f1fee18749768a29207a028c0df82f91442281c0fa812302da1ccc39f8175036e12d40c4818f1f4a293217cc1fd0916287c2ed82f913d1176e2e98a39082e1bcc2dc87370e6a1fd43ed85db0a06167425a9245149610cc855906913d1413e1c58387115a11fc24588a48d871b541bd8f67065219548868059043617242e88fab209e22b45108a2d1fee4bb4522872302461b0c50347238daa0de41bd8311019605c4391873107721dac7ed915d194a08e46a2504f8b921b541bd85d11f5644341bc83110ba61bcc827811f202e3fdc9768a29213e105420b8fdb143a06fc09189e6a21b0834105927ca09f07f4065905f02e2105439a8fdb0fb632947cb85009ecf016473ec5c91ecd35560ab848499033e040c9472381961fb46528c808d8706fc81e4659a59a141232ac06b227103a607480590b92264c7b344ff889a3fc2074cc5d01d106b632c86c30ca903a62e4910d25ce174c36a86df256a139c82781fd1cfa1874334831106524bb46aa8a471452258451f8a2f091601c4061836d02e6419c39887370e6a297438c87230fb63f6407484ff035a27ba6aac1fd0de60ad44aa814512b6122c6aa92cda13e1f6c12092cca5db1b6c36a86df089a4b6c24186091e7e07b40aa829b06f20cdc1644e7d8b9239f495a52e78b9217342e8805922820ad445888b51fed450641c88350a7939f62e4910d0b9a17442e980591cf9430e26e92449cfb07f48278e7d25361f6c405848f0de20c948619141056a256c971c62b0cad430e73e848f03fa413c94d87db0de20c9487192e3056a430a971c839106a4b644aa52db889a11fa8a0c961148e01c48a050c3916222d486192d98a7a4b062268f6ca09f2564827510da21a26ca95ac83314a939f695a8a5a824b39f409252b7887233fa956c0d903e51d9630786f125591b0615c862d05e21b043b281dd256d1b0617887650ece1dd440483330d82194295bc76b24bd25de15782a312ed4ac621e808101f14ab632984fc95631b6c1f883f9012e02e492c8369259e2ac2329c7db0fb2202c3f986530d8e3fea955c09904c54a9e74192151a5d39f613e8e7c9d073a0c9714a7995262a6453792a914f14a86336818f0d324a764c181b89cfb39f41338e2093730a8c4dc50cfa19e45da741c26704fa3a0a833c6ed213d33fe47890669957099c655440599fe10128c9d1930ca5321e0918c86a537123c94bc6f10a094a467d984fea0c3418427f528b82b60c3a93fc223102501662ba8058990f0d74643527b855e0a8c4b3527185521064506526f92be0aa450949a7926e0aa44d3525192a60aa450451e592c60aa450b5179928e45c615489dea2a325941548a18a28f0a8c4dd514385624b62886c2b1258143f695e906ea1c7202c05650c392c228bc8278a5b023301c408c507f83fa14143ec873f02464aec82f81dd01c206da3bbc36d0eed409e813850292b310744ac4dc99b9209ac675504fa50e2582823c9ef055e253a822c999055e29524acc41712b1406615892b49fa306346a74dd3a4a2388c6a082dd1ba5189615892d6832718940c9499d855e26727e7c26b19b93d8e510860f14b13d160a286ef22861ce440780ac80b3153402c4e5b828a497a724c1450246353a71dc62b08f9355637985049a9f07d483f816e80b3149c02c4d4b811a07ca678c10b02b9329602292a698fb02dc0a94c7b900e44ea56ed1070752175254ed0e302dd201608b81f28f4f3d8c0b944d7882e04621d3c55f074d0bce24786f102e63d8c32941d78572255a037cf4501d1016602c806f08664c0a03ac2f325c101be02c806f00ea09f41338239048e135c0eb85210a3e48544788e3a83af02e436a83790db6075a0dfc6d506f202bc0e281be83af075c54e4507831e439488b44d7995649c4652442d8472392203ac0590a42147c03a842d09ae1752216c42d1f8d135e40684d70daa0de41b4843703ae4a8226bc6d506f2148428f80af038a07340df8507085a175203ad26f00e90be6091816c80eb135c03782390daa016452a8379048a297437687a713de12f417c83690662148428f85d5019a0fec90a86d506f20dec29280b1016e109c95088f1100a05ec03a819d2499201651189b3254e048c6aa8d4b07ca20146a742f989ae295402c806f048a297437682f90f4f1b541bc85250a42147c2dc8f3d015e02d40e28a35144606fc33785d5249a054c0ab9047145d18961088c7d190a0b6465844d78daa135c36d86248b53264c4f844d78a3e01bc02c82ab01721b541bc834d0472148426b85d5242a277c50c8a13019a109c25e92a111e216a42ec8e5b076e0f9420645a983f212f40518c871ca638e41f2854f1ca23f4472b44d780b202e417cc6d506f20da494b81d7819602dc05886d506f6149437180770aee00a486190b8837f1b541bd80cb18f6456a0dec6d520c505d60de81d7037d037630786eb0e821d0c405881d1ff61b1c328405980de016411c80dd04fa33fc13d927119e1037636a837b02ea258455d85d3147e091c11c82450daa0be44f7898106f20d3456e8a5501ba264c1938a5b145e411431685a90ca21ba485084d714b9) (ReplayFast.packedGroup 6 0x170c2e2912b19fe181c44b8a43112a226450848958daa3cf47ec8415091e1bc4273837b0622225429b8a118172137c07c80f524d206540e8804122c922562e285c30b722844811860f112a227c452836f0cde18ac8534a43882a083c18780b9134f07b407a48978b8a170c36d86d51496269c521889694971b6c36a887b10f2408c521ca1d06d2187c516c5b3251d287636d86df05862b7418749a78b8a170c24786f103fa0d3436d86d524b6048c6db84b50972269c50e8a2d19d2408a516c38b071212ac4544a1d8de207f445185b3232a182c922460782b60c3c3038482934f284452992cf1f4915a645888b50ad227bc7ec92ed0172137c7a080f5032a45922b4c6d506f60c441bc834d142a0dbc511848f0de207f4273925b024629746db8363096a12e451a8a4f031a06fc523814702de353c203c73101461c6405f80f4837f1b6c2259145095615a41e58fae82e31b5422b837b0de207f418880e900b216e436f929b0fae1e8c0ef85c30b8e17140b88a1d1412195479789a7143d05c636a845706f60c440ef85c50b8e170c0fe929b0fb21cfc3eb87a30fb61cd402c848f0de203a42dc8171080e3f644d68a19148628447978655072e06fc52549ad83fa4a6c3ed880b091e26b2508c8bb117a14f24d6c60f0359101e36a845706f60c440ef85c50b8e170c0fe929b0fae1e8c37880e900b216e436f89df13ce1954062840713d2269e1cb815b228a181c95b830e82e31b541bd81fd06f20d34188812302de05c40ee806b036e028c828445781d24794074926f08ae4aba312c4890fea26b222bca2d1f6a03a44d386d506f20d3479e8fd906221894307848f03fa03a402c8abb0b86171422b8957228219bc26f9103096e25740cd8fa488af03a455d85c700b23d147aa902324e2183c24781fd25361d943ed84b7101648ec1548a1108ae283a516cdd7145a3ed607492509eab0aa444a4f458552224a72ec0232045375e07489a6945b03a48bc848f03fa0c44378925b0c4a048c18880e900b21b6c36a8abb0b86171c2e290b1069a36dc25a8a2d228233a630f85b30d6928b6938907e941b16cc7ef462581d245420bac419255105663748158815f03a405786d506f605d42eb81df80b244420bac32d228505660fc925a815f1b5483180e91bae077c0578a2d141902be0748dd70daa40f437981df03fa33a41bc85b90dbe105c0ba848b209e4ad405780bf03d207b42418485089e0e5c8b287a5027e12d40ac40af8c4a01dc03e8fb7015e28ae1dc80f482eb03a45158dd7207a105c36a837b06220ca497981450de6077c0fe8ce906f2141484f87d700d61e8c72e903d0de64bcc0ba92b49cbb16e436f87370c4a02fc0f68e5c8c4b1b8c07880b5038a02bc7aa41df81d240f467480590dbe492c31281df0916413c2e785cb256a320429e4ce98556224a312ca2b01d2375c37986d506f60c4419492f3028a492c674862303be0334312812303fa0de41a6815f257636dc20a84b501ea32942364ce99bae03a4515924b03be03342e586d506f60c44194862502460de436d86df06d244e425e91ef256a0ea421592db090a44ac95f8add83ce0d2a0efc0e91456175c50681df2272188c2b985d50b16430a0efc41701d228ac36a8dd706f6189409181fd0de60ca4979814506f20d3418885b90dbe12f48f792b52156321c3ed87d901461cd439f816d247e01ac0ef80f10f4a07b46744a0d85562832515ca2b01d23ed2515cdd701d24a1429585d70a6217545158a2d819a02e421380f494574bdc40686d51bae0de497b8363069a0dec18880e9250a14ac2eb85310baa057c36d86df0c3e2b7497f86ef1456051451689ed144228cc0fa8123057205bc889925e945b03347a2806b252928ae51689e31436048c6db84b5097228ac981c451079612aa56ec0e915ba492a97bc6d520c64bda97fcc8100e94bde07486d50dde0dec188903d249644e431281fd091e496a979c2ab14154a1636a837b250a057c19752f1808a0502976c58b0b6d4b9e2ca9214a03f407c0d652cd8db61b5426e86b8a4b70d7492d528581d21b54966924b1e7a03a46eb80b909be4a140f6908ca50b1b6c37186d50dbe02e40ca82cf061e401411988f100c24a12966c0e90daa3ed4377837b0c4a01641bc831102be1b7c0fa812315ba182c313919506c64ad40ad92f30ad24ba4187811b1ed92b7607486d506f618947da8379069a0c4456e906320792b7609181f50dde03a4247925b227236dc25a924515ba45b495ac2ab141d36de0fa85010fb61f6439a873f1b6e05ba92dc4bd0c1e194e3298500a4970aac4ef506183fa048c0dc81dd20c12b760ad85d70b16405456e513985562862888c5610af541a68b18357031a444281ec2ab14253ed61558a169baf175c6e9c0e9157532061d492da9473173c9254a2988a2496a503cf431f69225e44c88970a791fd622684828e6f0e2c1c3847e8c0f083c1c586070a791c8e42b88590a791b0e45b88b90a79196645588ad0a791956315848b03fa4a322edc1fd091e4a6c87187da85f30b746eb4175828a07f432c40e981d205d40409138837f11348a241758daa418c074910d00b2086c36a837b0b9217440ba88b5136629545118ff71ece0ca430e8a2f0caa4bb481e8a47037e122c4f781230e4505d6074910d0daa0de41bd80590436)))) (q (q (q (ReplayFast.packedGroup 6 0x48c1b5818d1b6e12d425c8a8b037e2a140a386551a9e05bc20a840680431b5455d8021054b0c441bd4021815e123c3788fd900b2086c93d8359024636dc25a82a506c61d9c2d985df080a187c93280bd00423972152c6db141905d636a837b065e3d9c1488175054a0b0c02c86d506f21b7c17987791496082c107830f017210e44d347798712137c05c843907e50bce2e285c310fe21f41b4853d087244ac67f8a1c85871b541bc834d015e016454789fd25da2a5c0fe848f1e7a1d9c53e8a6b0cde183c88184b701722a2c202819b20ea3d1a152c6d502ea0de41a6837b05223d9c179832f0b8a07d40d486d506f20dec18880590dbe0da415288d311aa2a4c53490230dd2048c30782c3232a2a0c21c815b19fe0c3a152c1a906d20d3402c86f1091e0a9446f88dd14de408c0918db7096a12e435b8a8c854b07d424786f10b8a06a402c86df02b212f445f88c10a020a9481187db1016225c9718a6685e70c445478a97091e2914535417582ea0c4495742a5918222541b4417585223d9c05780590db61b542dc8981135a0a942e3817511a6235454989fb14fe29d481186e91e7a0de4276862d099629ec534834d0eee2a220bac5c702ea26744bc4175891e1bc40fe86db0daa05d441e883b12ce25244b4902306b6158479e84cb0ef225ac885897082eb123c37884e70b8e1b542dc81751e7a0de41a688c50c5a0bcc5328a63148645f43eb42f3828a18b40fe860f2552039c17948c58b8e1b6c46188c514e22984811841909961d9425b8a7282eb27dc4fc817513e90a9654789fd152e29dc27381fd0de2123c79e836d0c5a29f433782a50ac21d324d6c0af135a07d42478a28933b2a0420c8a78930302bc4ce8abb130226b61578972930307f424780af00b21b544c08f3d06f20d3493d89ad0db6183c157883d107625ac811866f0996440c25b897093032604057499d80b207d44ce8a3711a623545498a6920461ba43078123232a4b045414a3783ea123c0578a298de249ec92d89ad855e25e24cec0af151e2a5c24781590549260615789488ecf165413047338c56051c7b242ef824605140fa816f1c921ccc13d876705dd208e960832e8ebf09f413d8cd08d6f11448b545e199b234422e7c6db0daa1adc1f786b88b9709f41338d608997132c5144561828a18b48c142f78c561df2148c2b1015d09361588980842b2b6482341dfa03226720b8c2b1241903a6111915c815f02bc2bc8170815f05c44c98dd302e202bc45a88b100b21b541bc80e90b9e172c066842b0a7a03d407b861d194a0edc20683e508d903a607480af142a05c436a8dd306f60ca4517822313660514511805904360c448318a5503fa139c1b788b511621b6c2dc8a3f018a077c2458a470bc201ac10a8415142227bc091816d0e621d7c3b5871905220bdc0c4818d049a0adc1a58a34842b1b6c0b880e90daa0dec19486e3104602bc50a8a2f0446288c02c821b077236ac2b082150baa3ebc726858b1ca210d472a45e19ba602bc45a88b10dbe178420a80f701f207b405b8483089e45922f0c0e9015e28540b886d51ba60dec1948a2f0446016410d8fff0866327c1238daa83bf15847d58fff0baa36b472c853105b60bb47208f3b1aa505c60ef8171015e296c074895123c90bf61d883ba83bf31740b880e903be0bf42f089518b8a171c2e186d506f60c9c1bc86df087a020489580f703da06042ee83bb1f523fc422f845d0bbe2ac22f0c17101d21b7c93789ad091213fc51b42fd83be171436a817106f20d3436f82fd087a4ac404080f7014607b406480c720b206041dd83871f52448c39288ab10f2421445342fd81d21b540b8837b064e077c02c821b06221b7c93789ad149213fc51b81490b8e1bc40748a490c5a178405688070ed60bf4111823912a249c470e4a4994160aa44aa4a4383fe10642824a41848e32820b8c1bd02e126b602c85c30b8a45040748f55135928de4ad82a9141d260e0dc89831ff528b60a2862d232526b62e285c301d201648a08f452045011e1c58387228a2292021c0471e8e010c07c48ad8c4a408a44ac2c32045115e20a89ac82e302bc02c81711366215c42c902308ae189630f85df8db61b545164457912a05c44db80af1366016442c8857204626c44da86d508ae0dec18886df1352177c0ac8a4b1341177e24492cb0c4905c636a837b065e03a40b88a17015e296c2e38a41018a295c0fe84e700b222e445b90230b8a170c1b786d508ae0de41a6837b06221b7c4778a531fb20d8c4f88a370246063430f8a430bbe33fc30388ad1491177e0fe86db0daa10542ef86b5096a4a448304a5382e21b5422b837b11de02bc52d8059117222dc8118a5706f20d341888a5f148629144f88a4b88722842522c6ed024612f46db4a43a58201d20b8c171112928ce0f680f6915b051c54e41718daa01640b888ad015e295445590230db628cc30f85dd251d28ce36a845706f605c40578a550b8e28f42768059115a22ac81180e914260dbc2e285c306f20c442dc86df14b23d8c3748a431e7a28cc3378a4b19fe181c522862b0e9601d463d4a4b815e10e452a4a4394b21ba47b18a2113da0da40fa812305864654522889782b6113418792e9228905c60b888958daa15a6197837a82e31b5422b837906f60c4405780e900b21b7c0b884150ad2) (ReplayFast.packedGroup 6 0xa7c06982348bff180c2ff86e49527033c1324a91a35a107c2fcc7af0f0d17de2fc85f70dc92a3633d9302951704dc09f90368c6f2f940f946358c6e18d429e4a898c56123432b4a8786560c32542c63915070ea47c781ed08212a060a3848d1c7529fe2b985770ce529f637a86b494f70ea48984a7999920b7466b4197a60236d209cc58f07b504ce09c8133206e07cc0cb86f894ef45ec014903700ba0a8253ac38907ed1166236845908c929ce2db83f682ff053c0bf4a718a3e14a42db4a6f92a60ad45114a6b83ee0d7c052850694d316342db4a658ae215d433941318db61b442f3412b826200140954a638a9a14a42c68fc50af5272621c89c8937b16744de47f58c7a1fd2530c31d1cb528de31e92da933b170479749178062097a439c6ff20c5132e33d84ca89ff18f427f486d8ade4ba21b2c365224d1dfe274877e8f5313b43d44689891245b21e9c4ad07a501d697080750d110a2e3788500850f0a1c48b8872850f0a1c436848d12210a1e247848910cd09d64ce8a37051609d41438cd4946f28dc66d827319e528de1448a3694a705ec0f94a4b8752441a3a9c48d159518663a9861893f701744fd4a49897e290e3e887868fd748443c1410d8f5a1fac08647dd8de61f742814a3784ee0a2c6dc4a2da5460612514d2a303012876047918c941b417438a49ff9a3a37d41388e7493fb27bc20b89e693f715ac11949f980623e9a4fbc5eb1f4d27d62f5861693bb32dc6f1823d1c8d20ae36d86e30dbe40cc415424993ea09244ee8c908493090c1248daa93eb39146ef823d1969277611d8c9e93b735140b18de2900b083c40249d780763e9a4dec5431c0d26e6977827d1a5609ec97749ad880a02ba4cecd1f1cee09c46fc4991831e12e491f498f8e8606da4c1c0b118f926060f680f292e30e1c1dd496fa53a1a6a4b5c5532451259e65d80e11a25254692f81dd066501b6191848d0c56051c036411b823645123d3c1470f4e44ea4a4c6e9091e3daa468c323091e2912462c35d0ca52016402802880df01bc28148ad8de218ac244928c874f015c1d3489783ea048c9594895a1420fac7e3487f898e487241ec6df190228e2414c15f131d209e25e90ce900b1b8c08988048ba3277441385d113b5209e247848d15a9174624489d6886b351c16e8dd885ef0334206429185ee140210dc32302b1077e39b8d54824b00f421a40d9821e459429b82cc80431b5436f8059015e0084148821b01b2174c2e485d10b9a077c1bc837b064e3d7c0bd817d200e0bcc14d80cf104e44847ec8f9325da3a0c414812505620abc822884f109a122429e84ff248120a674181df076a441415882af13224112413c6d5015e17241bc8f5f00b2101497686b32101036610d8291004202bc37186d512ea171c1bc837b02f6209c01f8829107a036496e483d8dc6024e049809103e520a601f86e300324b7c02d48278042086c14880af12ea170c36a837906f605ec3b38f5f080a1b6c37186df1ee906560ca89728437016473e821a85e71b8c14a82971a95086e1488021015e016436d86e30daa1b7c4ba85c50b860dec193823124f6086c41392151eea0bca413c0590daa0084148821b015e25d41bc85c30db61b8c36f882702a21d9c7ba84048ecf1b8c3b392ab1f15209e14880af12ea008421d80590daa0dec10d927b0b8a0c9c118897705460abc109897312de12249754339822e0ce41644823886e03e2303ccab192d0a4602c911105220082179c21325a609046d8826d1b410a462e48950832b12244b74021815e3d9c01081952286451a0cac02105e63d9c05780590daa17142e1837b032a10fc67f912b065e0a443039023143a4294858821906d1181e151885a85230a8c42e4195815e3d9c01089b905e602bc0108f670b8610e489585c519fe208c36a837b2162016436f821b065e181c0ca88270b6618944338489254d065621c86d50dbe3cf405c829109be03d40ca81ed059e0c3a413c0af00b20da450e82a310b6217429e4823854626f23bcc35f0a0d008605782a300411956232846d0bf6189a177c38b08c50a4629b8539149506f67398df104d236fa010c1bd05223d9c177802115290bbe7b382ef0caa0bbc1798f6700b22a6446c88db0ef2292c4ff47798872236c46c90230daa0dec7e38a91097a0c44477812323de208c54342f385e63d9c3bc80af055e24e23bccf67015e0bbc4bb465580b2236446d88ac85df06f417746538cda12ec0c78982880f183c378865285e70a8c05742ef815e0a8c01041bf8972063c41441758506445a010cf6700420a44547817500b223542e285c311a60bca010c1751fb23d9c010829113fa016443f85c50b8621f4179402182ea0a447b38021037e0c8c18e8a60837f06fc2e285c31ece0a440ba8021015e01647eb834d06c60bbc45f88c105e7189429e42ef891e1bc436d81231b6e12d425c84070c4a408c46388c3031a0ae417741bf9ece0a440ba8021091e1bc40fe8a6b104e29dc0918145145a05bc3058731259a1dac1b1925f057229f2010cfd9015e016436a802106f63f5c188834d06c6086c3b381bf05e622fc46088ac85e7123c37886db024636dc25a84b90c4a49942039023004a050417942c3858634da203c38b071212ac46842f3842634dc2d982c384da351a0dfc48f0de207f42738a6b14fa)) (q (ReplayFast.packedGroup 6 0x491c13c8bf10d5e0cdc2db85d70af2108c7f380db0bf648bc23241e185b22f5a0edc1db04ce2efa0edc1db04f62cfa0edc09503c6302c0ed8bd7066e47f41ea41db857631a40ed81e107aa0bb48d191fc8577078c63486e303e22d9c1ea859104f62cfc04a81c7225e491c86f82a106620cdc1f68bd7181603dc83d91ad05ea1e0c78e82ba87ab09f463341e384f22fc20edc10101fe076a0f0c5ed0bd6076e5eb91cb18a5068e01e803b1a71067e18b82b90c5a19bc374860f033e201c328419f8ed61dd44a84157897a07e4881410d98e231dc16d8c6c810b10547e3810d010a13b427584e71582121c1ea8a0502ae0ebc1d683b709da13a42738ac71212241c33d84eb1582182c0f081db0d8a112c7b68ab9034627440cf861f0c3a1fd45508acd1596079c091835d229e3e9440784b521d5068e2258909120e05440d184af08c206020d1c1a322463fba0cfc4e709da241c484853d09d62b042748ac708963db455c867b0c161b24362819f1596453c40388090ed61fcc53082b703c6069455e82b91541078e48489070cf612cc2579011096a13241a58acd157a0d5c34c419f8896139431c872503ce196c2c984b282db068c0cf415789ce043427684871212241c2758ac109d22b1c20a83bb02da01fc0ab416d821a13b427484e7158e10541dd806b09d62b048838ab9010a182c0ed81e30d8a274418c83d70c722b2c8a7880f0e7205b4225811f098e11921ebc4ed09ce13ac56084e9227a2b1a1eac10d09da13a42738ac7099e13ac27384ed021a2b0448384e9158e066c83a83d28757439434c410d821a0eac20a84c721d104361d584e909d6139c20a8c5d021a2b4a1d5c3d50756021420a83d687ab0eac1d483ab146e114c1d584a509d2139c24383d5123a247c20a8a39082207b41e684850a79121e2a7808487ab114c27384e9094a247448f83ab010a10541ea84b1090e102c2fd8a3889630ea41d543d5810a10541ea44a5875610541e583a90f9d0f562a983f08757129422984e709d6244448984e915a6021420a83ab151a0f2c1f885531472439c1ea43ab89d2139c2758ad3079613a427384eb15a610541d587ce89530ca41bb43d58cf614f41ea84b0894b114c27584e709d2131c569445389a2114a1ebc45b07ad114e20a850a88a30694341834687b30cb41bb43d787522c12086c6d50da62a0a042c4151f8e02141ec810c810b20f4086808509ca13ac273841507162da41dd844b1222114c2288a3908160f5c25484a521aa11b25b4c38b107a043404284eb09ce10541d483ab122219ec2288a390a7a0f547a981e921c1067e0cf8028962b139c27684eb258e2b0241ec4ed09ce13ac56092c702190f66263846282af112c51b913d09021b6432081e702ae14f41ec84b28c7b0f2c7a9410d89da13a427584e7082a18f441e8ad3158e0434582c48108fe07b436f8410907b18f426884628c7b10547e384e709d224742768ac709d62b4c1c58085082a043441e841103da12147c786df0c7a102c1e6853c890f102c20686df03da121a577c1e909651f3e205840d0db64372317c1a50c5d19fe26491ba8cf719ec33f853c8f67171c7a947ab819a10423aac5471851158e2b1863d0a79000e27684e900051bfe37f850a883f00dc8fb82b2851313b4274808f0b120f22086c4ed09d213ac2738ad307522b1a04dcb450f9e12fa042c54d021a021427684e7181a0a2420f87ab0135107e7a88b4507ca2fea144c085181a2c5459384ed09ce15445bd828916a646f43aa87b101ca1082144c55116f6148c0728035051213b427384210f661c843ab918f1f2a3e6c5d982db17d62f1c08791b6821b021458a854d181a15445bd8c090d1e13b427385d904fa043420f4aeb87520eea548c7910f120e32001c7930f1e1e743c183c300060e52159c4ed09d232d2042cb15010a15342a88a910f061e341598f510eae2da45878aef168a00f404b8b01160a0f9422e8ae9237a2baa5b4c7850f5a13b427380e708412c2e22e8b36857717b416d82ba952314fc3fe8b0f15de00f47e942b38f121f4c1598b0f097e2c2a159c53f01ce2db2042cb150a7e021427684e7071a1e143d6809b8bb2107a042cc610a7e2e5c01e8c29190246b454887830f1a3d443ab878f0a9a315466c808505662da2042c5270a4a13b427484e5008204440148085078630e404f809b1ef2020a66cc4ed09d6013402f83a118490ace15987ca98c3036c29f8b6c98530e5483c8c1189d213ac2f58442972f15342a88b9296db13b427384210bf20e3225fc4e909ce12fa04bc4e909d617ac04b8fd2897f1a3c25f4097a0f2110a048c091012e3d4a5a2c4ed09d216041e04b1598222e5c5b684ed09d6139c63087810f061e243c2878f0f821eb4249842102be059458a8c2901b6020c01f80e5168933463e08492996b02241e14cab83621302652c4e909d6040422247cf9ea21f3a5cbcb97182132860888028993f01441d04c8189da139c6404c2989da13ac026805f074230a2640d1ad0bf210825cbc049172e13b427391ad15221e143d682b508412a4627684e7152131f62fa82bc98f716041e34be58de6140a5c5c41d08362a8256ec63b0dc92b560fd807123d92ac66e4827b04ce3402242c64109092a6619f911a952717247b08a9305392a5e2a4917e952b2e2c7b04603853a) (ReplayFast.packedGroup 6 0x67c0118533002e20e405e817504ca0de427e86b306d113f67ac840482eb20e4271884f033e20c433581750fb242c40cf883107160e243178849031e138c427870503f212d429b852506c6214c376866d21561054385859d0af225bc31391d282eb067c41888390cd60e2c1c4862f1092063c25a873f0fe648f426e88530dda05d2271c19f106207e42e98845096a1bcc20b85030fb21fcc41c84fd1086138c335c359107d138e1c583890c5e212456784e289fb1bcc25a835309c6167c8bb44e389ba214a0cfc5d3108a13b425a838907161ddc420836d0efa2144378862d033e213c2dd841709fa1f5c3a5866b2372212433684e310a513f6378883709fa20bc2448d4b108d067e3828fd91e7a0de40cf88528efb12d43bb85330e0214ec3be8a739e7a2a4a3bec525002e3d1c38084e30a4a008c2998f3d06f220e42db8265039a10123bbc7771f5a21423bbc83f070e0e2c8a288470c56122437885d3108a0c843bb884f082e1df427e477786420e1c1c59145108e12247ec90b119b2214c1a6882f03fa101a344c5370a4a005c5398a750876212c6e988510d1212b47ec884910a6189c41f8f47107212dc30782131c651a266e9885114ea1ddc66c882f064a0e1c1c59145108e10ec4258831107e048c34447779082375c6e988510c5a29d421d884b0de2174c42284ed0a6e009c1c383891fb2359c4188849097242c41a692b906c620fc42182b90eee3a9c2008eac9baf29d485888531ba6214453a843b10961c1429b80270a4a005c1c4838b069a067c3178f3d10922224418883f059a189c7a381f90c1e194c71982d91d75067e1a688411086067c41f4dd394ea1c142e480231f5a374c29d8f61209a07c432f8c0b06f1374e9358a758ba6211442784532142212c4c9882f0e02105c0fe8d53095a3f6479e83791092214c41c8843069a19c425b8f3894e729d47ec8a729b0f361c49586f3125d361e37786f1124d2a0e4548899113e226c54188a494e729cc2568537003a008c299852d1b0e17243828f3d04ca1a14549829f046a0c148294dc98a6e14941c5862708c529ce1b9926b0a6e149429983890716454c313846b038e29ca6dbc36720012496492892c94eb29d401180170179354e01380170716354a6dac419083a242a6cec2b5111929d61c483f30862367453a85250a6616da492c4b91249368624588549b3b29d42d98d87855e0ad445a4299804e007401185330a5a2a4c13281a7046a415c0f881ed06f60c1414c4d6787120e2c8dd4d618df60d8c1bc4889911212ec25e891e9113222c25b88889aab18e439b4d53828211926a7c4dd07e1352e1c3838b1a570544240467f87120e2c33f45d38ba60e1c1c480d7082534760f381d29a23171c20544ad833612b235fc0d70d7d33c6798837886570cac8634ce99e7e43da66cc705196b0c9c1bd42eb9b0a37e41768f0485ab0b5417487f485ab0b546a482d71a710b5616a82eb1bb532861939020990307e425c902687a7131c1e9458d8b1616343724c7d81264ab263bc35d11a131c66ce8d4505b635ba634c293217247f2633c6d306f531867fb853d0b220a7a62ac63b22d1314e15885d0988f0f8c2364c378b1616448454c2992c24a1c52a4c238a424642605ca9906e21b92310c61b0c4214f25f8cfcd13652fae36a908a97cf18e4322832e97cb071c9784bd789ba11b25d9c26b17652f1e1508f61177f01649764bb3806e482a5b6c59116d92eae0f682a0972f0f8c23143ad870e0eb496c4999a5ca26625c8c5ed057d21fe43f846c96db47f4130809905412da61f781d2941b46b41588a0c96cf497453b4b3fa39e4682586c0cb05412c162d985e6959b02e48464acb83f212e42814ac58b22491a55ec1ff252d2ae60a78758951b19149454a87875210ac3d54a8386a20ae4885915721e90f561ea903894730a347c6495199a21e5248ec2351ffe018414f410982121d22488c5eb152d241e1768f68907b0b6c17482ed1acd1fd63fa82d905ce3a723facd8705a635c23e7c63b150d141e25d850687b31c041ec411b82363df239dc1f909722f9486084a08e733fac3134725850a461a364c4f3216910fe06592430e0645cc21f83ef0bcd085e2a482168d8b152c936465b80823282328c36d028a1cea251c5032182128a199c6c706650dd638283748c3f10c43f0461d94e23f8a2a9c351033d12a638084a88963041c63e44a599e207ca243c3f302720fe2242c5290a4215ea229c52d0a4a15ea1ebc52f0a4e15ea1eacf6d1e7d0aee2e486e483c700dc1c741e1814a1c420edc1db1eb22e42045c6150116168a0edcc0b03c60ee41db8c230a9600f40ed8c4703c2036c15d8c3707fa0e543c68785048a08e43ab87ad17ce2eac38a842300ba159c2eb91b31f560f5215dc54b007a0aec0ed83d683c3311c2a5803d0576076c0f08c3707af47841f38bbf18ce0e543c38f870bb2469a0f0cc47076e308c15d803f0a9600f40ed83fd072a1e0c3c6878f0eae2b1438a8bab00ba159c041824517ce05f48d981e116cd0aee59f803503b6091c58683b9188e302c2a583950f1a1c8407282ba87ab31a416d8bd68577029c8c78089177e478461b41db83b6078e1238b0c83b7076c1db8c2283b7302c0ed854f04f62cfc1dc8c4704fa319c1f38c3707fa46b43c187851ea21eb450e8bbf0b22))) (q (q (ReplayFast.packedGroup 6 0x55a147c38b1e2a0e2478886491112009c00b8f1b08d217ac0a0817d1d960b8c44088e911d62a5c0408579093e00d441f8fd511d908ee4448537004e005c1c591ad230e1e0c7a7828f08d205040be823b059a1f3c3d0c06d206508ee00e852d206208d433f823b05c6396233fce9305b63b82147c461051e19fc16882d90cca35e233fcd6f05c21994749428f8a6e009c1c482cf06620cdc33281d505c2364c7f68d5e83ab3b547f68e66837f095c29b8525037e3bac8d687830f1a1ed43ab8715051e075433f862710e61e842308d8105c2199475f47a187163bec1c48ef7004e3c048a688431d323dcc255467f87163bec1c48ef70cfe13743d08f0083ab0e2c77d83891dee222400e801709be3c04232914d02763a64806881103a90a3e1c58f0314da3bac38a8889004e005c17187cb1d7e48146c041bf84ae0a3c41c81bf09ba0ba416f8889004e005c47e814108c205f477048fd85ce0b7c2929255202e35e423dc665245106fe26e8881070e0e241c588f306ae238c036862f118223a41b788e118ba23ac0df91871e1611ec78a41bf8dda06fa470c0c1018a20fc07e88e488f70e1c1c5814308f61204473483991320a3c12b85370a4a008c299852d07120b7c16982e711c246b43c18f4f10f620e41a7867f00da22a413190a10cb212e47938fed1d01238644480171d963a8c6c6817d24050a3e12b8889003a005c1c488fd051e3c448d6878d0eae1c5416f82e905a60b9c76a8f291d5623846c948fd9112007400b838b1e2a46b43c687570e2a0b7c17482d305ce3b6c7958eb31b2e23860be8811201a11840ea428f84ae137c256828f0f43126c454428f9112007400b8f19235a1e343ab871505be0b4c1738edd1d6e3664408817d03aa403212bc0230a66095c4688dc284af0e2470b808f0b121e843ae8257051a0a3c8198dac8f430e2470b8589011e0e1c707838b1c4a380c3c587a1078e0f1424d83fd1c5638741c6854307d238b2468c06d04c522d61c4838b1c2e126c71248a19e9e3fb244dc3fd1dad224625b91ee9113149400b806d20663d1c442d2eb047229022dec5bd0b7624342e988da884f1b64368866885ef10cc040897081fb0e1c1c480fc845f11cc2504175870e0e2468840fd884e0bda036c06d01fa05d4117468983f225243ec87f3097a1bb41c490ff01460fd42ce9116887f172421f44d389a221ba117c22f2116032c15084d3004e00742968017046a22140a08688910b0c9c335833706e5210e4448925112120e61ae835911791d9649888ed116a249c4978871111a0d7c46846898a5a032c11782a1003a08d47d684e38a4a14dc14dc627202d08be36a8379045e0bcc36f8027003a00844c98fad0e6e0572117c0cb003a0a6c1178fad0041134e011853306d209945f5837882eb03f4036867f1fae0d8c011853304ca422c37180cb20de1bec1bd80270a5a069c96881f281fb01b40658acc80db1a2407e806d09be05d2200c36119e1064e41e87f482eb05d40c98d9c85331344445419385ea1c1400e85330a5a08d4539801d0a5a08d47b0926b0a4a005c7a3843b0a6e009c16681750ba62214440888b08320a6442a900d065e0504038866503250a6621d888b21620d34935831103da12d44c9888f08021d9414c889088030e1c1c584890902221a036c0fd0d1205d429b801d0a4a008c299852d002e01b420084d309c6210c0e6836104ca3d1c41c84050b6e2a4c82b84cf03e21a147ba8883860a08d2421c5370a4a005c7a3883911060c9c194887710be21d4313835b1085220e29b852511fa2384430835b07b2189c47d88438c1e084c6fd483991360c9c42c44e38a4a14cc93585b70a4a005c7a38537004e008c2998373039a0d8413282cf080a226c335885889a72154441832724d63672200c06d0df63f6442a8cb5110501b60ba815f00da134c80684e310720ca420048398a4a005c7a3815f004e36dc440814100e20c7c63f8c8d05ce0bb465986b11975138e7ec888e89a701b40ba81fb096a0e1c1c58401228a3f6444088870646051c246807102e61cd43ed828b09a6222a200cfd9110501b60ba85d30a6e149427188390c92189c42183230c92149400b8f4702be4034036889b065e01c41098c8c80db01c43078525002e3d1c1c383891626330c6608c990402084c1be88a1008e10041fe806c90870abc45e483989c6057c0ba900d00e20c7c1578525002e3d1c29b802710f6226c45c8329095232340e5836118fe0b3c16c8cac89c705d4157889881fb1a2427180fc8efb123c245890d1aaa24123bbc14506da2aac88c466b864e053c633830a8a770e1c1c584eb09da2194695890481fb05d433588bd0352008c00b80bd096a14ec0ba90350ba6228406184ed03ee14dc29285330a5a038415a80e5116a10ec32c86ed21561f8c07e900d0e461ddc12284c71152063c328889b008e051c245909e8eef10c464840fd8a5a14cc29285370876196400e83890716264c66c86c3046a2a4c317889901fa22a229dd0350ba6228406188bd03ee14dc29285330a5a0ad445a843b0cb21064376806f00e20904123885919a6336429d466b855e05d227ec8f311d21bac2cf835f0a0d0a6637d80230a660e241c5837906c61a94132829915de415a271c4dd0d11067e47b9145122505d60ba84d1109505d6271884f0e0a) (ReplayFast.packedGroup 6 0x11c48d860f064237a473582711a250786013801703c2198c0e5822302810a6614c82470472326a111c17d0a6e00742968327065a01b411a8f3b11f6246446d82990446091c64d466383c214dc2928663202d18ee263890e865721ac245891e83c3068c1a68537004e1494299852d07120e2c0f084df10020b34167862f04b224644338c550c760cac487891b0cda221c0c784b50712047c230866922ce1b9c48981f9190225bc20a90bc84b314dc01382cf066e0cc41c3889108c220fc12c875d10d2226c41c8d0d05c2333244dc3870712363c1708ecc90d3398c1708d5a8ebb0e1c76282e11b1109661c383891a7e37f47048dbd19be00ec044858904d609643ae878b071d20fe1c4838b08e220fc44d8e011a8638546718dc11efe21a43c0489b87120e2c1708ccf1b16364441c8d5c912314dc01382cf066e0cc41c4838b1122226c2388f251a5a38a473f88391e2d226e1c383891e3e34a47868e13107239ea448c3870712224444d854905c63b346868e631d8a022493682710b12465c3c1489b870e0e246fe8e091b7a337c2a3926d0f063d3c1358fec91230e241c58471107e0b8c7008e1519c637042a38f7f24da21a671387831ea228741fe83e91c3520fe1c4838b1da637846878e651d9220e604482710b1209647bd91ac9003068c1c3838b107e20e414c846110860b8c4004843870e0e2c75a84711d5120fe48c85330a5a078429285371326219a41cc3870716204414c82e110033a342388e9085330e1c1c58dd508e237420f0c1a30a6e14940af86cb202e182c358862703c2137c245815f0d9620044088123053120461c3838b1ada11c46b448019002048c7fa888a90030e2c1c48537004e0b3c317815f0d96405c29286b10c4e182c1a684b509a2222c48f892d03ea4a843e5c5790dd6249a365c027002e1f2a0f0c1a3069a12d429b802707120e2c0f082cd059e3154317891b121e0d84443812303ea4a843768ff5122507860d181e10cbb137c44341e182be009c00b81a90246050418f8d64834712d40d188010396078412bc027002e05046a588e683c30d3429b8027002e0e241c581e12406220416682cf0c5e23a4365818f09d6047c1c3838b1f42020441f81f704ae06e439e867f0e3211d432e8f088d970dbc03688c08cbb0e1c1c58d270cba383233fc7c509d611c423c86ca83c3009c00b838b102219fc0a0888102be05f44b8883908e237546848caf0a96461c02881e090730e1c41c8433107d19fe40883870cfe11c46e88e8d1d5200f432789f69073374432e8d0690230e1c1c58ea108e23a7a400c1a3202d1e861f48404834714dc01385250d62118431381a30f420b321c9c16707251e866aa88e70656217c24584d111d5197605291868347068c29b85250cb9068e0d18dcf048a3a2a0d1c67f03461e846b282451a711e8608087a1167e372a3d0c54b230e0e4c0b3827b1a0519fe1c58dd5048a3a4226ac26704f633f2177c03d0a961e8215dd0350f320aec33f82ef09aa378c765854b007a204226ac889071623bc6aa84650c46239c08f817d11e6354c42f84ad09aa23a444888ea85df0bbc33fc2bb040e40d4444802306fa14b41c38389071620e444d88011c06385c7128e0f1c5e041c2a3867f0c2a0bd43fc90071b5a157c28e91c10b12370a400c38b1072226c15d82071112008c299837d0a5a0e1c1c488011e163c4478a8f1b020e152430a87f91e3a12c415f82f50662401c1328e4f1cf2157c8fd48018a9600f41c5889b0576081c44480230a660df42968387071221a47858f111e2a3c6c08386150ff2200478e84b1057e0bd4198900704ca393c4218e7890d30e2c44d83950f061e3478e8868913717d42f68f2a90d30aec1038889004614cc1be852d070e0e241c58fa71e523cac791810709620afc17a8331200e099472c8e851087015c047800c9073118441c838b0f3235e476d8107206a378c765854b057646643cc83871d9e0e2476a82bb1112403407e83b91136239241cc2bb0cca23ba15dc1bf04260aea408c38907163b2c76d8ed51dba1e86129914c85770adc81a81bf07120e2c70b8e25057637d41ac835b05ae49544948e2f08c238aa15dd0350f32378c4448027002e0aec3d08e2f05ba35140be87cb839605023d0c5370a4a198e358865d8cca189a15dd035071638941c48e17171a380c29b8525004614cc71588b5229a1edc8f484630f3a38b485f8fe70d5e370c32e86630b6e44b454c82ba8f3340d43d08761848a08fc6d6467f8a8e17b43b084b08ba718ec184449f87fa49b43cc91b486cf06641a141bfa06a06fa147c2df0e29095e06188e111ca174c46041d58e020de20dfc1bf03aa0d9c29b852504ae189c26f88bd095a35548a9831106c20ca45414257871629b20eac1bf04ae222401380170716075426e846508c60504354823b82fa0dea0eac537004e149400b838b03aa119423181411326189a0eac34d111214dc0138525002e0e2c26384d10476189c234811f028205f40ea888111e623a447586ed13223ecc43441d58a6e009c1c481d505c60b4475c8f291e360b3c8d68331066e1e0c4508e8483ab14dc01383890cfe3b2c16791ad06620cdc3c18f4f03a908ee26884c7096a0d341c4838b04763c4478a828f0c1611846c6849f05c21994765449f910223cc47488eb093a)) (q (ReplayFast.packedGroup 6 0x122427584b5070e0e2441788512062137426f84c71082214c418884906da052431881f90cda063c0848845084a06ae206840b017e16e40f241098de6105c2dd825680ab011c24584d1096a0e1c1c480fd08660eec1fa80810b3a219410b81f90211011e0238d551a96015426881a38346198c24784df1115068e26f888e80ab0e1c39b86df07120e2c24081ed0826079c36c84b303460db43148d4b1aaa13740f080550356361c111892b12462434499892f0b7a139c336841704af1d3c3ef8aca844707d41c3838908260db4247891f1212249c49684e9031e16ec3368db3018a06be03688d48357352c1c3838b090210c40d54055870e21bc43a886b10ca14ec43b86f10cda01540d5c3bb134e4032084c4170b761f7202ac41508622b2c43891490fad011e29b852500aa0d3426e810912321344023888703960a6a084c10910e6244a084c05509ba246c1a685370a4a14cc296899310ce1b2c47390170c1619740fe86ed096a048c950863a80ab096434381d51232137c44384d1098e06ac4894047898e244c084890e803b011c02a865d00aa007426881af042f137c6d0888a835f137c445848907b2223a02ac4d100aa06bc00e84890c920e1c1c584dd125a085c271846111d6183c77f84711de5085e244835d11d506be02a804709a2244c26e84c7123606ae487810906ba239a084c91b03f219240d4838b021211a408f865304ad042629b922c80ab134402384b507120e2c02a81091226243c0fc862f099223fc48d866f22c61bb41ab90690eea047c40a90170c161a62084c055003a0e1c1c58633021219fc0d581af08e2337c17482e71a52118466641af99c60ba41738d2d08c2333a0d5c0230a660e2c0d5847119c634948c3826f00da098c67d41ab804614cc1c38d2319be461c13788d119ed04261c383890716088c0d781090356085c3928f0f08e23c1a10bc38707120e2c70484711c2906ae1c4838b035611c470a8d9105d2118479241ab870e0e247048d8f05d2118478f4109835e14dc013838707120e2c0848471035611844088d3f1b120a142a5903f05be0b3416783e91ae506ae2388387071611a40d58dfd1e1a0ba41428035122106ae04481a90a6e009c00b8387006e0e3c3c1878d0f123d443ab87e7078e144428c81ab1086384c142828f1da2050419382cc83573e9c1ae861282130e1c1c5844908c204247908e0d1e120ba43924109811206bc0d581f909d60e2c23b847902121bb41ae835f042e00dc8c3838f1c521e0c7d38f5115ad085e044838b1c02300c78b80350d16085c54b87510a323d448e883c882130e2c0848e011e2e0ba401a85490c32085a084c08909d60df41c58037071e1e0c3c48f510fce0f1c1e185110a32146c1cd84030c261c2462c8108889306bc29b802707120e2c4088d8b1a860a148c382df059a0b3c6bb83e98c5e0ca44914223870e0e2c11180890bde00dc1c787830f123d443da87e7078e31ec1e185110a3216142c384491de23bf41fe83e91df111260fc84eb096a11c4239844917da040408281b91afe1cf4230874b1de61bb430945ef870e0e2c2f74633898e247a2f7cee908e23b9a02ac01d00aa18cc49585ef121118ce02a818f008e0074319467f870e0e2c68a84711a3518ce0fc8387071201b4319848b045e21d446d890d01fa0dbc3ae80c10cfe0ddc36a8425081519fe1888327224a23ea117c3d9045e2192319c919120a17be1ec822f81fa10941c3900d077501560c784e9008e007425a85370a4a14cc29684dd045e07e4036880108ea246448d88cd07b219b4376915f06de170406288670fae1f8c3d287c50e321d2c32884a100aa15742f786330f2a0e9223ad0b1091620040fc818f107e1d74061847507b221dc42e866d0dda1704251867f0f4911d60fc818f11b624bc6c3893306de170433681e508ea1cea41fc38703aa21d4219883981020eea400c4170dce122c858892f07b221c23aec85107b220ba373d0b1122919fe33f83fd21e108be49589130dce24b20f2c4e903ca1d243a787c7045d1b9e336818f09d201b446a83d906de1704062886f028e07d48c487490f8e128423987cb0e9d088e1c3838907163bbc2388ef4808f00741c3838907161cdc2408d551a9618a436986d90dbe050c0f381ed0966104c02381a305f61dc411188751246243426f888f03ea063c14cd18900da236a111c01d1a961cdc36980470446123c14c866389be215214ccd4b091e0e1c1c5848103da0e2439b86df082621940f386d9096621ac314814303460bec3b881f9031e462411bc06d10b9088e00e81e10e6e18a41c3838b1a961b4c24080470286068c17d877103da0e2436f841303ce1b64259886f123e242426f888b03ea063c036918911a9078639b86d320c5068e1c3838b1a9635548a2886111f6123c26888f6808f0c441bb401d871600746aa8d4b0d96138c3588468803b14dc29281e10c92007480b86b10c4d00760d180170396009c0a0846103c214dc00e852d00da011c11b82cd044605f414c8ddb0472390a14cc5370346009c166801d0a5a01b411b81e10c1e0a6412cc4dd1235088e29b8027059a0e1c1c582230c9e38f47458d031d1a3a446e580570abe1b1423892c8844714dc01382cd1d2e210c18b88f4808f005c0e580270282118429b83270cd60b3c95c8259066e) (ReplayFast.packedGroup 6 0x223a023c5370a4a189c1c5801700f6009c02a814108d63d1c07e80c509a2131c1888143004614cc0368263003a011c44088e911d6421434480a30f41011e37480c5062214dc29286270716005c03d802700aa050423584b501fa007430784d10322167434e881b101615fc363804701d1064629280171e8e015406285370c4e0e2c03d8027028211ac011853300da098c20283eb03220dc40d1819f0042179a0d1ce8704ce38d20c8c055002e14947a380fd00f6009c0a085370c4e0bac858819e828714dc29286270716005c03d802700aa0504235801d10ea217c42a815909a5031629b85250c4e0e2c00b807b004e01540a0846b096a14cc03680fd1e8e0e240a183690c5e49ac2db819f018a21d442f860f1dca367c1708e34818b14dc2928627032203120cfc5370a4a189c1c5801700f6009c0a0846b0b3e13443b241918322230415388ec83230c8c94c40c5818a23bc4478923125e07d4091866d031e167c4b74161863e0c94477414386ea3f8429b85250c4e0e2c00b807b004e01540a0846b004614cc036826301fa3d1c3b285b70b3e09d476182eb1b0a028c42f888102c2131c27e40558a4a005c7a380fd004614cc03682630a6e1494313801d071606fc234846300aa072c4ff40fd804614cc1a6806d04c6050c44c835506be238c07e88808287008c299806d04c60d341ae835b06a221ec44f80fda26a1b4479e407b8a4a14dc3139017004614cc0368263003a1494444807b02fa49ac2db40e9870e0e2c315862d033d031637586e9125d03062e091ae80f700740df90351d05011e00e8157220607f442a401d804e005c1c5801d008e352c2328141003a011c6aa8dc9008e0e1c1c591450a6e009c166836500f60c446db407b80f60e1c1c580470902007439b86d30a12352c36f838903da104c0d186d90956050c3148d55228a030443a88fb124623bc48181fd03220ae417d82990ee1030603d83870716011c240801d0e6e1b4c2848d4b0dbe0e240f68413034613b436c84ab028618a48a2848f0de22184435885f10c60db433882b924be1dbc3a685c1046d01ee1c58047003a1cdc36985091a96009c00b846500f624b47ec814080f700741c580471aaa118c29b852523c5011e0608993008e00741c5846308ca01ec03688d5018a0aac49340c58a6e149431386fb01820e1c218823b0775011e02380c50182007429b85250716122407e888f08c6119408f88ef0c4e359c49180e9069a3f5a074c9910e821dbc03688db0a6e009c81980e911f6053c193830725724002074c31301d105d625c81f90dda4a8207ec9930181011e06280c1003a0e241c5888708c61194305811f11ce01ec48981f9008e188c48d84bd0dda0d74950890f0c5e23fc8ee906920620ae447a4047818a221c060807b122607e41c5801d08ca239c08f84630a6e149448c86270de2359c487818f0972011c81383591149011e1c384150776114c0408175008d01ee1c5801d08c614dc292807b101a189a062c0c1003a0e2c09d84648183007406080c5122603f426d807b1b9103f600e8d52818b00746a9801d018a06bc26d8dc8818b007425685370a4a14cc296838b00f6247c23184650c16188c036892d11aa19b40ea834d06c2071c32c8901049e064419a8775102a1f2c48f892d0cda0e248478696818300741c584f708c6031424581ab1aa6188c2568877065612dc376866d0c1614dc29285330a5a01b40ea885d069a0d8434c87230182218a062c01d0716118c30585370a4a14cc2968867091e24646a98623095a246c48784b70dda19b403688cd03aa0d341b08699114a23fc060c815049e44a200ec01d0182264c229401d818203f4062801d091621c403682ab10b9007626880c1124e134443780fd018a007405184b50a6e1494299852d042e07d426e84c7125a0cac32c86eb0b3e1de2060c4d101fa03140608579035606be437848d125506ae244848b10e9068e484877d10c903062bc81a301fa03140d7806d0182122415488da8183134407e80c509d6007425a81ab125623541f5862b018205d448484dd09be131c2e0892d1116247c374866d03ee1dfc3a741af89a203f4062884b091221420d1c387087a20e207ec0fd0352352c6aa84d9034503f61c58d4b1aaa007429b80270a4a137431392f108d1031603688cd018a1b9c15388a4818b06bc00e8023002e02f41a6806d119a03f448280c5035e221c0e6891303f2139c00e84b50a6e1494299852d070e0fac1dd808110ce123c2638919121e3eb40c788e70eee23d20e6c895003906be00e81c9039a405c02a87010cca0dda02ac5370a4a0724270829a808f211c20c8904803b40d4023801d00aa1224245857910ea22e495882af10a1015600e84d1008e12d429b85250a6614b41c3838908620fd41dd85790b3a16cc495892d0cb21234374886f09be131c040888b123e29ac425401d80aa00720d5c36f035d0076268804709d6007415b84b5070e0e244938489091624bc43884dd09be131c8188931111a248447c86ed03f2063c336836d029207841fa83bb0b3a020442781e5035636d20f2c66d03f2122c244846f20b601b41a68475045d07860fc841508661094855884f121641cc3eb405589a2015403682ab11a90156023801d056e1224245805503c20ab4036885d1326236a0f0c6f30916))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9be0428bfe84b302145814257810a3112127c085179d08ee0428bb8846f02145c2422f810a2cca112c0851891088e0428c2c8437021461e4217810a3132104c0851831079e0428c4083cb005c1468015206d014e274805283c30c6487141d583f2409a037c1ff00dd07363768826837f0c5c2b041bb863a176a0dbc5c9105506be2ca876681b3083c06c41ab86ba29120d2c1f5190d068e1af8da4831718fc7dd41758a8616820abc08517dd049e00a82ab2162005415188b0808f499c00ac0150416083493e8157024e005402382af1161055e15a8127802a20d402382b110990486521838c808f082c106904c804f336c1358db8803b099c13d8cf2802b224c09080151186049c00e88c7117e0cbc0ab4015824e216c0238027003a231c29c820f0412149c105820d151a232c0ba83110652236445f862b091a005446e86270cde1ba42bf88090fe61a5c449821325a90056449812710b6083c1058a8d119605d419488d9091a22fc1888147008e007446380250412083400a82131fb221f40a081231a6e09ac7e84175841e082c6338308824f083c10581271942230a093c993008e009c00e88c70a72083c104820d11b2049c45f82b9062e3a5c7448e5f1b963f9c74a82731125055e15c8156824f23640238027003a231c18888bf1126084c3604027804e011e00e88c7117e0d3c1a8804711b9009e45f802711ba183c09388d882af083c10483130426372a093c89302430ac42bc88d6804f009c023cfd910f9009e45f812110b6009c46e81a90c16083c0128209041a00540918141008e049c449826d086a16cc15888d6824f0834107860b0412011c13388928243009c46e86fb06f6048445f801d118e0c9c46182b9024e084c4494127841e08241058d391b4605f41208c8a8243055c46c88bf0c22183400e88c7105a083c104820b041a047c09082ed024e0b7417281971b46372c1938893044a230a0abc20f041222fc0ab82ed05ba048c1728dcb065a216a0abc60b004e237445f801d118e06340d4820f004a08241068015101a234c0fc889302ea055c0a081b704d6011a0bac02711ba2034469889303f222fc00e88c7031a083c104820b041a0cb43e79169118618a431c82b9119605241898e5f05f6372c3b88271131d055e39e87750e821dbc45f801d118e06340d48025002a216c0a0817506220ca4461814505720ccc17d40278352009400a802702ae216c0a0801d118e083c104820b02ea0ca446188bf0572048c69c82391a9905d6107820b0ba6230c45f83150572048c6b241579326009e46c860f117d0076107820d004e21f429c8527117e00748128343068a23740f481eb0da20d741bb81570346062c3138175065a048c42d418b841e08243fa8dfa82eb083c1068027003a40941a181e903d60d143688377034623740ab887d117e0d7401188cf097605d40c588d2834723740ab887d117e0d7429c82090a4e082c00a92a502fa0f643138e4b1bf608f465f418b89a2360a0abc87d117e0d7410780250412005430788d9065a216c0a08123107a34f200ec8bf041e0834013887d0046233c0c78025041200541a6836311ba224c25d801d10b6050488c81230e7a1d0c3e2881d20ee11040ab860b008e062c46986ed04da445a0c5c4d108cd055e01188cf0cda083c106802710fa12ec0ba8ff311a610ec46b401d917e007462e88d2803b0d8c46e834d041e0834013887d0046233c00e860b0c1e236419681a3031500761b188dd0dda083c106802710fa07e401188cf0cda12ec449834d031e055c00e81750756236408f80a5065a20ec0408186803b008c46784b903f214e429386490de2122446581a5069a0d8c46e86272542047c00e41a5917e008c4678539041e0824293820d204a2374313835d1d3a37ec16c92a083471dcc3a2820f0416083438084270ba619a41a288c30c5218e41a688cb117e26440a491148317008c467866d0dda12e40fc87e3103e1f3428186990faa182c0c588d91ff622fa0c5c3bd082a008c46784e9041e082c1068701084e174c334834b118618a436f81e906da1b3c7a983ff1191008e0d28022803b11a423684410896137c26e88cf10fa2374336818f09421f343e28745102a068c45f86ed03f2083c104835d1ff6062c88c81bb247e007434c88d9120e216c16e832d1b95068e37688bf06ba48fc1728698833f123c203419183f212f4145417385820d2a056c6f10159050e01d85470e5903f600b8a7e81d30d2436e9136818b2a243dd8a8080db00ec7f283948047083c10686830695007625e869a802f00740df82b1004603f400b8649003a01b4062814311f2213c07482f710e624544388927029207f40b987310ed60aec87a40c5803a0abc0df406d80d60312011c017065203f400e80230a6606fc81a8de300da098c7c241438af2005a07ec01d0f3103a66aa8016818b007444440c18dda140202ac4ed0181005e00b843108a5005e2298055002d01ee37d837a80ab0e242d98d4e802f007400b81be808f34dc6ac82db1ac5009e1b08366802f01b400b82a311bd005e07e807b0a6e1494313801d004e14cc2968017071601540a0846b008e226442c86c310f6086c0fa81230cb2194c26288a8808f14dc29286270716005c03d802700aa050423580fd003a0314188814309a2011c49588ef148a) (ReplayFast.packedGroup 6 0x145c221463196122bcc583862b88e21c5a311c5590406117c2a884b50dba1b5c5cf8c05180e015c2af8471074a1e543c889cb179211ec35d84d302fa36a457d45c18ab214e41018665096a1b7436b85c10aca3f242e980192426308c90f86ba8b8330845d0823d15fe169e0be86188ab314e4101845f0cca153c2a886230c560ee431884310c6615645d0823d15fd15662ac85a708e218822acc5590b822e7a2acd1ad0f061e3c2bd87170ab24604579463396e22e545c08b7d163a2e245c6839108e21faa318c5390c56179410186d70c621abc1bc46318406199488f852b1f5518be2c886af0b6d18ae31184b509e213d424383bb002200648ff4623896a13c427a856507663f2400c84868c432e9c11e8b068c3313bc27983068a7307c421980f50866080c25a853907e2484c29486e30dae179c7d545398866080c33286d70a723f9c1bc45398cca07c40f786e10bfa0c3c848832e840712d40f88f97040610cc07a80f7016201dc231852f0a7210d22c2c4b50a5e17a46318c070b0a2e3201ad18718262ca401a8a968c230b6c1748bc48407080c37181f105422aea1c1c2af054625e2101c579040617947cb8383072e12d40f786e108c60eec8e5817d221d176e27784f5155d14de27784f109ea265c56d44cd89e213cc29a8f890a6e2d821c1c55107062e0411c8ba08707154425a84f109ea15941db83b31f92006423684630a5e121c8e585e9070613345be91f50b8308f457d44cd8aca3f2400c800f07660edc2a884cd16e216f61208af0899b13342d3cba9047a2c22266c4cd15ea08f490c44cd83e213bc27982db0b0a192407b80bd02760c1a1c1cbaf0bb62e62101c4b50706080c2668c2a84070e0c10184b5099a2fe2101c383096a080c3478c27099b0ecc30c85d28407080c2a491ab0f121f9c1c185bd096a133423184b523962f2c5a783b30ba6471c30883f8899b152416d91848707080c1c185a7070212d4231852f0882472c2f485c10abe2eb45cf8b9b007a0b6c26645c18a9208042e091ab181e2f2416d86170ff214742c085830c1b2ff48f08bb48b83152410087830f1214743f3861705b616e42c085830b7647845d845a78aa2080c1c08201096a2ebc6358c130abe26f48d587830a5e17a42d343838b7a17041c18b6e8bb708f458b45c18b7a1a3c5b583838aa2080c1c08201096a14bc2f48383137a1a3c5d78c130abe46ac3c185a78a3a16042c18bc2870712d4101852f0bd2118c22084ef09e62eb46358c0f18be16e401e82db1f4e08f44e2817d1621080e2de855117322dc45ca8b490a82169c10185c10c1a2e0c2ed83830e8e1e2c1c68b7c8ba712d42e9460d97322e5434785a70a8212d48f08b730c1a2e041d9861987f214bc308c531242518362e082030702157c136875a8bdf17ac2f685a18b422e222edc4b50abe2e042e9c3b307e117062c08583170647845b945bd823e3e5a2ddc4f309e22f347c48c308b7313cc2788bd91f12315a2d3c5e90bd6471c5c445a1a3962dd22a8c0490aa212d427984f11e8e004c22c459f979a2f441fe8bca8b0f47841f38b4d04e62daa2c2c03d1f4d15fe5e984711795158e347869317e515865c1849b1711151662d82db17a514f622f8c3309363142177cb8d180e2f5462882ef186514ee5ea82d9171914de62d82ed171114d629a8b6f16920b6c5a74535a46e2f6c16c8b988a670ee4600452f88da471c231452d8bd617b4292cc0523962f2228dc0cd08564362284c367089114062d685b1062d13f60088019013a294c04144f7807e4342271c7050bfd1386436910689b313642bc84db89b6274c24489ce89b7122c3e444d9958227442bc875289a7043c5f244d18202111a266c5470d1e1c4c7e9447b8a9e11ea264c6f7160913161768d64897702f41fc4023913a008c45344b9899e066c81644b38a9a16da031c06700c512be2bb8573062d12b6219838a86b30d640e844ab89be0fa40e844a38142166c13144a19bf60b746e640d581aa00a224fc34b03e60a4c8324479831e07e425144778cda0e941d0855b07fa1f943e3909488eb09cc2a287871f0e169c3438c2288e745ac1f2862e88cf11542fe811c802f005c6304453802e1882224c01721f110d600b865a884f005c33d4413802e158a0b6c01702d9101e00b8a7687ff005c54543e9802e42ea1ecc0170c6904ce00b8132878f005c53243ab802e20121cdc01713050e2e00b8a108713005c92b4387802e45921bec0170df10dde00b912286eb005c899436f802e3e8a1b3c0171fed0d9600b8ac886b3005c86a4357802e20621a2c01720750d0e00b8ff8866b005c4014333802e3f2a195c0170ce5054e00b8152863f005c7a14029802e00a218bc0170a790c5618a826719f10c566df826b19c10b061608f368613005c92e8a072241049662f8c43180e30cc13e85d902490c1e03a8213138a23ba17bc4f123f22e345c18b8717120ff43dc42f399960bb468042eb94f233aa173c01700fa2d9c07a42df852a26b216ac2e50fce1cac7f442c184f609f469942878a72149c29a852f050d0ae615c87628577150c38842b98f62108a156c4af090d07360fc81cc83771bc40dd42a78a86127a14dc34d05a90a6633b84cc851f0bcc0d7418b8a72062a0b9c19d02e50a162a3926c84eb1c143854271812a2a62042c08516b9)) (q (ReplayFast.packedGroup 6 0xa345de83db0fee30ca097c2f1025e00e410e830b0a6a2d241db82d316b22d2c02b855f16aa00f496491548617078c01c8349043a013c01a81db039601040be8141240603ec5ed8b7517a62f242f5854924690bc60f18349043a013c01a81db05e2072c020817d24062f541db857e85e304bc5b18039099a11c41db8b58825f00e409742a58072318c1768b8c825f047c0f18468807308741a4803503b61ac423d860b009e0a941a4834d00720bc43b4881b061600d40ed86b108c207c40f784ef09e22dd45ea84c3043e47340c08af501e205940708945127a24fc33686ed0d3100e61858349006a076c358821d08f614dc01a81db06921ac4185803908c2087422d804f0cca153c1db847b0c4e2f2c5e98bd5025e48ac2f484710a964692185c349006a076c3588461043a013c23d8b4e85a701748df425395e2245c3c487c10f1a1c743c187b50f1e00c40af824103d72b842f5803509ca47e429c8051092a111c1d0849300e619340818105018610640ff90130a05078e01a81db0882116c22e84cc8257472c5ed404f809e0d341a4404f809e0b6416e82b7054a07c40f781eb0dc2078c1858be916ee155c31b812b173a094c412412b854a00d40ed845b17c60b4c0958bde85a7155c0ba8253801e3d1a0f1c04f1eb20b6408f82b7006a076c29a845b0a762e245be8253163a0b4c1db8b8124621e443c481e285a72c74332811f03e207bc27784f315e206040b280f101c224fc49d84891285094e01a81db16fa00ec22d8b890bea199408f82b703de1b841f78b950a860e543c187b509a248c429c8b8104420edc1878181065d013e15b803503b60b4c0278f590a6a2d2422d8b6316c22d5425d803d0a960adc1db82530935013e152854508ea00d40ed84610a8a15840e5845d00922e245c6852f163a013c5be8547006e038c0ba82531701038e00790ee809f012458e803503b611745c4815f02fa2bc40158b7d122e1e0c3c687b50e3a48c48fc8b81009e0ecc03980e3170d14be024852f172a15042b1817d16fa2bc401a81db08ba2e2448b87830f6a48c42bec5bd23f1158e01a81db039611745c492f100362df40ba8b81152248c22b0c0491731151601a81db08c2117415b82db0ac21512129c2532461158601a81db08c2304c2a58c6323561e0c3da9231047247ca297c03507de076a169cb510a5e0b4c0248b788a5f14bc5a842a58dae0a9229ccb8908e247e2297c03508c2076a261d1cd1649121e16e904088eb01245bb44679ebe2df222cc24715ed0bbe5c4919b169105d627984f502e900d601a821d8dae0dea108c4310af505d62b283b0825711c4315899b139503a67c48c1c806b05d410884f309ea03a481c820b0dc607c401a85670a9e199480e84310776017447891b3025609d400b829f0bf6478430c82ee825703a401a856709e613d481c854f0cca407421883bb200e0bd402e91b30bae05d410584b503de07ac278815f02fa020422c873901f6007c23386870b66121c18b83f1224215f48f081a9025604bc2a5838d00da2dac23a8b4c825f2f2416c8b548257130c095812f043a1ca4607851324350876095812f0e4e46a45e4403583e20874846803485ef01040a0403581d212d42368463022214bc27984f52072148c29c901d0bd2087417b81750c92093401a4559801e08d210ec2f701d213cc27a9039096a11b4297852302ea084436e86d709de156409d81c701721ae480d89c3077610c41f6901d043a19245598aad091616122acc0e909e613d481c84b508da14bc291846302224bc40be83bb08620cb480e42f782ea12d423191cb05ee091c29e42d38c222fd41698bda85ef12d423180e908da14bc29581110dc607c40be901b07720bda2a8d25d005114f658b82db15e90bde17388f0843b12d42b1869482eb05d42a88b7c82eb05d417b80e9096a11b42978523043a2e642a3838d0f121f9c29885e9203a192430992090d0e16dc5ca42f781d212d40ba846d0a5e0bdc08884f309ea40e429cc52b0a7210c41dd453982fa010480d88f1249205020bac2f701d2082c2b3855108be17ec2a7866516920c5c313901d0f0215f42d686870bae1e1c5ca8f8702e90bde27984f501d240e411084b508c611942b385510a9e199480e843105ee0eec8f0817d2036420c478453785b2091c57a44c396aa161c8c344bb848e2bb224dcb5905b22f2a101c23d174104be01d91d9025d03a637081ef096a03a423291cb061e080c332854f0e720d2435784f3096a13c422c801f002607bc197818101023f641dc84ba86931b5c1bc40e9840619942a886dd03d6117c29c8559008a03a41f383ed093614dc603853d05de46b48ee847b0f121a1c35787d309860d240d48f568a6f1544101866508be14e4074855907ce0fb424d85370b4e0eea29bc2030cca15947e4801921be04ec30c449b89de13c45c68561170e14dc27c918b132a27640be80e715e103a62ac80450a72080c22f86650aa212d436e86d701d22dc45ca8b7d17122e342a1838d0f061e3c3158b810aca3f242e980192426308c35d81c7017903a629c855901d2170424d862281d301141018665096a07c40f781eb0dc205f404183b9065e006c1f8830f25e247848ee84d301d1126e8d687830f6a1e3c1cb85590406117c1dd83e10c62014411e8ba717522e8c238849b074a) (ReplayFast.packedGroup 6 0x11041fe852517fa03fc1f18055181e2ca47b4846680bf00bc00484ef09ea2a8202bc02f001213bc27a8aa1001a14cc006805717f2017c0ba4057805e00d40ed83fd17fa47841f18bb5181e13cc27780090066304c29682050a82160c4e283810c2a1fe43ff851d0f860e64248402f8066304c296800d001200d40ed80570c9215e41db83b9005e2fe460084fb020a04bc20b83fd17fa47841f18055176a303c59482770a82160c045412f801213cc27a89bf09162a7a082c00d001213bc27a8081020a176c5c5897a80af003400483b7077200bc5fc8c0109f6015c040810503c6042600484f309ea2a7a082c033182614b45738009006a076c27984e509e2105c20c83fd17fa47841f18055176a303c594820504ee15042c185a30fd21fc43f78f4f0f1e147438f87e70a1a15741ce83990152185c0c684771319015e600803503b61b8c36b84ef09e6015c20b83fd0ba2435c5fe405789e613d426d4033980e00cc594805517fa00d40ed845b180a003400484f309ea0edc5fc8471153e0ff42994033806a076c22d8c05001a00242798461180e2d540198105076e19945fc8bdd08e2015a082c033180e00248e188ee80af059c4e04033806a076c22d8c0508c22d540808033020a0e14006800903de057c0c1812d043e1c9c5be87b504021c240268c07006a076c22d8c05001a0edc5fc923100ae08c2082c089010e1832006c105048a0032082cf59006a076c0828b4908c23d645788b8d001a00245cc85ef0c9e07aa082cf5915e22e3401a81db023e041422d91cb054a2e62082cf5915e200345c6816b16fa00b408f800917120bbc080904b04861c9c28985392465040e00486c50f1a1d5c13d871480ab00d41f281da809f00f41fe83950f1a1e143ab87ad0e2a28341578422801b00345848f59048e2e32006c12f04063d645788009006a076c129860b0a922bec01e9155230e1e0c3c487b50fce1f04006845d160e17ac4fa804f0c960d2432486e9006a076c22e8b07023e3d6457881ef09de13cc183905900aa11c41854055806a076c56f800909e6139427a84470886124c54f8a0102060414336810903f20d7c0ea80551552106453389c912f90d2600484ef09e64712006cf5915e2182c57d803d22aa1e243f387831e3a1e3456f8aed08d2110400685ed0252013c029918a84a72c5c3328348840704bc101825306933d64004803503b607bc27784f309e223bc4e28181023e117482c84611732316c609849b230e0e5c23883bb154a2a9c5008279082a1bc40c78c8084a70024097820309de23bc27989c503de0604123803503b6117408f8f59043a094c5be42f1877615942bd42a596ea2d245be8165025108f6291857a843b00d40ed8b8908ba2d22101c6490cca091c7ac8009173217bc0f5c9f916f9078e24488ee825f3d6422c8b768253151c24340c38b5a179a027c00915f63e9c58b40099eb2002201cd1cb176100be1bf838117f1003627984f115ea3e2458340098012078c01c8468801300240178349006a076c0e580e3001a05d45c0400d825e00241a4802f006a076c0e580e308f600241a4802f006a076c0e580e3043a013c0ba8bcb237e080a004c02f025e078c01c8349043a013c01a81db018600245e984cd0396038c8df8620801304bc152802f018600340f18009069200d40ed81eb039604a20f5c00d054a18ac0f1812f005e030c004821d009e07ac0718231979246fc5cf41eb801a0a940f1812f005e030c00481298072304c1768b54801300e4234862b06920874027803503b6047c0e580e30252002457a91bf0c610026238803d22aa1e0c3da85eb088e00241d0810508861e243e087e70f1a1c74315854b06920d3410e804f03d605a411891bf15ca08f43248618847b0e942ae855b006a139411e4231874a15742ad803509ca2b8c118823d8922184c33686ed0e9611dc8784231806a076c27784f30c1e17ca0f5c47109de13cc4ea89a300e6125420c864d190104a601c821d009e2f6c8df8bae801b030c017812f0f1e1e0c00691ad03d500363ca87c10f221e5c38e872f054a11c40618201070200bc0978039006a13bc27984f50a6a08c45b78b1702020594016812900a20034223844513aa273c0398495077e17c420c86f108f108c63ca879108e20d2410e86e303e20bb42f58aed088e03ec11e8b4b05fe0b249108ffe83d70d2410e804f006a076c0e580e315f62f248df823d173d030e5be82a5025e2bc40f18b8908e2013c5ba8039173217bc0178349043a00d40ed89170f061e3c3da862b09a22dc45a491bf0396038a017c2a5025e078c01c815f05e200bc0618b9917122df4578854700620e543c1878d0f121e3c3da871d0f8218ac0f540c38186091c57d40c38a9600f40f78181072a1e0c3c78349043a1b8c0f882470c620bfc8848f3b066e14ac14f8230805f04bc178839702be0a940f18039009e13945ed8b7515ca2f4c29e8bc90afe17ac0178051122e1e0c3c687890f1e1ed438e87c1074a0e84223844300e61254249855b0aba030c081810503fe106432687a9093a3f0a178c12f08ea0bc224dcb17047a47ca23dc17515fd11d6123830b8472485a178c12f0af90a960978b8d054a2d8c6038b09005e013c5ea8349043a13c427a91550f063d3c11e821317520bfc8df91091e763ffc00c83370a62))) (q (q (ReplayFast.packedGroup 6 0x478402b8f4f14722dca029c04f001a014c027800d007200241db802f006600dc01a81db07c6017c5c08b8d043a2e0c1c7847101120ff43c1878f1ea20e7c28a83c480a73d7c5ca404f805e040c004c053001a0edc01a81db00aa01bc027845d005e00f401f80090dc645543c18f1d010e307411c8ba10416017483d805705ea12c40458bca810f01bc017803d22aa1e0c78e878f006a076c02a804f08ba021c61880a5174618ac61940a5806a076c22e80551862003401f80090dc6082c02e907b00ae0bd42588bcd0117043c2a8408780de00bc01e91550f061e3c0049187006a076c0199201010e0fbc13e8bac810f00cc017806f007a45541fe87850f5a0154027800d0dc607c402b829f001a00d40ed81c9007e00cc01780091eae036c5068422809f00bc2a58039006600340048b5b076e013c5ac406f807200bc03785430a8e021c5a4900f16d5021e043900f240d021e01a81db07de2e52037c00d076e015401f8039006600bc00486e300de41ec02b82f51f722e045c18b49043a0e341fe87831e3a3d442588a1d16ea2dcc0878095080d01be00683b7010e01bc02f8b80810f017c5b8406f80aa017c019802f17060e347cc920080a700340298f5f1639014e019802f001a002401a81db0a96014c5a183e316620edc0278b2c80a700bc0198415001216748c38273020a2c8201cc02f001200d40ed803923c20f8c02a8053230e2f049138b4280a7017c0178053007600e41c787831e9e015401a81db07c64784220800d076e2dcc3198b95163a3e341468056807300e400683b700de30ec615808718c501be0178053001a0edc01d8009071e1e0c3c6878f0f6a1cbc0378c33182e4684315923117c22e8c1698bcc80df0024017803b00a604041c7878d0e5e04b40af800d076e01bc8d0808717be199410f86191701021e017805300760e3c3c187b51ea21e3c019847107fa0424268406f805e014c01d838f0f063c743c7854f001a0edc0198415001207c461092011752082c83d856700ae0bd42588bd50bfa087c00b81251719014e01c800d076e00bc01d8033001200d40ed80530a863f4c3c1878f1ea2022c043845b183a30c41fe92010b0204241e28ba701d2002c83d8bd305fe01bc1c98be2810f022c017803b00a63f4c3c180391876316c043812a811700bc01d803300a63f4c3c6872100720ef402a808b17862ecc5a3408b80aa4784017803b0066014c7e9878d0e4200d40ed845b17762ecc59c4053807200d40ed808b014a014c22d83e318ad022e01c802f0116316c8e58bdb010e1e0c3c0408781fe00cc01c800d076e30ac1fe80090f1e3c747a8920102122ebc04382bc811700341db8033006a076c22d8c1d07fa022c3c1878f1ea2042405380e917a5042628c8517025d03a607f800d076e307401980090f1e3c7490082bd174e021e17a907a80a700d40ed80a508b630c201cd1d5010e00bc2a3803b072a1e143d6878d0eae1e0c7a8878f001a0edc0198415001200d40ed80a700a616e45e583e30a9a16ec074859f240200e45cd820d0b22159c18b85e913ae192480e805f0bae2dd421182af0e29014e017854700760e543c487e70f1a1cbc3c18f1d001a01ac00484ef09e613c42f6812901fe050c91c871b057e275c30b836d04a207d437480531042462c0e68ad2814f1e3c00683b7006600d40ed84f309e20adc7c485b9183a0f8c2dd9201174e01748df8be3048a3d7c5c44087805e151c01d83950f063d4400683b709e613c40438109014e08142c1817501d201547e040e98066105427984f10b7628742cf83fd01d105d6017854700760e543c487e70f063c743c6837f001217b409480ff2472275c30b851d06da1ba411380532316204a053c087005e151c01d83950f121f9c3c6872f0f063c740048035014e17b409480ff0e360afc30b81f50ef504be1e280070745029e084802f0a8e00ec1ca859d0f1a1d5c0178009014e09f438a40a78066105405391e107ea3ee42d04109805e151c01d83950f121f9c3c6872f0f061ed4006806b001204042f58f7113ea412c16a84d113ae07d43468820810f00bc2a3803b072a1e343ab91bd010e028c2ce8033082a029c082d1e107e9029e0068f5f16e500e601c8bba810f00bc2a3803b072a1e1c7c3878d0e42021c7c88277056a029a052c03503b631ac1f18c3a81171e04017406f806a076c631845b18a1017e7af800c806700cc00683b9188500ce00683b900be00cc2388c3f00be00cc0178009006a076c22d845d2396313c5e88b5f0bda04a424689d680bf00341db8c1b07720032019c1090066003437181f1077230bc02f91e1053e015a02fc02f021200cc01a81db185e2e941f180550e2e312c59a878f0f060e4202bc05d214500ce2018033001a01ac004803503b613bc27988ef154e1bc44e2808112fa137c0378a01014a287a019c403001a0024279803300ae02044be82b50af22aa202bc02f001a002401a81db0dae13bc27984e50dc22a9c4e084df09ba07f45008aad031e42ac3f1865115360ca433485790c162aa47af83b90346461c5c34033801213cc2788aa4805f301c006805700f200bc0ba8bf8805f017c006805702be00bc0198c130a5a002404584970f7e1fec30a853f0a92421a045c15f0066304c0068009006a076c3278bdd02fa0ee42348b551802) (ReplayFast.packedGroup 6 0x28692e805d024e063c0f483a2811348043c987af055e0ac421140178a9a009c01f8211024e159c0f1805d20f60c2401580cb186e422c00b85b701620f140c5402b80ba020c1b98fd7064e29c411a4027805610cc013402b804e3f6c1084027803a00ac13f802724ea17941dc80a118d9009e00e802b04fe337400e802b04fe49d42a680270b220844093808918da00c405085c90bc615c418b85e90212042c0748ceb19c6335c2a3810705ae097c3c187891e3a1f9c5c883550c2d028600e802b04fe02841208cd28143007493a854d004e16442db8211052a159c0f1832a8113007493a854d004e16441088127011217242f1857100de07cc18b90070526017413280e90c7e00440e0902f0105022600e802b04fe339467092750a9a009c2c885b720da0ac400e92750a9a009c2c885b7005609fc82284f909ba339a015c01d24ea009c2c8821100560224037c54d024e17247b085e300de2a4a044c01d24ea15341998026805700740138211052a49d42c8854d0ace00ac2f2839c805700741028c8f07aa00746f88211226200746f680510702336c01580e124ea009c2c8854d024e159c18b8211052a0ac41258ddd04f203a40858dcd1be6028410381071bde0db404484230f5e1c3a1eac01d1be2336c1028c8f0056038493a802704220a541498deb1bea0f541fd8f5308060f8c6fb440389f210842fc838e87ab007493a80270b2215340938567062e084414a830b073b078c19585b68617178c08583d484f3153433385e3203908161dc83b720f6007493a80270b2215340938567062e084414a801d19b637c40728211226237b401392751bea441c050836d05620812050c0a102723ff41f186b6840b26244c3847103aa37ca00ec27904fa0074102842c85730eac1a3420584220ae413e827904ce007473b827b1a3e3bb465e854b052a032c04a803f00ba101c052808b1b0a3bf412282051d850ae613e827904ce007473b827b1a3e0844216812705260a5465e818f807e0174032c18f0105017e04a805f00ca029200ec211024e00742c8839d0b920ae4562854d0bc60c2c7b0806f83d201bc2b88316861717942f1854d012a2b142e48591024e159c0f98365062e00e4037863f219a06642ac80bc861302545628127007e0174014819d068e044c0a142b984f609e41858211073a172400e859104f609e4093854d0bc6159c18b810901d23ccc2e4827b04f2178c2a68591024e159c18b810b1a3603a46828107021234842f28d190bae0abc1238c7320f607cc1db82f51ffa0c2415c9238877f049c1df42e7812a2b1414a80cb024e00fc173819d0286054c0898759200629c21e2c0210cca173a1dfcbc7054216d401083670c36173a1d2c3d9009d0e7600e85910a9a3f5c2db432b9fc6014c800401d84ce09e400e8211073a17248419057209a49740f4806106560e8e093912103920df45b4439d84f200741338e6d07da06f41338279003a0f9c73891ad0f061e3c195826704f20edc73792011c6e41ec2b384a91fc50e6602c802107274bb42b584530b9d08468588210870b09046d84335991e09046d3421184220dcc1bc8667066a49d41c9826905020e146e3439384220cd493a837306f2199c6fc826d1b720e162429214866b0cd41b9437f9fae18721b7ca8f091e26ea1b6cdef07fa37b2013c02704d209fc66a435982f6024a1a4cdeb04d236ea183c099038108461b9830704fa099c13c834907da39dc97392150a5214842cc805304210d261b98307069244bc97392150a5214842cc80530fc215ea1a4c37304fa099c13c8e7721620cd67eb837914e2199c7f1430784f609f413c801d1a3e44b42c8854d013a098418383339fae47c2183c54d024e15c438285dd060d0cae1238ca8861708e467643099a2e34541fe8d18860f01bc18b42ef86561ad2176c42704e50b96023831f03050b8689f8ce685ab1a8c07f42d18da61b7c2f342cd85c20b9471142bf816200a2061c5c301850af66f182391c8d0a966ef82391c8908fe11f82451b5509de07482cc84e7165c1ed4253a4f64942128c70501fd090e63882ed05b23ae2118c23105c20b446b542319aea0b6474742279c3e06c4670421f819600320c9c193094234f210ec41303bd08360328061001908166fc820505b20b4c74d420580760e543c18f1d20f60bd417f84b11d35080e16e9272840319e41b186b883e7159c83d85e306ca0c5c31f802e83e3035c21441ef860a0c0c09681eb813a00320e7c19906c2073a0f1c54d066a29a20edc1db03c605ac0b28d3a83c732340b38c7883b7276c64940098012127a0eac00909c5018e0048062839b002486841c9801213da0e0c00909f9068e0048358831f0024184417580124a920a1c00918d104ce0048c7c825f00242c6412d8012302a095c009094904a6004924e824b0024099411580122a52049c0090125042e00485fe821300242fb41058012298a081c00915b90406004925281ff002493040e980121802053c009226d0296004836e8117002408a40878012434a037c0092165016e004805a80bf00240e0405580124012029c0091f89013e0048332807300247ba403580123e72019c009021500be00486e4801b07cc004c03503b600340178033007200240518037076e013c029859d00be2d245c0845d054e3f4c5c186330f06)) (q (ReplayFast.packedGroup 6 0x153c084862683b70424085846880df11b4231811125e100b60ed827d005a01ba12fc0c706e900d6017803504bd09ee8968089018e0032135c2e104fa09ec6984261825e16da0efc59904c1065e05881de81772ac405d82eb04d6065a133c2e71cd2099c6f342e784fa273216ed2fd0265072601f92fd03910b5e15180148587048c462426984d2099c13d8cf484c30cfc13042bb879e3d4a0cfc1fd033d0ae626e83f8852b12e434242838db20cec187427f8c0e09f496241bd8d4a06f2136c5c9051a00542d586f70b5e1a8c030c18f005d015600b825b0df61a8c14e829f00c2015212dca71177e180a101c2b120890716040824d1326436c03f8021003a0a3400a801706c60cdc12d833d02e2101c18f860f06ee0474160818308b60dc439c851f0405054e30782c082370abc1588940801300841db8017019601f41508f5f04fe07bc1bd86d10df600241b481c5023609b2004c22d051a005419b825b067a054c00441c18b9a0a5c0e08264803b006400e41c5851a005404a81c5248e072402d85290b2a032c05a82a0850337a46e582dd1a7509fe0f78ff4816b02d401342798df615a2136cc531a5d08d61468015005e0a840c7856d046907862e4828d002a1bf41ec802e80ab015411a4191832207843ed42699f9e36ea073c11d0051039607280e718da099c637425f8cfa0c5a00ec00f0039090e3648641062d0846638824305f238ba103c53104c90816304808b089a0572101c28d002a096c19f8029005e047422784550c8d07ce957908a83c70b1c1a58681062d00b60168c8302ce331a0dec6ad005d06ce1ba8368831f190c31f831683170a3400a825b067a0c7c006416b8b960b0a0b1c597005d050e3af8cc90506351a093c0b7005104365b6829c81c30eac0458608817b1354672826b1b8502ee133827b05e5029e07280e702190286017834b01d2191a044c33d013a47f2039c33d0019005e7ac801680df35ec65c81651dbd01962b6888280bf0e942db402d82d6058c6cd402b825e0c5a013c23507d2054c006401d8036101a00bd0b10056009c00b801d005a0a0419a402d870a325a013c02b002e007419a802707de0844015802d077e07a402f81d3042a0de41af86fb02e1017e1df802d257a049c1ff90de805b032c1df402b842200ac21980171f6100ae0158017004e007410883ed005a09a41408dc7192e3814149803100be351c1c783b30f1a38b4708871d02ca01441578072805b00ac01383ed002e00746478df91bd60ecc6fa8ded00a20abc108801d04da36e414980270576059402f8d3c8057005c015801d00de0a0464b8211004e09a46e3829300ca017c6a3802d1c42039c70280a105620222050ce2107f6103c1f28e31080638b2044cf5700be351c07381271312022470883fd1c323ff41f281991a3a0032044c06920720fa47168f4b02ca2502037c0650056009c00e8df904da36e47ab801d002e323c1088027005637e41368db9052602541258ddd0b4a0de40538701090a0992032c02b002e009c00e800f008a02ec03282811c42325c07382b1129e0d7c1a9899f1ac22612032cc8f1bd634f46fc85430ffa092c3c18ddd1e3a159c8df82351f56373417a82031bf500ae013802b00ca15342b381e3065647c2032c027042200ac92e81bd053e07a403280bd03ca0fbc85b40658422009c83e801d0692005c022806504d2322407380451a6e02ec1f78dc50366253c4a5841718ba2532032c3e7191e36e469e806507de37da032cdef0f021e0c3c48f510f8228741b6903908de37d40b284f9092500ae09380590042162c1c94017804e00741088127007e005c13482810056172492e84070036019482690291ec23d5c0f4843100de38846d883b71c22020c044837d1c320f940e9406f8b5a01ba032c5c924ba00fc203812700ca032c84180ef010210fc04583b7226203840508e210bce384470c86d307fa38b40ef84d88143172492e803f080e049c0a1815320f501962e4812700ca371c149818e80cb1724050402b8772009c01f8211024e00ac95e82050056019400b408987fa0222032c02704224af48908fd902e20d6c126402b802e0a04013803f003a0844093805d0056032c1db913100ca025417380291c42384404580e11c320ff41588fd715460d6c5684065842200ac00b828104d2009c00e81271b8e422c61b8398805701740138211024e01940154107859a3502015c017050209a4013803f003a00ac6e340178772005a032c293052a019200bc027007e007410881271be2005c6fc826d1b72025408385c90bce101c1db86d30e0603ec00d8deb2262077c2a181f32052448404181a902be0df40c541f39bea0edc04a803f0b92101c093829320f6063c0a9808121da13648ef836c820f009c00e80171bf209b46dc8095007e0844093810703e60816065807721fa0a84014819d0db60ae20f9c01d020e009c00b8df904da36e404a8deb0a86009c89081a9007e0074108837322b607a40f281c9010e03ec0af818b80da34f2083c027003a005c6fc826d1b7202546f885d9007e0844093805d052600a41db907b226237b46fa910702a643b404591df1be60db456140e1812a166c7fe847307b5019601f8064802f00746f880270422049c2a683b71bda0f9c6f7836d0112369c00b85c9014230dc84181f31589) (ReplayFast.packedGroup 6 0x47f454c833704a20c5c0ea8043010e05f408e802c810f005c0048047001e04ac9358089022a026454c82510bba15342c8812d08263ef40434043801e177400480470a9a164400b926b0256022408a8099153247f40f0808d0526010c197412b801e164400b80890bba17942a68009008e44b495581df0946006400f803904a23d4c0c784130762046c006815d02f60eea08dc00f0bc60dea043c5e5077501660f68182805b01fc0f2811480570754084846a8043003c2ee85e50012011c00b83e700b2103c01083bb039216b401640218ae217742f1854d24d600848268f3f06160c140154059802e002400783e70bba178c2f2857100b20dec08d8087243e05e4049411b876e00fc03c817b08160b72043c18122de07b40a68f5305f9016600480172526003c2ee85e303b615c40078009008e1402010c0890b2209c40318317046a1b247de400f802e021c0078009132612147ac811b080a01640108975008e04ac0a1808d001a026406983768287046c7ac8d2f010e0024007899321b617841bd864f0df64124160412b802e021c0078009132612147ac811b080a01640108975008e04ac193808d030200340e2809904c904ae1bd818703063cb403f814b029e070208dc087001e00244c98485004225d400b802da4ba487c0168327011a060401f907b25f60a72046c1ed0b4a0a82043c00f0e0a264c010908880e7183c1c14059813a4b0a016c2e5007e061a007c009008e005c007802d02a601cc08d8f59080a05c432f83291a5e021c63a81650286072c16f8297011a073402c8367025605ac1018fc682d700b400b817102a60ca40078f591a5e0024039811b010e31d40b28143080a011c32f81cb052e0b7c04681cd025601641b3816b1372080e1d98a36839b00648ad80e2839704b40088019003e07064128448810f0024039815302e2093419480170cbe003c0168f59080a046c83d808d010e07340a18011024604b410a8361038105ae007801702a63d64039816b02e234bc27c826b00120934194811b02ca050c0e580e3104a084c12092f482e3454c0a9cf59001e002469780730236436c247816b21423f1c40683b902e231d40b2814308c2054c126416b8012080a039c25d005b002455d85791eb20024007802d0bc22aec38280210bce01cc697843b07660cbc88382af105101ce00482af054624e2016c00f00122aec38280210bce0ee41258c74801f002400b8fb9005a01cc13a9293001e3a0c0b58329039209fc0b2811b040b415c82680d31049003e00b80090cbe1994023827100a601642e68367052e491c97d8329066e003c102828e84eb454c0164073805a00242bc8aba805b00847dc8009002e0724039925d243e00b408d827504fe3a0c0b2816a84eb121400490db0236005c923836106c608540b8824d112a31dc101402d802e00840168371211101ce00b802d06e200840049089157500b60108fb90012005c039925d243e0724016811b04bb10c413a40738012187c55d404384ba0cdc0c7830e8013005c004804300e609e413dc54d22a61c0432f812f0b6e1a8c07f805308664a7a13cc61d0d560ac2039c00900e609e40658a2a84f300240398f5f080a09e4021801703be454c38080ff00a6165493b929e84f3010c242800900e63d7c1dc84051fb6002495580f480e7002482a40438086002421e8fda808715e400492b1001201cc2a685e50086005c13c89a704f603e41db80f5018e49a402d843b017a49ac1979107050e0dd213cc57900124ac400480730bca1534021801708760b5c05e82e70a9a1a8c13c85ab00721914143818e85d7113c24042e780e6179400480f90a9a0b5c07a807d0ae2005c2d682a3002a07cc1b442d7801217944d3827b002d0ac616a861c801310cc004909105ae02040638a3304220ddc0048081030107ce18b82c7070d05ce37881f90a0d038612382411b5d00260b9910d0196002400b80b7016207cc332865f05621b6c02c8367086608440708028856304b484541f38196008419782a121160c1409641758d0219f42574173801205cc32f801703e60dc40ba82b107da0f9c351812f005e03fc2ea80cd21521032158c175001205cc33282d709ba03f453e41758172005c0ba836884c315341304175801205cc05c80b70cca0ac407683eb02ea11b2158c017001205cc32f80b1056202dc7d6866505ae15cc2bb8211005206740f184d31f0211a2158d2e7025905ce0f98485242a008428d8009065e005c1b882d7016e02e40588433073608440b9836905620b5616a8fe28563121426e82b107b60fc2158c2990cee099e07f8faa842301dc55a4173a14600a4141817283e715e405c8073032f17742f183ef0b6609f403740d99f520eea039c439008b1f842bc80208013005c935837b22a61b542428009008a032c0f982a124ba09942b38ab900e50116004808124d6454c242807b06f61b443698017242a10cc07b90cd01923d248518045038e0c341b480d9069500269359153090a01ec30e837b0daa3fd47dc8017032e032c0f982a124ba09942b3901d067a0cdc2a7800d041a1d6405280091efa314c108802d0562271a0cbd15324d601ec30e8485242a3ee41bd86d305ae3fd4133803f076e3a0c0cb8c5284cf454c935807b0c3a3ee4242921504cd0b86242924684cf099c125827e84fb)))) (q (q (q (ReplayFast.packedGroup 6 0x36c1db80bd00be0434004813919c2382c70e8dab006e0e3c3c1878d0f1e1c8431580a91c3606a411381111a8104e6004803d235a1e3411c872119de463c2518e388157017c2c790c5001202f40958047002602ac7638ddf0a9a050c17b8d75194e461c76c823102c6054c257896a815702ac095854d02d6431405e810d9bfe08e472640ab82562aec095854d02d6004c0088047218a0edc00480bd00be44c409c83e3093205c40868ce11c1635046d58e1d1c3e00dc11387810f061e343c4878f0e5e1c843e98717015613040059224821b08e40868e5282e301040cb8508821b33bc6a881b1021905ae83d83292039058e08385fd0461054e357900082873f642db413185ee068c1b940bd876e04ac05e81a1036d02f6022805f025604c48a9807b01ea12141eb9049018e02f41f18100826301148a9812b1f8e05c40088f5f076e0114035898b090a0c840a981010282011c004854d1fc60e2480e8075220e40545d58130817b11b41c5817280fb1bec05e404580be01f4380814301ea031c4d39269249a199432f857302c601141ed8053098e129c23141638b26058a0a1c07d065204ac0a1816b1575050e03e8011008e017c2bb857305da043e057805280fb0cbc087805f00fa269c934924d01ea031c7ed812b07ae121402b814307b612141eb84ad020206cc90191611fc5043e1db812b021e06de8988aba821f0edc197812b220e004c008805f021e01040aa41b3898e44720d7c4dd20d5068e0e181a2821f12140a0810f020241ac7d586fb0d3e03fa0d0c0cd01e9065e26582f6821f311c087419584e6496408141738222118a086cabb015e08540e7810c82e32abc5c5897b082e25fa02fc3f50256017c0b8870104f60de2088c11105ed017e09581710aee15cc1fa8173008e2aec057810d156e017a0b9c1711f5a41ea0b8c12b07ea0fcc26e861c82d733a4898415da0fa3ff435f4155815e101c55d415384aa407415e4143870e03d20a0c52b047904c609882ab056a25b44b9896909ae24e2098c99905520dba009c013201104b65f88a5a825710c400b40a581da0292094d17b0891045608a834281a71814069412783f23dba08ec6fb0401046e28081178046011a08ad10d008d041637786cc808b008c94f402188562baa00ec58b0209005e01183b70ae215e402285dd0bc6431400880470a02030c7e3810901d2045c00e826300ae005c0048114802f002400b8021230e08e472082db1cb1045e01180470ae2011428085dd0bc604240ea8b96803b0074041804103b500460088fbe822b28dc03a40179cf23c447278f0b002e3c4a087c1010a6221fa010cdc300423872083c03922e904061fa83db098e0fe2079c1f50585039608b800c803f007c0d0920e81b3090c0174023804649aa021c0ef0eda3232011c0e50046159c2d28439219a010a039c5e30b5a14040c780e9061d008e01180e5205201cc21e92b1212215d42b890cd146604c416890b10fc206bc2e180b7017203cc1b481810202120c06c410188be177a079c1f3041e0d2a011d02901ca179407c912f014603dc2a6859d0af2002421d857121620d342d980b70b5a02e41b4833103e6008c45d88b7115605cc43c40ef8472091c1228c9c81cb020403940d386760b2a049c23f05490226106823280e715d4039843d0992022431281b6811315d40448073087a034c07c8a33099217142e186df061e083c1088093062e0b1409340d3815e034c07784c900e5034e0398089087a01f44d38fdb01ea039436f85c30b8a27ec187820f070e0b1406940e5887a1322069c575062d01ce03980af801202ba039c57900e610e407c80d30fc103860708ca304723252039c4390fc201cc02b80cb2106159c10580890a9a178c61b818f006a2b14846407388721f842bc807301a702e40cb4073811215e42f1800908760edc88380751ebe1d8485885710aea01ac4d380c301a600bc187828300e60da2069c63f031e1b0c39186591176228c0fe86ed104102262bc8088819f32dc1238de2817b19dc01740bb89c22a3204fc0b91302425c079808f8202097a044c7050ad1021e0aa82ea80e704a4074810f0529019e033815107610196019808b08d1015604f816d07b5010e10f8cfe804336b47078e17002f162404783fd233a4802007c09d04ca098c0ce85c9080d002600b8009008e003c2a6802112ea09e44c986491eb2010c03283290cca015412d83670d0e17a40399293156209a42a39043071901ce010800f001225d4021801704f20194194825b0d66199423640658042005c007915304f1010e0108017001e09e44c9854d0b2247c431786b306c63f641328011003e05042364039820e0b341718d94805b024c90f4021801e00242f185dd004200b40328f5f0072264c66c837b20f615c40be904d24f6010c074810901750196016803919b2081401c843b0ae200b4010800f0bca3d6418a80e5132600244bb8043017a13fc1518194807300b4010800f0bba178c2a68009008e005c08d85710072415c82681e9019e034c0328825006a09b40d94039823615c42bc832f001225dc00b8f59005a008400785dd0bc649ec02181090c7e2ac401c860f0d460e0a021c00924f625dc0168021001e011c00b83451fce01cc558402d801e17742a68009008e005c0448591025649ac04681150132) (ReplayFast.packedGroup 6 0xba033c94718ba01cc4f6401f93be007c155806680e710744f7804b93da008c05480811342171c011894703fe1054039857913e2023c1db926308160ef41e583cd13d6171c011894703fe21e42bc85710aea27c418b808f00fe0edc05e821d082207c44f492ab09120b1c14589e500961f5a047c6f1077600841d4831113d2122414840738b8e008c20a8879096a01cc04890df2242061c5018571001e18f43d9857522960f3418b86f702120bba040c023015227b420a85c7010227a40498a7b149627c44ef89e30de2123c93f40818046251c2bc89f10de22b5203cc57913e101ce25a90cb229616cc15c406793de008c4a34063802603e2030c43300ab00ac00980f6803b0074259404b8f8a2892019c361006501169519279011e03c2016c301005a003201ac6db04e2422a016c09d0682081c022402b810200840158023233e031c06480eb01da00b41bb8527065a0bc2016c02b233e03ac501402b810228b40408a29026a04f4196802307ae033a012c00f0e0a10c404f400f801e011c32f8667004a03f408740258af20982007c02b004a003c353869f01610096012801302fa2f5c015c00f0c39009600780e3016d003e007810d0d5e3f5a007c5b3001d007e0049170801f42c400f80e3002605ec03c807f064e41ec01292fd07ce16b40078a9302660edc6884025803e42c4009807f00f203d4023800f09560da2007c5b10b5a004c193870501c6011c0078f8106720cdc06980ab0ae21774050400f81ea16c42d6801300fe01e40bd8705008e15c42ee811b06ca042c0128307001e039a012c34b004a4be4014401f81c600ac2a685710bba0eec01a801f029e01ca00fc0e3005615c41dd90b1006a4274188804b02f200b41dd85dd0bc615c42a6843b008e04ec09e813506d20d9402a83af01b21b242c8801e80ab01542ee85e304ee0eec1cb909d0012094c053895512be256c06a8962809717740238a031fde0604031814b00ce1ecc1f3804b01dd00d61938f3e805742c402385dd0a9a178c2b8832f0b5a063c01a83690432038c0898073011a0184213811b01d2427426f802b252603840048253022a029e05380db1a6904564ae895f096e2592089c32f0bba178c2b8854d25a2044c1828317006a0da426f802b038604dc09f83570019044e2c8812f060a017a071c0e306e210c416a84310c39038e218837e81a3062c06840db81b6038c16d8e3e82231994824410d8cca178c2ee827c80f70c8c0cf4025804a01ea083c047004622c2039c11700e5009e105802680571c140154101891a1e9a07fcc2912b2257c20d8a3c81eb05f400940bd817a1042077c029017a0aea072c0810025038e66282411cad036e1208239192103563168489029211f43dd80ac81a3079414f40cf870e03c2061cf351f02119205ec0d101a902de80583ba816303fc7f140ab82a2104c2414099813207aa045c08b11de0c6c50d40a993da251c20c89e6813f02bc2f340558b9204a200dc01b00a900867fa8020803f04ec00f837681170c841898a30804300840c2814d1f42061c02488250085007e00f836880eb16fc0934043808603bc114405f8ace247202ac019034e0832010d1530012017c04580210862454c0048f5900be00842ba80750776008c02387050086030c1d68f3e80433d648a9800900be02dc8a9800900ea00844d989a91362215c02f8485013e02ac021901d00ca153c22589af016202a402a89b68163105420b83bb075226aa04fd153090a002403a8021136626a44d8805f126e107404f901d00ca15342a7844b135e02a44db80650896137423686bd25260ae41fb83b3084a0f6c8838019104902a64da89b10c1e12dc8808ee309be268204fc00922a6017c0214021a2a6002402f8021025a02da010d1530012017c05b800922a60084477848f144100868a9800900ea0f5c242809f091e02c405480550152123c02f904914be02f4032844f0896294425b80cf086600848158106819f11747718de505d23b042198be507f102f6219802120560922058d15321b5027e8a9800900ea017c1eb8485017a02ac04f805580aa02c204fca5707ae412452c860f197605940b492c70866293404f88c513d902f60048832816f095480e89dc816310cc01084dd08ca0ae41f8844b01620f6a02ac4330042137415c809f07e202c405b80e300aa0f4c1ed40aba2a602a67f184330aca0eea049c4251509022e7ac80ce80ef083485140659eda3cfc23f84810ada1d6202fc161136a0c844d4404580be0b3a019d16b1f02114200bc29b0325004e01980130cc219941bd40138772005c00a8045002603ac03b803f012500ce022801301d601dc1dc801707ae050401f80b1005200cc0458065035e1192009c0450772005c01f801100260552049c065057d0056004801480f706740f14015802a0aac458405f82260392022c3b90089016e0048a6e808b016c7ed80bd1ebe015c022809280b704ac02f805b00222aec1db81b700f6040429085310b36045203dd07b02020f4424287010329016e02f812b0b1e02a418880ab24d203d40d0915306f601ec02d80c70da20f8c15680db0a9a195206dc111086a149c0a140ab81520c4402f858f218a02f409580470022004c1f181310a9a050c1228e1d1a82059c1138935056a2692054c0ab00be0f8c8628fdb00ae)) (q (ReplayFast.packedGroup 6 0x1aa018c00507da0f840188c0c806f0f84002400b807a09ba002c00b0012001427684e700e5002e2178005805200dc0428461006e0214005802909d213ac273909b044a00140ab855508be08dc10d91ad0f061ed42218445236217a407d824f1fce3cd48ed86ff1eda45ac569400584ae002c01b8085000a00a427484e7036a13043e98789235a41c411b40378052010410d845b000a002c01b84e909ce095c0d884c10fa6475a020c005001632943db87910f3a1f443c48391044a13a427382b304460f8c6558256801709bc2128051000a002c137804109da13a42738ac70336133c0e84051885e09ba020cb53085e13b42738425140a06c427684e7181213a42638ac68017002c137403d80d600f2005c00b007b0ee457c400b8052091c8388b7a800b2c9c0028b2b00a2010459b803d163208bc01484ed09d213ac0408b1b235a1e0c7a887b52362110c2228b230a32002c8ee80c3079245ac7b68b2f08122afa002c06d0f1e1e0c3ca8791007a2c6401484e909d6117c59b8443088a144c002839480db023c01e8b1900f201ac58f806d15d1023e59d815f09d6139c24987c10f1246b458d8081807a012458c4051807a2c642308028808300f458c845f005100f659d822f07720ecc5748b2b09d6139c0b2895100d500c65a28bfa805302440148031007900a6048808f00a200a40208080807b024404780510052020401e8041964e3034604809b07c22fea01ec09d0122023c014804118ca027c5b28049171e00f404b409f80520244632808f0076025e04b80a08083023c014804107722c3a020c0810a8e010204ec0810a8e0244028802916822cf4020c121097d00c604f8031011e020404e8097008202861f08c348083151c020409f80523d641238b92813b02042a3805100522d0459e8041808212fa049c4ed09d6139c24987bd0f821e3c3c48092812f47ac5a24091811e0144014808107d60f745a08b27165e2d143cf8f510f221e0c7bb8b1918222c2a047c26f011e020401482250a8201441178097046e00f40488394812f0144117808f010200a41128049010a3ddc048c7831ea22d141f28222811f0204014822504ae09bc25f87d30f1246b47bb823700920212028c02901020144112808f04ae1a3c048826e811f01440408029044a079c2a0826f006e0e543c487c1011e025c11b408f84de00dc2a083950f1a1d5c047821b237a1174042409789d6139c2498f5f009209640b28084811f09bc01b809680f313b427583a680a313b427484e7085e109458a8ac680530204047805100f2151c1178037083e1d54111821b0b1e0f8c12b80910d0e15342598029022e15c42f1810b062d014604784ed09d609bc59383b907662be45fb805107421e4c3ce83df05662fea04cc4ed09d61e6c7a8870d0f06024e91183a0812313a42738a490509023e040808907da0f9c11d822304de0a247a887831eee46b40428555046d022600483ed225e13b427483e7081e28ec56283ef2125020610b807989da139c004842f00e7109451e406b89da13ac64f404382221aa4035400f850201cc02182d9001d01ce16d84c480df026454c406d81ca406a035c2670d420442033c13b22dd018e1a7889680bb10948984057841602d2012c023004a49aa021c043190a3d641238d4880a7014c010404380863d7c6a440438026091411c8d7d1aae0b4c335907a80531b5436f85dd04c100460658054801f003c7218f590472376a007c00f008632c2007c3b70026159c55c8057051a3a9402e80111a16082c7ac8ddb048a3a5c0078ebd07221e0c7a78f8d1cc20a4c0068ea9077201fc758913102da0a9c8ef8eae8023082c7ac8ddb008632c402e80e5002600fc752815f0a96091474b80f5002235c401480fb00da06a489040439eb2091c6ed401186b20042007c0e5001d0076031801d0b2212ca00ec0670056004c07c900f219a29c4035801d008501ae057908b0111019e2198063801e454c30e4061805602e4031404b906e123c80f404194860e5201ac041010605dc092401f806a26842d480351342007c21d804b0e0a27b403089e902a213fc80a84310236027a030c48900c227bc01a89a119b2278c01a89a10056251c4f0831300ce27c455e87db101602b2033c03513262682030c035134200ac56c4035806a007e10a801f0196018201ac07918ba012c011894713da00d44f9806713d2051c2478071064a419a033cc5d0096008c4a38c5d13da00d44f986ed091e07f428287d70f8a01c4192811920ce278c0ee8f6d089611044f5914b20ed00d662e89ed015e01ac4f8808113d200d40338023150e27f201ac06b13e202044f4806f064a31744f686f100e607f428287db1016023c4f782ab015a277c4f19107042a0edc7eb80350fd9023e0378879078d02061928c5d13da07f4456832518ba27b437880af082a019c01189ef082e03144f383970f5501be03589f1064a01cc62e89ed00de182c2a781ad101e1f7c41b841500ce008c07282f080df01ac0af8081011e1054033802309ba02dc03782b8811f01cc03589f1064a31744f686f103fa02bc28287db1016195c31486fb005d02060af801280d701cc62e89ed015e21e437a80fd0206278c0a283190af2014c4f780210de601ac0728067213d01ce62e89ed015e21e4247848b13e227a437a80fd0c72) (ReplayFast.packedGroup 6 0x1fb419790fb1f7202540168415014a028c181822d00ae003400f8189004a28848248016804b002401289b5136e26a425e835d01ba48f2012c02511de069452f4025891e20dc02587d9020a182c39f8017144e1a448ac4023804600ac0009143000a3f5c1888c5d00120aac5098a171432282422b8026800b0c440158c5d000202bc00480052286009411082ab1426285c0fe867514160bfc0138415115a02ec50740278056004c8668076804b02bc0028023805600048a1801318ba00241558a13142e3d642478884800b2c34015908b019607bc1974001801202bc00c8001004a296c002836306c2288c52e801f0642183c374802306e2009c19389b301e6048c0fa8a4f232a3e0c5f38a46804f00940118019000a0cbc0158027208a0dc4831402780120004012802300320014197802b1576296c511832106c2007c1b18a5d015e05642448a47006e45bc09e813503ca0342011c019001200040128a5b000a288c1908361003e0d8c52e80af1fea29540ac812d091200840158a47157600c401b400586e600640048001004a296c0028a2f06363f74057802314ba009c200801f006600ac1bc802915761b4479f834703d20a82019c00914aa1bc44d98bf1032100a60048fdd14aa0de451186d302b244142448a46804f0adc00480250046297400c8a5b000a28bc18d8fdd14aa009c1bc8a231f021b4c3078ff1148e43d47ae923a804f0064002832e8047358400040059fba00640048001004a296c51183211eb20dcc193800500262fc444240058012288c52a832705fe2fc46b0840114ba056400f4001804a0024000801f1fb2006452d8a3514ba1ba40028311004625840138a2306a2154c5178327136601c40fd8101148e056c84c8a5500f612d425b8a4f033642ba013cfd90012297400c9282804702e401580130012041c02240058012000400f8107095a002451a8001003e3f6452e801914b6288c2a98a2f0c1e0c8408380af157625841158005001641244b3400b806a00a2002c373038e002c0104001804a00040d4801900122aec86d8a35000a26cc0138a55006603fc01d8039004500ee0048961116622bc00c90db06220c841bd90ad0df6297201cc0af001212245238031003700dc8b7813d026a04a403288250896006a01bc151076e205c03f8087025100c67d083b7006100ce87b815d076e3e8479f402783523f744068368804700244b081f7116622bc00c90db14aa03fc37885050fb6202c011837b0df629740ac80748047006486d8009064e02b45174005801200044b0801921b62aec0af832500e200148798fc714aa04b407f86f120be048c02d4005882a057c86d8009085e295409686f12502417a000c009004600ac009800114aa208c00480230002295405184371fba0d343838009004600ac4d981f5146a06341b581a9015e015428580bf096a00140a28147145e291c32281bd06d100060048023146a00ac4d9801914b60c9400986f1091e00dc01980a30072105402a90cd017e009c24781f5031a0dac0d58123069e297400090ff028e13745278f5b148d00e60048023005626cc0fa85050fb61f6439a873f00c6288a019c009004600dc50a802b1366006452d848f0de207d451a818d06d6004c07880f9017e033420a80df147e14140198a470fae1e8c4ce8397220d00de011802b0026006405787ed05c2422a019c009145e06ec52d40318c8a441200cc99300261c048a9857900320de42bb85730cbe10cc057801500a60184027817506d100662bc804722a60ca44c980130e0202bc0298abb011a05d4018882500be006488d403186f201bc14e402780124b5c511400f8ade01a40134005a1920012005c01306f61bec4c98025209200a4009837b0daa264c1b98033001e002c19b8059053d003e0098031001d002e7af800a8063004c014803080670094009802b157500c6164814b030500a68638012801f0dec36a89931fea009401580591ebe003c1dc83b7064200e4208898a8017003c004808a800f05e4092400180022a72002c0010e91000e3788937091e07f40a2831d0c5a000c3ed828b096a00144b28fd9003e254c091816f23261cc4305876b023a075c5304005851612d417a8127096e007c4ae89530066154c4ab40038de2123c0fe81bf12a5000600080030766079a000c001183e000e0028029239a00c400183b3046d000e018803700060ecc12c40038006002c0b28006806f0edc018c00100622bf41dc8208806300041048003001600ec00284eb09ce059424987bd0f823d443c483950a8630940448037176e0a2460a400b80022fdc13783b515f200c4001816509d6139c668879e8007000c0008b5707660212001c003048e002c000803d076e082201ec3b90017000412c83b315f9001e27584e7239246b2001c003009208da001c00100920ecc5bf4001807a0004018879b0e1a002a000c005007a0f8402080010f1e1e0c00387930f3a13b427480030a220f02003d1e718710006002803d07c213b427484eb00d60e841cf80070002143c1ca87831ea20f0c1dc8b00807b010400284ed09d609bc0f382250a8600f401f80e5071a024c3c1815f0f1e0e8402680828083001427684e909d60fb41f3826f04460104288850f07823d341cf404189da13a4275800301320e8400383c2807b09bc12c85432512))) (q (q (ReplayFast.packedGroup 3 0x4f409a81b903ca06247a5400d8012000415a800512a6000c49b85d721b631744af8abb015e3f6437d8d6106f60c9c00684890036256a006c0010bae001486d8c5d00120ad44af83211fb2007c6b089570df60dec7eb8f9f12ba010c13c8298800700042eb800521b60c8462e8009056a257c37780af02be07f4247800312aa00344b28fd90df6007c091873312b61914017807d0cf225747cf8956801b001462e800900020ad44af85d721b60c8455d868718ee183c00e801f0096105407f8f4109be43dc06b805d0166003a002c02b00260084015801318ba00042eb80af00120c440028fd70046422c0658011161a) (ReplayFast.packedGroup 2 0x154c4ab8f3d06c210040cc8373056e3cb417d800703b2074c25a80c080230024007801f00020ad40028953000624dc62e895f0bae436c55d80af0912256c018803700cd003e0048001056a0014006896512a6000c49b85d721b60c8462e895f157602bc0fc8159097a0d7424480dd12b600c401b916f023e)) (q (ReplayFast.packedGroup 1 0x257c2eb90db1576005405789530642000c49b800d12ca183c007801f002206b440788070fbe1dac0038955064e08ac0a7800b024a05fa003c0090c5a) (ReplayFast.packedGroup 0 0x19000a31740048001056a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28196 : (runProg 6 (evenMask 217) (s28196,get4 s28196 0) p28196).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6213 := (m.poolC false [17, 43] [30] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 40] [30] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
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
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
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
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  intro h20 h24 h80 h86 h88 h90 h96 h100 h102 h106 h108 h116
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u84 := (R u20 Z970 20)
  have u98 := (R u106 (R u102 (R u100 Z1749 100) 102) 106)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s28196 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3849,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z5109 u90 90),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1989,(R Z6544 u98 98),Z1989,Z1989⟩,⟨(R u113 Z2953 113),(R Z7251 u98 98),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u100 Z185 100),(R Z4136 u90 90),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u24 Z1091 24),Z5487,(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨(R Z2237 u108 108),(R Z6743 u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3165 127),(R Z7479 u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4500,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1370,Z5999,Z1370,Z1370⟩,⟨Z2477,Z6945,Z2477,Z2477⟩,⟨(R u127 (R u96 Z3297 96) 127),(R Z7723 u108 108),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R Z4823 u90 90),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6200,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2706 49),(R Z7123 u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3880,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z917,(R (R Z5336 u86 86) u90 90),Z917,Z917⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z6584 u108 108),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z3002,Z7276,Z3002,Z3002⟩⟩,⟨⟨(R u65 Z239 65),(R Z4284 u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1180 u88 88) u95 95),(R Z5562 u90 90),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2318,(R Z6774 u108 108),Z2318,Z2318⟩,⟨Z3210,(R Z7591 u98 98),Z3210,Z3210⟩⟩,⟨⟨Z465,Z4700,Z465,Z465⟩,⟨(R u20 Z1409 20),Z6044,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u113 Z2526 113),Z6991,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3380,Z7786,Z3380,Z3380⟩⟩,⟨⟨(R u79 Z658 79),(R Z4905 u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1787 u36 36),Z6260,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2774 u38 38),Z7173,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4000,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 (R u20 Z976 20) 24),(R Z5395 u86 86),(R u24 (R u20 Z976 20) 24),(R u24 (R u20 Z976 20) 24)⟩,⟨Z2083,(R Z6635 u108 108),Z2083,Z2083⟩,⟨(R u127 Z3061 127),(R Z7327 u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4316 u90 90),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1273,Z5824,Z1273,Z1273⟩,⟨(R (R Z2370 u38 38) u42 42),Z6855,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u63 Z3232 63),Z7639,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z506 u90 90),Z4748,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1490,Z6095,Z1490,Z1490⟩,⟨(R u49 Z2546 49),Z7046,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3454⟩,⟨⟨Z702,(R Z4973 u90 90),Z702,Z702⟩,⟨(R Z1892 u38 38),Z6344,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u63 Z2826 63),Z7196,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4072,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1071 u86 86),(R Z5418 u90 90),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u106 Z2181 106),(R Z6687 u108 108),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u116 Z3108 116),Z7422,(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨(R u24 Z365 24),(R Z4372 u90 90),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1302,Z5886,Z1302,Z1302⟩,⟨(R u106 Z2393 106),Z6910,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3258 127),(R Z7681 u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z577,(R Z4796 u86 86),Z577,Z577⟩,⟨(R u96 Z1529 96),Z6148,(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u116 (R u113 Z2621 113) 116),Z7080,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,Z3553⟩,⟨⟨(R u15 Z734 15),(R (R Z5074 u86 86) u90 90),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u102 Z1954 102),Z6464,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u116 Z2891 116),Z7232,(R u116 Z2891 116),(R u116 Z2891 116)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3859,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z5313 u86 86) u90 90),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2004,(R Z6555 u98 98),Z2004,Z2004⟩,⟨Z2961,Z7257,Z2961,Z2961⟩⟩,⟨⟨(R u1 Z201 1),Z4172,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1095,Z5499,Z1095,Z1095⟩,⟨Z2248,Z6749,Z2248,Z2248⟩,⟨Z3182,Z7567,Z3182,Z3182⟩⟩,⟨⟨Z429,Z4636,Z429,Z429⟩,⟨(R Z1389 u95 95),(R Z6012 u108 108),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R (R Z2503 u80 80) u108 108),Z6965,(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨Z3317,(R Z7735 u98 98),Z3317,Z3317⟩⟩,⟨⟨Z618,Z4880,Z618,Z618⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6212,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2719 49),(R Z7128 u98 98),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3885,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z943,(R Z5346 u86 86),Z943,Z943⟩,⟨(R u100 Z2062 100),Z6599,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z3018,Z7282,Z3018,Z3018⟩⟩,⟨⟨(R Z271 u38 38),(R Z4296 u86 86),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u24 (R u20 Z1188 20) 24),(R Z5574 u90 90),(R u24 (R u20 Z1188 20) 24),(R u24 (R u20 Z1188 20) 24)⟩,⟨Z2339,Z6782,Z2339,Z2339⟩,⟨Z3216,Z7604,Z3216,Z3216⟩⟩,⟨⟨(R Z481 u42 42),Z4714,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u96 Z1427 96),(R Z6064 u98 98),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u113 Z2530 113),Z7008,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3415,(R Z7811 u108 108),Z3415,Z3415⟩⟩,⟨⟨Z671,(R (R Z4938 u86 86) u90 90),Z671,Z671⟩,⟨(R u100 Z1796 100),(R Z6276 u108 108),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R Z2779 u38 38),(R Z7178 u98 98),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4032,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z984 20),(R Z5406 u86 86),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R Z2108 u42 42),Z6647,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3071,Z7351,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z331 79),Z4338,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1282 u90 90),Z5830,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u106 Z2380 106),Z6884,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u63 Z3239 63),(R Z7646 u98 98),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4753,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1497 u95 95),Z6104,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u49 Z2550 49),Z7052,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3462⟩,⟨⟨Z715,(R Z4977 u90 90),Z715,Z715⟩,⟨Z1897,(R Z6412 u98 98),Z1897,Z1897⟩,⟨(R u127 Z2841 127),Z7201,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4100,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1078 24),(R Z5427 u90 90),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u108 108),Z6700,(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108)⟩,⟨(R Z3120 u108 108),Z7432,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z375,(R Z4404 u90 90),Z375,Z375⟩,⟨Z1306,Z5955,Z1306,Z1306⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6915,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3265 63),(R Z7691 u98 98),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z583,Z4800,Z583,Z583⟩,⟨(R (R Z1551 u86 86) u90 90),Z6163,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u113 Z2632 113),Z7098,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3566⟩,⟨⟨(R u79 Z748 79),(R Z5082 u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1964 102),Z6492,(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨Z2912,Z7237,Z2912,Z2912⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3866,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z864,(R Z5322 u86 86),Z864,Z864⟩,⟨Z2028,(R Z6567 u98 98),Z2028,Z2028⟩,⟨Z2980,Z7263,Z2980,Z2980⟩⟩,⟨⟨(R u65 Z221 65),Z4188,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1155,Z5504,Z1155,Z1155⟩,⟨(R (R Z2263 u36 36) u42 42),Z6757,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨Z3195,Z7572,Z3195,Z3195⟩⟩,⟨⟨(R u65 Z441 65),Z4678,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1394,Z6024,Z1394,Z1394⟩,⟨(R u49 Z2510 49),Z6980,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3322,(R (R Z7743 u98 98) u108 108),Z3322,Z3322⟩⟩,⟨⟨(R u15 Z634 15),Z4891,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1735 u36 36) u38 38),Z6220,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2733 113),Z7146,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3980,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z965 u84 84),(R Z5350 u86 86),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u102 (R u100 Z2068 100) 102),Z6608,(R u102 (R u100 Z2068 100) 102),(R u102 (R u100 Z2068 100) 102)⟩,⟨(R u63 Z3037 63),Z7288,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u102 Z277 102),(R Z4302 u86 86),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u24 (R u20 Z1195 20) 24),(R Z5582 u90 90),(R u24 (R u20 Z1195 20) 24),(R u24 (R u20 Z1195 20) 24)⟩,⟨Z2345,Z6817,Z2345,Z2345⟩,⟨Z3222,Z7617,Z3222,Z3222⟩⟩,⟨⟨(R Z485 u42 42),Z4728,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1447,Z6072,Z1447,Z1447⟩,⟨(R u113 Z2534 113),Z7032,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3432⟩,⟨⟨Z689,(R Z4948 u86 86),Z689,Z689⟩,⟨Z1817,Z6300,Z1817,Z1817⟩,⟨(R u102 Z2791 102),Z7186,(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3694⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4044,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1031,(R Z5410 u86 86),Z1031,Z1031⟩,⟨(R u106 Z2115 106),(R Z6656 u108 108),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R Z3093 u52 52),Z7370,(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R u79 Z341 79),Z4352,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1290,Z5836,Z1290,Z1290⟩,⟨(R u106 (R u102 Z2385 102) 106),Z6899,(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨(R u127 Z3248 127),Z7659,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4784 u86 86),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1507,Z6128,Z1507,Z1507⟩,⟨(R u116 (R u113 Z2571 113) 116),Z7061,(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩,Z3488⟩,⟨⟨(R Z719 u80 80),Z5032,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u102 Z1905 102),Z6424,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z2850 127),Z7218,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3745⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4112,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1082,Z5435,Z1082,Z1082⟩,⟨Z2191,Z6718,Z2191,Z2191⟩,⟨(R u63 Z3140 63),Z7436,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4416 u90 90),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1310,Z5964,Z1310,Z1310⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6930,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3270 63),Z7699,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z589,Z4808,Z589,Z589⟩,⟨(R u96 Z1645 96),Z6172,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u116 (R u100 Z2679 100) 116),Z7106,(R u116 (R u100 Z2679 100) 116),(R u116 (R u100 Z2679 100) 116)⟩,Z3578⟩,⟨⟨(R u79 Z755 79),(R Z5086 u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 (R Z1971 u98 98) 102),Z6520,(R u102 (R Z1971 u98 98) 102),(R u102 (R Z1971 u98 98) 102)⟩,⟨(R u49 Z2929 49),Z7241,(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3875,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R Z5326 u86 86),(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨Z2039,Z6575,Z2039,Z2039⟩,⟨(R Z2991 u42 42),Z7270,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4260 u86 86) u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1174,Z5508,Z1174,Z1174⟩,⟨Z2295,Z6763,Z2295,Z2295⟩,⟨Z3200,(R Z7583 u108 108),Z3200,Z3200⟩⟩,⟨⟨(R u65 Z450 65),Z4688,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u20 Z1402 20),Z6031,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u49 Z2518 49),Z6985,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3327,(R (R Z7759 u98 98) u108 108),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z647 79),Z4898,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1782,Z6232,Z1782,Z1782⟩,⟨(R u113 Z2744 113),(R Z7163 u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3988 u86 86),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 (R u20 Z971 20) 24),(R Z5391 u86 86),(R u24 (R u20 Z971 20) 24),(R u24 (R u20 Z971 20) 24)⟩,⟨(R u102 Z2072 102),Z6623,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u127 Z3050 127),Z7300,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u102 Z288 102),(R Z4308 u86 86),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1236,Z5628,Z1236,Z1236⟩,⟨Z2352,Z6827,Z2352,Z2352⟩,⟨Z3226,(R Z7626 u108 108),Z3226,Z3226⟩⟩,⟨⟨Z496,Z4736,Z496,Z496⟩,⟨Z1479,Z6080,Z1479,Z1479⟩,⟨(R u113 Z2538 113),Z7040,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3437⟩,⟨⟨Z694,Z4962,Z694,Z694⟩,⟨(R u116 (R u100 Z1863 100) 116),Z6323,(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨Z2806,Z7191,Z2806,Z2806⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4060 u86 86),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1048,(R Z5414 u86 86),Z1048,Z1048⟩,⟨Z2135,Z6669,Z2135,Z2135⟩,⟨(R Z3097 u52 52),(R Z7391 u108 108),(R Z3097 u52 52),(R Z3097 u52 52)⟩⟩,⟨⟨Z349,Z4362,Z349,Z349⟩,⟨Z1296,Z5860,Z1296,Z1296⟩,⟨(R u102 Z2389 102),Z6905,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3253 127),Z7672,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4791 u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1517,Z6136,Z1517,Z1517⟩,⟨Z2594,Z7069,Z2594,Z2594⟩,Z3505⟩,⟨⟨(R u15 Z727 15),Z5047,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1917,Z6444,Z1917,Z1917⟩,⟨(R u24 Z2875 24),Z7225,(R u24 Z2875 24),(R u24 Z2875 24)⟩,Z3759⟩⟩,⟨⟨⟨(R u100 Z176 100),(R Z4126 u86 86),(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R u24 Z1087 24),Z5442,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2198,Z6731,Z2198,Z2198⟩,⟨(R u127 Z3154 127),(R (R Z7448 u98 98) u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4460,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1363,(R Z5991 u98 98),Z1363,Z1363⟩,⟨Z2465,Z6939,Z2465,Z2465⟩,⟨(R u127 Z3293 127),Z7712,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z594,Z4812,Z594,Z594⟩,⟨(R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96),Z6192,(R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96),(R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96)⟩,⟨(R u116 (R u100 Z2690 100) 116),(R Z7113 u108 108),(R u116 (R u100 Z2690 100) 116),(R u116 (R u100 Z2690 100) 116)⟩,Z3593⟩,⟨⟨(R u15 Z762 15),Z5094,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 (R Z1976 u98 98) 102),(R Z6536 u98 98),(R u102 (R Z1976 u98 98) 102),(R u102 (R Z1976 u98 98) 102)⟩,⟨(R u113 Z2943 113),Z7246,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3854,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5113 u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1990,(R Z6545 u98 98),Z1990,Z1990⟩,⟨(R u113 Z2955 113),(R (R Z7252 u98 98) u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z188 u84 84),Z4140,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u24 Z1092 24),Z5495,(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R Z2238 u108 108),Z6746,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3166 127),(R Z7481 u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u1 Z421 1),Z4508,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1375,Z6003,Z1375,Z1375⟩,⟨Z2478,Z6959,Z2478,Z2478⟩,⟨(R u127 Z3298 127),(R Z7726 u108 108),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R Z4824 u90 90),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6204,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2707 49),Z7124,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3881,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z922 20),(R (R Z5337 u86 86) u90 90),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R (R Z2053 u36 36) u38 38),Z6588,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u106 Z3003 106),Z7277,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨Z247,(R Z4290 u86 86),Z247,Z247⟩,⟨(R u24 (R u20 Z1183 20) 24),(R Z5563 u90 90),(R u24 (R u20 Z1183 20) 24),(R u24 (R u20 Z1183 20) 24)⟩,⟨Z2319,Z6775,Z2319,Z2319⟩,⟨Z3212,(R (R Z7592 u98 98) u108 108),Z3212,Z3212⟩⟩,⟨⟨Z471,Z4704,Z471,Z471⟩,⟨Z1410,Z6051,Z1410,Z1410⟩,⟨(R u113 Z2527 113),(R Z6992 u98 98),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3395,(R Z7790 u108 108),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z659 79),Z4915,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1788 u36 36),Z6264,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2776 u38 38),Z7175,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4004,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z978 20),(R Z5396 u86 86),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R Z2104 u42 42),(R Z6636 u108 108),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3062 127),Z7331,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4318,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1274,Z5825,Z1274,Z1274⟩,⟨(R (R Z2373 u38 38) u42 42),Z6862,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u63 Z3233 63),Z7641,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z512,Z4749,Z512,Z512⟩,⟨(R Z1494 u95 95),Z6096,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u49 Z2547 49),Z7047,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3456⟩,⟨⟨Z703,(R Z4974 u90 90),Z703,Z703⟩,⟨(R Z1893 u38 38),Z6348,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2834 127),(R Z7197 u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3730⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4076,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1072 u86 86),(R Z5419 u90 90),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R (R u106 (R Z2183 u98 98) 106) u108 108),(R Z6688 u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108)⟩,⟨Z3110,Z7425,Z3110,Z3110⟩⟩,⟨⟨Z366,(R Z4376 u90 90),Z366,Z366⟩,⟨Z1303,Z5890,Z1303,Z1303⟩,⟨(R u102 Z2394 102),Z6911,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3260 127),Z7684,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z579,(R Z4797 u86 86),Z579,Z579⟩,⟨(R u96 Z1530 96),(R Z6152 u108 108),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u116 (R u113 Z2622 113) 116),Z7081,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,Z3560⟩,⟨⟨(R u15 Z737 15),(R Z5075 u86 86),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u102 Z1958 102),Z6472,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u116 Z2896 116),(R Z7233 u108 108),(R u116 Z2896 116),(R u116 Z2896 116)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3860,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5314 u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2024,(R Z6556 u98 98),Z2024,Z2024⟩,⟨Z2965,Z7258,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z206 1),Z4176,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1096,Z5500,Z1096,Z1096⟩,⟨Z2249,Z6751,Z2249,Z2249⟩,⟨Z3184,(R Z7568 u98 98),Z3184,Z3184⟩⟩,⟨⟨(R u65 Z434 65),Z4640,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1390 u95 95),Z6015,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R Z2504 u80 80),Z6970,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3318,(R (R Z7736 u98 98) u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z619 15),Z4881,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6213 u108 108),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2727 113),(R Z7131 u98 98),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3886,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z960,(R Z5347 u86 86),Z960,Z960⟩,⟨(R u100 Z2063 100),Z6600,(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R u63 Z3024 63),(R Z7283 u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z272 u38 38),(R Z4298 u86 86),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u24 (R u20 Z1189 20) 24),(R Z5575 u90 90),(R u24 (R u20 Z1189 20) 24),(R u24 (R u20 Z1189 20) 24)⟩,⟨Z2342,Z6791,Z2342,Z2342⟩,⟨Z3218,(R Z7607 u108 108),Z3218,Z3218⟩⟩,⟨⟨(R Z482 u42 42),Z4716,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1430,Z6067,Z1430,Z1430⟩,⟨(R u113 Z2531 113),Z7020,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3417,(R Z7836 u108 108),Z3417,Z3417⟩⟩,⟨⟨Z679,(R Z4944 u86 86),Z679,Z679⟩,⟨(R u100 Z1797 100),Z6280,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2781,Z7181,Z2781,Z2781⟩,Z3689⟩⟩,⟨⟨⟨(R Z87 u98 98),Z4036,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R u24 (R u20 Z987 20) 24),(R Z5407 u86 86),(R u24 (R u20 Z987 20) 24),(R u24 (R u20 Z987 20) 24)⟩,⟨(R u106 Z2110 106),Z6648,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3074,Z7352,Z3074,Z3074⟩⟩,⟨⟨(R u79 Z334 79),Z4346,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1283 u90 90),Z5833,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u106 Z2381 106),Z6886,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u63 Z3240 63),(R (R Z7647 u98 98) u108 108),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u79 Z539 79),Z4760,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1499 u95 95),Z6108,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u49 Z2551 49),Z7053,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3463⟩,⟨⟨Z716,(R Z4978 u90 90),Z716,Z716⟩,⟨(R u102 Z1899 102),Z6416,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z2846 127),Z7215,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3739⟩⟩,⟨⟨⟨Z141,Z4104,Z141,Z141⟩,⟨(R u24 Z1079 24),(R Z5428 u90 90),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R u106 (R Z2187 u98 98) 106),Z6712,(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨Z3124,Z7433,Z3124,Z3124⟩⟩,⟨⟨Z380,(R Z4408 u90 90),Z380,Z380⟩,⟨Z1307,Z5959,Z1307,Z1307⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6916,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3266 63),(R (R Z7692 u98 98) u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z585,Z4801,Z585,Z585⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6164,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2633 113),Z7100,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3572⟩,⟨⟨(R u79 Z750 79),(R Z5083 u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 Z1965 102),(R Z6495 u98 98),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u49 Z2920 49),(R Z7238 u98 98),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3868,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z875 20),(R Z5323 u86 86),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z2029,(R Z6568 u98 98),Z2029,Z2029⟩,⟨(R Z2986 u42 42),Z7264,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4254 u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1167,Z5505,Z1167,Z1167⟩,⟨(R (R Z2264 u36 36) u42 42),(R Z6759 u108 108),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨Z3196,(R Z7573 u108 108),Z3196,Z3196⟩⟩,⟨⟨(R u65 Z446 65),Z4680,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u20 Z1396 20),Z6025,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u49 Z2511 49),Z6981,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3324,(R (R Z7749 u98 98) u108 108),Z3324,Z3324⟩⟩,⟨⟨Z643,Z4892,Z643,Z643⟩,⟨(R (R Z1736 u36 36) u42 42),Z6227,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u113 Z2738 113),(R Z7147 u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3985 u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z966 u84 84),(R Z5359 u86 86),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u102 (R u100 Z2069 100) 102),(R Z6612 u108 108),(R u102 (R u100 Z2069 100) 102),(R u102 (R u100 Z2069 100) 102)⟩,⟨Z3042,Z7289,Z3042,Z3042⟩⟩,⟨⟨(R u102 Z282 102),(R Z4303 u86 86),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u24 Z1198 24),(R Z5583 u90 90),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2347,Z6818,Z2347,Z2347⟩,⟨Z3223,(R Z7618 u108 108),Z3223,Z3223⟩⟩,⟨⟨Z486,Z4732,Z486,Z486⟩,⟨Z1470,Z6075,Z1470,Z1470⟩,⟨(R u113 Z2535 113),Z7036,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3433⟩,⟨⟨Z690,(R Z4949 u86 86),Z690,Z690⟩,⟨(R u116 (R u100 Z1850 100) 116),(R Z6311 u98 98),(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R u102 Z2793 102),Z7187,(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4048,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1032,(R Z5411 u86 86),Z1032,Z1032⟩,⟨(R u106 Z2116 106),Z6660,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3094,Z7379,Z3094,Z3094⟩⟩,⟨⟨(R u79 Z343 79),Z4354,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1293,Z5853,Z1293,Z1293⟩,⟨(R u106 Z2386 106),Z6901,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u127 Z3249 127),Z7661,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4785 u86 86) u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1508,(R Z6131 u98 98),Z1508,Z1508⟩,⟨(R u113 Z2572 113),(R Z7063 u108 108),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3493⟩,⟨⟨(R Z720 u80 80),Z5034,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u102 Z1906 102),Z6428,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z2852 127),Z7220,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3746⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4114,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1083,Z5438,Z1083,Z1083⟩,⟨Z2192,Z6720,Z2192,Z2192⟩,⟨(R u127 Z3151 127),Z7437,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z401 u80 80),(R Z4420 u90 90),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1314,Z5968,Z1314,Z1314⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6935,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3272 63),Z7704,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z590,Z4809,Z590,Z590⟩,⟨(R u96 (R (R (R Z1653 u80 80) u88 88) u95 95) 96),Z6176,(R u96 (R (R (R Z1653 u80 80) u88 88) u95 95) 96),(R u96 (R (R (R Z1653 u80 80) u88 88) u95 95) 96)⟩,⟨(R u116 (R u100 Z2681 100) 116),Z7109,(R u116 (R u100 Z2681 100) 116),(R u116 (R u100 Z2681 100) 116)⟩,Z3579⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u95 95),(R Z5087 u86 86),(R (R (R u79 Z757 79) u80 80) u95 95),(R (R (R u79 Z757 79) u80 80) u95 95)⟩,⟨(R u102 (R Z1972 u98 98) 102),Z6528,(R u102 (R Z1972 u98 98) 102),(R u102 (R Z1972 u98 98) 102)⟩,⟨(R u49 Z2930 49),Z7242,(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3876,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R Z912 u84 84) u86 86) u90 90),(R (R Z5327 u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨Z2040,Z6576,Z2040,Z2040⟩,⟨Z2992,Z7272,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z233 65),(R Z4264 u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z5515 u90 90),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2300,Z6766,Z2300,Z2300⟩,⟨Z3201,Z7586,Z3201,Z3201⟩⟩,⟨⟨(R u65 Z452 65),Z4692,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u20 Z1403 20),Z6035,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u49 Z2520 49),Z6986,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3352,(R (R Z7762 u98 98) u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z648 79),Z4899,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1783,Z6244,Z1783,Z1783⟩,⟨(R u113 Z2745 113),(R Z7165 u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3990,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z972 20),(R Z5392 u86 86),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R u100 Z2073 100),Z6628,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u127 Z3051 127),Z7305,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4310 u86 86),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1257,Z5650,Z1257,Z1257⟩,⟨Z2358,Z6828,Z2358,Z2358⟩,⟨Z3227,Z7629,Z3227,Z3227⟩⟩,⟨⟨(R u106 Z498 106),Z4745,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1480,(R Z6083 u108 108),Z1480,Z1480⟩,⟨(R u113 Z2539 113),Z7041,(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3445⟩,⟨⟨Z695,Z4963,Z695,Z695⟩,⟨(R (R u100 (R Z1866 u98 98) 100) u108 108),Z6328,(R (R u100 (R Z1866 u98 98) 100) u108 108),(R (R u100 (R Z1866 u98 98) 100) u108 108)⟩,⟨(R u63 Z2814 63),(R Z7192 u98 98),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4062,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1063,(R Z5415 u86 86),Z1063,Z1063⟩,⟨(R u106 Z2168 106),Z6672,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u116 Z3099 116),Z7393,(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨Z353,Z4364,Z353,Z353⟩,⟨Z1297,Z5864,Z1297,Z1297⟩,⟨Z2390,Z6906,Z2390,Z2390⟩,⟨(R u127 Z3254 127),(R Z7673 u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4793 u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1518,Z6140,Z1518,Z1518⟩,⟨(R u49 Z2606 49),Z7073,(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3517⟩,⟨⟨(R u15 Z730 15),Z5051,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1923,Z6448,Z1923,Z1923⟩,⟨(R Z2880 u52 52),Z7226,(R Z2880 u52 52),(R Z2880 u52 52)⟩,Z3760⟩⟩,⟨⟨⟨Z178,(R Z4128 u86 86),Z178,Z178⟩,⟨(R u24 Z1088 24),Z5450,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2204,Z6732,Z2204,Z2204⟩,⟨(R u127 Z3162 127),Z7460,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z406,Z4464,Z406,Z406⟩,⟨Z1364,(R Z5992 u98 98),Z1364,Z1364⟩,⟨Z2471,Z6940,Z2471,Z2471⟩,⟨(R u127 (R u96 Z3294 96) 127),(R Z7718 u108 108),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨Z599,(R Z4818 u90 90),Z599,Z599⟩,⟨(R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96),(R Z6195 u98 98),(R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96),(R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96)⟩,⟨(R u116 (R Z2695 u84 84) 116),Z7116,(R u116 (R Z2695 u84 84) 116),(R u116 (R Z2695 u84 84) 116)⟩,Z3595⟩,⟨⟨(R u15 Z763 15),Z5098,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1977,(R Z6539 u98 98),Z1977,Z1977⟩,⟨(R u113 Z2946 113),Z7247,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3843⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3855,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5168,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2001,(R Z6548 u98 98),Z2001,Z2001⟩,⟨(R u113 Z2956 113),(R Z7255 u98 98),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z194,Z4160,Z194,Z194⟩,⟨Z1093,Z5496,Z1093,Z1093⟩,⟨(R Z2240 u108 108),Z6747,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3175,(R Z7482 u108 108),Z3175,Z3175⟩⟩,⟨⟨(R u1 Z424 1),Z4628,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1376,Z6007,Z1376,Z1376⟩,⟨Z2479,Z6960,Z2479,Z2479⟩,⟨(R u127 (R u96 Z3299 96) 127),Z7732,(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4846,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6207,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2712 49),Z7126,(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3882,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z925 20),(R (R Z5338 u86 86) u90 90),(R u20 Z925 20),(R u20 Z925 20)⟩,⟨(R u102 (R u100 Z2057 100) 102),Z6595,(R u102 (R u100 Z2057 100) 102),(R u102 (R u100 Z2057 100) 102)⟩,⟨(R u106 Z3008 106),(R Z7278 u108 108),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z261,(R Z4292 u86 86),Z261,Z261⟩,⟨(R u24 Z1185 24),(R Z5572 u90 90),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2326,Z6777,Z2326,Z2326⟩,⟨Z3213,(R Z7596 u98 98),Z3213,Z3213⟩⟩,⟨⟨Z473,Z4708,Z473,Z473⟩,⟨(R u20 Z1414 20),Z6052,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u113 Z2528 113),(R Z6995 u98 98),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3403,Z7807,Z3403,Z3403⟩⟩,⟨⟨(R u79 Z660 79),Z4918,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1789 u36 36),Z6268,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2777 u38 38),Z7176,(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4020,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 (R u20 Z981 20) 24),(R Z5404 u86 86),(R u24 (R u20 Z981 20) 24),(R u24 (R u20 Z981 20) 24)⟩,⟨(R Z2105 u42 42),Z6639,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3063 127),Z7336,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4320,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1277,Z5826,Z1277,Z1277⟩,⟨(R u106 Z2375 106),Z6868,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u63 Z3235 63),(R Z7643 u98 98),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4750,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1495 u95 95),Z6099,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u49 Z2548 49),(R Z7048 u108 108),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3458⟩,⟨⟨Z705,(R Z4975 u90 90),Z705,Z705⟩,⟨(R Z1894 u38 38),Z6408,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2837 127),Z7198,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4092,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1074 u86 86),(R Z5423 u90 90),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R (R u106 (R Z2184 u98 98) 106) u108 108),Z6695,(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R u106 (R Z2184 u98 98) 106) u108 108)⟩,⟨(R u116 Z3112 116),Z7428,(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨(R u24 Z369 24),(R Z4392 u90 90),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1304,Z5902,Z1304,Z1304⟩,⟨Z2401,(R Z6912 u108 108),Z2401,Z2401⟩,⟨(R u127 (R Z3263 u95 95) 127),Z7687,(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨Z580,(R Z4798 u86 86),Z580,Z580⟩,⟨Z1536,Z6155,Z1536,Z1536⟩,⟨(R u116 (R u113 Z2623 113) 116),Z7095,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,Z3563⟩,⟨⟨(R u15 Z741 15),(R Z5076 u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u102 Z1959 102),(R Z6476 u108 108),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u116 Z2897 116),Z7234,(R u116 Z2897 116),(R u116 Z2897 116)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3861,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5319 u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2025,(R Z6563 u98 98),Z2025,Z2025⟩,⟨Z2969,Z7259,Z2969,Z2969⟩⟩,⟨⟨(R u1 Z212 1),Z4180,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1129,Z5502,Z1129,Z1129⟩,⟨Z2252,Z6752,Z2252,Z2252⟩,⟨Z3188,Z7569,Z3188,Z3188⟩⟩,⟨⟨(R u65 Z437 65),Z4644,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1392 u95 95),Z6016,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R (R Z2505 u80 80) u108 108),Z6973,(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,⟨Z3320,(R Z7740 u98 98),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z621 15),Z4889,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R Z6216 u108 108),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2731 113),(R (R Z7132 u98 98) u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3915,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z961,(R Z5348 u86 86),Z961,Z961⟩,⟨Z2065,Z6603,Z2065,Z2065⟩,⟨(R u63 Z3025 63),(R Z7285 u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z273 u38 38),(R Z4300 u86 86),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u24 Z1192 24),(R Z5576 u90 90),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2343,Z6806,Z2343,Z2343⟩,⟨Z3219,Z7608,Z3219,Z3219⟩⟩,⟨⟨(R Z483 u42 42),Z4720,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u96 Z1439 96),Z6068,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u113 Z2532 113),Z7026,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3418⟩,⟨⟨Z680,(R Z4946 u86 86),Z680,Z680⟩,⟨(R u100 Z1799 100),Z6288,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u102 Z2782 102),(R Z7183 u108 108),(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3690⟩⟩,⟨⟨⟨Z88,Z4038,Z88,Z88⟩,⟨Z1023,(R Z5408 u86 86),Z1023,Z1023⟩,⟨(R u106 Z2112 106),Z6651,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3083,(R Z7355 u98 98),Z3083,Z3083⟩⟩,⟨⟨(R u79 Z335 79),Z4348,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1285 u90 90),Z5834,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u102 Z2382 102),Z6892,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3241 63),Z7652,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z543 79),Z4764,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1500,Z6112,Z1500,Z1500⟩,⟨(R u116 (R u113 Z2568 113) 116),Z7055,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,Z3465⟩,⟨⟨Z717,Z4988,Z717,Z717⟩,⟨(R u102 Z1900 102),Z6420,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 Z2847 127),Z7216,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3741⟩⟩,⟨⟨⟨Z146,Z4106,Z146,Z146⟩,⟨(R u24 Z1080 24),(R Z5429 u90 90),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R (R u106 (R Z2188 u98 98) 106) u108 108),Z6714,(R (R u106 (R Z2188 u98 98) 106) u108 108),(R (R u106 (R Z2188 u98 98) 106) u108 108)⟩,⟨(R u63 Z3127 63),(R Z7434 u98 98),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z383,(R Z4412 u90 90),Z383,Z383⟩,⟨Z1308,Z5960,Z1308,Z1308⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6921,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3267 63),(R Z7695 u98 98),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z586,Z4805,Z586,Z586⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6167,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2635 113),Z7101,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3574⟩,⟨⟨(R u79 Z751 79),(R Z5084 u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1966 102),Z6497,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u49 Z2921 49),Z7239,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3873,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z878 20),(R Z5324 u86 86),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z2030,Z6571,Z2030,Z2030⟩,⟨(R Z2989 u42 42),Z7266,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4256 u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1168,Z5506,Z1168,Z1168⟩,⟨(R (R Z2266 u36 36) u42 42),Z6760,(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨Z3197,Z7576,Z3197,Z3197⟩⟩,⟨⟨(R u65 Z447 65),Z4684,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1397,Z6027,Z1397,Z1397⟩,⟨(R u49 Z2514 49),Z6983,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3325,(R (R Z7754 u98 98) u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z645 79),Z4894,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1737 u38 38) u42 42),Z6228,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2739 113),Z7157,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3986 u86 86),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z967 u84 84),(R Z5360 u86 86),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u102 Z2070 102),Z6615,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u127 Z3045 127),Z7292,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z284,(R Z4304 u86 86),Z284,Z284⟩,⟨(R u24 (R u20 Z1201 20) 24),(R Z5584 u90 90),(R u24 (R u20 Z1201 20) 24),(R u24 (R u20 Z1201 20) 24)⟩,⟨Z2348,Z6822,Z2348,Z2348⟩,⟨Z3224,Z7622,Z3224,Z3224⟩⟩,⟨⟨(R u106 Z489 106),Z4733,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1471,Z6076,Z1471,Z1471⟩,⟨(R u113 Z2536 113),Z7037,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3434⟩,⟨⟨Z691,(R Z4950 u86 86),Z691,Z691⟩,⟨(R u100 Z1851 100),(R Z6312 u98 98),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u102 Z2796 102),Z7189,(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3697⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4052,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1045,(R Z5412 u86 86),Z1045,Z1045⟩,⟨(R u106 Z2119 106),Z6667,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R Z3095 u52 52),Z7381,(R Z3095 u52 52),(R Z3095 u52 52)⟩⟩,⟨⟨(R u79 Z344 79),Z4356,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1294,Z5857,Z1294,Z1294⟩,⟨(R u106 Z2387 106),Z6902,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u127 Z3250 127),(R Z7662 u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4786 u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1509,(R Z6132 u98 98),Z1509,Z1509⟩,⟨(R u113 Z2574 113),Z7064,(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3495⟩,⟨⟨(R Z721 u80 80),Z5043,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1911,(R Z6432 u108 108),Z1911,Z1911⟩,⟨Z2855,Z7221,Z2855,Z2855⟩,Z3756⟩⟩,⟨⟨⟨Z172,Z4116,Z172,Z172⟩,⟨Z1085,Z5439,Z1085,Z1085⟩,⟨Z2193,Z6729,Z2193,Z2193⟩,⟨(R u127 Z3152 127),(R Z7439 u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4448,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1341,Z5980,Z1341,Z1341⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6936 u98 98),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3291 127),Z7706,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z591,Z4810,Z591,Z591⟩,⟨(R u96 (R (R Z1654 u88 88) u95 95) 96),Z6184,(R u96 (R (R Z1654 u88 88) u95 95) 96),(R u96 (R (R Z1654 u88 88) u95 95) 96)⟩,⟨(R u116 (R u100 Z2685 100) 116),Z7111,(R u116 (R u100 Z2685 100) 116),(R u116 (R u100 Z2685 100) 116)⟩,Z3589⟩,⟨⟨(R u15 Z759 15),(R Z5088 u90 90),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u102 (R Z1973 u98 98) 102),Z6532,(R u102 (R Z1973 u98 98) 102),(R u102 (R Z1973 u98 98) 102)⟩,⟨(R u49 Z2932 49),(R Z7243 u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3878,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5332 u86 86) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2050,Z6580,Z2050,Z2050⟩,⟨(R u106 Z2994 106),(R Z7273 u108 108),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4266 u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1177 u88 88) u95 95),(R Z5518 u90 90),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2312,Z6767,Z2312,Z2312⟩,⟨Z3203,Z7587,Z3203,Z3203⟩⟩,⟨⟨Z455,Z4694,Z455,Z455⟩,⟨Z1404,Z6036,Z1404,Z1404⟩,⟨(R u49 Z2524 49),(R Z6987 u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3359,(R Z7768 u98 98),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z656 79),Z4901,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1784,Z6248,Z1784,Z1784⟩,⟨Z2753,(R Z7166 u108 108),Z2753,Z2753⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3992,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u20 Z973 20),(R Z5393 u86 86),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u100 Z2075 100),Z6631,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u127 Z3056 127),Z7320,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4312 u86 86),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1259,Z5683,Z1259,Z1259⟩,⟨Z2364,Z6837,Z2364,Z2364⟩,⟨Z3228,Z7632,Z3228,Z3228⟩⟩,⟨⟨(R u106 Z500 106),Z4746,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1481,Z6087,Z1481,Z1481⟩,⟨(R u113 Z2540 113),Z7042,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3451⟩,⟨⟨Z696,Z4964,Z696,Z696⟩,⟨Z1871,(R Z6332 u108 108),Z1871,Z1871⟩,⟨(R u63 Z2815 63),Z7193,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4064,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1064,(R Z5416 u86 86),Z1064,Z1064⟩,⟨(R u106 Z2169 106),(R Z6676 u108 108),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3101,Z7397,Z3101,Z3101⟩⟩,⟨⟨(R u24 Z356 24),Z4366,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1298,Z5869,Z1298,Z1298⟩,⟨(R u106 (R u102 Z2391 102) 106),(R Z6907 u98 98),(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨(R u127 Z3255 127),(R Z7678 u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z562,(R Z4794 u86 86),Z562,Z562⟩,⟨Z1519,Z6143,Z1519,Z1519⟩,⟨(R u49 Z2608 49),Z7076,(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3524⟩,⟨⟨(R u15 Z731 15),Z5054,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u102 Z1952 102),(R Z6456 u98 98),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u116 Z2886 116),Z7227,(R u116 Z2886 116),(R u116 Z2886 116)⟩,Z3761⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4130,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u24 Z1089 24),Z5451,(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2214,Z6735,Z2214,Z2214⟩,⟨(R u127 Z3163 127),Z7472,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z411 1),Z4468,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1366,Z5995,Z1366,Z1366⟩,⟨Z2475,(R Z6941 u108 108),Z2475,Z2475⟩,⟨(R u127 Z3295 127),Z7721,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z605,(R Z4820 u90 90),Z605,Z605⟩,⟨Z1659,(R Z6196 u98 98),Z1659,Z1659⟩,⟨Z2700,Z7117,Z2700,Z2700⟩,Z3596⟩,⟨⟨(R u15 Z765 15),Z5099,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1978,(R Z6540 u98 98),Z1978,Z1978⟩,⟨(R u113 Z2947 113),(R Z7248 u98 98),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3858,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5187,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2002,(R (R Z6552 u98 98) u108 108),Z2002,Z2002⟩,⟨(R u113 Z2958 113),(R Z7256 u98 98),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4168,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1094,Z5497,Z1094,Z1094⟩,⟨Z2241,Z6748,Z2241,Z2241⟩,⟨Z3177,Z7488,Z3177,Z3177⟩⟩,⟨⟨(R u1 Z426 1),Z4634,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1388 u95 95),Z6008,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R (R Z2502 u80 80) u108 108),Z6962,(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,⟨(R u127 (R u96 Z3300 96) 127),(R Z7733 u98 98),(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4877,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6208,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2717 49),Z7127,(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3883,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z926 20),(R (R Z5339 u86 86) u90 90),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u102 Z2060 102),Z6596,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R Z3013 u90 90),Z7281,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4294 u86 86),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u24 Z1186 24),(R Z5573 u90 90),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2338,Z6778,Z2338,Z2338⟩,⟨Z3214,Z7601,Z3214,Z3214⟩⟩,⟨⟨Z476,Z4712,Z476,Z476⟩,⟨(R u96 Z1426 96),(R Z6063 u98 98),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u113 Z2529 113),Z7003,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3412,(R Z7808 u108 108),Z3412,Z3412⟩⟩,⟨⟨Z669,(R Z4937 u86 86),Z669,Z669⟩,⟨Z1791,Z6272,Z1791,Z1791⟩,⟨(R Z2778 u38 38),Z7177,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4028,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 (R u20 Z982 20) 24),(R Z5405 u86 86),(R u24 (R u20 Z982 20) 24),(R u24 (R u20 Z982 20) 24)⟩,⟨(R Z2107 u42 42),Z6640,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3068,(R Z7338 u108 108),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z328 79),Z4322,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1280,Z5828,Z1280,Z1280⟩,⟨(R u106 (R u102 Z2379 102) 106),(R Z6876 u108 108),(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨(R u63 Z3237 63),(R Z7645 u98 98),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4752 u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1496 u95 95),Z6100,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u49 Z2549 49),Z7051,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3460⟩,⟨⟨Z714,(R Z4976 u90 90),Z714,Z714⟩,⟨(R Z1896 u38 38),(R Z6411 u98 98),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2840 127),Z7200,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4098,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z1077 24),(R Z5425 u90 90),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R (R u106 Z2185 106) u108 108),Z6696,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u116 Z3115 116),(R Z7429 u108 108),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u24 Z372 24),(R Z4400 u90 90),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1305,(R Z5914 u98 98),Z1305,Z1305⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6913,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3264,(R Z7688 u98 98),Z3264,Z3264⟩⟩,⟨⟨Z581,(R Z4799 u90 90),Z581,Z581⟩,⟨(R u96 Z1542 96),Z6156,(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R u116 (R u113 Z2624 113) 116),Z7096,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,Z3564⟩,⟨⟨(R u79 Z747 79),(R Z5080 u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1960 102),Z6480,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R Z2909 u88 88),Z7236,(R Z2909 u88 88),(R Z2909 u88 88)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3863,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5321 u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2027,(R Z6564 u98 98),Z2027,Z2027⟩,⟨Z2978,(R Z7260 u108 108),Z2978,Z2978⟩⟩,⟨⟨(R u1 Z213 1),Z4184,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u24 Z1130 24),Z5503,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2261,Z6753,Z2261,Z2261⟩,⟨Z3194,Z7571,Z3194,Z3194⟩⟩,⟨⟨(R u65 Z440 65),Z4676,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1393 u95 95),Z6023,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u49 Z2509 49),Z6976,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3321,(R Z7742 u98 98),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z622 15),Z4890,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z6219,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2732 113),Z7137,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3976,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z964 u84 84),(R Z5349 u86 86),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u102 (R u100 Z2067 100) 102),Z6604,(R u102 (R u100 Z2067 100) 102),(R u102 (R u100 Z2067 100) 102)⟩,⟨(R u63 Z3036 63),(R Z7286 u108 108),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z275,(R Z4301 u86 86),Z275,Z275⟩,⟨(R u24 (R u20 Z1194 20) 24),(R Z5581 u90 90),(R u24 (R u20 Z1194 20) 24),(R u24 (R u20 Z1194 20) 24)⟩,⟨Z2344,Z6812,Z2344,Z2344⟩,⟨Z3221,Z7611,Z3221,Z3221⟩⟩,⟨⟨(R Z484 u42 42),Z4724,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R (R Z1444 u84 84) u90 90),Z6071,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u113 Z2533 113),(R Z7029 u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3420⟩,⟨⟨Z688,(R Z4947 u86 86),Z688,Z688⟩,⟨(R u100 Z1800 100),Z6292,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2790,Z7184,Z2790,Z2790⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4040,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1025,(R Z5409 u86 86),Z1025,Z1025⟩,⟨(R u106 Z2113 106),Z6652,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3087,(R (R Z7357 u98 98) u108 108),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z340 79),Z4350,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1286 u90 90),Z5835,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u102 Z2383 102),Z6895,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3247 63),(R Z7655 u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z544 79),Z4765,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1506,Z6120,Z1506,Z1506⟩,⟨(R u116 (R u113 Z2569 113) 116),Z7060,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,Z3467⟩,⟨⟨(R Z718 u80 80),Z5030,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u102 Z1901 102),Z6423,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u127 Z2849 127),(R Z7217 u98 98),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3742⟩⟩,⟨⟨⟨(R u20 Z155 20),Z4108,(R u20 Z155 20),(R u20 Z155 20)⟩,⟨Z1081,(R Z5430 u90 90),Z1081,Z1081⟩,⟨Z2189,Z6716,Z2189,Z2189⟩,⟨(R u63 Z3128 63),Z7435,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z392,(R Z4414 u90 90),Z392,Z392⟩,⟨Z1309,Z5963,Z1309,Z1309⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6925,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3269 63),Z7697,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z588,Z4807,Z588,Z588⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6168,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2636 113),(R Z7102 u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3575⟩,⟨⟨(R u79 Z753 79),(R Z5085 u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 Z1970 102),Z6507,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u49 Z2926 49),Z7240,(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3874,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z889,(R Z5325 u86 86),Z889,Z889⟩,⟨Z2038,Z6572,Z2038,Z2038⟩,⟨(R Z2990 u42 42),(R Z7267 u108 108),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4258 u86 86) u90 90),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1171,Z5507,Z1171,Z1171⟩,⟨(R (R Z2268 u36 36) u42 42),Z6762,(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨Z3199,Z7577,Z3199,Z3199⟩⟩,⟨⟨(R u65 Z449 65),Z4686,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1398,Z6028,Z1398,Z1398⟩,⟨(R u49 Z2515 49),Z6984,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3326,(R Z7758 u98 98),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z646 79),Z4896,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1765,Z6231,Z1765,Z1765⟩,⟨(R u113 Z2743 113),(R Z7158 u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3987 u86 86),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z969,(R Z5361 u86 86),Z969,Z969⟩,⟨(R u102 Z2071 102),Z6616,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u127 Z3049 127),Z7296,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u102 Z286 102),(R Z4306 u86 86),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1235,(R Z5586 u90 90),Z1235,Z1235⟩,⟨Z2351,(R Z6824 u108 108),Z2351,Z2351⟩,⟨Z3225,(R Z7623 u108 108),Z3225,Z3225⟩⟩,⟨⟨(R u106 Z492 106),(R Z4735 u86 86),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1478,Z6079,Z1478,Z1478⟩,⟨(R u113 Z2537 113),Z7038,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3436⟩,⟨⟨Z692,(R Z4951 u86 86),Z692,Z692⟩,⟨(R u116 (R u100 Z1854 100) 116),Z6315,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R Z2801 u86 86),Z7190,(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3701⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4058 u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1046,(R Z5413 u86 86),Z1046,Z1046⟩,⟨Z2121,Z6668,Z2121,Z2121⟩,⟨(R Z3096 u52 52),Z7382,(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨(R u79 Z346 79),Z4358,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1295,Z5859,Z1295,Z1295⟩,⟨(R u102 Z2388 102),Z6904,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3251 127),(R Z7668 u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4787 u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1510,Z6135,Z1510,Z1510⟩,⟨(R u113 Z2576 113),Z7067,(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3496⟩,⟨⟨(R u15 Z726 15),Z5044,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1912,Z6436,Z1912,Z1912⟩,⟨Z2859,(R Z7222 u108 108),Z2859,Z2859⟩,Z3758⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4120,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1086,Z5440,Z1086,Z1086⟩,⟨Z2197,Z6730,Z2197,Z2197⟩,⟨(R u127 Z3153 127),Z7442,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4456,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1362,Z5984,Z1362,Z1362⟩,⟨Z2454,Z6937,Z2454,Z2454⟩,⟨(R u127 Z3292 127),(R Z7707 u108 108),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z593,Z4811,Z593,Z593⟩,⟨(R u96 (R (R Z1655 u80 80) u95 95) 96),Z6188,(R u96 (R (R Z1655 u80 80) u95 95) 96),(R u96 (R (R Z1655 u80 80) u95 95) 96)⟩,⟨(R u116 (R u100 Z2687 100) 116),Z7112,(R u116 (R u100 Z2687 100) 116),(R u116 (R u100 Z2687 100) 116)⟩,Z3591⟩,⟨⟨(R u15 Z760 15),Z5089,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 (R Z1975 u98 98) 102),(R Z6535 u98 98),(R u102 (R Z1975 u98 98) 102),(R u102 (R Z1975 u98 98) 102)⟩,⟨(R u113 Z2940 113),Z7244,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3879,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z915 u86 86) u90 90),(R (R Z5334 u86 86) u90 90),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z6583 u108 108),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u106 Z2997 106),Z7274,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4268 u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1179 u88 88) u95 95),(R Z5560 u90 90),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2313,Z6772,Z2313,Z2313⟩,⟨Z3208,(R Z7588 u98 98),Z3208,Z3208⟩⟩,⟨⟨Z459,Z4696,Z459,Z459⟩,⟨(R u20 Z1408 20),Z6039,(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R u113 Z2525 113),Z6990,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3378,Z7775,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z657 79),Z4902,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1786 u36 36),(R Z6256 u98 98),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2768,Z7172,Z2768,Z2768⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3996 u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 (R u20 Z975 20) 24),(R Z5394 u86 86),(R u24 (R u20 Z975 20) 24),(R u24 (R u20 Z975 20) 24)⟩,⟨Z2076,Z6632,Z2076,Z2076⟩,⟨(R u127 Z3057 127),Z7325,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z300,(R Z4314 u90 90),Z300,Z300⟩,⟨Z1260,Z5823,Z1260,Z1260⟩,⟨(R (R Z2369 u38 38) u42 42),Z6838,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3229,(R Z7638 u108 108),Z3229,Z3229⟩⟩,⟨⟨(R u106 Z503 106),Z4747,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1482,Z6088,Z1482,Z1482⟩,⟨Z2541,Z7044,Z2541,Z2541⟩,Z3452⟩,⟨⟨Z697,(R Z4971 u90 90),Z697,Z697⟩,⟨Z1886,Z6336,Z1886,Z1886⟩,⟨(R u63 Z2824 63),Z7195,(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4068 u90 90),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1070 u86 86),(R Z5417 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u106 Z2172 106),(R Z6684 u108 108),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u116 Z3106 116),Z7411,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u24 Z359 24),Z4368,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1299,Z5874,Z1299,Z1299⟩,⟨(R u106 (R u102 Z2392 102) 106),Z6908,(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨(R u127 Z3257 127),(R Z7680 u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z565,(R Z4795 u86 86),Z565,Z565⟩,⟨Z1520,Z6144,Z1520,Z1520⟩,⟨(R u49 Z2610 49),(R Z7077 u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3536⟩,⟨⟨(R u15 Z732 15),(R Z5073 u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u102 Z1953 102),Z6460,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2888,Z7231,Z2888,Z2888⟩,Z3762⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4132,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u24 Z1090 24),Z5484,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨(R Z2236 u108 108),Z6736,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3164 127),Z7478,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4492,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1369,Z5996,Z1369,Z1369⟩,⟨Z2476,Z6944,Z2476,Z2476⟩,⟨(R u127 Z3296 127),Z7722,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4822 u90 90),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6199,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2705 49),Z7119,(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3613⟩,⟨⟨(R u15 Z767 15),Z5100,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1980,(R Z6543 u98 98),Z1980,Z1980⟩,⟨(R u113 Z2952 113),(R Z7250 u98 98),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3848⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28196 ok28196)
