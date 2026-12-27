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
private def s28771 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195245) (lf 57349) (lf 57349)) (node (lf 352291) (lf 9150422813661565763608) (lf 352291) (lf 352291)) (node (lf 8781650092566125265038) (lf 1004413779926663224) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7718199347) (lf 828743701202665492) (lf 7718199347) (lf 7718199347))) (node (node (lf 684626317392527492) (lf 878301993096364056) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 131403384971407) (lf 8265123225404600696878) (lf 131403384971407) (lf 131403384971407)) (node (lf 1108007568553853078) (lf 1099008059235991647) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8255135803) (lf 7748461263454904713252) (lf 8255135803) (lf 8255135803))) (node (node (lf 5570224147) (lf 1116999922454822970) (lf 5570224147) (lf 5570224147)) (node (lf 31339772813337) (lf 122606552866852) (lf 31339772813337) (lf 31339772813337)) (node (lf 106390194929471084095537184) (lf 7674674271766769500168) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 17249050865) (lf 1098969576328691750) (lf 17249050865) (lf 17249050865))) (node (node (lf 1269787) (lf 927820693310439440) (lf 1269787) (lf 1269787)) (node (lf 1630279) (lf 1004418175557320724) (lf 1630279) (lf 1630279)) (node (lf 7315742795) (lf 7674674273965792755724) (lf 7315742795) (lf 7315742795)) (node (lf 3391803) (lf 945857082321043512) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597575) (lf 3424633) (lf 1597575) (lf 1597575)) (node (lf 127005875364007) (lf 9298275989428408090648) (lf 127005875364007) (lf 127005875364007)) (node (lf 14027448465) (lf 114355585286212) (lf 14027448465) (lf 14027448465)) (node (lf 66528306044981) (lf 1098959680724041748) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 13624500363) (lf 963877533110681628) (lf 13624500363) (lf 13624500363)) (node (lf 92487031319405306755432466) (lf 1008919572671742004) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 104576584825608357357895706) (lf 6936642379230459625480) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727329366077) (lf 1098968476817063972) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 29139004497941) (lf 1008926174237950042) (lf 29139004497941) (lf 29139004497941)) (node (lf 94905178124558541550600218) (lf 122604673859592) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1925349) (lf 909801896486141960) (lf 1925349) (lf 1925349)) (node (lf 3326211) (lf 936842186350690346) (lf 3326211) (lf 3326211))) (node (node (lf 33537051025421) (lf 9150422809263519252496) (lf 33537051025421) (lf 33537051025421)) (node (lf 14027382921) (lf 891802892548751396) (lf 14027382921) (lf 14027382921)) (node (lf 68727060930661) (lf 9002947933666353479692) (lf 68727060930661) (lf 68727060930661)) (node (lf 3260743) (lf 891816085010546748) (lf 3260743) (lf 3260743)))) (node (node (node (lf 9463472261) (lf 3506559) (lf 9463472261) (lf 9463472261)) (node (lf 1333096278577676296) (lf 8264979100320919928860) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 14698602707) (lf 122608834773062) (lf 14698602707) (lf 14698602707)) (node (lf 7986896951) (lf 8707854076080038838292) (lf 7986896951) (lf 7986896951))) (node (node (lf 1171471) (lf 1080959579020197934) (lf 1171471) (lf 1171471)) (node (lf 64324987412501) (lf 1135043453861691444) (lf 64324987412501) (lf 64324987412501)) (node (lf 53332555816989) (lf 8117306057544056471560) (lf 53332555816989) (lf 53332555816989)) (node (lf 9445872513900345131196) (lf 945846087607533604) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10268893331) (lf 684626311687372816) (lf 10268893331) (lf 10268893331)) (node (lf 1423205656064065564) (lf 1004392886252634124) (lf 1423205656064065564) (lf 1423205656064065564)) (node (lf 7315693637) (lf 6936642381429482881036) (lf 7315693637) (lf 7315693637)) (node (lf 3424537) (lf 846774591044419634) (lf 3424537) (lf 3424537))) (node (node (lf 103914386137229) (lf 9298167898639304491024) (lf 103914386137229) (lf 103914386137229)) (node (lf 129207314800843) (lf 122606687125542) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584211023) (lf 8707601874500905631764) (lf 7584211023) (lf 7584211023)) (node (lf 3162451) (lf 990895278289256508) (lf 3162451) (lf 3162451)))) (node (node (node (lf 11208302727) (lf 927848735286345744) (lf 11208302727) (lf 11208302727)) (node (lf 15906201741) (lf 1080959575597154350) (lf 15906201741) (lf 15906201741)) (node (lf 16376365204) (lf 990906273606893648) (lf 16376365204) (lf 16376365204)) (node (lf 66528305946681) (lf 765702102512386084) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1140973577) (lf 138551552344116) (lf 1140973577) (lf 1140973577)) (node (lf 93696104730989123407855654) (lf 8265105228598277226574) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1810589) (lf 7674611221371986198536) (lf 1810589) (lf 1810589)) (node (lf 2105567) (lf 8707664934791293583398) (lf 2105567) (lf 2105567))) (node (node (lf 48930482233353) (lf 8264843985735028801552) (lf 48930482233353) (lf 48930482233353)) (node (lf 17181409464) (lf 1062926485121916940) (lf 17181409464) (lf 17181409464)) (node (lf 2023655) (lf 6272640659568023879692) (lf 2023655) (lf 2023655)) (node (lf 3424553) (lf 8707800049377184710706) (lf 3424553) (lf 3424553))) (node (node (lf 86441664369572614215221262) (lf 8264925054926368129048) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 129756332376204) (lf 1098971775352168490) (lf 129756332376204) (lf 129756332376204)) (node (lf 7584211053) (lf 8707628896098669903892) (lf 7584211053) (lf 7584211053)) (node (lf 3178845) (lf 1098993765584617540) (lf 3178845) (lf 3178845))))) (node (node (node (node (lf 90119) (lf 3342701) (lf 90119) (lf 90119)) (node (lf 1400995) (lf 8855364980474223640600) (lf 1400995) (lf 1400995)) (node (lf 53331750412305) (lf 1004423675531460664) (lf 53331750412305) (lf 53331750412305)) (node (lf 16443662515) (lf 7305757411287486660628) (lf 16443662515) (lf 16443662515))) (node (node (lf 2885787659) (lf 963877532842246168) (lf 2885787659) (lf 2885787659)) (node (lf 130853629149326) (lf 9298167915131978907694) (lf 130853629149326) (lf 130853629149326)) (node (lf 66526426882073) (lf 6567671468958578475016) (lf 66526426882073) (lf 66526426882073)) (node (lf 16980598971) (lf 9002839860469435924516) (lf 16980598971) (lf 16980598971))) (node (node (lf 10134659219) (lf 1008919579315667022) (lf 10134659219) (lf 10134659219)) (node (lf 66524279136281) (lf 630578720997998600) (lf 66524279136281) (lf 66524279136281)) (node (lf 140752589668572) (lf 8707691939896383438856) (lf 140752589668572) (lf 140752589668572)) (node (lf 2105593) (lf 9002947947960004640806) (lf 2105593) (lf 2105593))) (node (node (lf 10537361555) (lf 1080943082922737680) (lf 10537361555) (lf 10537361555)) (node (lf 12027736550504854511682) (lf 1062930883168428052) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7181262891) (lf 7305757406889440149516) (lf 7181262891) (lf 7181262891)) (node (lf 3244349) (lf 891813887195267128) (lf 3244349) (lf 3244349)))) (node (node (node (lf 7158066364012550996100) (lf 3187075) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1035923583015338118) (lf 7895990175650529263644) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1712273) (lf 14965997636) (lf 1712273) (lf 1712273)) (node (lf 13724936103172250566708) (lf 7748542319452104507412) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 1206980094170578948) (lf 1080971123422527516) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1089973376620322978) (lf 1008923970718318644) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 121510733373595) (lf 8707529810309797806088) (lf 121510733373595) (lf 121510733373595)) (node (lf 114852675792889672658288700) (lf 891802892078989348) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10268876947) (lf 1117012567442522202) (lf 10268876947) (lf 10268876947)) (node (lf 138001394393259) (lf 936823495659749384) (lf 138001394393259) (lf 138001394393259)) (node (lf 1925351) (lf 9002902895471056437256) (lf 1925351) (lf 1925351)) (node (lf 3244301) (lf 9002956957358282653738) (lf 3244301) (lf 3244301))) (node (node (lf 51129237020685) (lf 9150512881256066826256) (lf 51129237020685) (lf 51129237020685)) (node (lf 1663051) (lf 936838888822538276) (lf 1663051) (lf 1663051)) (node (lf 1639378441399517284) (lf 9003074034455920082956) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3244363) (lf 1062952873400762428) (lf 3244363) (lf 3244363)))) (node (node (node (lf 11074117765) (lf 734172510832263184) (lf 11074117765) (lf 11074117765)) (node (lf 10994736874783047434250) (lf 8265105201110486532124) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14698569875) (lf 1098987168514957382) (lf 14698569875) (lf 14698569875)) (node (lf 16712130803) (lf 747687702660694052) (lf 16712130803) (lf 16712130803))) (node (node (lf 9731956875) (lf 107214597963828) (lf 9731956875) (lf 9731956875)) (node (lf 31339638464533) (lf 8855401025763917086774) (lf 31339638464533) (lf 31339638464533)) (node (lf 1567305453124927516) (lf 6789149491433807593480) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 9445872510601273245884) (lf 1062939679261392932) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 12282159251) (lf 7895891089861657165840) (lf 12282159251) (lf 12282159251)) (node (lf 12685107357) (lf 1004400582834143244) (lf 12685107357) (lf 12685107357)) (node (lf 6778560549) (lf 7748299120674179547148) (lf 6778560549) (lf 6778560549)) (node (lf 3440925) (lf 891810587452407858) (lf 3440925) (lf 3440925))) (node (node (lf 846763051944411276) (lf 6420169582758764707864) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 14832771275) (lf 122606687289382) (lf 14832771275) (lf 14832771275)) (node (lf 7449731119) (lf 6789149498030877360148) (lf 7449731119) (lf 7449731119)) (node (lf 3408215) (lf 9003074060844199149628) (lf 3408215) (lf 3408215)))) (node (node (node (lf 11208417415) (lf 1008895936393117712) (lf 11208417415) (lf 11208417415)) (node (lf 15906349197) (lf 8855256906177794457646) (lf 15906349197) (lf 15906349197)) (node (lf 48934106587159) (lf 122609640079442) (lf 48934106587159) (lf 48934106587159)) (node (lf 13872528070710259286072) (lf 801730898189238308) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 44531361882121) (lf 981891933365026870) (lf 44531361882121) (lf 44531361882121)) (node (lf 101717107957911) (lf 9298167932724164952142) (lf 101717107957911) (lf 101717107957911)) (node (lf 794719) (lf 6936777487219280986120) (lf 794719) (lf 794719)) (node (lf 2023663) (lf 7674674288259443916838) (lf 2023663) (lf 2023663))) (node (node (lf 84628054252196339615170568) (lf 783705503489703952) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 565315) (lf 1004393986301149204) (lf 565315) (lf 565315)) (node (lf 16040911015) (lf 7305658327697637818380) (lf 16040911015) (lf 16040911015)) (node (lf 3326251) (lf 9002956961756329164850) (lf 3326251) (lf 3326251))) (node (node (lf 1237135) (lf 819738698689445912) (lf 1237135) (lf 1237135)) (node (lf 44535523139655) (lf 122607492431922) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175194349) (lf 801722102096216084) (lf 16175194349) (lf 16175194349)) (node (lf 3318163) (lf 1062970465587003460) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1106053) (lf 3178869) (lf 1106053) (lf 1106053)) (node (lf 6778429477) (lf 8265123213309972791320) (lf 6778429477) (lf 6778429477)) (node (lf 1513262256791076880) (lf 891816085010505788) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16846315699) (lf 8117414150532183326740) (lf 16846315699) (lf 16846315699))) (node (node (lf 9597722763) (lf 1080971123154092056) (lf 9597722763) (lf 9597722763)) (node (lf 925743) (lf 1008906378532012084) (lf 925743) (lf 925743)) (node (lf 1549304248486510616) (lf 7674476113383164837896) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 16846250171) (lf 9002857874867945439268) (lf 16846250171) (lf 16846250171))) (node (node (lf 12013723795) (lf 1135020368882270286) (lf 12013723795) (lf 12013723795)) (node (lf 8120639513) (lf 738665112055087112) (lf 8120639513) (lf 8120639513)) (node (lf 876645) (lf 7453331357280361742344) (lf 876645) (lf 876645)) (node (lf 3162371) (lf 9003074048749571244070) (lf 3162371) (lf 3162371))) (node (node (lf 12550627475) (lf 8264961079325340647440) (lf 12550627475) (lf 12550627475)) (node (lf 98531217821735768159698950) (lf 1004393987374891044) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906726059) (lf 9002857861673805905932) (lf 15906726059) (lf 15906726059)) (node (lf 3195205) (lf 936849883469054008) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2483101701) (lf 3416479) (lf 2483101701) (lf 2483101701)) (node (lf 3825524773) (lf 963856087936040988) (lf 3825524773) (lf 3825524773)) (node (lf 15101206673) (lf 129757338239044) (lf 15101206673) (lf 15101206673)) (node (lf 16980582645) (lf 8707800032884510294036) (lf 16980582645) (lf 16980582645))) (node (node (lf 10537246859) (lf 107214061076526) (lf 10537246859) (lf 10537246859)) (node (lf 31339638579237) (lf 1008926169741606964) (lf 31339638579237) (lf 31339638579237)) (node (lf 138003407790235) (lf 6789140484234552836104) (lf 138003407790235) (lf 138003407790235)) (node (lf 139105067245805) (lf 909817290588504100) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10537312389) (lf 1117015865977405536) (lf 10537312389) (lf 10537312389)) (node (lf 1126003273486450842) (lf 990866691188293640) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1990891) (lf 9002947931467330224136) (lf 1990891) (lf 1990891)) (node (lf 3391763) (lf 828760192534904882) (lf 3391763) (lf 3391763))) (node (node (lf 85837127537679366701088780) (lf 8855401004873196158992) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12175328513094792527882) (lf 990882084351082532) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1941739) (lf 6936714443421567451156) (lf 1941739) (lf 1941739)) (node (lf 3440975) (lf 9002902924058358759484) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1006706695) (lf 89619861766160) (lf 1006706695) (lf 1006706695)) (node (lf 15772016811) (lf 8855446047466539712540) (lf 15772016811) (lf 15772016811)) (node (lf 16443482323) (lf 122609103208522) (lf 16443482323) (lf 16443482323)) (node (lf 16577880279) (lf 8117315080136474017828) (lf 16577880279) (lf 16577880279))) (node (node (lf 11745222795) (lf 119859854393396) (lf 11745222795) (lf 11745222795)) (node (lf 64325524299813) (lf 8265069188806141919290) (lf 64325524299813) (lf 64325524299813)) (node (lf 16980353243) (lf 747672310840082440) (lf 16980353243) (lf 16980353243)) (node (lf 1007735) (lf 765703200681836582) (lf 1007735) (lf 1007735))) (node (node (lf 14429905047) (lf 9150269686876188377104) (lf 14429905047) (lf 14429905047)) (node (lf 2072765) (lf 909804096918732812) (lf 2072765) (lf 2072765)) (node (lf 16443613413) (lf 6567779557548658819084) (lf 16443613413) (lf 16443613413)) (node (lf 3408159) (lf 1098976173398458418) (lf 3408159) (lf 3408159))) (node (node (lf 990895282651824268) (lf 8855139800492854706200) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 14832722061) (lf 1004400584847409194) (lf 14832722061) (lf 14832722061)) (node (lf 16175194287) (lf 7674593213570546450452) (lf 16175194287) (lf 16175194287)) (node (lf 3211609) (lf 108857557303364) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1677795333) (lf 1116982327450206224) (lf 1677795333) (lf 1677795333)) (node (lf 129754989936780) (lf 8855274920576303972398) (lf 129754989936780) (lf 129754989936780)) (node (lf 47834326425623) (lf 1099000918718709842) (lf 47834326425623) (lf 47834326425623)) (node (lf 17249018101) (lf 7748434241857140441124) (lf 17249018101) (lf 17249018101))) (node (node (lf 79724190736521) (lf 1116999922186387510) (lf 79724190736521) (lf 79724190736521)) (node (lf 100617327796375) (lf 8855446079352376918102) (lf 100617327796375) (lf 100617327796375)) (node (lf 1843423) (lf 7674647250169005228040) (lf 1843423) (lf 1843423)) (node (lf 2105473) (lf 7674692302657953431590) (lf 2105473) (lf 2105473))) (node (node (lf 101715094462613) (lf 7895990169053459496976) (lf 101715094462613) (lf 101715094462613)) (node (lf 1630403) (lf 846758098034458644) (lf 1630403) (lf 1630403)) (node (lf 2040039) (lf 8707610877302113878028) (lf 2040039) (lf 2040039)) (node (lf 3326259) (lf 8707854092572713254962) (lf 3326259) (lf 3326259))) (node (node (lf 2214830105) (lf 1008889885857579032) (lf 2214830105) (lf 2214830105)) (node (lf 100949364644900102929465358) (lf 1004417078058942514) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1153054011731837136) (lf 801722103438393364) (lf 1153054011731837136) (lf 1153054011731837136)) (node (lf 3473761) (lf 9002956974950468698186) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1597573) (lf 3252619) (lf 1597573) (lf 1597573)) (node (lf 3691372583) (lf 9150593950447406153752) (lf 3691372583) (lf 3691372583)) (node (lf 16174948559) (lf 108858027065412) (lf 16174948559) (lf 16174948559)) (node (lf 68727597867123) (lf 936830091722784788) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 11476787339) (lf 107212853116956) (lf 11476787339) (lf 11476787339)) (node (lf 1466419) (lf 1080966172666970164) (lf 1466419) (lf 1466419)) (node (lf 67626072694859) (lf 6124985639985762959368) (lf 67626072694859) (lf 67626072694859)) (node (lf 68727732084845) (lf 945846087204765732) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14161436819) (lf 1080981569252753494) (lf 14161436819) (lf 14161436819)) (node (lf 16711622809) (lf 828737102455177224) (lf 16711622809) (lf 16711622809)) (node (lf 942187) (lf 8117414143935113560072) (lf 942187) (lf 942187)) (node (lf 3252619) (lf 828755794488393770) (lf 3252619) (lf 3252619))) (node (node (lf 14698373275) (lf 7600896307069098344464) (lf 14698373275) (lf 14698373275)) (node (lf 15503909063) (lf 1004403882979688484) (lf 15503909063) (lf 15503909063)) (node (lf 16846250155) (lf 1062926485121695756) (lf 16846250155) (lf 16846250155)) (node (lf 3342661) (lf 990893079266000952) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630618117) (lf 3359103) (lf 4630618117) (lf 4630618117)) (node (lf 3825524745) (lf 1116978477548339228) (lf 3825524745) (lf 3825524745)) (node (lf 12470512453668972421186) (lf 1004413780866187334) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 2023543) (lf 9002956945263654748180) (lf 2023543) (lf 2023543))) (node (node (lf 1187981) (lf 963877534318641198) (lf 1187981) (lf 1187981)) (node (lf 33538661834773) (lf 1117015860944044084) (lf 33538661834773) (lf 33538661834773)) (node (lf 9224371956933029609626) (lf 7453223270889304653832) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141304224719037) (lf 936838888352776228) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1677910023) (lf 1135039060579942512) (lf 1677910023) (lf 1677910023)) (node (lf 33539064504349) (lf 1098953083654496264) (lf 33539064504349) (lf 33539064504349)) (node (lf 1597603) (lf 6051198665889813790732) (lf 1597603) (lf 1597603)) (node (lf 3293461) (lf 7748461271151486107698) (lf 3293461) (lf 3293461))) (node (node (lf 86322065875085) (lf 8855419019271705673744) (lf 86322065875085) (lf 86322065875085)) (node (lf 15772278987) (lf 1098968476817285156) (lf 15772278987) (lf 15772278987)) (node (lf 1974509) (lf 7674584206371291693076) (lf 1974509) (lf 1974509)) (node (lf 3211601) (lf 9002947960054632546364) (lf 3211601) (lf 3211601)))) (node (node (node (lf 4764917767) (lf 878301992559493136) (lf 4764917767) (lf 4764917767)) (node (lf 11476967565) (lf 837765192095268910) (lf 11476967565) (lf 11476967565)) (node (lf 16376365266) (lf 1099000918181838922) (lf 16376365266) (lf 16376365266)) (node (lf 16577650871) (lf 7305676355290286866468) (lf 16577650871) (lf 16577650871))) (node (node (lf 13892968591) (lf 131948912074804) (lf 13892968591) (lf 13892968591)) (node (lf 93091568025198314593337364) (lf 8855446063959214129210) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16980386013) (lf 6567806576947399835656) (lf 16980386013) (lf 16980386013)) (node (lf 115457138689183988937637950) (lf 6789203551122010554406) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 48929945346069) (lf 6715317483540607893520) (lf 48929945346069) (lf 48929945346069)) (node (lf 516143) (lf 76972190007308) (lf 516143) (lf 516143)) (node (lf 7449927751) (lf 7674584201973245181964) (lf 7449927751) (lf 7449927751)) (node (lf 3178789) (lf 909824987169898546) (lf 3178789) (lf 3178789))) (node (node (lf 221207) (lf 6715398552731947221016) (lf 221207) (lf 221207)) (node (lf 15906513037) (lf 936842187357421610) (lf 15906513037) (lf 15906513037)) (node (lf 16040911023) (lf 6936741465019331723284) (lf 16040911023) (lf 16040911023)) (node (lf 3391835) (lf 114355115524164) (lf 3391835) (lf 3391835)))) (node (node (node (lf 10268778631) (lf 878287699444989976) (lf 10268778631) (lf 10268778631)) (node (lf 3154468903) (lf 8265105211006091182126) (lf 3154468903) (lf 3154468903)) (node (lf 103367511432038939215052822) (lf 134155384815704) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2056315) (lf 9002812838871671652388) (lf 2056315) (lf 2056315))) (node (node (lf 114358941221000) (lf 981891933633462330) (lf 114358941221000) (lf 114358941221000)) (node (lf 1107986675685179542) (lf 8855446081551400173658) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1843297) (lf 6936804508817045258248) (lf 1843297) (lf 1843297)) (node (lf 8658034801) (lf 909818389160558630) (lf 8658034801) (lf 8658034801))) (node (node (lf 84122707067016) (lf 9150368766067990708240) (lf 84122707067016) (lf 84122707067016)) (node (lf 178125514752004) (lf 122605479165972) (lf 178125514752004) (lf 178125514752004)) (node (lf 136355549855972) (lf 7674647252368028483596) (lf 136355549855972) (lf 136355549855972)) (node (lf 3424567) (lf 9002857885863061717048) (lf 3424567) (lf 3424567))) (node (node (lf 6509830169) (lf 8264961083723387158552) (lf 6509830169) (lf 6509830169)) (node (lf 131405532717255) (lf 1062972119552196658) (lf 131405532717255) (lf 131405532717255)) (node (lf 7986896979) (lf 828743699860488212) (lf 7986896979) (lf 7986896979)) (node (lf 3162467) (lf 1062970465587003480) (lf 3162467) (lf 3162467)))))) (node (node (node (node (node (lf 90117) (lf 3244397) (lf 90117) (lf 90117)) (node (lf 417827) (lf 9297996766251510611992) (lf 417827) (lf 417827)) (node (lf 8781650092016033906830) (lf 1004418177973239864) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577896691) (lf 8707691946493453205524) (lf 16577896691) (lf 16577896691))) (node (node (lf 1138699) (lf 878304192119652376) (lf 1138699) (lf 1138699)) (node (lf 131403384938639) (lf 8855419035764380090414) (lf 131403384938639) (lf 131403384938639)) (node (lf 9076798001593970114710) (lf 1099008066416705644) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599027) (lf 828752497295687716) (lf 16980599027) (lf 16980599027))) (node (node (lf 5570256915) (lf 1135014320964337722) (lf 5570256915) (lf 5570256915)) (node (lf 66524279136309) (lf 122606687084582) (lf 66524279136309) (lf 66524279136309)) (node (lf 106390194929471084095471648) (lf 7748461248061741924360) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 17249050849) (lf 8707755006783841157158) (lf 17249050849) (lf 17249050849))) (node (node (lf 3959660571) (lf 963849490866274320) (lf 3959660571) (lf 3959660571)) (node (lf 56630687948871) (lf 122605479329812) (lf 56630687948871) (lf 56630687948871)) (node (lf 7315742763) (lf 7748461250260765179916) (lf 7315742763) (lf 7315742763)) (node (lf 3440955) (lf 101160975892536) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1204363) (lf 3449251) (lf 1204363) (lf 1204363)) (node (lf 127005875298439) (lf 783712100559470620) (lf 127005875298439) (lf 127005875298439)) (node (lf 132505178595473) (lf 122609505796164) (lf 132505178595473) (lf 132505178595473)) (node (lf 13724936103172250681444) (lf 7453376399873705295892) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1155085) (lf 981891931620196380) (lf 1155085) (lf 1155085)) (node (lf 92487031319406406267060242) (lf 1080977167783411764) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 121510733439179) (lf 666607516205088776) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727329235005) (lf 7453376408669798318116) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10182728842672787832836) (lf 1008926176385433690) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 103916399648939) (lf 891787499385962504) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990885) (lf 936823494653018120) (lf 1990885) (lf 1990885)) (node (lf 3211529) (lf 93464394498090) (lf 3211529) (lf 3211529))) (node (node (lf 18143888187405) (lf 9297996761853464100880) (lf 18143888187405) (lf 18143888187405)) (node (lf 1630345) (lf 1004411579561197604) (lf 1630345) (lf 1630345)) (node (lf 13429788193594314408036) (lf 9002956940865608237068) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3342663) (lf 936852081955340348) (lf 3342663) (lf 3342663)))) (node (node (node (lf 10000343173) (lf 3539327) (lf 10000343173) (lf 10000343173)) (node (lf 1400875) (lf 8855274910680699322396) (lf 1400875) (lf 1400875)) (node (lf 16309215443) (lf 1004423676470984774) (lf 16309215443) (lf 16309215443)) (node (lf 7986798647) (lf 9003074038853966594068) (lf 7986798647) (lf 7986798647))) (node (node (lf 3154255887) (lf 1116988376039227438) (lf 3154255887) (lf 3154255887)) (node (lf 33538930286629) (lf 8855274924974350483510) (lf 33538930286629) (lf 33538930286629)) (node (lf 68725718605853) (lf 8707601867903835865096) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445872513900345000124) (lf 8707809048879858073636) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10268893319) (lf 6715299469142098378768) (lf 10268893319) (lf 10268893319)) (node (lf 1548475) (lf 747674510333100044) (lf 1548475) (lf 1548475)) (node (lf 7315693605) (lf 666609715228344332) (lf 7315693605) (lf 7315693605)) (node (lf 3490073) (lf 846774592386596914) (lf 3490073) (lf 3490073))) (node (node (lf 121506572181645) (lf 9150666003643397701648) (lf 121506572181645) (lf 121506572181645)) (node (lf 120410416439435) (lf 1004411579695415334) (lf 120410416439435) (lf 120410416439435)) (node (lf 7584210991) (lf 9002749779680795328532) (lf 7584210991) (lf 7584210991)) (node (lf 3227987) (lf 1062952873400926268) (lf 3227987) (lf 3227987)))) (node (node (node (lf 13355786375) (lf 963859940119330832) (lf 13355786375) (lf 13355786375)) (node (lf 12684927117) (lf 1116988373152989230) (lf 12684927117) (lf 12684927117)) (node (lf 1761367) (lf 1004423677142073424) (lf 1761367) (lf 1761367)) (node (lf 13872528070710259515448) (lf 8707628904894762926116) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 44531361898505) (lf 878304194132918326) (lf 44531361898505) (lf 44531361898505)) (node (lf 93696104730989123407855638) (lf 9150548944137946316878) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16980353181) (lf 8707628889501600137224) (lf 16980353181) (lf 16980353181)) (node (lf 2056439) (lf 9002812839971183280166) (lf 2056439) (lf 2056439))) (node (node (lf 48932092846089) (lf 8855139796094808195088) (lf 48932092846089) (lf 48932092846089)) (node (lf 2097340) (lf 1098955282677751820) (lf 2097340) (lf 2097340)) (node (lf 1892551) (lf 6789149493632830849036) (lf 1892551) (lf 1892551)) (node (lf 3506473) (lf 9002947954557074407474) (lf 3506473) (lf 3506473))) (node (node (lf 1269911) (lf 8855220865286147522584) (lf 1269911) (lf 1269911)) (node (lf 129757137682572) (lf 1099000916034355242) (lf 129757137682572) (lf 129757137682572)) (node (lf 7584194641) (lf 9002776801278559600660) (lf 7584194641) (lf 7584194641)) (node (lf 3244381) (lf 120952453791812) (lf 3244381) (lf 3244381))))) (node (node (node (node (lf 155655) (lf 3285391) (lf 155655) (lf 155655)) (node (lf 1466531) (lf 9150512885654113337368) (lf 1466531) (lf 1466531)) (node (lf 62127843434513) (lf 1062950674377728056) (lf 62127843434513) (lf 62127843434513)) (node (lf 16577880275) (lf 7453331363877431509012) (lf 16577880275) (lf 16577880275))) (node (node (lf 5033271307) (lf 981891931351760920) (lf 5033271307) (lf 5033271307)) (node (lf 130853629116558) (lf 9150666020136072118318) (lf 130853629116558) (lf 130853629116558)) (node (lf 66526963769369) (lf 6789032397843495747592) (lf 66526963769369) (lf 66526963769369)) (node (lf 16846315739) (lf 846766894463025188) (lf 16846315739) (lf 16846315739))) (node (node (lf 10403094675) (lf 1080977171206242382) (lf 10403094675) (lf 10403094675)) (node (lf 3825639449) (lf 666607518017028104) (lf 3825639449) (lf 3825639449)) (node (lf 1153045214564942032) (lf 9002839845076273135624) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 17248952545) (lf 8707809049979369701414) (lf 17248952545) (lf 17248952545))) (node (node (lf 10537361547) (lf 1116971880478572560) (lf 10537361547) (lf 10537361547)) (node (lf 12027664488512300269574) (lf 1062972117538930708) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040960235) (lf 7674692288364302270476) (lf 16040960235) (lf 16040960235)) (node (lf 3350935) (lf 9002902921859335503928) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1089541) (lf 3219847) (lf 1089541) (lf 1089541)) (node (lf 1035927981061849222) (lf 8855220867485170778140) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15101206673) (lf 120952655151172) (lf 15101206673) (lf 15101206673)) (node (lf 139104933028083) (lf 909808494495481876) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1206980094371930116) (lf 1116999920441557020) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 1089971177395601554) (lf 1080981565829988404) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 138003542139035) (lf 9002677715489687502856) (lf 138003542139035) (lf 138003542139035)) (node (lf 114852675792889672121417788) (lf 8707755005684329529380) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10537312403) (lf 1135026965952036954) (lf 10537312403) (lf 10537312403)) (node (lf 138001394393243) (lf 945830694914506760) (lf 138001394393243) (lf 138001394393243)) (node (lf 1990887) (lf 8707773004689676255240) (lf 1990887) (lf 1990887)) (node (lf 3293453) (lf 1098971775352111146) (lf 3293453) (lf 3293453))) (node (node (lf 51131384569877) (lf 9298086833846011674640) (lf 51131384569877) (lf 51131384569877)) (node (lf 50033081278475) (lf 1004417077119418404) (lf 50033081278475) (lf 50033081278475)) (node (lf 1639378441600868452) (lf 6125057704176870785044) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3260747) (lf 1098981670956597308) (lf 3260747) (lf 3260747)))) (node (node (node (lf 11074183301) (lf 878287698908119056) (lf 11074183301) (lf 11074183301)) (node (lf 10994736881380117200906) (lf 8855401011470265925660) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 16309182611) (lf 1099000917913403462) (lf 16309182611) (lf 16309182611)) (node (lf 16712130791) (lf 7453232293481722200100) (lf 16712130791) (lf 16712130791))) (node (node (lf 9731956871) (lf 107214866432052) (lf 9731956871) (lf 9731956871)) (node (lf 64325255864357) (lf 8855446061760190873654) (lf 64325255864357) (lf 64325255864357)) (node (lf 15101305051) (lf 6936723444023752441864) (lf 15101305051) (lf 15101305051)) (node (lf 1056891) (lf 1098968476817227812) (lf 1056891) (lf 1056891))) (node (node (lf 14429642899) (lf 8043465042451602014224) (lf 14429642899) (lf 14429642899)) (node (lf 16980091067) (lf 76972189843468) (lf 16980091067) (lf 16980091067)) (node (lf 1941733) (lf 8707529812508821061644) (lf 1941733) (lf 1941733)) (node (lf 3490077) (lf 936846584397201458) (lf 3490077) (lf 3490077))) (node (node (lf 990878240020267148) (lf 7895909108658213191704) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15906513099) (lf 1004423674323501094) (lf 15906513099) (lf 15906513099)) (node (lf 16175194347) (lf 6936723450620822208532) (lf 16175194347) (lf 16175194347)) (node (lf 3424599) (lf 909835981346619460) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13355901063) (lf 1008913528579162128) (lf 13355901063) (lf 13355901063)) (node (lf 103365502861452) (lf 9150404811357684154414) (lf 103365502861452) (lf 103365502861452)) (node (lf 65426915254343) (lf 1062964968028889170) (lf 65426915254343) (lf 65426915254343)) (node (lf 13872528070710125068344) (lf 7305712384087305895972) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 5435957261) (lf 1008913531129298998) (lf 5435957261) (lf 5435957261)) (node (lf 135802102669491) (lf 9150666037728258162766) (lf 135802102669491) (lf 135802102669491)) (node (lf 778331) (lf 801715505026449416) (lf 778331) (lf 778331)) (node (lf 2023647) (lf 828753596807315494) (lf 2023647) (lf 2023647))) (node (node (lf 84628054252200188107210760) (lf 6715398548333900709904) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 581699) (lf 1004400583371014164) (lf 581699) (lf 581699)) (node (lf 16577781927) (lf 7453232280287582666764) (lf 16577781927) (lf 16577781927)) (node (lf 3326257) (lf 990889780731117618) (lf 3326257) (lf 3326257))) (node (node (lf 1826967) (lf 927825091356950552) (lf 1826967) (lf 1826967)) (node (lf 44535523106831) (lf 1004411580500721714) (lf 44535523106831) (lf 44535523106831)) (node (lf 16175194321) (lf 7305712375291212873748) (lf 16175194321) (lf 16175194321)) (node (lf 3375457) (lf 1099008059235991620) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1138821) (lf 3195253) (lf 1138821) (lf 1138821)) (node (lf 10773348927598900822020) (lf 8855419023669752184856) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1513271052884099088) (lf 936852082962071612) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16309182643) (lf 8707709960891962720276) (lf 16309182643) (lf 16309182643))) (node (node (lf 10403029131) (lf 1116999920173121560) (lf 10403029131) (lf 10403029131)) (node (lf 7583686673) (lf 1080963973643681844) (lf 7583686673) (lf 7583686673)) (node (lf 1549304248956297240) (lf 8707493781512778776584) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 16846119099) (lf 891802890871013412) (lf 16846119099) (lf 16846119099))) (node (node (lf 14161207443) (lf 981902379597906006) (lf 14161207443) (lf 14161207443)) (node (lf 12416639129) (lf 1004392885984198664) (lf 12416639129) (lf 12416639129)) (node (lf 942181) (lf 7674692286165279014920) (lf 942181) (lf 942181)) (node (lf 3187075) (lf 6789203553321033809962) (lf 3187075) (lf 3187075))) (node (node (lf 14698111123) (lf 8855256889685120040976) (lf 14698111123) (lf 14698111123)) (node (lf 14430101703) (lf 1004396186398179364) (lf 14430101703) (lf 14430101703)) (node (lf 16040943819) (lf 891789696731480076) (lf 16040943819) (lf 16040943819)) (node (lf 3227973) (lf 8707800052675719594040) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630585349) (lf 3441021) (lf 4630585349) (lf 4630585349)) (node (lf 2617548809) (lf 981870486713958428) (lf 2617548809) (lf 2617548809)) (node (lf 16174948497) (lf 134148203995204) (lf 16174948497) (lf 16174948497)) (node (lf 16712114405) (lf 9002947938064399990804) (lf 16712114405) (lf 16712114405))) (node (node (lf 1155211) (lf 819750800632234030) (lf 1155211) (lf 1155211)) (node (lf 31339638579221) (lf 1080983764853276724) (lf 31339638579221) (lf 31339638579221)) (node (lf 9224371956933029675210) (lf 6936714436824497684488) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139105067245789) (lf 8707773020082839044132) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 702645114753925252) (lf 1135030264486920288) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1126003273486385306) (lf 1004423672310235144) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1925315) (lf 1062924286098604040) (lf 1925315) (lf 1925315)) (node (lf 3178773) (lf 7305739413381651562546) (lf 3178773) (lf 3178773))) (node (node (lf 85837127663781805736280084) (lf 9150548910053085855760) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12175328519691862294538) (lf 1004423674189283364) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 139104396091621) (lf 738671707312914452) (lf 139104396091621) (lf 139104396091621)) (node (lf 3457359) (lf 7748542341442337062972) (lf 3457359) (lf 3457359)))) (node (node (node (lf 2617319431) (lf 79169333919760) (lf 2617319431) (lf 2617319431)) (node (lf 12550758539) (lf 9298167905236374257692) (lf 12550758539) (lf 12550758539)) (node (lf 14832787605) (lf 990902975072010314) (lf 14832787605) (lf 14832787605)) (node (lf 16577880247) (lf 8707610890496253411364) (lf 16577880247) (lf 16577880247))) (node (node (lf 13892706443) (lf 123158389325876) (lf 13892706443) (lf 13892706443)) (node (lf 64325524299797) (lf 8855364999165921312826) (lf 64325524299797) (lf 64325524299797)) (node (lf 14832853149) (lf 8117315064743311228936) (lf 14832853149) (lf 14832853149)) (node (lf 1007727) (lf 7453250308979743342630) (lf 1007727) (lf 1007727))) (node (node (lf 7896026202252887867526) (lf 9297843639466133225488) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16980091037) (lf 936825694683004940) (lf 16980091037) (lf 16980091037)) (node (lf 15906676901) (lf 6789140486433576091660) (lf 15906676901) (lf 15906676901)) (node (lf 3440927) (lf 8117459203021131530290) (lf 3440927) (lf 3440927))) (node (node (lf 270363) (lf 9150287705672744402968) (lf 270363) (lf 270363)) (node (lf 15906463885) (lf 93464864260138) (lf 15906463885) (lf 15906463885)) (node (lf 16040943823) (lf 8707610881700160389140) (lf 16040943823) (lf 16040943823)) (node (lf 3277145) (lf 1098987168514752580) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1677860873) (lf 1116999919636250640) (lf 1677860873) (lf 1677860873)) (node (lf 1062952877562298508) (lf 9150422825756193669166) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 65426781003799) (lf 129749620555839) (lf 65426781003799) (lf 65426781003799)) (node (lf 16712114361) (lf 801730899531415588) (lf 16712114361) (lf 16712114361))) (node (node (lf 79724123619464) (lf 1135014320695902262) (lf 79724123619464) (lf 79724123619464)) (node (lf 828762948696850582) (lf 9298167937122211463254) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1827035) (lf 801715506368626696) (lf 1827035) (lf 1827035)) (node (lf 8658067577) (lf 8707709970787567370278) (lf 8658067577) (lf 8658067577))) (node (node (lf 101715094462601) (lf 8043564121643404345360) (lf 101715094462601) (lf 101715094462601)) (node (lf 1663171) (lf 846758100181942292) (lf 1663171) (lf 1663171)) (node (lf 1974501) (lf 9002758782482003574796) (lf 1974501) (lf 1974501)) (node (lf 3424565) (lf 9003074055346641010738) (lf 3424565) (lf 3424565))) (node (node (lf 2214830097) (lf 1080947480969248792) (lf 2214830097) (lf 2214830097)) (node (lf 100949364644900102929432590) (lf 1004418177570586674) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1990771) (lf 8707664924895688933396) (lf 1990771) (lf 1990771)) (node (lf 3490145) (lf 1098989367538155594) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1138823) (lf 3277175) (lf 1138823) (lf 1138823)) (node (lf 6912663591) (lf 9298167903037351002136) (lf 6912663591) (lf 6912663591)) (node (lf 14027448465) (lf 122608834625604) (lf 14027448465) (lf 14027448465)) (node (lf 66528306159669) (lf 945837291111743508) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 13624270987) (lf 878301993364799516) (lf 13624270987) (lf 13624270987)) (node (lf 32439284441139) (lf 1116994970222805044) (lf 32439284441139) (lf 32439284441139)) (node (lf 50033349713947) (lf 6272559592575707807752) (lf 50033349713947) (lf 50033349713947)) (node (lf 68727732084797) (lf 90165859614756) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 7748434236364146507923) (lf 1080981571400237142) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136351858475160) (lf 1004403881100640264) (lf 136351858475160) (lf 136351858475160)) (node (lf 876579) (lf 8707709954294892953608) (lf 876579) (lf 876579)) (node (lf 3285391) (lf 7305739408983605051434) (lf 3285391) (lf 3285391))) (node (node (lf 8043618171440365453450) (lf 7896044212248988041232) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 14430036103) (lf 1004406082002976804) (lf 14430036103) (lf 14430036103)) (node (lf 15772246187) (lf 9002902897670079692812) (lf 15772246187) (lf 15772246187)) (node (lf 3162439) (lf 1062950674377670712) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2483200005) (lf 3383707) (lf 2483200005) (lf 2483200005)) (node (lf 466981) (lf 1134992876326256668) (lf 466981) (lf 466981)) (node (lf 12470404365078690807826) (lf 936857580520210502) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 8121147495) (lf 990873288056700948) (lf 8121147495) (lf 8121147495))) (node (node (lf 10537246853) (lf 981880387217866798) (lf 10537246853) (lf 10537246853)) (node (lf 64325524299827) (lf 1135030259721961524) (lf 64325524299827) (lf 64325524299827)) (node (lf 9224371956382669815962) (lf 7674584199774221926408) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139104664527037) (lf 8117504231320823922724) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 3691192343) (lf 1135043458626453624) (lf 3691192343) (lf 3691192343)) (node (lf 68723570860085) (lf 1099000913752653832) (lf 68723570860085) (lf 68723570860085)) (node (lf 8929278100447367282850) (lf 6124985642184786214924) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326229) (lf 828760193877082162) (lf 3326229) (lf 3326229))) (node (node (lf 103914386186389) (lf 9298140877041540218896) (lf 103914386186389) (lf 103914386186389)) (node (lf 13893197963) (lf 1099000915631702052) (lf 13893197963) (lf 13893197963)) (node (lf 1941733) (lf 7748371182666264117268) (lf 1941733) (lf 1941733)) (node (lf 3244369) (lf 945859281747066940) (lf 3244369) (lf 3244369)))) (node (node (node (lf 4765048839) (lf 837759150552727568) (lf 4765048839) (lf 4765048839)) (node (lf 15906201765) (lf 927837185984856110) (lf 15906201765) (lf 15906201765)) (node (lf 14765670548) (lf 945870277333106768) (lf 14765670548) (lf 14765670548)) (node (lf 9150697582724241866934) (lf 7453250307880231714852) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 7600842263877932630150) (lf 131954482479156) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 93091568025196665124454420) (lf 9298167921729048674362) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 15101304989) (lf 6789167505832317108232) (lf 15101304989) (lf 15101304989)) (node (lf 2105595) (lf 801731997700866086) (lf 2105595) (lf 2105595))) (node (node (lf 48929945346057) (lf 6862891436130552741904) (lf 48929945346057) (lf 48929945346057)) (node (lf 17248526521) (lf 122604942458892) (lf 17248526521) (lf 17248526521)) (node (lf 7986798663) (lf 7748371178268217606156) (lf 7986798663) (lf 7986798663)) (node (lf 3260709) (lf 8117477217419641045042) (lf 3260709) (lf 3260709))) (node (node (lf 778267) (lf 6862972505321892069400) (lf 778267) (lf 778267)) (node (lf 15906611341) (lf 1004418177033715754) (lf 15906611341) (lf 15906611341)) (node (lf 16040714415) (lf 7305676346494193844244) (lf 16040714415) (lf 16040714415)) (node (lf 3440987) (lf 1062963868517138500) (lf 3440987) (lf 3440987)))) (node (node (node (lf 9731907717) (lf 783715955561054232) (lf 9731907717) (lf 9731907717)) (node (lf 7449468971) (lf 8855401021365870575662) (lf 7449468971) (lf 7449468971)) (node (lf 1108007568553951430) (lf 1062970465587028060) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8389615731) (lf 6936804524210208047140) (lf 8389615731) (lf 8389615731))) (node (node (lf 1204243) (lf 1008913531397734458) (lf 1204243) (lf 1204243)) (node (lf 1107986125593821334) (lf 9298239996915272777818) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 53332555800657) (lf 828737102790721544) (lf 53332555800657) (lf 53332555800657)) (node (lf 8658034785) (lf 936839987327434790) (lf 8658034785) (lf 8658034785))) (node (node (lf 101165338640532) (lf 9297942718657935556624) (lf 101165338640532) (lf 101165338640532)) (node (lf 1459221259480481796) (lf 891794096455729172) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1925227) (lf 8707664920497642422284) (lf 1925227) (lf 1925227)) (node (lf 3506487) (lf 891813885987291192) (lf 3506487) (lf 3506487))) (node (node (lf 6509830161) (lf 8855256894083166552088) (lf 6509830161) (lf 6509830161)) (node (lf 8781650092566125297862) (lf 1099000916571226162) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7986896947) (lf 7305739396888977145876) (lf 7986896947) (lf 7986896947)) (node (lf 3309923) (lf 1099008059235991640) (lf 3309923) (lf 3309923)))))) (node (node (node (node (node (lf 155653) (lf 3260781) (lf 155653) (lf 155653)) (node (lf 1351843) (lf 7896134288639582126104) (lf 1351843) (lf 1351843)) (node (lf 1712209) (lf 101160975851576) (lf 1712209) (lf 1712209)) (node (lf 16846332147) (lf 9002839851673342902292) (lf 16846332147) (lf 16846332147))) (node (node (lf 1006739467) (lf 927848735823216664) (lf 1006739467) (lf 1006739467)) (node (lf 96218677297294) (lf 8855446057362144362542) (lf 96218677297294) (lf 96218677297294)) (node (lf 66526963769431) (lf 5460866824533992112136) (lf 66526963769431) (lf 66526963769431)) (node (lf 16980599019) (lf 8117396144929766834212) (lf 16980599019) (lf 16980599019))) (node (node (lf 5570453523) (lf 963883583041880142) (lf 5570453523) (lf 5570453523)) (node (lf 3825655833) (lf 122607492390962) (lf 3825655833) (lf 3825655833)) (node (lf 106390194929471083827036192) (lf 828737104132898824) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 2105597) (lf 9002920926362240368678) (lf 2105597) (lf 2105597))) (node (node (lf 6107144219) (lf 981863889644191760) (lf 6107144219) (lf 6107144219)) (node (lf 47834057990151) (lf 990873288258060308) (lf 47834057990151) (lf 47834057990151)) (node (lf 7449960523) (lf 828739303156154380) (lf 7449960523) (lf 7449960523)) (node (lf 3506491) (lf 1098979471933341752) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1335443) (lf 3506553) (lf 1335443) (lf 1335443)) (node (lf 819750800901554310) (lf 6715398554930970476572) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1843409) (lf 115454224400447) (lf 1843409) (lf 1843409)) (node (lf 13724918087124272316468) (lf 8707754996888236507156) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1206973497100812292) (lf 1008913529384468508) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 133602945163411) (lf 1117005965339246644) (lf 133602945163411) (lf 133602945163411)) (node (lf 138003542139091) (lf 7305577260705321746440) (lf 138003542139091) (lf 138003542139091)) (node (lf 68726792364093) (lf 7674737337554715590692) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10182836929063844724740) (lf 1080983768276009050) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 103916399648923) (lf 1004411577682149384) (lf 103916399648923) (lf 103916399648923)) (node (lf 1876163) (lf 1062924286098440200) (lf 1876163) (lf 1876163)) (node (lf 3326217) (lf 1062942977796112426) (lf 3326217) (lf 3326217))) (node (node (lf 51129505521677) (lf 7896134284241535614992) (lf 51129505521677) (lf 51129505521677)) (node (lf 1712265) (lf 1004413778584485924) (lf 1712265) (lf 1712265)) (node (lf 1639371844329750628) (lf 1062926485121859596) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3162443) (lf 945859281344299068) (lf 3162443) (lf 3162443)))) (node (node (node (lf 11074084997) (lf 734170311808974864) (lf 11074084997) (lf 11074084997)) (node (lf 58827831894059) (lf 8265069172313467502620) (lf 58827831894059) (lf 58827831894059)) (node (lf 14430134419) (lf 1062958370959122502) (lf 14430134419) (lf 14430134419)) (node (lf 7986667575) (lf 6567788577942053109796) (lf 7986667575) (lf 7986667575))) (node (node (lf 5301739535) (lf 1116999921649516590) (lf 5301739535) (lf 5301739535)) (node (lf 33538930286613) (lf 8265069186607118663734) (lf 33538930286613) (lf 33538930286613)) (node (lf 68725987057693) (lf 9002749773083725561864) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445872513899808129212) (lf 9002956954059747770404) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 12282175639) (lf 6862873421732043227152) (lf 12282175639) (lf 12282175639)) (node (lf 12685107357) (lf 1004393985764278284) (lf 12685107357) (lf 12685107357)) (node (lf 7852564549) (lf 7305577262904345001996) (lf 7852564549) (lf 7852564549)) (node (lf 3375389) (lf 8707709977384637136946) (lf 3375389) (lf 3375389))) (node (node (lf 121508719730837) (lf 9298239956233342550032) (lf 121508719730837) (lf 121508719730837)) (node (lf 129207314768011) (lf 1004413778718703654) (lf 129207314768011) (lf 129207314768011)) (node (lf 7449927759) (lf 6272640663966070390804) (lf 7449927759) (lf 7449927759)) (node (lf 3277139) (lf 1098981670956761148) (lf 3277139) (lf 3277139)))) (node (node (node (lf 11208351879) (lf 963877532305375248) (lf 11208351879) (lf 11208351879)) (node (lf 15906349221) (lf 1135002771930906670) (lf 15906349221) (lf 15906349221)) (node (lf 48934106587207) (lf 1062963868517261392) (lf 48934106587207) (lf 48934106587207)) (node (lf 113643749955258445950812216) (lf 6789203550022498926628) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 5435957263) (lf 927848737836482614) (lf 5435957263) (lf 5435957263)) (node (lf 93696104730989123407757334) (lf 8265123242996786741326) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16980353181) (lf 9002776794681489833992) (lf 16980353181) (lf 16980353181)) (node (lf 2056431) (lf 828753595465138214) (lf 2056431) (lf 2056431))) (node (node (lf 84626873552489231146975240) (lf 9150287701274697891856) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 2097336) (lf 1099000914021089292) (lf 2097336) (lf 2097336)) (node (lf 1892519) (lf 6936723446222775697420) (lf 1892519) (lf 1892519)) (node (lf 3162411) (lf 945853784188928050) (lf 3162411) (lf 3162411))) (node (node (lf 1269903) (lf 9150368770466037219352) (lf 1269903) (lf 1269903)) (node (lf 129757137731724) (lf 1004406082942500914) (lf 129757137731724) (lf 129757137731724)) (node (lf 8657969233) (lf 6789203541226405904404) (lf 8657969233) (lf 8657969233)) (node (lf 3277149) (lf 129749620555844) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 155659) (lf 3457393) (lf 155659) (lf 155659)) (node (lf 1351717) (lf 8265105198911463276568) (lf 1351717) (lf 1351717)) (node (lf 62128917192721) (lf 1099000916973879352) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577880243) (lf 7674692292762348781588) (lf 16577880243) (lf 16577880243))) (node (node (lf 2885804043) (lf 1008913529116033048) (lf 2885804043) (lf 2885804043)) (node (lf 1071952929991475342) (lf 9298239972726016966702) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1549304248956297302) (lf 6936606350433440595976) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 16846315707) (lf 7674692301558441803812) (lf 16846315707) (lf 16846315707))) (node (node (lf 12013707411) (lf 1080977173353726030) (lf 12013707411) (lf 12013707411)) (node (lf 8120639541) (lf 1004384089891045384) (lf 8120639541) (lf 8120639541)) (node (lf 140752589668560) (lf 846751501300236296) (lf 140752589668560) (lf 140752589668560)) (node (lf 2105585) (lf 1062940778773020710) (lf 2105585) (lf 2105585))) (node (node (lf 12550643867) (lf 1134986279256490000) (lf 12550643867) (lf 12550643867)) (node (lf 12027736546106338197510) (lf 1099000914557960212) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16846266603) (lf 7748479264659274694668) (lf 16846266603) (lf 16846266603)) (node (lf 3547567) (lf 7748542339243313807416) (lf 3547567) (lf 3547567)))) (node (node (node (lf 872488965) (lf 3375485) (lf 872488965) (lf 872488965)) (node (lf 8486322024707295297670) (lf 9150368772665060474908) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16174948497) (lf 122610311200836) (lf 16174948497) (lf 16174948497)) (node (lf 16712114419) (lf 8707773011286746021908) (lf 16712114419) (lf 16712114419))) (node (node (lf 9731940491) (lf 1135014318951071772) (lf 9731940491) (lf 9731940491)) (node (lf 1089973376418857106) (lf 1117010363385823284) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 138003407855819) (lf 6125057697579801018376) (lf 138003407855819) (lf 138003407855819)) (node (lf 114852565098911132447113276) (lf 9002902910864219226148) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10537345173) (lf 1080987066810892384) (lf 10537345173) (lf 10537345173)) (node (lf 846779546229620890) (lf 1004418174752014344) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1892547) (lf 9002920909869565952008) (lf 1892547) (lf 1892547)) (node (lf 3326221) (lf 9003074050948594499626) (lf 3326221) (lf 3326221))) (node (node (lf 51131384569869) (lf 8043744265628499492880) (lf 51131384569869) (lf 51131384569869)) (node (lf 12175328519692063694914) (lf 1004418176631062564) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 139104396091627) (lf 6567779561946705330196) (lf 139104396091627) (lf 139104396091627)) (node (lf 3293515) (lf 7453376421863937851452) (lf 3293515) (lf 3293515)))) (node (node (node (lf 738671712145571973) (lf 783715955024183312) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 12550791339) (lf 8265123215508996046876) (lf 12550791339) (lf 12550791339)) (node (lf 133605092909203) (lf 936859779543466058) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712130775) (lf 7674593222366639472676) (lf 16712130775) (lf 16712130775))) (node (node (lf 11745239183) (lf 113262784528436) (lf 11745239183) (lf 11745239183)) (node (lf 64325255864341) (lf 9150666024534118629430) (lf 64325255864341) (lf 64325255864341)) (node (lf 15101305051) (lf 747672309497905160) (lf 15101305051) (lf 15101305051)) (node (lf 1056887) (lf 9003001990056021557284) (lf 1056887) (lf 1056887))) (node (node (lf 12282159239) (lf 8264825971336519286800) (lf 12282159239) (lf 12282159239)) (node (lf 139100906021021) (lf 122604942295052) (lf 139100906021021) (lf 139100906021021)) (node (lf 2007269) (lf 9002677717688710758412) (lf 2007269) (lf 2007269)) (node (lf 3522845) (lf 945853783786160178) (lf 3522845) (lf 3522845))) (node (node (lf 990895282651873428) (lf 8043483061248158040088) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 14027415693) (lf 1062972118746890278) (lf 14027415693) (lf 14027415693)) (node (lf 16175194343) (lf 747678906567671828) (lf 16175194343) (lf 16175194343)) (node (lf 3490135) (lf 936857579513495620) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13356032135) (lf 1080953530431176720) (lf 13356032135) (lf 13356032135)) (node (lf 129754989936804) (lf 9297978763947629002798) (lf 129754989936804) (lf 129754989936804)) (node (lf 48934106488855) (lf 1062972121699680338) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712130805) (lf 7453286336677250744356) (lf 16712130805) (lf 16712130805))) (node (node (lf 5435957257) (lf 1080963977066709046) (lf 5435957257) (lf 5435957257)) (node (lf 101717107859607) (lf 9298239990318203011150) (lf 101717107859607) (lf 101717107859607)) (node (lf 778327) (lf 7305712368694143107080) (lf 778327) (lf 778327)) (node (lf 1958111) (lf 8707691956389057855526) (lf 1958111) (lf 1958111))) (node (node (lf 84628054252200188107194376) (lf 6862972500923845558288) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 614467) (lf 828743699524943892) (lf 614467) (lf 614467)) (node (lf 15503777959) (lf 7674593209172499939340) (lf 15503777959) (lf 15503777959)) (node (lf 3162419) (lf 1062947375842787378) (lf 3162419) (lf 3162419))) (node (node (lf 1826959) (lf 963853888912785432) (lf 1826959) (lf 1826959)) (node (lf 61028197556295) (lf 1004413779524010034) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175177937) (lf 7674647256766074994708) (lf 16175177937) (lf 16175177937)) (node (lf 3408225) (lf 9002920943954426413126) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1204357) (lf 3277173) (lf 1204357) (lf 1204357)) (node (lf 125355399856260) (lf 9298140881439586730008) (lf 125355399856260) (lf 125355399856260)) (node (lf 1513271053890756624) (lf 1062972120223285308) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 9224480056519836713138) (lf 9002857866071852417044) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11476770955) (lf 1135014318682636312) (lf 11476770955) (lf 11476770955)) (node (lf 925713) (lf 1116992771199516724) (lf 925713) (lf 925713)) (node (lf 1794139) (lf 9002641686692668473352) (lf 1794139) (lf 1794139)) (node (lf 9298289549712696230074) (lf 909817289648930852) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12013756563) (lf 1008923975214694486) (lf 12013756563) (lf 12013756563)) (node (lf 16711622839) (lf 1004393985495842824) (lf 16711622839) (lf 16711622839)) (node (lf 876647) (lf 7748479262460251439112) (lf 876647) (lf 876647)) (node (lf 3219847) (lf 8707664936990316838954) (lf 3219847) (lf 3219847))) (node (node (lf 12550627467) (lf 9150404794865009737744) (lf 12550627467) (lf 12550627467)) (node (lf 15503843527) (lf 1004400584444756004) (lf 15503843527) (lf 15503843527)) (node (lf 16040943787) (lf 936825693676273676) (lf 16040943787) (lf 16040943787)) (node (lf 3260741) (lf 9002947957855609290808) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1409392645) (lf 3506557) (lf 1409392645) (lf 1409392645)) (node (lf 466983) (lf 1008892084880834588) (lf 466983) (lf 466983)) (node (lf 1728595) (lf 134155384815684) (lf 1728595) (lf 1728595)) (node (lf 16980549861) (lf 945837291514511380) (lf 16980549861) (lf 16980549861))) (node (node (lf 9731940485) (lf 837765199141748782) (lf 9731940485) (lf 9731940485)) (node (lf 64325255864371) (lf 1117012562409111604) (lf 64325255864371) (lf 64325255864371)) (node (lf 8191345281055680184474) (lf 738665110243147784) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139105067245757) (lf 9002920925262728740900) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1237015) (lf 1117024662070427760) (lf 1237015) (lf 1237015)) (node (lf 1126002723126591642) (lf 1062924286098661384) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1990851) (lf 8707854069482969071624) (lf 1990851) (lf 1990851)) (node (lf 3227925) (lf 7453313365971596410930) (lf 3227925) (lf 3227925))) (node (node (lf 85837127663781805736280076) (lf 9298122862643030704144) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 99740291233317385788735498) (lf 1062939679261450276) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16980517101) (lf 7305649324896429572116) (lf 16980517101) (lf 16980517101)) (node (lf 3539279) (lf 909830484728037436) (lf 3539279) (lf 3539279)))) (node (node (node (lf 4764803079) (lf 107212047810576) (lf 4764803079) (lf 4764803079)) (node (lf 8633913991695749628042) (lf 9150666010240467468316) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16443400341) (lf 1004423676739420234) (lf 16443400341) (lf 16443400341)) (node (lf 16577781975) (lf 9002758795676143108132) (lf 16577781975) (lf 16577781975))) (node (node (lf 11745222791) (lf 131948911951907) (lf 11745222791) (lf 11745222791)) (node (lf 64324987297813) (lf 8855401027962940342330) (lf 64324987297813) (lf 64324987297813)) (node (lf 14832853149) (lf 8707610875103090622472) (lf 14832853149) (lf 14832853149)) (node (lf 1007711) (lf 7674611237864660615206) (lf 1007711) (lf 1007711))) (node (node (lf 1253401) (lf 6420169578360718196752) (lf 1253401) (lf 1253401)) (node (lf 516155) (lf 945832893937762316) (lf 516155) (lf 516155)) (node (lf 16443547813) (lf 738667309266403340) (lf 16443547813) (lf 16443547813)) (node (lf 3490079) (lf 8707755013380910923826) (lf 3490079) (lf 3490079))) (node (node (lf 270359) (lf 9297861658262689251352) (lf 270359) (lf 270359)) (node (lf 15906611409) (lf 122606955561002) (lf 15906611409) (lf 15906611409)) (node (lf 16040943791) (lf 9002758786880050085908) (lf 16040943791) (lf 16040943791)) (node (lf 3293529) (lf 945866977925742660) (lf 3293529) (lf 3293529)))) (node (node (node (lf 9739988966106397196292) (lf 1134996725959720976) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 129754989887628) (lf 9297996778346138517550) (lf 129754989887628) (lf 129754989887628)) (node (lf 103367511432038939215151174) (lf 129749620613208) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17249018041) (lf 8117369123332002562084) (lf 17249018041) (lf 17249018041))) (node (node (lf 114358941237388) (lf 927848738104918074) (lf 114358941237388) (lf 114358941237388)) (node (lf 1107986675685277862) (lf 9150666042126304673878) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1827031) (lf 8707664918298619166728) (lf 1827031) (lf 1827031)) (node (lf 8658067569) (lf 9002857875967457067046) (lf 8658067569) (lf 8658067569))) (node (node (lf 101715094446217) (lf 8264925050528321617936) (lf 101715094446217) (lf 101715094446217)) (node (lf 1728707) (lf 1004406080929234964) (lf 1728707) (lf 1728707)) (node (lf 2040037) (lf 9002776796880513089548) (lf 2040037) (lf 2040037)) (node (lf 3359031) (lf 846777889579302968) (lf 3359031) (lf 3359031))) (node (node (lf 6509830173) (lf 1116976278525083672) (lf 6509830173) (lf 6509830173)) (node (lf 100949364644899552838074382) (lf 122607492595762) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7852679251) (lf 9002812830075578630164) (lf 7852679251) (lf 7852679251)) (node (lf 3514795) (lf 9003074071839315427408) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204359) (lf 3375481) (lf 1204359) (lf 1204359)) (node (lf 56628540137479) (lf 9150666008041444212760) (lf 56628540137479) (lf 56628540137479)) (node (lf 15101206735) (lf 111057050353732) (lf 15101206735) (lf 15101206735)) (node (lf 68727597867109) (lf 81369766592532) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 11476885643) (lf 878304192388087836) (lf 11476885643) (lf 11476885643)) (node (lf 63225878470707) (lf 963883575726948404) (lf 63225878470707) (lf 63225878470707)) (node (lf 104576584825608357357961290) (lf 6567707497755597504520) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 70926889558125) (lf 990882084149559332) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1220629) (lf 1117010368419266646) (lf 1220629) (lf 1220629)) (node (lf 1531963) (lf 846751500964691976) (lf 1531963) (lf 1531963)) (node (lf 106994141370981130044981282) (lf 9002857859474782650376) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293443) (lf 7748461266753439596586) (lf 3293443) (lf 3293443))) (node (node (lf 1286173) (lf 8264979093723850162192) (lf 1286173) (lf 1286173)) (node (lf 8486466157489704943750) (lf 90166329376804) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9224444023324234301610) (lf 7748569336651822268428) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3211591) (lf 1098979471933505592) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4630683653) (lf 3408255) (lf 4630683653) (lf 4630683653)) (node (lf 303113) (lf 8264961085922410414108) (lf 303113) (lf 303113)) (node (lf 12470512451469747699730) (lf 1004418178912763974) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8121147479) (lf 1062930883168370708) (lf 8121147479) (lf 8121147479))) (node (node (lf 1155205) (lf 1008901984982138926) (lf 1155205) (lf 1155205)) (node (lf 29140480991253) (lf 1117024657037197364) (lf 29140480991253) (lf 29140480991253)) (node (lf 1810525) (lf 7748371176069194350600) (lf 1810525) (lf 1810525)) (node (lf 139104664395965) (lf 8707800041680603316260) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 5838675991) (lf 5756068777307456864272) (lf 5838675991) (lf 5838675991)) (node (lf 68723570860061) (lf 666609717040283660) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876069) (lf 6272559594774731063308) (lf 1876069) (lf 1876069)) (node (lf 3375385) (lf 8117396152626348228658) (lf 3375385) (lf 3375385))) (node (node (lf 121506572230797) (lf 8855446040869469945872) (lf 121506572230797) (lf 121506572230797)) (node (lf 15772377291) (lf 1004400584578973734) (lf 15772377291) (lf 15772377291)) (node (lf 2072813) (lf 738671708655091732) (lf 2072813) (lf 2072813)) (node (lf 3293521) (lf 8707809062073997606972) (lf 3293521) (lf 3293521)))) (node (node (node (lf 9597689991) (lf 878304191582781456) (lf 9597689991) (lf 9597689991)) (node (lf 12684976269) (lf 963865983540690990) (lf 12684976269) (lf 12684976269)) (node (lf 16376283284) (lf 114355585351760) (lf 16376283284) (lf 16376283284)) (node (lf 2039929) (lf 7674611236765148987428) (lf 2039929) (lf 2039929))) (node (node (lf 1187857) (lf 136350381572148) (lf 1187857) (lf 1187857)) (node (lf 93091568025198314593222676) (lf 9298239979323086733370) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 139103322218653) (lf 6936741458422261956616) (lf 139103322218653) (lf 139103322218653)) (node (lf 2105591) (lf 7453286337776762372134) (lf 2105591) (lf 2105591))) (node (node (lf 48929945329673) (lf 7600761199080276983824) (lf 48929945329673) (lf 48929945329673)) (node (lf 1540280) (lf 990868890211549196) (lf 1540280) (lf 1540280)) (node (lf 6912794663) (lf 738667310608580620) (lf 6912794663) (lf 6912794663)) (node (lf 3309861) (lf 8707773027779420438578) (lf 3309861) (lf 3309861))) (node (node (lf 188431) (lf 7895990173451506008088) (lf 188431) (lf 188431)) (node (lf 129757137731786) (lf 122606955724842) (lf 129757137731786) (lf 129757137731786)) (node (lf 8855513644349823500462) (lf 7748398204264028389396) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3490139) (lf 1098992666072973380) (lf 3490139) (lf 3490139)))) (node (node (node (lf 10268778629) (lf 878297595049787416) (lf 10268778629) (lf 10268778629)) (node (lf 96218744414351) (lf 9150548926545760272430) (lf 96218744414351) (lf 96218744414351)) (node (lf 999917328870719638) (lf 1062972122370768988) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8389615707) (lf 828752495953510436) (lf 8389615707) (lf 8389615707))) (node (node (lf 3422724115) (lf 1080966176089964602) (lf 3422724115) (lf 3422724115)) (node (lf 1515577) (lf 9150666047623862812768) (lf 1515577) (lf 1515577)) (node (lf 70925010280529) (lf 7305739390291907379208) (lf 70925010280529) (lf 70925010280529)) (node (lf 8657969249) (lf 91265371242534) (lf 8657969249) (lf 8657969249))) (node (node (lf 101165338640520) (lf 819734300642934800) (lf 101165338640520) (lf 101165338640520)) (node (lf 1459221259480481796) (lf 1004411578487455764) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7449976939) (lf 9002812825677532119052) (lf 7449976939) (lf 7449976939)) (node (lf 3522871) (lf 909828284765208632) (lf 3522871) (lf 3522871))) (node (node (lf 303139) (lf 8264979098121896673304) (lf 303139) (lf 303139)) (node (lf 8191291231262545068174) (lf 122607895085112) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8255332435) (lf 7674674278363839266836) (lf 8255332435) (lf 8255332435)) (lf 3342691))))) (node (node (node (node (node (lf 286725) (lf 3309933) (lf 286725) (lf 286725)) (node (lf 1368227) (lf 8265069170114444247064) (lf 1368227) (lf 1368227)) (node (lf 62128917192783) (lf 122607895248952) (lf 62128917192783) (lf 62128917192783)) (node (lf 16443662547) (lf 846758098370002964) (lf 16443662547) (lf 16443662547))) (node (node (lf 1812045835) (lf 963859940656201752) (lf 1812045835) (lf 1812045835)) (node (lf 130853629149350) (lf 9150593962542034059310) (lf 130853629149350) (lf 130853629149350)) (node (lf 53332287348761) (lf 6051162634893771505672) (lf 53332287348761) (lf 53332287348761)) (node (lf 16980599003) (lf 8707691955289546227748) (lf 16980599003) (lf 16980599003))) (node (node (lf 82814444134824463330082835) (lf 1008919577168183374) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 8120639543) (lf 14965833791) (lf 8120639543) (lf 8120639543)) (node (lf 123709958095056) (lf 8117396129536604045320) (lf 123709958095056) (lf 123709958095056)) (node (lf 17249018081) (lf 8117504232420335550502) (lf 17249018081) (lf 17249018081))) (node (node (lf 6107389979) (lf 1008885487811067920) (lf 6107389979) (lf 6107389979)) (node (lf 56630151012359) (lf 1004423673115541524) (lf 56630151012359) (lf 56630151012359)) (node (lf 8255266891) (lf 9002839847275296391180) (lf 8255266891) (lf 8255266891)) (node (lf 3522875) (lf 7453376419664914595896) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1597587) (lf 3539321) (lf 1597587) (lf 1597587)) (node (lf 1035927981531652258) (lf 6862972507520915324956) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1974481) (lf 122609640030276) (lf 1974481) (lf 1974481)) (node (lf 13724936101522781798452) (lf 9002902902068126203924) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1206980094371930122) (lf 1080953531236483100) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 837769598262853778) (lf 1135020364117164084) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 121510733439131) (lf 7453151213295266594824) (lf 121510733439131) (lf 121510733439131)) (node (lf 114852675792889672658419772) (lf 7748524313849688014884) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10182836931262867980292) (lf 1080983770423492698) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 138001394393267) (lf 909801897895477256) (lf 138001394393267) (lf 138001394393267)) (node (lf 1876131) (lf 1098953083654275080) (lf 1876131) (lf 1876131)) (node (lf 3178765) (lf 9002902914162754109482) (lf 3178765) (lf 3178765))) (node (node (lf 33537050976269) (lf 8265069165716397735952) (lf 33537050976269) (lf 33537050976269)) (node (lf 13960265864) (lf 936838887815766052) (lf 13960265864) (lf 13960265864)) (node (lf 1639378441600868458) (lf 8707854071681992327180) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3195211) (lf 103359999148092) (lf 3195211) (lf 3195211)))) (node (node (node (lf 10000375941) (lf 878285499884830736) (lf 10000375941) (lf 10000375941)) (node (lf 10994736881380318601250) (lf 8855364982673246896156) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 16309248211) (lf 1062972120894373958) (lf 16309248211) (lf 16309248211)) (node (lf 113038991888536552793096246) (lf 6789149506826970382372) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 5301985295) (lf 1135002774548742190) (lf 5301985295) (lf 5301985295)) (node (lf 64325524332597) (lf 8265105215404137693238) (lf 64325524332597) (lf 64325524332597)) (node (lf 1567320846489067610) (lf 6567788562548890320904) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 9335178535360133824700) (lf 990882084149723172) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 14429659287) (lf 7600743184681767469072) (lf 14429659287) (lf 14429659287)) (node (lf 16980091067) (lf 801717705861644300) (lf 16980091067) (lf 16980091067)) (node (lf 7852564517) (lf 7674512144379207122956) (lf 7852564517) (lf 7852564517)) (node (lf 3391773) (lf 9002857882564526833714) (lf 3391773) (lf 3391773))) (node (node (lf 121508719730829) (lf 9298275985030361579536) (lf 121508719730829) (lf 121508719730829)) (node (lf 8634058124478159274122) (lf 1004418176765280294) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449927727) (lf 6567788569145960087572) (lf 7449927727) (lf 7449927727)) (node (lf 3342675) (lf 8707854098070271393852) (lf 3342675) (lf 3342675)))) (node (node (node (lf 13355835527) (lf 981891930814890000) (lf 13355835527) (lf 13355835527)) (node (lf 15906152589) (lf 8264961095818015064110) (lf 15906152589) (lf 15906152589)) (node (lf 65426915254355) (lf 1098992666073096272) (lf 65426915254355) (lf 65426915254355)) (node (lf 13872496543863466033208) (lf 6936777502612443775012) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1140957193) (lf 963877534855512118) (lf 1140957193) (lf 1140957193)) (node (lf 101717107957927) (lf 9150593980134220103758) (lf 101717107957927) (lf 101717107957927)) (node (lf 1826911) (lf 6789203534629336137736) (lf 1826911) (lf 1826911)) (node (lf 2056415) (lf 7453313359374526644262) (lf 2056415) (lf 2056415))) (node (node (lf 84628054252200188107210772) (lf 9297861653864642740240) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1597507) (lf 1004392886789505044) (lf 1597507) (lf 1597507)) (node (lf 16040911047) (lf 747674508521160716) (lf 16040911047) (lf 16040911047)) (node (lf 3309867) (lf 8707809056576439468082) (lf 3309867) (lf 3309867))) (node (node (lf 1826971) (lf 9297942723055982067736) (lf 1826971) (lf 1826971)) (node (lf 1695823) (lf 97862910771250) (lf 1695823) (lf 1695823)) (node (lf 13577380161132323242064) (lf 6936777493816350752788) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3342685) (lf 134148203937860) (lf 3342685) (lf 3342685))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3482023) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3557072901) (lf 8855401009271242670104) (lf 3557072901) (lf 3557072901)) (node (lf 1513271053890756686) (lf 103360468910140) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16846315731) (lf 846758099712180244) (lf 16846315731) (lf 16846315731))) (node (node (lf 5033517067) (lf 1080953530968047640) (lf 5033517067) (lf 5033517067)) (node (lf 385041) (lf 963870381587218484) (lf 385041) (lf 385041)) (node (lf 1549291054346977304) (lf 630578719186059272) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 16846250203) (lf 846766895805202468) (lf 16846250203) (lf 16846250203))) (node (node (lf 14161191059) (lf 1117005970372755534) (lf 14161191059) (lf 14161191059)) (node (lf 66524279119897) (lf 738665109907603464) (lf 66524279119897) (lf 66524279119897)) (node (lf 843877) (lf 7305757404690416893960) (lf 843877) (lf 843877)) (node (lf 2105569) (lf 1098969576328855590) (lf 2105569) (lf 2105569))) (node (node (lf 14698127515) (lf 6863008529720864587792) (lf 14698127515) (lf 14698127515)) (node (lf 12027736550504384708614) (lf 747687704472633380) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906726091) (lf 8707709956493916209164) (lf 15906726091) (lf 15906726091)) (node (lf 3178821) (lf 909828285704781880) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1409359877) (lf 3391869) (lf 1409359877) (lf 1409359877)) (node (lf 319525) (lf 9297942725255005323292) (lf 319525) (lf 319525)) (node (lf 16175079633) (lf 129749620613188) (lf 16175079633) (lf 16175079633)) (node (lf 16980549875) (lf 9002920916466635718676) (lf 16980549875) (lf 16980549875))) (node (node (lf 9731940491) (lf 95668450787374) (lf 9731940491) (lf 9731940491)) (node (lf 33538930286643) (lf 1135024762163740724) (lf 33538930286643) (lf 33538930286643)) (node (lf 120410684874907) (lf 6567779555349635563528) (lf 120410684874907) (lf 120410684874907)) (node (lf 114852675792886373586534460) (lf 7748542328248197529636) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10268876933) (lf 1080987068958376032) (lf 10268876933) (lf 10268876933)) (node (lf 1126003273486450858) (lf 122604674023432) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1892515) (lf 8707800026287440527368) (lf 1892515) (lf 1892515)) (node (lf 3457297) (lf 6936804531906789441586) (lf 3457297) (lf 3457297))) (node (node (lf 85835946946058649289785356) (lf 8265105194513416765456) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12175256455500754599946) (lf 122606553071652) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175177963) (lf 6789140490831622602772) (lf 16175177963) (lf 16175177963)) (node (lf 3408207) (lf 7748524327043827548220) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1105927) (lf 79168327147536) (lf 1105927) (lf 1105927)) (node (lf 11745452171) (lf 8855419025868775440412) (lf 11745452171) (lf 11745452171)) (node (lf 8929206034056095482002) (lf 1004418179181199434) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130743) (lf 747687704002871332) (lf 16712130743) (lf 16712130743))) (node (node (lf 13892722831) (lf 117660831105076) (lf 13892722831) (lf 13892722831)) (node (lf 33538661720085) (lf 9298239977124063477814) (lf 33538661720085) (lf 33538661720085)) (node (lf 1810651) (lf 7674593206973476683784) (lf 1810651) (lf 1810651)) (node (lf 1056863) (lf 9003074047650059616292) (lf 1056863) (lf 1056863))) (node (node (lf 14429642887) (lf 8855121781696298680336) (lf 14429642887) (lf 14429642887)) (node (lf 1548445) (lf 891789698409218060) (lf 1548445) (lf 1548445)) (node (lf 1876133) (lf 6125057699778824273932) (lf 1876133) (lf 1876133)) (node (lf 3359007) (lf 1062947375842623538) (lf 3359007) (lf 3359007))) (node (node (lf 990895282651873420) (lf 8264843990133075312664) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 15906611403) (lf 1099000915765919782) (lf 15906611403) (lf 15906611403)) (node (lf 16175194319) (lf 7453232284685629177876) (lf 16175194319) (lf 16175194319)) (node (lf 3178841) (lf 945864778902454340) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1122313) (lf 1080971122617221136) (lf 1122313) (lf 1122313)) (node (lf 129753781928076) (lf 8264979110216524578862) (lf 129753781928076) (lf 129753781928076)) (node (lf 65426781003847) (lf 1098993765584617535) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712130745) (lf 7674647265562168016932) (lf 16712130745) (lf 16712130745))) (node (node (lf 82209907356971112272592904) (lf 1080971125167358006) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 135802102669479) (lf 8265123247394833252438) (lf 135802102669479) (lf 135802102669479)) (node (lf 778319) (lf 7453286321284087955464) (lf 778319) (lf 778319)) (node (lf 1153058960071049438) (lf 9002839861568947552294) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 84122774184073) (lf 7600842263873569800208) (lf 84122774184073) (lf 84122774184073)) (node (lf 680003) (lf 1004403881905946644) (lf 680003) (lf 680003)) (node (lf 1974503) (lf 747674509863337996) (lf 1974503) (lf 1974503)) (node (lf 3309875) (lf 1098976173398622258) (lf 3309875) (lf 3309875))) (node (node (lf 122056126677134) (lf 981868287690702872) (lf 122056126677134) (lf 122056126677134)) (node (lf 43435743043599) (lf 936846585403932722) (lf 43435743043599) (lf 43435743043599)) (node (lf 17248952529) (lf 7748434233061047418900) (lf 17248952529) (lf 17248952529)) (node (lf 3440993) (lf 9002956972751445442630) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1335429) (lf 3309941) (lf 1335429) (lf 1335429)) (node (lf 1368103) (lf 8855446045267516456984) (lf 1368103) (lf 1368103)) (node (lf 1712335) (lf 1099000917242314812) (lf 1712335) (lf 1712335)) (node (lf 2007157) (lf 891794094777991188) (lf 2007157) (lf 2007157))) (node (node (lf 13624254603) (lf 783715955829489692) (lf 13624254603) (lf 13624254603)) (node (lf 167133283991568) (lf 963872580610506804) (lf 167133283991568) (lf 167133283991568)) (node (lf 51133398278219) (lf 6051198663690790535176) (lf 51133398278219) (lf 51133398278219)) (node (lf 2072701) (lf 936838887815807012) (lf 2072701) (lf 2072701))) (node (node (lf 14161240211) (lf 1008923977362178134) (lf 14161240211) (lf 14161240211)) (node (lf 136901614297241) (lf 1004400582565707784) (lf 136901614297241) (lf 136901614297241)) (node (lf 942183) (lf 846751502642413576) (lf 942183) (lf 942183)) (node (lf 3227907) (lf 9002812842170206535722) (lf 3227907) (lf 3227907))) (node (node (lf 14698111115) (lf 9297978747454954586128) (lf 14698111115) (lf 14698111115)) (node (lf 13893165191) (lf 828752495617966116) (lf 13893165191) (lf 13893165191)) (node (lf 16846250187) (lf 945832893065232396) (lf 16846250187) (lf 16846250187)) (node (lf 3293509) (lf 945857082723811384) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2483134469) (lf 3539325) (lf 2483134469) (lf 2483134469)) (node (lf 319497) (lf 1080949679992504348) (lf 319497) (lf 319497)) (node (lf 50033618214931) (lf 909835982755938374) (lf 50033618214931) (lf 50033618214931)) (node (lf 1135043461982863588) (lf 8707809040083765051412) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10537279629) (lf 963865988708352046) (lf 10537279629) (lf 10537279629)) (node (lf 33538661834789) (lf 1080987063388209204) (lf 33538661834789) (lf 33538661834789)) (node (lf 9224371956933029675162) (lf 7305649318299359805448) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224719069) (lf 7748569349845961801764) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1677910035) (lf 1135039058432458864) (lf 1677910035) (lf 1677910035)) (node (lf 1548349) (lf 1062972116733624328) (lf 1548349) (lf 1548349)) (node (lf 1990819) (lf 9003074032256896827400) (lf 1990819) (lf 1990819)) (node (lf 3277077) (lf 7674674294856513683506) (lf 3277077) (lf 3277077))) (node (node (lf 85837127663781805736230924) (lf 8265123208911926280208) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 14698537163) (lf 1062972118612672548) (lf 14698537163) (lf 14698537163)) (node (lf 16980517101) (lf 7453223277486374420500) (lf 16980517101) (lf 16980517101)) (node (lf 3178833) (lf 7748569363040101335100) (lf 3178833) (lf 3178833)))) (node (node (node (lf 2617368583) (lf 819744752043212816) (lf 2617368583) (lf 2617368583)) (node (lf 12684976293) (lf 9298239962830412316700) (lf 12684976293) (lf 12684976293)) (node (lf 16443482261) (lf 1062960569982378058) (lf 16443482261) (lf 16443482261)) (node (lf 16577781943) (lf 765702101170208804) (lf 16577781943) (lf 16577781943))) (node (node (lf 13892706439) (lf 131952334995508) (lf 13892706439) (lf 13892706439)) (node (lf 93091568025198314593337380) (lf 9298122885732774887482) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1843421) (lf 9002758780282980319240) (lf 1843421) (lf 1843421)) (node (lf 1007679) (lf 8707628905994274553894) (lf 1007679) (lf 1007679))) (node (node (lf 13745439023113) (lf 702640710196887568) (lf 13745439023113) (lf 13745439023113)) (node (lf 516151) (lf 1004418175020449804) (lf 516151) (lf 516151)) (node (lf 1892455) (lf 7305649320498383061004) (lf 1892455) (lf 1892455)) (node (lf 3522847) (lf 9002902918560800620594) (lf 3522847) (lf 3522847))) (node (node (lf 778273) (lf 783709901536215064) (lf 778273) (lf 778273)) (node (lf 14832771213) (lf 891806191083634730) (lf 14832771213) (lf 14832771213)) (node (lf 16040911055) (lf 6789167512429386874900) (lf 16040911055) (lf 16040911055)) (node (lf 3359067) (lf 111056580591684) (lf 3359067) (lf 3359067)))) (node (node (node (lf 9731907719) (lf 1135014318145765392) (lf 9731907719) (lf 9731907719)) (node (lf 1433647) (lf 7896134300734210031662) (lf 1433647) (lf 1433647)) (node (lf 103367511432038939215151126) (lf 129757338239064) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1153058410315284664) (lf 8707664933691781955620) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 114358941237384) (lf 963877535123947578) (lf 114358941237384) (lf 114358941237384)) (node (lf 1107986675685277846) (lf 9298239994716249522262) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1827023) (lf 9002812823478508863496) (lf 1827023) (lf 1827023)) (node (lf 8658067553) (lf 891803990382641190) (lf 8658067553) (lf 8658067553))) (node (node (lf 828746454143238280) (lf 8855220860888101011472) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 178127595151426) (lf 81370236354580) (lf 178127595151426) (lf 178127595151426)) (node (lf 2040049) (lf 6789203536828359393292) (lf 2040049) (lf 2040049)) (node (lf 3408183) (lf 846777890921480248) (lf 3408183) (lf 3408183))) (node (node (lf 2214797329) (lf 1134990677303001112) (lf 2214797329) (lf 2214797329)) (node (lf 114912858300615) (lf 1004423675128807474) (lf 114912858300615) (lf 114912858300615)) (node (lf 7852679219) (lf 6936804515414115024916) (lf 7852679219) (lf 7852679219)) (node (lf 3539297) (lf 1098993765584666706) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1335431) (lf 3408249) (lf 1335431) (lf 1335431)) (node (lf 100617059360903) (lf 9298239960631389061144) (lf 100617059360903) (lf 100617059360903)) (node (lf 16174948559) (lf 122609103093828) (lf 16174948559) (lf 16174948559)) (node (lf 68727597867061) (lf 1062930883168206868) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 13624369291) (lf 927848736091652124) (lf 13624369291) (lf 13624369291)) (node (lf 92487031301390908245950482) (lf 981897974504865844) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 104576584825608357357961242) (lf 6789068426640514777096) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727329366109) (lf 1062939679261229092) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 15944596496403) (lf 1135024766928781398) (lf 15944596496403) (lf 15944596496403)) (node (lf 94905178124558541550665754) (lf 74773166587912) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892581) (lf 891787497708224520) (lf 1892581) (lf 1892581)) (node (lf 3318163) (lf 828755795830571050) (lf 3318163) (lf 3318163))) (node (node (lf 15944730714125) (lf 8855274904083629555728) (lf 15944730714125) (lf 15944730714125)) (node (lf 1712327) (lf 122606552907812) (lf 1712327) (lf 1712327)) (node (lf 1941613) (lf 936825694213242892) (lf 1941613) (lf 1941613)) (node (lf 3227975) (lf 9003002001051137835064) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4630814725) (lf 3441023) (lf 4630814725) (lf 4630814725)) (node (lf 466953) (lf 8855256896282189807644) (lf 466953) (lf 466953)) (node (lf 12470512453668770955282) (lf 108858027212870) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 8121147447) (lf 1098959680724205588) (lf 8121147447) (lf 8121147447))) (node (node (lf 1286285) (lf 1008913530592428078) (lf 1286285) (lf 1286285)) (node (lf 64324987412517) (lf 1135039055815114804) (lf 64324987412517) (lf 64324987412517)) (node (lf 68725987057755) (lf 738665111585325064) (lf 68725987057755) (lf 68725987057755)) (node (lf 9445872513900345131228) (lf 9002947946860493013028) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 5838921751) (lf 6420151563962208682000) (lf 5838921751) (lf 5838921751)) (node (lf 68723570810909) (lf 738667311078342668) (lf 68723570810909) (lf 68723570810909)) (node (lf 7852630117) (lf 6789068428839538032652) (lf 7852630117) (lf 7852630117)) (node (lf 3408153) (lf 9002839868166017318962) (lf 3408153) (lf 3408153))) (node (node (lf 121508719730843) (lf 9150593946049359642640) (lf 121508719730843) (lf 121508719730843)) (node (lf 14698504331) (lf 1004403883113906214) (lf 14698504331) (lf 14698504331)) (node (lf 1957999) (lf 8117306064141126238228) (lf 1957999) (lf 1957999)) (node (lf 3342673) (lf 9002956967253887303740) (lf 3342673) (lf 3342673)))) (node (node (node (lf 10134560903) (lf 927831143100301328) (lf 10134560903) (lf 10134560903)) (node (lf 15906349227) (lf 1008901980485484590) (lf 15906349227) (lf 15906349227)) (node (lf 134155184259220) (lf 122609505861712) (lf 134155184259220) (lf 134155184259220)) (node (lf 70926621122649) (lf 7748398213060121411620) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 1140973581) (lf 136352529055796) (lf 1140973581) (lf 1140973581)) (node (lf 1499191) (lf 8043744299713359953998) (lf 1499191) (lf 1499191)) (node (lf 2072797) (lf 7453250292487068925960) (lf 2072797) (lf 2072797)) (node (lf 2105583) (lf 801731999043043366) (lf 2105583) (lf 2105583))) (node (node (lf 48932092846101) (lf 7895909104260166680592) (lf 48932092846101) (lf 48932092846101)) (node (lf 17181409464) (lf 1004423672578670604) (lf 17181409464) (lf 17181409464)) (node (lf 1958119) (lf 9002749775282748817420) (lf 1958119) (lf 1958119)) (node (lf 3326245) (lf 9002920932959310135346) (lf 3326245) (lf 3326245))) (node (node (lf 778263) (lf 8043564126041450856472) (lf 778263) (lf 778263)) (node (lf 120960239353996) (lf 1004423674591936554) (lf 120960239353996) (lf 120960239353996)) (node (lf 1974385) (lf 765693306419363860) (lf 1974385) (lf 1974385)) (node (lf 3539291) (lf 115454627168324) (lf 3539291) (lf 3539291)))) (node (node (node (lf 10268844169) (lf 107212584681496) (lf 10268844169) (lf 10268844169)) (node (lf 131403384971431) (lf 9298122879135705120814) (lf 131403384971431) (lf 131403384971431)) (node (lf 1108007568553951382) (lf 1099000919389798492) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8389615675) (lf 7674674287159932289060) (lf 8389615675) (lf 8389615675))) (node (node (lf 5570207763) (lf 1080971125435793466) (lf 5570207763) (lf 5570207763)) (node (lf 3825655861) (lf 9298240000213807661152) (lf 3825655861) (lf 3825655861)) (node (lf 106390194929471084095537232) (lf 7453313342881852227592) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 17249050873) (lf 1062940778772856870) (lf 17249050873) (lf 17249050873))) (node (node (lf 101165338624136) (lf 837748699420852240) (lf 101165338624136) (lf 101165338624136)) (node (lf 1459221259480481796) (lf 936830092729516052) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 8255283307) (lf 7305739392490930634764) (lf 8255283307) (lf 8255283307)) (node (lf 3359035) (lf 936849882932084792) (lf 3359035) (lf 3359035))) (node (node (lf 319523) (lf 8855274908481676066840) (lf 319523) (lf 319523)) (node (lf 8781650092566125297806) (lf 1004411580903374904) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8255332403) (lf 7748461254658811691028) (lf 8255332403) (lf 8255332403)) (lf 3178861))))))
set_option maxRecDepth 524288 in
private def p28771 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbea8a8c28501aa0334040514f91ba153c10a8011220a1594114914d884e1c4a8a5c29513151d463a881e0a287121c55650c991ba0d8c8a58555042a426c8648045097a450c0bf514b86c644d41b28461097a450e8a1825704c6451403f914993160a3c14a8a63157a451e2e88286a28b05e40f4912901e6262a8a1c313152a0d5c46e913b155a0d3c2768645027e28e417287750ef620ec3fa87450eaa0c4c54a8357066e23741318343221a2a6c4c5818303e606d406f81e0a283049c85d837ea27f03fc87f47398fd21ce4092513d8a9a15e429586368ec3208c3b0513b828e43e40bc47cd8fea1f3289cc8230ef144de2628ab8a26b2374025854f042944ce0d38c92a26300cc897c62506fe44b63cb8816a25703f487f5129852a0a3c55e903314c5449e2438ab8a24b430440b512380ca034484242838dde0a0c0f7512180da15b41ce40d181aa0344014511f8a5a0084842511d8c9e051417b511b89b21422801c195200544660a390faa22f060c0d95115819207ba889c1f50fee06cc888c78d0e99443e344832ea21b01fc0798065019a0892282c4e90a09442e2e685cb0a7544260a282f2a20f1fbc410c823104144162b28578a2070184021808086fb0da401e811f06fa0a7c880c76d0f1d43fe1b4803d024a42ec1be50fd86ea117287dc4f50caa0e6424050f989ea404c8768655090143ae449807310e54196380906521d614ea87bc3730b3614ea87ac52d004208aa879c5830112147412487fd0ed31e2c3b450f18032008404050ef803a0202876c061045543ae2b585690ddd0a7e101829e86631a2419850658e024192874c70506c1439e1038565044d43960c681cea1c71bcc30f86a8a1c30a1c86fc5d90baa14ea86ec4650921436e1008089049510be217870b0a19436613180f2a1af1c3c1b250d581d603b464550d3809604ca868c6f50d51433e0a3847e86f700e41bd50cd83c605e2865c201011e092a864d0c3218f181c22d50578a82160c1b48201011200e482b47978fd21e5a862c1e302f9430e2aa8636a07f40fc09250c18fd21ce285fc3110c4942f62a886bb0c6d42ee3cc873b8f161cea85cc5290a561a52809c56d202542de38286c4a16b1c3c1b150b3819a03d2858c353215f1c141b150ad89d21bf42068502a1570da41bdc54106f5407e29f901ea15317dc07e8125053e429e3b68732a14b0dc427b84f50739428e387902ea14319bc33a86eea13f0574092509d811e09223b6c8290ed9426e102804b04293a7e74f85470a863faa74fce9f0a7e3a8284cc23d046e39227edd0991fb615147fa50998a7e15047ee50978232113a171c35705c54256019837b00ea1c6638c8790a12700cc1bd509186e2019c06c839ca11f0b9c80942a58052405c15282f6836313a428181b1211b1fb4845c8310e8d1a160a3817c8d071a14341853aa113033407b50878b261772842c2070451404e1039012a1071c2418a8364a10315343398578a0ff061425043ff89ee03641ff507d8d16111c25b47f38fea1fca315c7090d0618ac83dc3510d8141e60a2831302f941de3408187063d41ae34890658b961bba82cc61302320aaa401c0cd01e51d9628e906b0b511c8e16080fd024d1c7e2ae805b071d1c6641587228e2717442f842478a46149c29e854f0a9615347418f9b1f063e740fe803f0e3e41d47bb821320ca0afc82c8f3b0f1e1e4c15687130e320c74191876510063c7c2c182470522169283ac1fd20e70b44109471f8eba1c7c3cb90599f06153c1b48e83007e4162838c431205d41be34f85a8a0db1e6c3c7437786d20dda835c7ff10521fe2834c1fd006e084a833c5810b4941960fe8213208e0afc700810d1e750dfe1b4837ea0c7160c2d250618d42169a82fc37b0b5241763c9905b9032200a82cc53d06f9414e82987648e371c6c40a8626a0af092c3b287130f1e0dfa82ac65902a20bda3d2c7a520a720a43c7505181ce3412827c16f03dd41362a2803d06fd412e30886930559412607f8126a08f151c16a8212a08b19640a8847ea08707d40f085010e9e20ec3f5504186de17d407f843ea07f1d6c39bc80b0e6d40f633686710ddd40ee09e863d02d640e633490378e861fd44124419883240d62e785f0a0671744145503186ae04ec31f82e50cd21dd441d881ca05f13c428645ab8aca0bb4034822a8b4f16ac28885a6a05b40a40f78171026540ae2c085a8a053042c08481ee87ff176c1ff46c989ee176c20146c78d8e1b6c364500b8416402a813c4f707fd409641487a48f371c4c3cd4e5b8b06160472d502390521d92810c7150f4d001e00380030b06092280fc6a10b511f1624b846515bd1e7638d87c48e2b1c543ce501d8f5a1d9a6aac033006200b46aa47ad8e3e1eb280dc7f10e5f203c39750198296053c0145017829a0524014501582860504014501380da08aa808c34506c5403e3bf883b1059403608682aaa017043430482aaa013078c0e75005831a062c802500783ca073a800c2af2002401c74882b11e8d400e36d825306650abe80182c7055e0b0c73c5007856a0b2c7335001a0064002802c10d005214d41565003a0060aec1688e64a0073a2415b8f3ea00339ec79782bf1ef13ffe370806500d207ba1bcc36906f13ff67fe8fff005a00c469c4fff9ffa325c01b8c849ffb00bc01a803b190d) (q (ReplayFast.packedGroup 6 0xe761b8839c88f713d423d447d89ea11f2284c4f10a1112ee27984ba896f13cc25b44b589e612d225cc4f30971141e27885068a1713c4285505986e24482822c317223914e629c90f49b7f155484d4cbd89ea41122d5c20b20b1143610385aa85c30d3c560867b0a1a27d41708641862628e40ba834322ca2a6a170cac10a1a27d41898a950be62374170811d02f2050415586410287050c84442e186262a542f988dd05c236ac80686419c8a0a7486442e194720cdc170898b0c822ae43a6c4f10505190633d88dd098a0d0c54d908922b601948a942e1952a237488680a305c241c455c42e18c820d5c33d86f7098a07d40db87470e9a20c43c68777106e0b842fb86a88a1b449c0aa831b147217cc46e8cbd1b7e44dc7278195131644a414a81e900ba2af4040842f0686005455c82ad090e0bec32c8aac832b237428680770ef2065455c8487155a19640a8844522b944de037912702aa0c6c51c81f1158219ec17382ef05da44dc4c58283157213a437b84c522d62ab409e848702d6459c280516b89d241142208481086a2ad41c98185093e2a943eb8409107645da89bd127147207c419b8ac10cf6143455c84e90dee13148b985011ce61fb42fb8831105e1aa26dfc11d066e17cc560916f05ce0d0c54d8b8f131601cc65785f722da33125c7d12703e2143455c86f7098a36fc65f8157171d36fe893815d0ef232bc66085f722e132f68938155063628e45608cbd22d636ac1738dad0bee18046e18dbb08a2142489b8dbea2d7055418d8a3922d6010c8778132997b17cc5608cbd1b560b9c6d685f71b8645b62a68636997b45ac4c58073195a0b9c65785f70c02331422a8cbca2d7449c2868ab9098a45ac3bc8ec11c9e3b1c30085f505ce115c73c516b88aa114c7288ecd05ce17dc73a41b183620d920cac07b0329458e05b90b2a22b03f414f90a7024d43261a18a9a971f13a428087ed10621d1c1aa8183208606d406080a301e506c61b181b1158243248b1834f171d06562868ab911be23743bc8487155a11140a88029032a44525c7cac113ea0c6c51c916d03e2449c1a18a9b06aa060c8ba898b22d636ac5c78e4f2252056414782950182298c55e81e101b210bc3a78aa5157220ec20486f7098a45de3f58502a2d728e44fa912706360b7c46e82e705de0bb40308081002600540208229155a0a0c55c848722d50a0e26b85088453411487d8441088608a40cd828303de1a5413e858d04dd45d689388dd0a1a2ae48ba8e4f0ef2121c55684450cb20544221915ca2eb449c16f82e705de0bb48b591738a1a2ae403b807b11be23743bc8487155a111424090fb00520e8411480ad216545b616f916f05ce44c44c5807322d945c62288cc4a2df36ac727815d195944c616f913122db325c657837d196944c689391310a122ae42628ec702ba36fa898c2df226245ae6de8e7306fa3a6a898d12702ba1de42288dc3226236ca8b1d16306c945a60b391678fde1d064118740a2c70c6c86c8070a2bb0ab417d50d993ea449c021806f06360cdc1a1834f153628e40998183003a043c0408e9d0ef24362893c4f509e22ebc8938aac80e327d419b8343069e2a6c51c818300e22c4c8ae8e9d83e2047425e8453036641143a38aad106204f439f816480e301c4039898b1d3a2ebc86c84571d3644bc7654e9da2c63a742798bb309862ad274ed1630ef2142422a8ab9098a3b348988e9ca2c7114c22b8779177644c45cf4779a08a2ab42438ab90a1b10c428641b186ca0c4c54a835706c6432419b88dd15820d0c1a78a9b147219fc0c181b122ca458c0bc8011026a07a40a38aad0c8a0b943bc88230f060c841219161228a44a405a898aa2cb060c19b807900fe262c0f9913b172244a4147829514c62af406c842f154a2ae420483a51c9944ee54a835711ba44ec55684ed0c8a04fc172877b0ef21fd441187550f06078419080c1048645828b1ca9506ae237c46e8179026a07a40a38143202a2ab432282e50ef2208c3c18321048645848a29129015a262a8b0c225045615a414441b1869e28e41a1831311ba2b040b881b11c9e2ebc2b2822b0036007403281ef0336133c86cd0d91d8d06c60ba8171069e28e41898ac1036232b4809915f08a632de65b8b1308fa32f42328aaca2bf2c4c8aed0d9198106c609781b0a113159411541b182ea0c4c0d8826904be42246a780e71316455e07c88030866448e53182911579422646f88dd221a04a44c59153051e034453141b1869e28e456081b11722422472890d98a1244da844c45721b239520d8c175023a0d3c51c834315360c4c09491570362130c2628ab5157213cc28441b1869e28e41a18a9b030619fc18988df11ba456c5d9826f0aca439c28480a322462ae48a986f703ea262c0d884052111455e809811d0cfe12f41d3915722b7060c54a8357066e2374121825d064244343bf898b107607cc8acc7450365455e1eb826ea2ab04b40bc50d9a2623922864c363219243641b25153851e0a545318abd229f17441445135885203e286cd1350636237412b826304ca453c86185550a56180c3048605042a0044022915305f607a486c91291315454e46e8229220a174414481ed0ddd453e18d88dd11be11748a7854f042a01148a98a63051e0a444c58abd086603e28a9c285050e43840f486e90c26) (ReplayFast.packedGroup 6 0x417e2a2912e91bb152c8824283897a11820acc3930901050e2dc841880e30d3c0a1821700e214f41418215008a0562141ca39042e2b041418313152a08645318cb714722374141c21713ea0c6c141853d1582237e10b8343153619fc0c1912703e20cdc82f8a63051e09e44c5832120e2065446f507f8dee41be2628500a0bf0df44c580cd0bb30a2c81985d90af10a0e560833706862a6c141904793160a3c1be8a6291bf2ae43c286f7098a1fcc28040719472050c10b8ac100e20c4c54a821914c6237c65b815891bf050c0388313152a08645318a39042e2b0446f8cb780fe0df44c54b0f8b721c4a1bec1f3066e0a548948abd01b20d0c2e8842f154a2a6c1438ab90812060c33f837c91bf050c03888dd86262a5410c8a631472085c560823722be23740bc914503d2097414248dd997e237c46e812f02e204a422980d1196e0a14894839f04ba03e44c540718286085c03881590ec70114320c54f04290566131825722ae4522038c31b1472050c17e8ac100e2050c10b8ac113ea07c418d82fd066e0d0c86c8a9b030619fc0ac898b052a0a3c8948abd14c603642e8842f154a0a1c55c840906fb090c37b84c50a060c84120c7870fed056633f8183224e0b7c0f89071032a2ae46de86f7098a140474d87eb06fa1dfc18f4071947227d40f88217066e08dc65f8b11161e01c41a18c97153605640c1867f0482262c14a828f22522af453180c10ba21d44143878104860c82120d1270ef244c40d8c1190c260ab20a1c2fd15820cdc0d8853d02860854131909b04ca0d3c1a18011008a28e454d867f03060bf4141898b03e608a403989f5062644ec8a2422983e60a541478abd14c6174421787f51572101437b84c50482140c3f9876282870d3c56082290626050c17e86410ec319fc864414394722b0419b8143195a0d0c54d828313160a5414780e7157a298c6a785d104ba0a1a141d071208e07d455c414394722b0446e814302f2047409781290506262c46f88dd052a0a3c55e8a630686174421780d115362ae4144867f098a456a141c33720e22ae40fa9047219108a64fa9127063628e4560905f0452393c0ca898b052a0a3c55e8a630ba20a1c12f8e530a8239220cad0710ef2065455c8443228508a65608a3913ea0c6c82f806f224e0bf417782ed00c21d844c58081002600540208283157228e456084c50dee07c419b88dd052a0a3c55e8a630ba20d0c37782290cf22ab4821813d090e20cc832c74102d51d860378a3903e22b048b9907115721bdc26285010fde1d84120505f83e20cdc1a18a9b208e262c0398cad05de0bb489381f1066e0d0c54d867f208e262c14a8073157a32fc2178ab90dee1314243916b1559411e33f818320e22ae437b84c5208620d43f9874b0a0606d420280a301f1410e354853f0d5540ee1039064a0630804879500589d2410a421c36920bd21061039160907f081c844483d840642a241dc369212920e6244903a9063081c87c482f805e427a415c309206120a629f906e9047082c802481b89e2446a40cc3692125203e2c4909c8feb1c342f847e989d641fa3eec03b208d1c8e01e8722849708041254249840209221dac36d0769140e274850287130dac1c4438f86d60e3a172c35705c90ec61b683b0842707f410942a384060a8a150c20305411e3601e8378887b0dbc21e438b86d60e2a1c6c36b07190e461b5839088730dbc21c443b86de10ea250c4eb09410fc627783f0893b13ac24e474f8f1a1d3a3c3c78d0f0d1df63c6877c83c31fd40f0474b8fea1d2a3c5c7f50fb91d0e3fa8742801f1e2c007476b8f161daa3afc78b0ebd1cb63c5872c8e4b1e2c39247718f161dc238ec7e90e391f563f487d48f7b1fa43de472b8fd21caa406c80f10191ece40787b28ee7208c3b947cb90461f2a083c831020d202e418882e8fb320c43ec478190621e023abc83b0ead1c8641d87208faf20ec3eb477f90761dfa3bac83b0ee9191e4058646902b202c40a47e590161f923e9c80b0fa51f8e40c87e28f7720643dd47a990321ea23c4c8190f111ca640c87288fa320ac3e847b990561ee228ec8290a391c4641487108f8320a43e046d990861b623fec83d0db11fee42086d88ff320fc36c475790721b62323c81b0c8d14763fc851c8eab1ff428e47538ff614720f0c75503c11d3e3ab81e08e631d4c0f047218e9e0782083c731020d003e390800e8e3b1c7400747178e2e003a388c711001d1d1e0fa84e90a061fb44188747030606cc417867f0d521fac41d877f05820c7a839c1fd0a7e41ca18fc355063d0c861aa8320893f13ac24f447589da11d223bc4ed08ed11e6276847887eb13bc1fa43f389de0fca1d7c36d075d0ece1b683b2875b0db41d6443f86de10fa280c4e90a0113fe27484fe885f13c421750ed840e43b2867c4f5219d43d610490f6a11f15b484750ad83f642b2865c5892195425e3099096a09b0da482650698a8641a2825c20b209541de1aa90768e3f0dac38f507d89e641f210ac2050429100e27b8402896713cc25943c786e60f1a806c20b20190ff627b83fc87f713dc1fd440189ee1002115c2070455089e1038226845b081c11642a784160a9a155c20b0555113e1ba844e844b081c112448389ea120a240c4f5090111fe27a847e8553082c15442ad84160ab212ac20904a9))) (q (q (ReplayFast.packedGroup 6 0x46f2902c7070ced032e06480cb0051480e3838508a403060c33f831ea3ff195c17d51fd8dee12fc28151fb869e0d8a7ffc6df1ffe0a2a8fcc645027e0b928fbc4c5036947d689c8782a3e71e043fe51f18a920dfa0cac1950d5d47be3848364a33b060c19e919ca2230cf4888519da33a456a8f6c63f0612198a8efc30923bd47ae184813b0c7e0b928f4c5c10ead479e0a88482a2af07e48ab49d5897e27528f2c1f902d5478e31e8664a3bf04ec8ef4113822e044c0f751e1888211ea8efc6fb03f2122c8ab4aeb831a07ba4d4c9a915fa270c2048aea935326a4206840b15cd26a64df8407135147762ed80d90801476e2a2837f225a188a8d9c13f236547668e1900095371a0454d4331831a0cc28ced19d0369475e09f864503c21dec17151d581aa087c14551d3825204bc01440e1888211fa06fc18306aa07cc07081af01be039c8e8c7310e820592070c7490e8a1d0439080e102c9473e2a88636a39b112422d51b58bb646d28e5c28503d20bea8e4c12103e206ca8e3d19d03651ece3d987f0869302fc1a490e48313062409581caa38b0a6c83b4d919b22039c68e51c3821a0a9a8e0c151090146fe0a38480a37b14040ca86a8a25f1bdc89751bb8516087c18d51b981a20a2a8d8d1b108821b8c25b51b786ea0dcc25a51b581b20a2a8d9c64505c546c622084b508fe0efc80c51af8fd6140a8d6c3bf032e12e28d5c01d0265468e1db91a2a353466c0b551a78e7e06ba3dac74f0f6946963a581b2a3471b6c36f84b923430794813519f958206d28cec74b0f0944460c1867f222206d28cdc7410e61466626784b8a32f0ea405183e08e8f13143a35195849e0a228c8c321232212828c9c29905ed46463c58784a31f079425c51438686450a8c6c34306c52a5606c8a94a31700e48c4c37f230f02948c2c72d0f31460e3cc837ea3030f3c2f850a9808642a4014517f82ea010c8bed0a9010145ee0ca8500a2f316dc2f8515d8f16061433e81e108d2127a891c39707f9262e0a2817a80e3262c05c898b22ba01c485991652245454e3ec87ec957b454c1bf498b931601c48b28abca287450c1b151778b3e0f82381c1830e05062e0c4818b00514576214915c8e070cf43815175831e073a8b9c189025607328b8c50522ce05b28b7c6dd0dc61b12404c72d101145ae32886ee8c1b183437751658e1a0d8a8b0c6df0515171e19e85c6a2bb109c8ae515f898a1bdc281515d93162af614a8abca287093436d86df066607948a1515b83061c0e33f832089bb1c0c21284dc8e1f1c3c284511b882e446a8abc50522ce05aa05dc0bb0262072a114c6fd045242b28a9c75f0f31452e80b82f890371c0c40d46438d2612ea05ac0b5015a00a22e3c67f03060d5426286f703ea13a43f587ed0efe422c4058321063e06cc0da86ab0d52410c04485830bee03f42d287ff20461db428e8249053e190c2e38756a293190c14f5145884a428a8a1c24d051144ee8458750a26f0f1c1f051118d562b06888883680e30d440384ab98c5e1afa55ac4e108b12a6e0c384a09473095413748df83d205e2215c14505f101c61a78a9b156a2ae456086f7147207d4262850308561c34038820d11bd44c60309084953744c454d4aa5a10a0bea54dc42b0e1a2ad455c8a9b131610240a18aa4953710ac3868071041a2a6a898c427085544be1148502a24f159484244dd89ba142a55ac42f08552a6e1a185b914c602e43fa8713019209bc2e5825488570d3c2154761831e12e2215ca39224e2ae42158705158213140fa86f1157a44bc28187eb0ec21f5c2cf834311be2a6c131867f22620f841f283a90fd22ad2898c429229544be8938ab9157a1014206840713162a940678a62a253167c1f24507884a136c28351278e1e10aa890c1850986447633e84a08ec30cdc3f6880b0ec21aaa215c351085532de0fa8cb688572af4038820d08562b0288dc3b707fd44360cc8693097143e603f80f6956b133c55a50ed8dd21202531c0b901e910ae37a82950522262c53180cd01720d3c07a8a39080a10ac55c84c503ea237c28150d9885203d2823c0cd05113a760228214996f42b484681b4971f03348a74aad81720f92038c35100e11cfe845873e952b176c14449f58aca43b246fc7ed1016422c3f5877f066e0d0c54d81830cfe0c840da86ab0486028c2cf826e8cf71e743ca437d818a1c82038c34f00e10b860f4817c80e301c41b242298d56065640587ec80e306544fa8313152a28e43a68ab903ea2b0426286f700e219ec19b82290686098c1328a9b11be060c14e898b063e0a3c14a878514c62af43f98713080a140a114c313152a0bf403885f315820b8410b82370432298c1a18a9b05520a7465b8cae832b0bf451c8ac1032a098c13288df13160a3c0398a630452085c1be48df8ec6455a3bcc4292165065617e8a390e9a2ae4560807105c2055410b82370636131474e9047224e085c1a18a9b030608dc0fa84c50dee19ec19b877911be065428087eb0a9a1dfc76585f7063d1de68938a9b0be632fc64b84870ef22e3c556844505593a76893815506862a6c0c1831b05fa0cdc74e90d919811da63b48754a1ef012c32050f38eae1faa864c7210fd542a602e805f03dd427e38e8752a13b158c84ac54b0af1424e0f087fa80e301c41b250898b9e1002838c01b0101) (ReplayFast.packedGroup 6 0x113a99ec7db0a0902ae31f8668814f02ac00180a6a67741b440c5339a20e141299bc0cd0509203636f83628bcf1fc440685e6a66b09fc2ee533383ca03ca998c5f701fa0a8296bc0fd25f1490617392d724dd40fe01b903ea1830b3486051d7891249028cad215232946ee27691d6a2e307e48b840d581aa46ea152c53505494c963289324a59b022496652c78a7e4b1a8fbc1f523ed1d1e19d8746907b0b0441e53158abe4c52444c1f511114bfe26092fea65f00e41bf502b8a8240aa915c35924553ffe06a8ffe8177138405d532d8e1a0d924e7c5cf139d49a601f92688c2319443085201867a48028afc1f522bd0dee1b4837a901f080440747dd83fa1f72211c0cf08454cae0f280f4a65302242c18248a64f15141bf53258a6e14d480c802907361202991c3bb01a60ff28e0c65923814c862af85610ddd08a62628228a63f18fc17147b3812a024414443f38a061ecc1f9531d831e12da98dc2c9059a331298cc6e90dca185488553178b260f1a98ac58b0a9614ea989c06703dd0fd606385c907e94c469888df1056e36f2988c2cf057239ca987d30f057a0b547b1530f9c660afc6f6530da61a0afc15e8e26a61b37ac16a8f56a6171834156530989ee033c0f7488989821402443c887111214ea97ec48525f933ce65f8cf3056e345a16cc29b05b14c1e1a890aea60b174c29d5163885a458a35fc6df0dca1afa4eac70913a94bfe0c292fe934b269420389b0a60707d40d9530183f610248fe52ff83ea06d297ec6fb23c54bee62c92a317c54be62fb829ea5ef0b541608b94a5eb00fc92c52f38f8210f2978c46513ed4bbe2928636a5db03fc07e8bf2a5d703f415e90fe8daf127c36b8720a5d30c4c0bd52e78c0e113a972c6090c6d4b8e2aa92e18092085296fc48702454b76000837ea5b70c8c14447b589ea13dc3da525181fe494296cc44f08b94b5e00e82aaa5ab13d427b8b2520b22c52969c4f109ea4a26969928913e14b4e242848b13d9025e27984f7012e0f1a968c79b0e3d4b3e6418c7f0d4a305a57dcafb14ad4b360d680a8a59700e41bf87990e5a4b26075923aa58f1a7c31152c59b7e320a57dcafb09822bfa961c17502654b060868132a57f0fa48ad52638672498a8c4c0e723114af60ba80808f6b2e4482c8ba287e31ed41f852bb9d3a2e7a95cc4f509ee2f3c82c8c4aa51713d4279928aa30700e4054872d23054ade24b9260a56b0434156526b8a9249aa8f5c5190765456e02d855d07192b8e2458ae28fb7441c33445ff8916137c57940578bee1cec2a2836905821c8c07e86270c4a07c40c285ff05420a7c261849f067a04ec3ed87df22721e1c3a791eb00ae456a91ac4f109ea13cc2449234a2d304f40fc84870dee45a428052b3862220e2958c7a521554abe2a083768e371c6c3ca52ad8a8a43fa955c0ff25534a7409252a78a62113a952c6970c6d210e2a08842a54713cc27b80a18142166c1e352a1821a4a7e30482aca53b1cdc94dc79506f14a6621a8617023a117294bc3ef07da424a94ac7370f2a1e324f7c4f109e627ba50ac4f509e6425a4e6c9cd252a28442628a14a52b13042618a1aa527151416690fea52342ec091528f891e298e3e887908e5310a453147178e521c5a8f9c68123e64712946c05310754a2e087844ea5131224554528789ea13cc07d80ff01fa2d5c5a48613089d49962fb80fd06fe1e3c3cc87950eda1cec932528596ae2d2484bc375212d154e2a98e9ca5071604917c54124b517fe2ff867f0541275618c8364939f107c20049cd939a27544e7522da45e48b2940c56524dd49fe3c0831ea4fb49f415f82c1192d49f664e82d5195d49ee34384b2a4f3022c052527786de040c0438710a4eb063c25d527386460ab2938c08b0b020ec286dc58321b549be173822a8d831a24360526d85ce0aaa81fd03f20d1479e32c91e6a4d700fc1095269806e00c464752678cf60dfa932c81505421c8c931c33d0c4d49860828601087d497e2a4925d807e0dfa3b8c5830b511d5640a8804811b1dc43aa405783fe023402b800ea14f03f401e8125214e0a7a910c29f24421dba92bd257100e16a292dc37f20ba169292cc37f0cf610f292bc7972099495601182a6a4a7022c24b83b2a4a3057c092524f900e1cac91d524da0420ec2925c0ff02494926303853aa48f09d4135859104a94916829837ea48704143885241827a478c81b8166a47f14c431b523d812a095291dc089014948e62cd80a104a948de2c483b0a46b122c577523381fe17d421e52318f3a1e82917c489091626ba916c9b312a2121c4df522b89de031c0f052298a922af601f8abca44f023c2c483b2957b2af410950c18bee03f4913829f0ede1db48608811217f42fc0925227860a0c1c892c125224a1892912c5f70c4d488e04480a8a4431e5c1bf521f80aa0e3a90ec66100e127de3008105087927be4f889ef097e27da90cd21904251d6e40a875aa43717dc31252198eb620543125089808a155410a44238846422290bc3550cfe1d5a90ac209040e0a1a308c44d09051836308860ca42719fc35552119bfa3e5416a8e7ea32b00a40689194a41f051c0bc41d38fe61e2c28181d30941483604d809107c1482e05b81ce8e331c641bc52098c7a04f437d81f9207340e40b3520783321a4c25b46ff8dfe18c433b51bd8dee)) (q (ReplayFast.packedGroup 6 0x5de0a28176a8af137c363536b82a2470465e861126d5515605f81d0a8a71b9436d85f0a8a3152c294858d214215e2a26c37128994cd62ca9334a83b167ca0e53a58ca24e929c0c30927014e4e3289392a89f00cc99353698e0e1d3298ec68b263919ae328866a85f3196417c46118ada4da21a6c14b0c210cc61a68330a2bb13ac8ae43f189de0fc2904c485241146c68db91b0a89b159c29d544b8df61402a24d05d06ed20063dc8800a88f129c0cd544582e607baa21c9e3090e29ea3adc393238118a63ad8628a85b0184a16544183c612daa1fc4c7287b1f8c3c9543b813e12bc0cd52d1a5a21e3aa1cc03d007e36e2a1bc7b91002169a2b4c569044d2b1e09d813d158d1da62c48769101d179e37e85e70a054cd62b49334a86b153c2af5433a68a05f2a18d34502f148de0479236a85f0824102826c9233223c48c8487125950b62b49084a85700cc82f542980aa20eaa13c5f50c4d43ce1aa90f287f30fe48435425a02a05f26b4c05500a635a2a11c03d20bd508601d8ca2a83f150487f541d8a823a7aa0dc5950bb94c0e0c284c1260511d631e8474a833046422e538d8cfe060c355d38d0d55505e08786148483457c1208702a82b15449724d879a16039c6c354138c3e4ce637d848526724bf20ecd31f03b20c7aa08cd8101ce3402a07c5b927b150360d891e6a6ff04f49bf91e2a0df1bcc245906ea4ff0c3c24593b88eef048409d83090536060c9da93810daa49fc3bb540b89961c3a807d00f0e05502619f8ac0a80f12248f1540583e2500e09093eea8030d442de90b6a7ff0d442de84df216d406e80d8502a67b1bec31e848526794ff605f93ae8723016c1c853fb86a242da9fcc70f07ae428a96cc4cf25b14ea637493a926094fde2438a7ca7eb122c2448a78a45b055491653f3821e11629f8c1b12542116a55cc6e50dbe2ae29f7c29b238d4fb621683e0a2f713148bd4a1d943a4fbc9f68a16a7df122c2448af0a7db121450753eb8ace0e726e0cdc1058239da9f4c42927ad4f9e30482aaa7cb033c1fe53e3857e37ca9f0c44508fd4f7e2ca8254a7bb0ae479f4f2f9ef237dc1608f2ea72b4e8c9ca53db807e4a0a9e5c60927954f66104820504dd4f5e05c80f88d7f18d435f4a8f8c7a2a3a9e0c6e50dd214d49e050c38c12430a9eac6ed27a7024c04881ee864b045419282a6a7a30a6c8d941b783ea06da9e7c45b08c2181c31b53cd821e04ca9e5d39f08b94f260f28334a78f133c25950f38c8a43ca9e2c42f13c1403e8079212a1e713a48798888958319f426181851581199630f86fb0cc94016260818520094f0e17e8364a07318f409e9038a78318542258028a63b134c98e53bf897a117a8e5c209040e082c8e551f9843247e2667cccf047a39329dec23d19a14ece29585310bb92b060d98ac121c540ee37286ed0dd2442c81d820904164eca9ddc2f705ea053484245b58c5e1b9436f85b4a7731bdc09084c502cd4ede18d8364831302dc27080f901ea4cac0c481cb0086032a83dc1e901e916d62da907aa7674ecc17d53b58672037a9bdc6f303ea4dea8b3d1670a014ece0f18334a763111c1db84b2a75f011c09953ad840e082c17a53aba20e199a9bdc33f2755059e0f885010fde1fb43a0908b26f6059a9d5c4c50c3e199633285008abf157c2bc51c7a4020cf40c191c6a7530e4c9c953058bae4c1298ec44726394e9e2238614a74b110c23f53a386ea0dc423d53a18c5a14ea9cfc20b06ea184c29d539d888611729cdc2c11ce54e66309845c8d9b0e94366845ca72f08241039336a72b406424046cd8b564d8a335c443219d199e33586cd0ccd4e4e221847aa723187c37d84ff0ccb1fbc3f688211016199436890e2a71f19f40c286a9271b2b040d9536d8de64db4335538b89c20f928bdd17b2425455e37b91568e2f1c5c054536da6da1aba39fc73f02c94e263799216a70f054417d41b7867e06da0cac6fb0c3e13148af833f03294e1641080aaa3e70d5c8f95113a226140a987d30f1d7e36e41608e6ea6c749f49b151a78306469a9c1c06307f94e0609d931ea34f04848d344798c7a11e29b6c80b103d4c36986936ca34f07c48d381668cd318fc1848668a337466c0b3537fa06e05aa8efc40723bd0e462ae8390a6fb122c37d816b206e199217cc15105f1406e80d80eea4fb083493e8cab057a33da0eac6df0e9905b61d28c9e82d305b40ea8168a6f707640d9537985aa48a20dbc4c522be42340db53778c3e048470a47478dee1d1a57ad05921220a1250ecafd143a121c57a5375954626242048ab6a6e74dcc9ba89410606250a9bac309061e25f29b9c99500e20c044a84acd959a01c4549830913e52b36566830f060627ea566cacd06022872723c2371c8d4dc6034822aa6df08fc11a8caca68742cc9a180f4a6db3ab46da82c11cd54dae0d882faa6d301b4842535180d24d429b3ccbf046e393a9b2c48b129d4d8e93e8cc4a6c304f409d8ac8a6bf187c8f1535d899e110422c535b85364c7a9acc6f30c3e19929abc0eb1ab94d5631f813b21254d4e030805f05f5141637d81f90916141272ace551b560b04722535185da08aa9a7c78f0f360e3a9a6c02f196948862fb80fd24414d2e1a382aca6931b7c1b25347a05204ca9a2c1e901e54d0e06785dca1e71a048795341819e106c07b533f8226) (ReplayFast.packedGroup 6 0x2e1a490cb5f006e08f459983a518c630b42a4837f0f321cb407587c8922b31fc15f8bf68f93029491d808b17be4a8c62a46d5a30e2062367c23d1665154615e8bf68a17250c4a2829b12810f1601f803d1b590766181829b0c7e19fc379861f03b2207433141d98eea1dfc0ec43c3898a07d48de43c18fb21f220efc6332741076e6448c95057e321a0ebc607219d02ee20290a307820f0c27784ed09d22b8448a80bb148a077c1cd8399074613bc27584e915ca2424483868b09da2b8430b81db03ae1b3c2208cbd158a142c50383c50c5e18b49d28aa115d22b9c0f18121067e47b483e8825097a4692285c4411212241c0a3850b096e115c0bc450b832e474c86643c589d213bc48389090a7613b457084eb15ca110465e8ac50d16185c36a86cf078a2b9c8f6881d103e1dd440593810532142c0cc8ad105362a82285c909120e1a2c25d84b721ea12f4268833515d22b4419e86a8878b1104273864d01c2078c81e85930975064e0cb819283bf13a41e084ef122a242448384ed15c213ac5728405074e077c03e83c483bf0f0427784eb09d22b9420283a700de13b457091c1158a0f0c30b81d703be1b3c50383050a16193457391ed104a1d0c0b28441023a133c22d450b89de13a42768ae109d6478457244b9869e459205dc3c109de13ac2748ae509aa13b427484ef07822b8448384eb15ca063c05d91b08893110425a440fa33e1aa21e0c40f0782101426791a2881f0f0427584ed09d210148a2840f15dd0f0625c83c10786101422444b987820e4c1e093930a160f042a884eb09d2245425c892112461014982840103d20ee4a38853a922b15341e144b98a1613a427585511242248c1e083c3080a12e448a8bd307f6181c982491587260f0225cc3c3080a12e22a8c3c1080a0edc1c98b2a897315441ee43c1a332142c27484ed122a245c2758aef0786101425c93b1076e0f742a8930523420f0225cc4eb09d213b457783b709d613a42768aef080a0e5459543c18d1614ec1e084b8a333142c27684e909d6133c577450b89ae142a224c4510891142e202850aa31f0edc1ee47bd86320d82224c393231d103e36f86dd28c10f0e20290a3078641a43de43c3a4e61ef420784e709da13a4202837523320e9c22089150892111c98283fb078612bc25190a908c146661ba92730f7a103c27684e9080a0e4c1ca89150d16111c982853b0782409c0f291988327064c01453a989d213bc276935d15c149ce27784e909da2b849ae87bca0d3133c22c43c588824e4c8f0847d0dc619540f190190a760f1425d4be7877a4f1a3dec4ef09d613b4274840517ce41a45778ae50f7a463e23e847b03d21ba4200506997ce135c22c4c0f880a428a5f3c405214613a4275892109de2b942768aef06ea103c20287bd275210040f4947102b21ba432883fb077214ea5e9c3fb07fa1ba40f4848296570fec1fe86e5231d190e0cc86429617134493d468b8d161a3c29d48018ac2194429d47e189de13ac59547078e0e142a3dfc4ef09d6023c2c483b48f7b13bc27584ed09d22bbc1c98ae48f6f51fc3f094828ebb1ee43d3440f8a96103c58584ef09d230bc3ae87bd0f6e521a3ded02528fe0f4460e475d961630bc4008b4b09de13a42a78b9d0f7e2ddc3ee875d0f7a03ac20847bf8a9e2e7429180eb006e13bc27484110f7e1cb43af923b20d241cc5e982bf181e2f9c0869272881f2c2c400854b185e30ac34f84ef09d2178ca1b840e98d70e4c1d34b318f3a1e541bb4b2b8f3e1e6c3d4878f075e000c1bf4b1189de13aca3d4b0b900231ac2a5854f290a1e64598875f291a2cd4588803f29022cac22987dd161552363c887b909de13a40768410a917114c5aa54858a7a206459a8b11007e42aa598c7950fca521459a94831661521629e80ed290931ae400853d18d613bc27483770f221ee4a43c5e3081d31aea46853d290e00fca45925f0f1e1e64812875f0f36152c635948f29221f745c454918a4e149427784eb09ce010c087802901060ebc62b809f0136413c040548f89de13b4027806307163112a46c0dd0a7a5212a45c37f0cf6522627584ed0bea10e2a43c54b0a9e2ed2a42c4ef09d210443dd8376a90713ac2749482a90313ac27685f5290242aaa41c69f098d520633d8438a8ff13bc2758581075951f63e9848ea8f7022c1d75467835213225f0c4eb09da03fc21d47e1a04a1f82400c80118652ee6087802896c701541c5480190022ee427784e924be2d8c3c887b9052a10425b1c4ef09d2519a400d47b16c613bc274825904ce2f8464085830bc615042d28801081d51ee075803909de13a420887bf0f721cb43c890ab1902096c91d8be0a8f3180414f54778b020ecaa3ac6fd0a0551ce206840b15411da61008768a8df193c37752b383ee01cc9594de9a8de0b5415f8de8a8e31954240546f9b660b04734546d8c1a0aa290cc547243151ae03993628c17183c30586eea8d31944377860f0905519e92f87bb081d105620a87bb8f761e4a301c6050c061bba9d8c68b27615196095813101a1301e60381ee8c97192c324853a88570c5c21554638c9a51861c981591aa307a42004479827a122423c4d399a720b046a848098b4e2024053545f8c9a1202a2ec58f078d516e90a802901a20184145428d840e0a32a2cc37307c54b9e23092e708b5)))) (q (q (q (ReplayFast.packedGroup 6 0x14e443785c1080e13fc3f587570cf249d4433867d09ca21da27fc6fb0a0a13fc423848529b6219229cc70d216240441b1853910ed1a5638491fa8ccb199484188728ccb21541b8837523ce219431e84850df65354430830d0cca21bc20387db09fd1996186837106ea479c432848521624594a628877066e211c0fc8664865323fca76870d23f60ca443994ed0d2a5314423831106e20dd48f38865085e21ac42588550242482234ac8590d2a0ca4439863f29da10bc43586fb29aa21842778535004e0dc41b990b124f6212c43384c122ca0cdc9a5834710aa217414d91f31ea60fb47ad4695a9da459443b832910e6450c29cc33710b221740ec8854865353b438685d10a6a14cc84194f10a7240cc8a381e503da46dc1b190a106520d4434a54f1a65a53b65e589d529cb1c248fd94de91ff23fc85894e48df31be449886fd12691be637c86fb125d53a605f8274a9cb47ec38494598a6a14941ba863708b10d4e1a990e8925724ac49948ffa8b2028ca72870f29d223fc8a69307052a24e2a6fc02700320dd4a6f48ffa9aa53c48a188a3229a23faa74d4e904ba53b28a6c70d0b72453247fc1f329e606d414a88fea9e7422c3f6915f052a24baa78c373080a0f742dc94ef125e102c48454ef8812103448654e586e653bc1ee842729d55166a2c94e529df16e4a75c295115153961b983df084e53941b983df080a450c21294eaa9db0dcc1ba91b7096607943728288a9d70a5449c88db11fe1d1c49754e986e60dd425986db06c552a619e94a89257130449554e7890e21e2766c6f9256539d67668e75056a3a12a72c5bd28b149ee1b9837524f5538e8af87470b8d4ed647088ad112a04ec09083012769228e45184c3098a248a451c8a5097e228aa70c64d2745537e099845aa9bb135c1ef54db86e20dd4a6cc14708f9535e19e921296170dcc1ba8b0aa9ab176c1b8837301b2100aa69c1e30399534605f83e2a99f173c1fd54cd831e46daa65c42907bd1b2606c86c8a9930c5c4c554c7a02646d2a62c70d29870c4c1b2467b8cf610fa0dfc015002606fc0cd54c1a9820b448d854c1a982370c15d8daca9830ae41698e78a01f0cf480747bb8f76104a884c313221152fe0fa84c1222552f626281f5225d52ee04f83c69bd31664194825497bf37a45ef524986e20e6492494608b1b162c2c686eea3cb122c09d830923c952e619f927ea96f1b7c14354b59c7e36f415f8df0a96716ec2d8853aa6af4d5c75c54b18dba0d92a57d0df0a76164414454ad8c9e1bfaa55c3cf08c152a637b84c5201d48fe290923ea94f046465e54a5816609baa51c34f06b94f860a593e0a9431114a30549f98862b62a4ec44508b91b0638286c0a93707049d7518786f600e48c3549981d6069c053549780724b229d0c531274152560f4828aa6cb4d944de444d86e20e640a5847f089a14ea96cd2d908c1524e13a809504d94aa601e80fd02be4aa22dbc5b704d9524691b901d101d523e3d9945aa91b00f494ad29524a1521e07594858072022405287270e5a408c3cc82490a220dfaa3dc61120262a5482a9058a28300f48a054798b9e4faaa3ac0cd05155186326847ea86f061451c50d9816e4362a06c1f50982140a9e3c2470af14ec60a29370a70f19649c34bdf97be3a829d0c25121c147d619d829b238a47d48d94b87970e4162939c277265147dea3e87a0a3db08ac87380650511041e0838750a3c317d490c47c786de0154232800f0f8e10f28dec2bf05a20b546f351b1a3620af41678f46a363385415b8df4a34b07a403e91a3825e05e2215c64f085506d60c1833d03691ef638487bca343503482a4a3983ea1304a3a9153093d01160098041008a28e2863d0c70c6d467e13c9328843b1db40ff85f701fa1474388821d25f145ae27a916aa3330d448b251898e06060c1208785080a1d2c07a80a323ed44962fa80ff224941d62a39074a30b15249974bb980862ee2867c35702761d3a866c50322a61282368c6d1063d31fe386835e98fb10248af4c638d1242da62ac35121d1310e19d81d8985b1b9437686df26424202604c10528f12fde1ef945d07c92f7e1068de91ea20af47104bd38a5214842bc4bcb8a5a14942bc4bb38a5e149c2bc428d84120a325c3ccbd20252d7e8e0861105f11c2e38585d10ddd2cae07380a4922b00d40d380a88f93008c00981328aa324542a88b5f01d630b401c8b2b0f321cb43e44b2b985a15445af8a0780720de22a8c5511766281c1338c7c940f24546168541140e178c3c9905b16552cce8c28378965715445d9825920c62f7a503cc2d0a8215445d988190ec62cca48ac91518c5248610080890e212456616855117661d8c5998033122a31f41bc87990aa22ecc1338b5f0ec62ccc39680e70f91245648a85511766153c2cf821500920f8a48acc2d0aa22ecc3b18b3300664a8c1e683cb17be2d7c63e8755811215048c446cf8c4a1d542d24551985a1b3c1d283a31886152401f8c630aa203744908c5507d20dfc3cc8791047608bc3af87b918122f2c935841300c215942ef926f21022452490c549007e281c490455198c6152401f89210aa23154503d2a307a62f7c63e837f0f26416c2f190628aa3318c1d18c43124201042a4803f07d20dfc3c787990f361d7c8ad926b179601842b28081047630240ba926f0aa2) (ReplayFast.packedGroup 6 0x640b5911f042a20de9b3822f27791f6e2e185c1121e535446247798a82169482e881883b30dc41b981d889ff119c24f441b86e20dcca6741d988364f920b5c16b03b24c1c27f46d9817209aa27fc0cd29aa009c00c837106ea450c27f81330db2459485a836306ba1b7c38482fd208e090c3bc8837113e22ac43c88ad1152229420387db0c3e07e48f39339114120de1b186df208e090c29a85250e1218dc37890b522ca450c42e8837126624c49bb888c90bb0cfc19c8902906f450c41b8903120249fc441483783ea14d42928637019a53541ba81832312244444a8939080e04849df91128ef3226447088cb11a60cf48c446d9804214b436c908304564cdc12e87788fb722744568c4311351b6629a85250c6e006401384ff026643f227fc535004e450c15680cd004214b429c822b266e0a2c36f836304ba01fc40144e5914624ac45643558a4a14d4194c63721f907660b580cd21b105ae19481d902d613841aa4483a37a46c21aac4e506aa53aa207c4d711490d5616f84b9004214b41159033265a149400c8215085e14d401382ab09ca535444f8899114a10241aa887921e20c6c09980730ce64d8a1aac42f114a459419b932d05fa07a425e89d511560d549c8930711590d561b88375090a11f4450416b83b20ca427284bd02d60d5420794a3069e120a26cc2ef0455120ea6a8535004e450c1b182ad09061c2428384b90db207eca7784ff09b223ba36cc8eb0626223227fc5df03f653bc85687ed1016136447988e311e219fc19d90e289b30bf429a85250a6614b41b8837523ce0c4c44388952826224a241c87f0a722322207c535004e21e444d9143055a14e21aac16b0e0a42c443c94c3113505ae272815506aa05ac878848309b20c5420744d98a4a006410a8155004e0d4c44c813300e60c2c64f8cb1059e0b5467c86bd1a15120e85888aa82d70d5427281f7097a0dc41ba840f23ce42c444c88a1061e04f4244807302d61d043f7944b09b22292207d0b111350d5627284bd29aa0dc41ba914306aa479c841840f1132238446688cf00e2141c09e848900e60c44469840922ad103e8a194d5097a13941aa908306e20dd48f381f7081e227448188f71202141c30f813d0c7a01cc185937d11f5103e29a8525004e450c15694d5097a13941aa90830c6e006410a815521e2103c455893b21d60d3c19d8d1d19d20afc659440f8a6a14940139143055a535425e84e506aa420c31b8019042a0554878837106ea479c20788ad123e0d3c244807319e5103e18784bd067619fc379861f21c620cc410840f280e2282207c34f1d2236440e191b086ab226c47988c911c6141c8fd834f09720cec1ae88eb0e1253bc17e88f109164e420ecc32909ca12f4a6a8535004e00641b88375033a07cc27f914303b2055420782ad02661b643ed88e51192238c27780c5067604841aa81830cfe06cc3a2874b0e4220d409a813d21c6239c478864d09051f6e29a815529aa14941b8837523ce420c878863700e6149400c8215033a055401381330a6a0ab40f99363119a232c467807109de03141aa8183027a0c4424491a88db3055429a852500322384479908321e2085431b946a881f07648a184e529aa103a332c48b090e243ca708904881f05540ce840f1222240c27793b4881f07cc25e840f11ea232c27780c5067e17140c284cf11f1171609d835722764722207c1f3097a060ca0188cd09de031486787f709ae133c469930111a107668a184e529aa0764062891111ea22144ea85c5119a310c48741d9a9aa450c27284bd03b2171444090f11106060c44a833d0cfe07cc0ce8535004e149400c82ad026621fc10a9083112618dc379861f26c6039c20745c5897a14d401389d5055a14e447288f111e6232447186f30c3e19fc19e86a9106a1fcc26784d711d24c04475453986260514a5882f683b3535414e914306e60dd40ec8181030a060c47c8903110612ec4ea86791196240419f86f30c7e438c181861f10662084331429d86e20dd427684ef110a536448241d9a28607cca6a87db0fee21744ea829d026a04fc2e2866513aa14e419e86d903b2233463e88d28db324c463e890e8b8b0dc41ba847d11ed0a7629a85250c6e0d5c39081e10e8a1dec3c2829d1206232c19f81b3023a43f214ec29d11c224ec181935a853b20dc1ab94d504ee0d9c33f833d036a1c0c900829b053a233403886f30c7e535c82186d90b8a40c242ec35703e62254441833d10ba07843c29201053621fa42ec5350a4a14cc296837106ea04d409f88870906193444981d910fd1f6e1ab82df228607cc29a80210a4a14cc296837106ea1e1c3a78135027e08ac33287db1106221c381848304861ba414347db93aa536c46788f718862472332c89529b6247a29cc9d5027e04d485a83370a72233c47b81d9123914e61b8837508f913fe26f832889cb139426b886a89cb139442584ff10de14e48cc88768a731c3429c914310ba1d1c42a4539880a2c3a27fc4e5109607d4a6a8861097a1bf420385030fda422c27f88730e12450c4ea885d108e060c1b183372392215227fc6fd097a139442581f529aa218420385030fe61704277837106ea450c42e835509fe1fec31f863d10b2479c43244ff8cfe4c1c43b44e5a9aa218427784bd06e60dd4332885906ae1a5443986fb0c7e)) (q (ReplayFast.packedGroup 6 0x3a8c72c8d570a8a22b699788ad0f1d240e1b9837508ca23e41658e991d5e356c72f854520ae4cbc47fcec30f1e409491b83e907aa3ada47cc37306ea3e347408d831e3a3e0447ac08b0b12092c829925e91b70f141b8837511f223d435c845711f60b2c46d48fb86e20dd47b484651ead23e648e85330a5a103c292853513aa221a47ac37106ea23a435c82c911b73ccc2328f388d730dc41ba8e7108ca39aa207c3c50a6a14940aa88b121fa185c35e86370d72138424381551162236c4748121081d23a61b883751bde11946f548db91b6048486b88a491b70dd41b98535004e0ab43218155116243f429286bd0c6e185c19b84bd09ae2294491893303e24e3c468c5770dea24ba458c027003223a235cc3c5066e12f429a802706e60dd435c82ab055a52b4321891f12260d14450812103e24e3c37b90d7122d1ae61e286b91133138445046b982aa009c00c819d024204cc1858de4878b12f41e281c50d72215601380190266536c46746b9866e14d4013801906e60dd446d92c111320aac156864311a222c40c284ed023a0dc41ba907900fe21540f986b903661d1436b872108d223d47e748b186b205ac45848f586e20dd49148ea68daf1f5c276846508da1b5a46dc37511b623d423292291ce123d61b892291cd5236e1b883751e9a11947a443c5a1fa14d401385250d7a115c31b83c511b60aaa479c15f21fd236ea7088cf299221fc24384d711a50f161e285350a4a236a1e2c3c51cd208ec79843c591e60f1447a8de5047636b247ad229252a3992479c3751ce208ec79c48e9838a04ca470c6bd11b719cc31b48cd847608d472748cb8c9e0bd23d2c3e9265e1e9493848a38a8a14fc7f2485d831a0cb2118c2311047149400c82148f5b0b0c93546b9818a23a446694d5116113963848362846313941a784e50f5a2174013801906ea08c426f845b08b204cc35c849b82ea0d92118c535004e149400c83750462116c22c813313aa18da118c33710ba14d4013852500320dd426784d7046218dc22e811d026605d424d889911c2234446986f726064234444449b8a6a009c1b9849b05960ac47b78ff31fce0ab492f831d06461e3c4568f2a893714d4013837311923e0c156925f063a0c8c3c79023104508c626b84cf097a0cdc1b9837504623f5c7ef849b0c2e115c70e88a3059219cc7c148a39132238446888d309320f0a24dc3751fbe0dcc7eb865d10ba009c00c8fe708ba17d409981751f060b2c44c88d111a6486403f8577093600dc42a8cb711b508c642e8535004e00641ba925f24521e3c81188a308ba04cc0ba8231055610ac0b5911e8463008429690450456232411882cb1e1d232679d82bf1f39228e22b88a311920ac415e86731c0123266f882c90ce63cea451c535004e0dcc156831d064619cc41182c91c56432c6ef48239f1e432c78f44e58f5a14d429288a31f4e497c3c787990f261f043af905b24d6232441188cb0c6e4da427284571c1e0b243398f7689cb0dd47dd83731f6a009c7e092b709ca3d0c82584b291970dcc7da8fa70d2e40ac2de8fc290470dd47dd83731f6a2174010801909c23f0422d92b7025a3d0c8788823241523261ba8fc5156a3e9c935885d004e006416587dd1eee4b0c70748a38f5a232445188cb09be0b44161885d004e0064479813308ae05d47ce48f3859e0b0c292931121fa3804472c67325c9232e26f889906e20dcc1ba88e1067a232c0b58643116223441ac88e9228a234c47992291fa223947ef48f38dee4012474c0c3018e21540ec88cc91cb0dc41ba813508e211f446748a391921eb442e806f06e60dd4451889911ca238419e88cb0c861c3c27292291fc523961b98b0b0b7a23441f183dd014602e42028425082e109c42a88d3119a236c0f984c1018a1bf480d48a391920dcc45180b92995228e3d682cf056e0b0c42e8375042243c447288e908b6217429a802706e60dd40ba8f831e7645141bb82ad0f26190c82d84e5114640ac2de8f9a91d321741b98f8f02ea38aa472cf9902ea38ea464c7ad10ba008400c837311d223247eb925f0f321d7c93582c305a20adc1678f8f1fe63d644728e2a91d32174010801906ea3f7c92f87990ebe49ac16182d1056e0b3c7cb8ff71eca38d4472c175104643c422b920a91931eb4270885d00de0dcca6688c9092e234416182cf017e0f7c0e88405084e109449389230dfa04b48b8888a9193217401080191fc6497c3cc875f24d60b0c15b82cf1f323dac71d882302ea482c87847ad91d223cc74783711d520dd476083731d623a6c3d68d5d11ca23241ae48e58e4e1cb4812879906fe144404583b124a60fa476388e51d7123261b98eb1011621740138019122a02a46de819d25851eb63d68e6111d223cc74783731d623a6c29a852504c23b242c088430d2e1a8476586370ce62322479ce9b10ba009c00c8039007a35746de80bf026605d41ae48e98f5a398474d88e9007209746ae48e98f5a398412e83731d6235740458e9b06f21e6439680a526ae0e9442e47ad86e63ac404785890f5a1d9c124827704f2447c72747ad86e63ac42c4808f06e23aa41ba8ec11d361e5c3d683b30762125c1f48ec71d720ddc472c54107aa3b22471ce8f047a345a464c33706bf1c241af48ada046432a44fc45707c522762a0881891370afc82f485d8a4a) (ReplayFast.packedGroup 6 0x275444388b1119e43f430b889903f21bdc25e8121271e103a083c8e10d2e139448e84e11142135c26781a1122d01662678917020e244a010c24b00b2226402c802109ae0d541b3c4e129ce22921aac4e1114a12143de88aa80b3135c02c83670042121432e837106ea137c499838506aa115c469861f1f7e11947d84385890a0cfc469436780b2092c26b891709be133c48f81a19226041c19f88ce820f247c0fa865d033a0dd4083845d023a2b0442a41078a6a4bba02cc4d7049612f41b9837500b2041c48b891303ea190c26888f7123e19fc90086f7067a471c3bf811d105a43f430b86a8820f0164010837106ea1d4408388eb03420d9c2328d5705a20b3c6cd84571a890d9e6ad82d1059e368c22b8d4883430dd40d084651ab648a46cb41a186e2364c9148d56820f0dc41b98375087e069c08381a106ce48a47ea84651f950d9e1b8837306ea3a8c2328eae83430dcc1ba81a108ca3abc71482d108ae3fc20d0c37106e63a8c71182d108ae3fb2083c1a70a6a009c1b8837306ea041c23281a108ae23a46da8e170a922af416182ab055a119c6fd41a188ca0dc41ba845d03423a4c7e982d1006e47820d0c08b033a14d4013801906e200e41bc878f0f321e54812875f102a0ecc2888519034223ec75687ad1f1604cc18982aa8343417c19f8622820f0dc41ba858508ae041c7f78ea71f9e0b4491441078116069c0d081f509da0dd4235846d020e1bdc19f8367007248a41bc8ec50f1e417c81291ea86cf022c1ba8e99184a3f8401b869b20ea48643ac8519204a4a5c1da410786ea041c74c8fe105a200dc2a3862920e9041e04584ed06ce0dd401c83790f1e1e54812881507660ebc28885190a360e141f786230e2231bc0834585834e14d4013837306ea23a470d8dbb24520b0c15582ad1bfe119e3218315125110fe1b883750d72022c36b803906f21e3c3ca90250f8220541d99477075e144428c85850b0e10fc7d78fbd07d20f547db443f83ea13b425e846508ce10fc60880ff020606cc704874508ae1d5c7d886f70c451b5e1b883750dad1d4626789228daf3e942328fa080b3008402c875112621b5c484475180b2061412580210ea123ae1b883751b1211946c6475183ea0dc41b9816b0ea2121c3238893118a243c0ec835911d6030c47a83610dbe105c1fd48f585fa0c4c8dd88f08c8f1ef432388848ea3247448286d78f7a191e0ec8417093f0dc487883a680b30614275824b004212f429a85250a6614b426f875103ea05ac47a8469123a247c45c87bd0cfa1bdc8fe83590b92031c44387eb0fee0fcc3eb87210eae433c24f80590ab617e432387a1071d11a68b2848711ea07d40c288ff11d6031423487bd112a21f433e86f70b92433436b83f288d307d40c288c5126a1be449d83590b9219f427f8469147123fe1b884e5112610a447cc07f074d23d620388d1090e459449a87bd112123ae43987bd108d23468b2891a8daf1b5c1f491ae8ea324c448b88d1126513fe27581e10ea21fec3ec84fe91a319f40c284eb02d622fc3de83590b92031c446813d03e248ac3a887d9093e119c46887fa8d730dc41b983751f5a11947d9424b80420dc41b98375274611f4a7094db0c721b7437186e9026a078c0f484bb0806092c1e282e30ef61ae44498929121e138445581f1030a22b6915816b11891ae601094db27461b7412586b9091622b443cc4e110f122b6a6d848b06e20dd423e81e906e64e8c3748403110a078c37184bb111618e409a83c505c61dec0fa818524561d360b5887c8d73008435593a30c720dc41ba94db0dba11f41258135078a0b8c3bd81e906e61ba420181e30dc612ec44689231212138445281f1030a05ac91588be8d574e8c36e874c878b0dc41ba94db29c2479c44088f10916135c475424b85fa0d82010c37500425384a6d88b106aa1af422e422d8c9e19da010c5350a4a092c32e802121fa1af431b4021878a00640e280270266115c1258535004214b40b586ab045a0aac45681750d7239e41178ee28d7314d41e2802705560084296816b045a092c30f86b911c3137c48f48ad8a6a009c155837106ea22b43308ed91e6235dc7998f391cca016c2ae918508ca4d3a456c535004e0aac79f88fb0606239a355c019038a009c09985350a720d0c156424b804e006412586ab038a22b409946b98d72236e11e822f198d22b60ba8535004214b4189831902d608ac80688f1123a231435c8219047a331a355c24b0a6a149447090fc881f133c489424b878a0cdc29a80270a4a14cc296837306ea103c27088db05560ab4321824b123a221ca56864f0d565322378c5b907c11aae489891f0cfa22840c284bd06e6047422b8677240a1bc448b81f5297e1aac2029176849714d401382ad06460c741b888ad08ae23e412588ff1206244447a8d7f05923512488c37106e6388c1648f8692073c6c1648dda91ff0dc47bd82c91c2d092e1b883731b6a3a4c7518e591aae00f4045858904961d9c3cb837891f30dcc1ba846511f2240c74c8dbb1d5e356c72f905711fe1e32481c37306ea0b246a48e1b1c5223d46ee48ad8a6a009c1568323063a0dcc1ba88ad120611947f88da31d8a3ca447a8fe092070dc41b98fed1b363f4c75688f51e4d22b61b88373120624442a382cb1f0e35fc78d88ad1ef524461b883731d26))) (q (q (ReplayFast.packedGroup 6 0x231c0d99199176506ce1058205115e06cc16a82c102420b34732831910f506ce19788c7103622f40d984bd098222ec343940083670cbc463881b117a07d430b88af03b222d40c1820b040a081c0d987490e8a44e43bf82e3063210ac37f88b30c9a471445b88bb27a213441658e7485c71d143bf8749227222bc0ec88b503060674012801710f604cc19982fd062a22cc09d829b0da20b8a197c19d004a005c197833110f604cc1a94367897a131438788bc86a7076445a820b040a081c1998315116622bc14d81211b5a08bc6e343338416081c46588b3115e0c0414d81211bc90cc64ea832f9186187c457432d83e21cfc01041d98416082402c88970a6e149c4578343221e0cb419788c703ca079c36d833f06c2076419983530c6e0cc418c812110f50d4e105820523623a42198c20b041201641a1910f065a07940f3832f0db60d8419988c703b2225c457833f033222ec2618367066222f2199c8c703b2225c457833f0a6e08142938207002e4d1c0ba87bd0c6e3bd474882331a390cc626b8e1083b3225c457833f0416009410280170c3e230c18c887b026604848de8db0833306640ec43298d5e1b2c35640ab8df602aa17fc03d0a8a4302179c3330dce2baa118c03d25220dfa0f1c2bf2431076610582090d260cd200cc0190461071e66b8cad057e331a0b5c5b904d9031e37b850080b30d1442e402786160c440384021867a445a00cc02700320dd4010805929b6116c099802100b25384a2c805906e20dd48f38535004e0aac19880c705fa0d4a063c0c706e20dd402c847d00424e8c36e850929b61ba41b981e90806076437184b3026a18e4a7091e702d6224c478892900e224040fc818705360b8c456877a82d7031c1b8837500b211f401093a30dba1424a6d86e906e607a420181d909de1b8c25981350c72479c24586fb1102222c43f888306ae1a0414d931f22721fe42e4874c818f0dd402c802127461b7428494db004e006422d80c7126642c409940c780420dd402c94e108b214d429292a480b301644ea80c700420dd422c845b038e05ac45f81e3052224ba0f1c5350a4a18dc382805906e2109c24d83a6818f078c0638059004214d42928375090a0ca4455845908b60474038863724f624a41798337215d0bce9818749227205ac4628535004e447c17f88f1028a0c4c179934b21d10bfe17f91f886cf13040fa86f7271d0ca64ea805883c7031c02c802106e60dd4450845908b6185c08e88cf038e245c0fa81e30c62247c26286f7067e4e3c489864311ee4a848e390450536239a0f1c3750042116429a8525260e18da0e3c3750042116429a85252406206c31b40c780b200841ba812d08b501660108059018e245c0e384dd240651620e3c02129bd031e01094df00421a5419484dd28b10166010805929ca078a02cc0210a6a1494299852d110e122ca72891c8043008402c89d51795008601080c707ae127a063c0b90041016626b81c7018e01642bb81e306532234244893083c71214243889283b32424332888480b315dc0ec81c7018e078c0b58059090a0a3c462405989ae071c06384ed004212f402c8931117e0f5c31e80c30836242426f84e1099e172449988a512461bcc33e81f322ba1fea0f1c4d7038e031c435848510e507661b8843311f1071e0e3819d29b6538426d81e2838f0dd4a6d94e1004214d4013852509be18dc9d7845c818f137c01080b9018e05ac45c886505262342063c91f0652245c0e388a102d622e401080c710ca0a4c1eb83431236106c46788f7120a10243a340c7866e05ac45c81d9120a031c0e388a10652245c0fa84e9004212f429a85250a6614b41b883d7074e01fc443848b099e24744899083030a233c2e288e686534fe401041c78042070c0e390fd06520d56384867306c10ca629a85250386138c19440219046008214ec493020f298c1bc402180420dcc21386f08043041c010405986b20a72010c4d700b213b40108299097a0dc41b9892f090a121c49a889109be13842679045127222a449388ef0dee07d40c2867d06ae04fc1b383e1074e167c03f886f06fa0d54a77437d8cfa07d4243848508c644bc0b5833708d2191a1b3c1f5080a10a420b915f10de24341be87ea849709d4137834304a9041e26b810702d60a4445f410780b2008414c8485090e041c125829302d621f44ea88c484971bf4243848509da12f41b88373108e21cc82284df09c2133c42c88771096219c1ab813f0c8a07d433e81850496218420b835587fa0fec06085bf09fd092e37e84070b820e12083c059090e135c25e837106e6076421483a707c201fc2cf888506ce07d40d0405980b25384a6d810709ae078e0f188790916138445241e389c222aa083c37127461ba41b9837508fa07a420181e30dc612ec1e283570c72536ca7084df0d56041c12586f906aa24c4494890f127624d43ed84e90cfa101c1c2c7fb0fe650321aac1f106e20dcc20183570916248c484892f126613ac0c285c10cfa4d54063829d82d622fa125d4db06e20dd423e84270495041e1b8888d1126222c442829d112a1bec33e810704970e9c83d90f08343101c2e085e6820f1014213940d112247a43f540598a6a1494083833709be068448e84d700b222840e28328834306849b489168343041c26f891f066e14d429285330a5a) (ReplayFast.packedGroup 6 0x211663882d5175920b64168b8d16ce0afc5b5482da5ee2fec15e8bba90470e94611481f88c24a2c22c48018bea17dc3f9cc27142a2fa23edc70122f11f1634986fe8f7b370416a93e28f5b004c00d809d288a020238dc04122f914be2978a0b090a2812297c48715c5107e086949a86a703fc21e43318a8a1a7c38d90aa85c714bc0a5847c85b315344724059946a130c558401780b2005c20f85cf05b216e42f842d98e1a01620ecc2d51bc9016617181b3052221b200bc2e310a2076443a81b310be17241a980bb004a005c1a1885a802f082c103801710ae4e1c02c833110c621c440e863d2711005e0d9820b003e081410380170432310c14d88711c8a275404088da83b30b640ec886c85b30d4c20290a305b10dc6220847c86a70dc41a943318416081c9c3833100b2218c4228871091218f4187935886a70b8c1a9885b068600921a9c1b3051e1f143de87ad109221a40ec83528f8b0d3c01247bd804a1ef41a788a68f7b1eb4496802506a20d0c49b88d70e8e23f23d6c1b3085e0a3c43642e3851e06ca16cc2e305b11e9631c81788ef701ac98947778aea15c429d4751885206223a6c44708b11d2634181ca8e8b3a441608e668e7f035c0144651830a07d4866452f88f6470432882aa8a1319f41c7838b0ab20fa43fe87d92239031e33e84bf0eae1fac063449d8996142223ac565040e14ba1e0c47507821272387c44b0c12046a00cc019295d1c2e00c94b28dff00648dc46f980324e82378c0191771077e00c81de8d17006434546e3803220020c9c01903251b6600c945a8daf0064a32418b8032062a325c0190c951b4600c914a8d970064a1246b980324c12357c0192075062600c81888d5b006498c46ab80324c52353c0192329032e00c80ca8d3700648e946938032437a341c019215102d600c80b48ccb0064885464d80324382323c0190d05190e00c90168c73006480a463180324062014c019005114ee00c853a8c53178c94145e798ee317c6148c510b83178c9ed45b7a51201c22d1c4f30f6a2ebc5d28bab175a0fa43e245879a7a0b546ba45859a72357a29ac01900f6523c07a45338c1e1294227452f803240f42cc81de8a5b1a7c2d3452784fe09ba292c2cd102a1cdc85f41e3807617dc0f145018a8220ea25bc4b717ed0df60fa837c86e7148c1b944ff8a821e92271c33729810a9629b82a489bb151499744db8e1a1c4a0bbc31302ed135e278870a89a702ec5bf44d18176308225dc0bb1651127e05d8c60893702ec5f7446d81762f62235c0bb175111a605d8b5288cf02ec632443f81763132219c0bb18b510ae05d8c66883702ec61d440f81763172068c01904ee06cc068405789d6015a1f7c30527090f1619e938c876707d4889438586721dda1bec6f722f50dd629b93c086e714ac9e54367867e4ee2152c65305490cce0f8906e865f2a5457a428d8a82168a0eac12d28a9066626087e8804b42bc012416b8176304a02cc20b040e0cca012c32f02d600941b88936804b0d9c0b590b503aa0dc44368025124a066447e8bb304161ef444788d700e60c2c19d8ce9051a0a6c476402583f606cc06184e90416149c103852f0af21ef444788d700e60c2c0128cc911960864476402591ae223c29785270af206cc1ac820b004a081400b9081062a4d8c476811d026604ec8e88059030e23f21b8c29103650d9e0b5801f002e02043de8bb286670c5446543318416081c884428d8a4e14bc67c83150af105ae102820902d507560d9828f10d106ce0ea828d03664e5c4348331052a24b2146c1b3040e082499b81b306ce0dc40d98331051a101419991fb114e0d8c1a889370e8e235a1b3c29506cd0dc61038209296d0d9e14684050366450c90a885b0dbe0d8c8fd835110920d4e43a874710a10cd6a1e83768667082c1038209242a451c14286e5279223f2198c2070412451a146c1b3040e08248a381b3051a4e5c1a98333066221b4204890a8667082c0d992150dca0824103828503ca0cd437491cb272e081400b8bb313aa4544199829510b6215c428829b11b639ba199c20b10da23f4476888f0666235a1a9c1b3272e0754496829510d10cce14d807319e10cc60ea81b3051a0cc416cc2d910d10cc60ea81b3051a0b8e206840b120d0b66203885e851b03642ed828c83ab06cc0ea921484e70484039816880b3082c104805883b30d4410282090b6d06ce0d988c706a2081410485bd04d906ce198833311660b8c0d981d9116a19fc1a98897069e459446086f504e61a9c419882d0ee61dfc457829b05b2471418f811d1176060426981cc84e70814104859f017e09ca1a9c367115d0cc619988b306620d4c43d4367866221ec0f883331166076445a836728050d4e18088ae86670b8c199831511860d4c46386f30366076445a867f115e0bf41058207270e22dc31e833110f612249ac881f10161a9c2cf813d285e0d3c9ec88970146469a1a9c33110f6082c1039387116e0ccc18a88c309120b8c00f801706a20cbc426808100e6345a199c20b040e52c417a43318416081c198910911650cc64ea88c303b222d44578c43118e0cc48cc88c08663177c5d941b383660b8e0ec88b5115e0ce419d82e3118d0cbe10282090db105960fb807302c906ce0d98897115e0cbc463861f0d2a230a197c1b305c742c444b41b3865e)) (q (ReplayFast.packedGroup 6 0x22362a786ed03da2da45ba856504ae085414480112109222e5d684650f69221e04b84570aa122165f282631691220e160912a80b3016426284bf146521ee3b68c0890f343dc5cc48758ec62e7a42ec85d007a00cc586485d96f200bc5904855847a2c6a426cbad24962d9a40fc4f509ee1b0a04bc0970de31b841b246e78b7215e2361c563073916be232887f246227da05bd0971879025e27a84f7012e416405b85650a9a19cc8828427074e44c42dc84da8a6b2fa415e8b78851b010c09940b7812e12f42308459021e207c27a84f720b2148c2d791050be602dc29a828d0cba21e205bc535012e13d427b9059097a118440f8523051a083437386e109e2213409681c1016e1b0c88189ef074e109c1ec91050de2197455d8aaf090e2152426c09709ea13dc82c84bd08c2207c2918459021e4ebc0ba83a7084e0c648824535851a12f422c8a150a6a08f42d1472990ea305c15b8bfa8a6b12f422c809708c2207c295810f0dda07b40ba9103074a14d22d1cb3b057e2c5a29ac53522610a3614685a30e511bc625e884d259d168e14685a3097a118440f85f30a46426c5dd854506ee1e5440a86270d461bc45cd428d90ba0a345cf45a38b4621745cf4729897a2e7c87b84608b4712f42d1828d08c2207c291909b17761bc450a8b9505762e6a378c28d10f6025c25e8461103e148c84d8bbb0a8a0ddc3ca88150f321cb42f991050cba4b1c5db872904d2097c3788b4117260e9401c923b01ce2c4a43dc097097a0a34230881f0b46043c27a84f720b216be29585af10df109c1d345af82ea010c881913122c604ca146c5a3012e081c2b2885d08aa181c2a6867316ce14ec31b91050f1a15ec2d786970bbe1e4c5db905b0519168e27a84f7012e416410b84bd08b2116c2b2885d0a9a19cc88284270b460e9c951817522062e3c898486d857a08f458b486ba54e0f1a430c23d1619125e5be82bd17d50cc650a82fa85e708cc5e140af807a4a740934097897a025c05786730a9a1b9c9ff90c681ef1b841b1409781ee21bc19880af08aa19cc42e82f317222edc5cf8bad175e21ac2a083770f1e1e4c3cd905b10fe2e8c4368097247e1a5c2d442f381ee0cc41798861092e21ea179c047015e19cc25e81ed03d6079c375817501020e9418d801d07ba0bec9d792a32542107c1794497a4be1e3c3e0879b07020cc40578455074e0f34440805504662f1c5e48bc508ca125c1c78517087122065978b15165a21fe232871e90f70cc4057845510ba12f437386e11782309c614805b0aba11941c787a10f3a27dc5f482d90d8a107c0ba90991641218619880f7015e19cc25e86e710c221b404b93fb247d21860238bc304662c940ba8753810200749fe433181ee02bc22a86730a9a217419886f1074a21ec213887d0ea62f0c1198b248ea721843a984650505218643f8861178121fe92f878f0f3615e438f8557243e2c5243ecb91176e2e8c5cf8b41175a2ebc1bd846525a121ee07b86f10bda02bc370887b0d760d8a43dc0af0ce6473c29590808de30cc425e84f309ee2fdc1d3801300364af2198c4bd09e613dc2b1839f214a006c5fb4283978e08cc59640f783da10a407a8429015e12f407b83dd012e14a437686e10be2420207bc429015e19cc37080f7217a0d8a07bc67303da07ac375860905f643e418d40af897a07b41418331085203d407b80af00ee116440f85370de1215625e881f0be631e46148855175d1ca60f6872890f348a461a8b4d006e486243ac2bf05a22f92198c283066221be25e84f309ee21bc1d2804302ea020400d8bf710e71b84134836290df21744378b13045e2c52437c237047a2e42434c4f109ee4dd2422c4f309ea20b484b8845170121861198b208ecb08dc5894753979208cc5974331897a0cc43a9876518951d4e1988753097a1d9460d4753866212f43a9869f188e1d961cf887510d91d4e3a9854724ba1e5440a833110d212f43b28459097a28545f58b6b073e21b4945887307c91d962a382bf24490cc63a9876510c20dac25e8459103e10d450a85f310de15745e68bc1177a00fc15f833090df151c0fe886f24ba30c45f482bf0c4e204428e85810b0621de60f92a317a921be2a381fd0f1e1e5428e88150c4e0afc43285810b06219c9518bd090c321743a9836b03fa12f45e78c83186a1574a0e925d0f1e207c2f988608ecb21a44378765171921be434869f17161d9642e875306d607f425e881f0be61d94a0e869f179e30d42ae925d0f1e218628e85810b064bea3b2c4bd0ea6207c2f98459086a13c427a8bcd190630c463b8865007e0afc82f8233251205d459b475390d221745dd8b91176e2d9c29f886103fe21ac3b28ba510de0db43a9879706ee2e7a436c4bd10d91d965dd8bb70d3e218429f84bd0eca2e8c1cf887587ca207c439c531012d1d9643581ff06d615743b248718bea17dc42fc85f175921be25e855d174621b61cf83dc90d716042c18ba525462e4a434c11d0505219e27a84f317da425c627486589ea13cc5fc909718d9218e3138519203d21862f985f525162eb242fca151729217687b854f097a13d42798215002a4b9a42dc15d02be2c6a42ccbed17e20fa45f5485780f200a242ac03f20bd21465f9846517d5213634f86a31829212e63882bf17e521265fc82c11905211e5fa82bd175d) (ReplayFast.packedGroup 6 0x153c10a80110dda1b848938289018b095c1b1400b818a1d8c00540c5818a03dc19b800b21ee21cc37681ed04ae153c132826305120854008881f224e2f2458a8bcd17822d145e1815d0a82039ca1440c5846e0312080ca1517a103160058763001643dc16b821709ea13cc58b909708b9003e1b4836b1835002e005855505ae1172005c00b018a03dc04b8551038a225c007881f1745003e29a800b01ee031404b8551038a225c425800b01ee031404b8551038a225c3788217103e2fac94082f28017031429a855505ae03dc3788217012e1544080800b17e621140e2889725020a0a005c5350d520314080800f0aaa002c07b80970aa2048c0e281028247003c354887f0aaa14d4062810100161bc410b8123112e05865f492811781048e00786a90aaa14d406281010016040e16b8c3505aa2de2005c2d708ba21fc07b86f1042e025c2a8811d038a225c091800b162e4a04440400b88ca00fc8f8878f0f8217d421e800b0716040c21c87950fa620543cc872510fe152407b83370de2085c27884f5075605841f89281160a126430f848b06a22bca24cc38f0ab6156404b84e709310fc61c7855b0ab2025c2738b0307e2126624686230cfa1bdc3ab8509235d0fc604b855109e213d430f85fe8757119427884f5141a272c03a90dd0812197ca5f412385ae1bc410b8bfb25022f3a007c101018a14d43cd878f001e497c1f8400f8f421f4c3ce87a30e4a1cec3548465020207f41b580c50a6a0b5c04b84f109ea13dc4168499171a2cec07f815d005e048c02a800f087a10ec5068a0500ea43741d585fd08121bec32844998f421e7423280f70de21bb40f682d50bea2c3421e80fb04662da417382a725b6439a1f8c0f70de2085c04b8551038a225c5908be9250208cc5e04101973e1aa429a8b130aaa2eb42328217172a0b5c5dd8871018a03dc37880970aa2513c3c7879b0f8221fc1a98b9116ce4a040e28896818b1aa429a855505ae05543b280c502022eec5d68b9f16261514019837f0f1e1e643ca879b0f821c943e9887f0b5d0406080823d164104062a4803f03d605e41bf878f0f3603dc37886ed03da08f444082e723864034191852b0512089a062c5350eca0e040aa86a90aaa0b5c10b84e717f62e545828bf30b462fa442885f500620154a27878f0f321e543cd87c10e4a1f4c1c7838b087a10e403a90dd091e15642ad80c50202040c0fd84090cbe0fc424c90928ecb14d442487649097207c5924849847a08bc96a47658a6a1d92354c535175e1aa45c18c29165e00c410b8bf501ee1bc427984f723e21e3c811823317920b9c94091c3201a439c00d83230a6209dc5ee83c7101e314229ac8490a6a0b5c378884b105a2d9c1d1884716fa2da402d855d16f200fc9a791f09097155416b80f70de2085c04b8551038a010c0ba8133258203ec5fd8b9517e62fa42fa854725e921262aa80f70de2085c04b855110920714021817525822fd41d18850909314d45c182d7108a11941d18b7c8a6b0b5c29a46a985ae31e416a8bae8a6b04742aa845c85af1bc407b80970aa21af416c8617042e224407b83370a6a0b5c3b988331092025c2a886bd08ae07b40f584f109e62e545fa88852112098c0bc8b1701e6057407389531296253433e86f70d5114d642480f7012e154435e86f105b221b404b855101ee1af4424803b08ae1bc422882170ce615341d182d90c6e2fac5f98bf50a6a4bb42f984650a924962424c0f7012e154435e84570de2085c16c8b6a908f018494047b59626513c3ca87d30f321c943c787c10f3600cc0aa82370b5f2c042fa809709ce1ed4445805521ba10f41c5848f00ea197c0808103018a10240fd90c90a05155604b8551086a11442298844892f28545fd4217842e0cdc07b421781ee125c15e82c1053222440f681eb03ce1bac10b82f7181a2e642aa8c070b5e2efc3aac755107d16be44880970aa2114460188470b5e2ffa423c555103e1d560088214842f125c160811d05321bb40f682170ec6153c12b8263042a099414480110e521d545b2472983d605e43944755823a21744248be3186a1d5459d4729812e15440f586eb0d7a19cc31b831b0a562a9210bc2bd023a0a6404b8551105a11444238bad173e085c5a0872907462e8c978879d0f2a281a394cb410ce604740f681eb09e213d4589817902ba03cc0738601929a25242428950842f025c2a88b9f007a11445d686010ce6047414c81eb0dd60f6c5db854106fe1e3c3e0835325e2222c5d1821707460bec0bc831a892f0a6404b85510e52212c439882d16ce11445c18b8116f2218401f854905320e8c449849690e71d8c58682371119212e448884b10f2025c2a884571096221c0e2845321ee2eb45d78873168222545cf85450072225c40f88931745225e00891aa912b43dc5a080970aa2114c5d6815502ea2c4c0168b9f289e1e3c3cc87c10e4a4bc43da8ba300a60e7c03a80e9175521ce87b8873176e14fc44a8175173e2c4c04b855108a62eb4a27878f0f824bc43b2c7650f69225604b8551038a114c5d693af003a2e7c40f8ba316624bc2443d0f71775212e04b855108ae114c14c82bf110e212a449d26725e1221e04b855108ae30d42a48c7924ba1e3c3e092f1045e4ae2394cb75110e1ca487b8b9a910f221c5ba48918dc24f0a447c54f25c1))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31646388101092d07f6007803d00c602dc85587990e5a015c1d4828303fa4beca4b8b6483fb0a0c951800f007a018c05b90ab0f321cb404b855108a22f6ca4b8b56816f015c04b855103fa085c05b8451079e31b20fec057001e07f46388a1517f604043c7878c820303f4031805701ee0e8c62583e900161e6c3b69025257e08e45e78101053d07f607b83a300c6025c2a88451187a0fa40fe878f0f36409411c833102c22fca11cc5190a2e0e1a0b0c0fd01ee0e8c61e806300161e6c3b692bf053e2f1c080c2df13e902de04b8551042e11446274057a53208e40078545007a0dfc3cc875f0f1e40943cd80f70746018c00580970aa20cc402b886517d60f3c2a58867016e4afc0808bbd041216442b2853b0be6508c32e816124d62e5202bc00f0a8a00f41bf8795102a1e6439d878f0eda03dc037800b09e213d427985f7020603f417f92f90e460a84a11862706ae498c0f886f300ae20e491a837d15dd0cc63cd80f70746018c04b855109ea13cc14c909710ca30f41e78867257e2f1c0309281180608ec3b18bac8473003c2a2803d06fe1e3c81280f7074613d4279823907060cc41008583087a02dc1419284816f018c20284f509e6219c91b885907d202da21ec00f0a8a00f41bf8795102a1e3c3b6879906d2002c2fb810301fa4be4a1186270a3a0d5c379821b00ae48d441543318472003c2a2803d06fe1e5440a87990e761e3c3b6800b012e0cc42fb810301fa1c8c150862703e246721c3c3b100120e32198c383001e151401e837f0b3e1e643af800f001649ac031840506624a8c1f0825910bd0e0e0078545007a0dfc3ca88150f321cec3c787c101ee01bc00580ff0bea4124a13913f0a4a0d4ca1181f10d3a20e211cc00f0a8a00f41bf87990ebe1f7411c80a30b3e018c202833125460f82198c0f70ec62e4a080c10117b508e60078545007a0dfc3c9905b0f321cb40449063052a029210bc0970aa2320c1e78c5883fb1e3400741eb812e154463c845118d1079e3b180f682c3153c373412380c2449a031c00f01ee002c3b183a524522eaa007cc2901ee018c03c800f103e306a007c16101ee018c0aa800f024630d4400800b03ce124c3e888130c4a14f42a392ba83cf05540918c3501ee002c04b85510cc22ff40ba83a508ba2de4611843507d21fcc60f80fd079e0a0c6188b4d207e21d20b0c00f001613c427b8aa080c7003c00584f109ee2a8407b882301ee058460d8063103d058600780970aa20fa460f92a3079e2f5461884f509e2002c0918c351002080429f858325120dac3128811102e14743ea83830919003e0918c35100203dc00580970aa2058432e857707460e940078c1b184613f40f381eb080e0fa460f92a3079e2f54618853f0b061b3a0f5c00b09ea13dc4f584871539079e07b800b09e213dc03f81eb10d251cc4c0416181ee002c1d183a5001e306c61184fd02c201fc0f581e7001613d427b8a9c83d7048c61a8801160e002c04b855109ea139c279840708120fa460f92a3079e0a0c5ea8c31169a080429f85830b4a1ffc403880520461e6c28e872b102a436c2ad83870706029c31381830a1226b20b0cc23012e154437686e109e213d40b0840707d228748c08c1e82c313d427b852e824b157428e41239852048c5a68283183e025c2a88451184e03dc00584f509ee0e8c60d8465153a0fa44114123812e15442288c2701ee002c27a845718522de40918161074619cc60d8bfd08ca04920b0c1231852002c9698070824b057c4f64123812e15442288c2708ae2de407f803502460dbc07b800b03d605540bd812521121ccc5cf87c103fa1c440278c29012e15442288c2701ee0e8c60d92f100b60582091c08b011221da07bc0f70476048a07bc0f7012e154411c8b6708ae03dc5898baf0246002c5dd88710cc2085a11cc0f716262ebc04b8551023a08e42288a1506622eea11cc0f71626048c5d78163173e00bc08e800b175a213407f913f04721ccc289888b25e50a0e04b83d10aa1048e0918b2f01ee08f45d74123824603dc589800b24522c82091c123050610f407b800b012e15440f584f109ea01c4944817908ae2eec9148c34887b002c091828309e201c427a928903d605e411e80970aa2114c08e80f705ae1ed45cf43f187aa0e9a1d5c3a70ac615e2198cb9516ce2e7c0ae810285e7148c2bc42d7812e15445d6845316cd0a0e32e8673047a03dc0058bbb10e2085ea158b9e83cf1214038412381ee21545cc40f783ce1bac07b86e102460b5a0f3c0f7050613d4278821703ce07b40f58c0700164a22141c23f05050b5e33b800b00e10a0e37580f70dc2048c33b800b16764874597421781ee07ac0be4123812e154422880f70016115c0918b1b161a2c84596948d165d048e04b855108ae217422880f7001607b40f581e7047e300c5fe8c0716de216c95541038a8a220a07bc54f042a0044024801521ee025c2a886ed03da040c14580f7066e21cc09182170d7a430c3944217824607ac375817908ba0cc418d41238cba19cc1a781eb02f207b4376828b01e6217400584f109ea139c37584f309ee117450a844f05f617cc1a88123130a26044c1898712fa255c4b4898d1282121c1ab864503ea172437b80c68247002c09180e716b64a1c5b28b4d02ba4ab2091c00b1642417c59d410383da) (ReplayFast.packedGroup 6 0x22861f083c7099e0f92415c1f11055226613786d104a92256680823d1cfd1b46137832304e9139e9d686d088ff0b5c23f442d9dd608dc6824115822a0252211c0b9085a16e41d1842309ce4fb43b187458e8a09ba449ca53147a310c520489194a628f451a8a49148247d4526488d9512299c5438a5f188629ba318c63108fd1676332859c9117027412a488788b6044c97347018172503a299c53308c110b621693d68333454c0cc46558caa025a2d6c7010b5a17c21bec33d06f9221643e8e471961220e9b18237047a3952440c5d10ad121f6117823d04763322306ce7d045e3b92305c60b0c19188e311853a889b1134669822f19810c9e193833090f3233432248779a0a08f474148758d0e025a439c6e50d8921c6927906290db1504434d4490b491afe35f8ab90cc9219e38693b687070e0ca38853a8d23052c34848658ba250b2035c06b028e0e72430c0a50226117220ac415265d12a61e384a907c91eee3dd90aa8ebb0fa4209875d246d217e8808c0890bb393c754808f1d61204e1cd80288b13398c7298eab1d66023e2c4808f07d2493495f47238bee3afa32dcfc91f52384c0818f448a6714cc22e45b38ac2196a2d6c5ad0b66191c40946698e4619a41658e3290b707a40bd485983d2143414548558a1a05e2266c4cd226d214632982fa8b3b167429d4691888a11f2226c23d046e39421a6d325089a0d32346c6910d1a1dda426c1ef2101212e4f093f5150d21262a28549283a3b3a422c54d050618da41cc28305ae1172416c46108b2043c9d7406380c6025a3e8cafb098a12fc52744ab8dd21b7c33b432ba94e415207bc09701ee1f420dfc32b095606fa415c1212811208e1dd9026903f08fc11a8cd0902f2bf4a4f8aca9027194c04b481180ca08aa402ce891cca0b046d74801898a45a23f9c27d05f51f56177809685c716ac17147d18d1a14ea32ad16b0caa14ea184c9f106122a423dacf4f057a387a2d1d4b50b464e6c76541538c2a044c22181528daf09dc0d986d68947128c05046538cae194c29d4601a45a18023d6c597012d1e8e31a853a8ef70afc6bc4765823603423a4d33303911d1626780a08e67362c07580e71a2513662b584d88e53099c07c47238cd236e238dcf7905aa37da301c6031f711c46542848b13c51bc60b982fe8927026424946efa7661aaa376c2cd1d211bae08680288dcf01749c146e18d16179a36cc53105511b3e34584b28d531b7437485f08d07066c04a466985920b3475f465f845e3bba328c5e30a59015e0ef80568137027c04d81fc8c8b3a0c1178eea8c4741f41e3460d9cfe08bc774460b846a08ec726460385aa38322ffc1ed055517f65598ab1080e2a7a2f3c597078d018e34580628b5f06c488690968b4752d416a82bd1edd16462c882c9056237b22c8cdfd057a3cda25acebb035235621dfc3bf096916360168b2a8ab7120c3a28db08ab31b8c9ca4555a1ea16441f0455188822f9a2a3c323036114d6034806501291496203894c8a2f0464309926c8a13152497544f785824b5a27ac72321764c9a279c48b0df619a481b91e489e3027404a43c38cfe0cf41e1418b812a062c1d844e7885a16e4556400b80161dea24cc00b22f9125e005871a88eb002c23a449380161eb2246c00b0e9110f6005946c8763002c9a34387801616321c1c00b28d10cc6005930a85ff002c9e942d78016182a141c00b0c0508e60059450842f002ca3741fd8016413a0f7c00b264107b6005860c8227002c08941eb80161a0a0f3c00b22fd058600590a08203002c81e40f7801641aa05bc00b205902960059028812f002c3774095801607ba031c00b0c164cfa02bc64b0ced006600581b9268d003e00680050149002e04b855101ee003c03180190016028c01c83a300ae02542cf81e716ce2e8c22984ff21562e9443e878f2546048c81192731725025602b80f7012a015c07b801900160e8c00780630072025c2a883cf03ce2e8c5d782d7174a0de4232808b07d21e3c3cd9025071214541d840958ec62eda005c0b700ae0064007800b0a82151404a8b6704ce2e2a04ac09504ce4b1204ac0970aa20f6c5db400b81ee0e8c14180410032018c007800b0dda04044fa812305be05845d18ba516ce0b5c1bb83e90f1e1db48128c09246e2e545c9810d012a1b620b0c0f702461bb40f682590511040607b83a302c204040f38ba282c3079c5c841018506079c031800f174a0ddc83692be816f03dc02b87631681015e007800b24510066007800b2452079c00780b7007a00641bc878f20460a0c04b8551079e4a8c21a80f707462e4c43e8bb716824ca413b81228033015c07b83a300323164625810118f1006600780b701ee0e8c01e800b06f21e3c3cc879b0f821cec00c8c511872494443f92f118022f144238bec8033002c007803d06f21e643af80f707460064080908924d62e8a080c00f016e00f41bc878f0f8240943cd806308ca0fa411c83528033003c05b803d06f21e3c3b6879b0a9a03dc1d18063080a002c0f68c41257e2f2410389f50aca048c16f8c0917ea182484480190bce2eba05bc05701ee0e8c007803d00c6002c04b8551016e1504855878f0f3640940fe810108a230f462783e9257e160411c83b1178e058400689f517e60b9c0f588f3180504060fe800f007a02dc855878f00ae)) (q (ReplayFast.packedGroup 6 0x12b22fec343247117969d98282895b19cc33785710b8e1d741e38161099e12b422c45c78b261eb22dac5ff054e1794155456180f60e8c2c4831501761d8c2b088d100ba0ee412586732955158603d8589002e02ec33985750ae21b840b08593262e1d34450407b863616d405d807b20f64cac98480f5019242cc3e88bb317a6048c46183c717a62ecc3a888a10ac24b048ff90948b8b0f3c3a245b5874602ec3e885890ec62f4c2da91dd00ba092c2a583cf0b7a4f3a2dac3a306361f448e08bd31166162405d83c702160a344698587869e45d22b0c4cf2399123697392d909be45b20c8c1bb0919042e5e982f3032222848b690810e0a1ac40f740cf819e03d202ec04301020174085880d080114be98e828c832352ac0c842178bce4c5c10b452589061162240d37528e62604203898687bf39fc45392291efd0cb60b481f922cd02ee85183e10fa202ec24091ef04720f7c3848363069e0d441a190b304be19bc33982fd0246420c3b1907b0746517c9f2806f0ae2177404b843d0b6a0cb40d9829112310cb62b885dd097a152c2cf87770d1620e408e8525065a14bc1488a891502299c53c91f514dd14be57f8af915b22b2c8fa8af0865b297c148832c8a4b149429782910ac227744ef89db13b247d44f34561890e07e40d08a768a5f14bc50789fb143e27fc8fa8a128a5f121c5648af71496501456a4525865a0a445118a5b13ae07c40d0432d957e28dc4f98a9926c20cb2241c10f05191206240855307c112063e880bb0746120c03d852505e62ecc83d83e1212a16f48e788c309020c6c43c4525a7ca0bcc5d9907b07c24254355947128ea16f450e91cf1186104c14891ff10960c6c297860a89071f44882854b07c112068ff8413821a506205dd4dd002e12042b883e10b62077c00b84810ec60e8c2ba83e10fa215c42b085b10c961c2c2de83df11a622cc38490830cee0bf49c980bb07ce1b9c8ee808106c600ac12f8343054e16d41f5930f17be133c1bc87910f722304208828f052a29a45388a7b23ea2a0a208c41108260a444b88487127d0fae1f5828f052a29821f5c989052225a205dc01707c216c432583df0b7a1c2433b82fd23f61c2c32e85c723f60f842de83df097a233c2678839261e168c5ef930d2766450c05d80c181820a545048409142d03064a78525128d02ee27180c10b0a03ac2fe80bb07d6269a060c277045e120c92f825f0f1e0a1481180c1017603ac2c3880f1ad502ee05d85fd112226dc4c881850b8917f624389a48b8f20e42e385e5a2864eca2e3c5f3099e20e42df85c70bca231c91492191fb917966dc8ebf28463a5a2e3c5fd0b8e0a542f2898312fa25fc4a0898712ae121c87945c7957e28dc4c48aa3156e235446c8a990b8e4c022b0c481210627d2240c763074622cc00b87d100de0bcc1f083df0a96425435588d3220a15841fd85bd11b64704240831b03d222dc45e88bb10f1236e17991cf25b1235e36882ac860f0c1c4f448d3916613841464383a1da0e0a463c03f118d1c4630082950e212346a6391dc8aab49e4725422184a20882294c5290a421552404c6a5035a2022467d39925b1233612391050c89231e01b803b1a8523160c6888a9187032c07a44a387c2128c1f244cd899a0f92179c52b05e51b3e22386ce8a6714cc0b0474d899e1d34385452f880e14ba460c8c105220a544bd48c1938a0a3c54648bf948e258c2048a50917b22f4148829512f122f6545828f138522ee3888291052a25bc4ba896b23be24fa388d365051e1c4245cc295143922de349828a894b12b425283de916b47543534221844214ea459c01521dd22c6308856d065d1f4621380448ee3160443641e7901e4074913410b821606ec0f346ef89f21f422f4c5e90ddd13d601e84f48dff150c3b846f9a42a1bfa347c5210df10dce29883728c9b22bc326455183ea41fa1dfc68f0aa1065e0cb83be8297052ca5047018e02005a457d397002d217616092208b8b07c42e247dba492517a36ac0330da91da62c187788ebb108c9a1470f86da1da22c5c65926d508e62c582388b6b023c42e9229045e3b7c15f8f0e808b16e402241bd837a125a085c28d0216079a2cec2cf05a238122c4c01320e11426204933c808b108c00b80450ae61f6c2da8664808b1d8c02244938b0621b2047cf231fae3bf47e8808f1fb10646450853125b101161d1804500fa01e426d812309264cb40ba817305fe108c00b802902aa15cc2bb858908ba48fc31b870f032248f428445898846005c22586650fe9142607d85730ade15dca2985df0b3a18dc97290c70e1e0f440f289cf0eba22bc28488690b123af2284c54924be00fc117879320b6142494190631da514266e985091dc122be45488ab845e373415e8eda8ebb1d7491488ab10d222bc75e48698a82396c43448af9d6622b6755808f1cc522ae729941f1b552176730885d1d711d763ae88a99d2a39247498e97011e395a3aec22f1df23bec77b8ed10eba0fa41478a5a8b3b118422e83d10896108c00b859c8927136c211826f04ea4cb43fa834309264f7a0fec099013a07f2433c25d07c101162bb886709b615cc3548423002e1fd42e58665008a09bc02084970102079400c837326a501162e5842322ca0d0c022888b093115562988554914f19a490848a58cbe3a22254c4a907c1) (ReplayFast.packedGroup 6 0x5040bc4875822e50ea437ccc5057632ba08ac11514a60cec5204115867e0ce408a481f88ba16ac02e47c5807235623d6ca37157e0cf454c47a393f2283450d89fd23ea284205acfa31d1a02d491440f78b7203da3c6c78d059a0ad46f3478d9c2a0acc7a34769807a00cc65047338e6603ac0768c8c89e308fc11a8cca81330264278475da0a236123a9c72b014d1d4666a827919c51d161688f848e77004c4504723807248ba38dc583245d1c4615d82d31bc906e609581b9001600a2373c0bf27151aae0f9894c8d0707ec0fa893c8cab00cc01f8cb08bbb18bc3d140f7885e03da23fd0fb0a761b8c23f417f9a160b5464f40f781ee05fc094812f0bba195434186878ba222d2341c61110dd19de21180170442453a32ac5dd202621ba2f3c5e705960ad465745e799ee0ac466245dd81ee05fc87b856a860f08d411f8ccc81ef15dc21380f7060e136c24c881e860f15cc2ef84271a0a0c1c7bb8f911f363e0c019823d21563a0c3cc909b111e1cb470094991b090c1e682823d1d06095c2ee40f78bce108c07b807118aa31fc38694a30686009c5108a011432274c3a38405206a0c1a329c23b047e32ea324c0bd0099179e21385e68c0704ac35345e78bce0e9c26d86108bcf177c2b585e90c8200440098049074e179c436857b0c0651e43fa460398d622822f4cd09046e3bb22f3ccfb046e3b922eecf831a0a3e6c3b48f1e870710941d341d7828e19541c186e903ae51322e2c147238251c411545bb882e23422dbc41707c116be36183a68b23109c354458f907e15aa0f5c87703d608fc43b456b910a21f49b74561a1aa50422adc1ef0a7515662b291ec860f25441838a188a6b117423084cf212d14be00d801d288e002a248c65305e9041e08384908a434eec8734075806601d2271c033007a327a25bc54d0af112d63bb85950b32040224cc611074d0c1e2048a0a81ef1c3421180170ae615bc18683070b6e2d7c32c8cbd20aa174407b81b0892f16bc22c448d882e518a205c535224d101e809937128bd0ff665e901308f611f42b5937083d708ec65f414f96be08943088227029e51c20dec71b1cf504565018adb090e2b5a078cec91c7a0af47b640b58c063a32056c115015a27042058ae8815b101c20689aa80ef1c8c737406380c60b4415b8f5080c73a8415d8e6880bb138c2ad40458bb64faa00cc05d003202e400b401980ba006402280f1014a01da022c01900ba01043a9401980ba02e400c84b500ba010445980190a9a02b41d2804507462f4c17985590c6e123402fc68727fd006602e80b900ba125c020849900320e8c05a805d0082020402f945f00c2126445984970ae215d405683a5008a118422e81bd094e113c0cd83d10a6219241fe81eb0bba1c2403141eb80ba01041269150816b01740568041092e02d4052801903d502d602e8497074a011417980ad07460104430846108ba01dc0de8499094e4b640cd93950dba4632056c0ad0b1101de03b80b4896b19c43398364892f0794078849686630ab49d98330822b271457f840915d90446088811480bb0e9402e445f8b5e117a183c311060d120e1a781d0877b11742308113099e113a1dcc99b12be26d43a389ae86f3085c14a828d930e25042438982842f2adc4f98487155506461a88274831322e4300410b9b6e3ad41608e6c819f1acc34385e707c502ee0d8845880f70d0c341405d80ba42cc0c48763024601ec305405d8fa202ec02e85890ec615841d180cf0216228429085310b361932085c9f511420ef45e98709042d03d62c9859702c22f4a06ec25706b9033e1dc91dd049503262bd88a080bb02ec02e82fd01ba4cac07a80cf23de0d9462a80c90db60f3c25b810b0a964f3a085d4a30905037602e82fd0176154c0c487d1002e162445983cf0322528c11d8eb91b72057c25a893d052a274202ec05d01760f3c2a990b3024603741d181890176042c1468d591d4a3ae4726803906f21e3c3cc879b0e5a21fc0538eb7033a12d42418db8851b00fc92f8799045e1cb46b68f07014e48ec0d68ed50bfa3bc202ec0bb0b1e154c0c48017116601747bf8e7f29460a346fe937924523e542c886770b761ddca0a405d80ba1f442a586ab0aa60624085ce97015308bc77d405d8fa2152c35588b30b12005c2a983a3031202ec054805d0dce3a946dc8e4d1d721e343c7879b22b61c7c43f83e708c63adca2e85e9094a0584085405d916616242a983a301760174146945d0b8a161a054c7d10a961aac4598589002e154c1d1818901764774a2e83cf092a14bc3738d591d4a36e47268eb91d7600e425a878d0f1e1e643ca879b0e761cb43f2871f0152132400692de8dcf48a411786e68a5f010c29787c48dcf37449bc82cf1e123bc435dc67306a244f2355c9f5062a441233bc8a70c1216422ddc6bb21d10646146819106b906263b183a300f602ec0c480cf23ba005c2c488b307723154a5185610b760a341e793cf0c971c24292c57100ad062603d80bb0fa214948f78c5501ea2f4c5d9913d019206241e788a08a4b01ec8f787d1214612042c48763074601ec03789a917a60c3446688a105e6005c2a590950d564414292871106ba097c3264525a38243eca4a88ba831311840c485248ac309bc2cd824a895b1c1443a407b817601ec384856101ea032483d932b2612))) (q (q (ReplayFast.packedGroup 6 0x426465a822f199916c669982371e19167679280891b31156601c8c84888b008c222863085c74704171406380c622120a6cd591b420b546a340db8dd24e1c17d814d28f1024604880da8a570da41b58fca8907120c038452589d213b42778ae0822b16f4292801913aa045222fc20b0c29045629283a52146117c29280190b72425425288dd002e152c2af83a500fa0994305913d0a56045410b83cf11f114ae4d480ad09020c3430f88a48a4b005c22f825f094a1674132854b0a5616c42ac86df0a4915662b585710ab20e9ca3d88b105e24e7ca3045d78ca622522cec52b0a9616e41d5452b802e152c29585b1094a192a295c5ed0a96129422f8265078913f6339913c81df07dc07744a58b72016222fc5b908bd120e4c384851305117e02c835c83fb07f434d42c385861d12227d1d90379073e05f81ce864f1b6c19340d781ae448a204c3470d81100e457868e87f706849f4420b84161baa10ec2c104390d36291834c818f13ac06343978a8a4b2a1cac48926fd0c9e3728326842f105c10b8239872e08e2095c131025600a20fcc1f90d050b1e068869305110b168ea821f0dd2139a0dec1bd072a0b143768db0858b0b1c1628dc2837b06f42ce8e8905a636ba1f8c07d10ad0f2e1cf8402878b44142b5439585920b0c1658e1484d71e34797411182220a9a08ac3950bae0fea05ac27f224d016602c81a100b200649838319227a42548a283a506261d8c0ba80b504d20d6c1a181ef2172129422e40b5a27a152c2af88dd103e167c1f58115228646d413582430902239c05a82950f590ee600a8383a4da14ac93743318e7e1202146c175003109ae143828b04c2233211cc0d3080108a612788ec842f00a40698822834301fc00c41958c7e2a3a0b2c45911f2113a02cc05926d20e0c02c41539a4e0afc675414b846e328a02cc059017e01640a5831907b222d20a5c059029619cc1ed882c8297016413480250b7a0f6c05980bd07a644f446e90950636190c8ff92c10e16117a08ac80d050d01669f481950cea0164132836280b301640ca86750b7a19bc1c391fb062a19cc4ea80170b3e15c43bb8229106e04549c993a50296110c1cd839303d2117422c8363023a12f419b825f06860a1419881530cf2234c0fd828d081a13f40568409078a22fa08ac2fd0b7a06544ea867523f619cc18a8571045220dc00b874d00b2152c0d08217022a097c1a187a311a62b1c17e8765120204740b2873d0eea0a5446d4115a3f623c408a87a300e6332c1178cb2842f06544ea86730cea16f402c801723f60c542b88229106e1d3411c825f11f6152c3b28216847306544ea86730cea01648fd83150ae208a441b88fb032a19d48fd89d5062a19cc2de8059002e15c411488370e9a068440f8897236a1b0c10bc3f1089a0a5437741a1852a085a02cc1950cea16f4337838723f60c5433989d5002e167c2b887770e9a08a441b805904724e4c9d2814b08860e4c0f4845d08b20d8c08e84bd066e097c1a182850662185433c81a112c226444e0894d280a26720d0c26b03f20a3427e80ad077206844ae83c513310ee645d88be851b44bc460426b929e251c34181a08473167c2de819513aa19d48fd80170cde0e1c3bb86730ae21d3418a8229106e01642a5823904d626f4148897484d709ac24389b1052225c2135c94f052224fa11cd1fb05fa450c1b1825f0eca0e9c1f88405089a27341dc8487132227044ce91f5136d01664c3898912ae0a3402c81f527260e4c0d08980845308ac8098897120106562de819521ee44f484a85631201073e2708482832b16f42a5859f047244f446e90950abe0bcc2b181cf11c222e488c83a712020fc441b8405079604bc09484590df2113c886826b06b607bc33c822911a60a540ca88bc845301c41148ab711d70a4452f48b9847223740e788e1002e0c6c38588b911d523862de88e10626005c385860111d7237441b48e1a12a158c179854b0abe237489e859f063644641d3890107e210141e5812f0252116437c844f221a20dc135835b03de19e447083b911d6121447a48e180e208a44c3426b86c6491c36d91ac839f0d3c0e7826a86fb261c4c6895706fa25fa425c84b120623844f2490390964fd49fb41cfa3f6138436f90070516073a02cc059131924061f884608c9b08dc1178cba83cb19340f248ff80161b0a47ec485155523ee14782952886234a47cd3f308c123de008864091eb25944e38747134123ce4df88e9130d23c68a188d2881310342048ad291df28d44ab840d146d1936326844b11db0344142470b82a21c2c65e48e5852a2392475c9bf11d327044c88c431339239e4c6898712ae52a44bf48e5851e28aa470c4850916277246dcad915964f4457848d3852a0a3c542488ba1220a2a0e7c1cf21ca222a467c033007a325a301c1310c051d96458864d0a560cba385d0fb08861c2a0f2c28503ca07a43b248cd83ca0722463c2870c9a0a1437486e501a20434a0b40cb819603ca461c08b0da922ee1e2899e916f402c2d5845a83ab13840ea473f815a187c4d44229890a2abc5188983152e2aac19e8228832b1214525819515ed088e26289c681a7034c39f418b804a07448049007026247fc111818a916b42741d348b381121b52448c55d0e1d22167458f41057e3eaa1c1d0950ac60e0a43cd00d0556) (ReplayFast.packedGroup 6 0x6842c442db8bc648ba092c36b02490b1e2a783aa853b0b7416d82fd232509ce29d8647070e1b1211cc2df09ed06562988194830f1a040c3420386de080a001c545000506062a09066803f007c0c042218dd20baa0f7c34718c502ee0fa80ba83af0db429541b98a8a217203dc34f00f506be02381b8819f1ac406741958a6e0d32063c6f7018d0606008823882f322bc1634171861609ca078c2090441023e26a80bf0b0d01ae059802880cf53148b2932d13aa002c03583430972019c03882fd0e1a108c30b916d108a19ac2df85d10b9e10bc2928195011e28ec55d898d154e2abc0f98508811f1bcc331881d242e2964147897e80d74cb48b286d113aa1c34a6280670d6a07bc04785eb073e01ac141809708aa05c423e85b2811f108c00b85f10b961772035c5eb074a0a0c04b920f0b65002e98384270da2002c38683a3265a05cc0ba8763298a17c444089d522ca108c00b85df0ae6199438586070c12431c035825d07a205e40d7818101e21dc404741af91521dc475e88ad1ca506060c0858110da22aa0c0c7b524be1e3c11787c11e063c2c9788ee082f305e47168eb3057a3d720bcc17910d222a20bcc22f1dba0af46e7406b8da21c342f885cb206a228404c826e80171b4438685f10b9640d48b285730016098c39d821480171b4438685f10846005c2b98665205e531444085cb0b9a514c81a8713265a0bf48b280670c2e075c1d385af00d6006c00e800b02f2115c1a183a700d605e408e818122aa0e0419b89d502aa005c0cd824b0d9e028c1d4864d0b7220dc22684fb111a154c1fa87b10f5e1dcc84582dd041e0a74474889303e606ba2a9cad115d22b146218ae680cf108c033932c85431f2410542278aa632ac11e8dc30a9e089c9708d4c844f089c2a98cab047e381411e8dc3046e37543d182770a9e441433a85651c421ca4721854101ce1b54a42808b1bc638bc87a827f1071089e2a98cab0eca177c3688e43102635342a98cab005a039c71088231bc608dc11f8dd51c0a159412b8e15102635343688e430a82154c65580e7005a177c2ac925b0daa1e3c3cc87930a3200343b6872d0ed6416c05385a7067e0cf41508297014209dc17382269047150443848138da2390c2a98cab0bbe38842a0803324b6160c6f182590ecb08f46e14553874a38cc71088131b860e8c71385531c8615042f18e3f0eca09646f1858320c6496c3ff9023000e09dc13c81231ba91d967198e430bc638842a08d4d0eca03ac997925b0f76462c3c785150b060f9c004879b1bc6128c1c784651c71154e40985531b85204e00c823b045e38146ea87cd908e14e44fa46c987921b22158c2b10141080e1019242892344145e98490830f061c8c847bd956e108c4c3472987f60452371c1a10e511ab668582bf19cd17fe3568e1e85d71b7417585fe845b1c2418a822c88f71b8c23d46f18aca15aa27fc15d1075064e15992a88143028477186f1045e39e2050c0a10f7a33da050c3a3003215949d8812304ee3d4403087cd1afa081c3c68f7306f61e3c81193291e2e09f404a8f57074a01f47b191dd032613fc0508f5e8f9b1bc473c87cd0f7a33dc7a883a5007e3d8c3c68f730bc648bc2c1825d1e2d1f5612e82888f9b1bc43e6805d0de239e49148f508f9b1bc473c87bd19ee0a3411d8f3e88ef1f340f0927708ed1ef6378823d1cf11bc6378876319ed1bc6378823f1e7d1e8e47b91268de3129487b876319ee3dcc3788f4704c635f412b8f171ea2022407386aa8de3223c6fa876319ee3dcc6be81a71ea2150440c87990e5a039c05345898de216223c6c1a102291dd633f833d297915661bf88190ab11d9601e80391a991d361f1841701411c4638893dd1c090be617c861123410f2e1e590268e8b105c1f2473f8a0a122c9d54445a72a1114409473d822a09d22adc6b70d660a0c2ad47199a4a19ee11b8efe8beb50f41bf4523a6ca270a28fc5230a3e4902001c5f5001a000c33d837e8e17108c033441d883a428a37cc07f003203e2377c07f003244d2376c047008644d2375c2c1243512ae255855e8d4b1b7c43945a98d4a16a236cc2c126611b4621181148ca70bbc32946c1a36a176c3ea4567869e09d21fcc56707f11ab60d38d988c9b193466746ab8a821b52347c57128360582341c7bd1ee63b3c15e8e428cf3212474f4653a66a025a321cd3705a632a231cce1f05a63faa2f6c53f24ad0ade43782b705a233da03fc0b900fd16f647e80708adf051c0bd453380661c6403a40cb857e34b203fc07f019650ca18cc87507c5032e03f9431025204bc18c84231766032a257c6730a65045e08b809f095e21aa1cec6390d3605ea192ccf519860afc69b42ab8da21b6444c4223844626fa05dc1f10d55019e2de80670826459408a870d0aee02ec1ce817102ea0c4c15583250bfe4e942e7842711fe0e9a1cec70d064e526c3e490d306360bac04b85cb0ba2226205dc1c5068a02ea033c1150aee45942de80170e1a109c2f890350ade15cc3568665021e110c2238643025a05c40ba83a7073a006c033807a8933048c24c45bd884e045400b870d08ba118425c87f50aee40d42e585cd0ae614ec9cf8443088e112c3219165068616f41d3807900fa05cc01493d50bd9190e18d8019074e416406d45ed87c22284a5d920d012916f6297839c8b73)) (q (ReplayFast.packedGroup 6 0x48ec11b8009010e02147058dd91b9601d42cd8565047e07c429d8df70be614343208011107e4a0426c82df1bce0a8c14f8e0f02b61c848ac873103c21dcc3c2829d064215fc4144249847a223c6d8423987a2382a110c20d00ba48a2101c6f90229080608a84a51bee08ec6d886e302b310a408a4157861e4d7a093c08b0e2d04161fd873c81ff129413a40f1a48a467a066c5650a4101469708270805f0b8c29a400b8ec61904008801500a234940058f4f070619ea005c051019a3fac44787631a4a002c320802b04ae03c4008802f1fc90336447800b0ce603fc1a884fd03560f92005c88f00a236643b18d2501e2002c320801521ee153c7d480cd03a2049c33980e7020a3d3c15c89570e32108c88241279fd23ea47f586c70c721a8c51d40cd80a23ea4447876301e2002c32080150a9e033411080531e9e0ae42118d991a4a039c25c8956819b01444478d990ec63494078800b0c8200447f580e7046e3bfc41f928105be3d3c27b87530edd01463b1888f00a2324c005864100560044066825719c6022491191830e4e1444811824904ee449c3a840ff8c8200541a586bd040103363b18051111e324c00590f71a3603fc69b8643024e055c0ac80cd12ae03ac14a8d2f146e17bc1b140cd8846033451b8291144505660ac80f312ad05661478295144640cc51b41578e92233425c83eb22c247ea093c0f10016190401580110ec620fc94082df0a1233d207fc88f00a21d8c68d8c9301e2002c320802b002a153c339810519ea03f415c81270e6a1e2407f84b902ad03fe33990f70a9e014c07f41578846255c0758d2f06821a5c0d5410584424a7c0f782d881ff4c1c86340518c82014407f888f065103fe078800b0c820044447883f25020b7c07f8da51af6057427a80fd046236a428990a705720b946c740ff8c820146015800b00a103c600586410056223c87b87631952387c6a5805181ce2ccc053400b911e43dc3b1800b1952352c073805080a7153c10286730505014687b800b0ec632a402882371ba501462a790f70c820044005888f1a96014470980531bc2387c41f928109b2449c05a82df1be603c42f980ff1c4a38f40ab81591c6e0414503878f0eda0a8c19c829e82b3143430382d70c1e089c33a82bb220a056421184d70905055e5c3839f094503fe87b800b00a637842a78641002220fc89380f1250201446f987631952223c6a58e13035a390470f802b0702015407f81571c5a022c2c686d50e4e151410182270c0e38da0abc641002202d489385650026153c10286e102c20f2426d910481ff1b248ee4053911e0144121827080a3223c87b800b1a96387c3b18ca90c82004412b8de101ce521413b8279224e374a005c6410056004444790f70ec6002c07f829900a6185c0ab805104ae00bc69282eb02aa0b042fb904d28461e3c32e876d04720c6a175c1031a4900be16080fd02ba20bc41e873705be1e5441f944f06521674073802e80a301441cb41578582055c2ff4053911e0da402982ea850744f46168bd30ab5014e32080110ce6002c3b1888f072e153c1388053107e02d4893910501e21c341414397a266346a029c15d0652069c0738ef31f52014c299436981fe0a64447836905ca36a21b4c25701fe0a643b1864100220b9469b8feb1e5a039c1b4912704ee5212172c351040319cc12b854f0ec618dc27e860703560e9c100870d108a019c06d831a84030ff445841ab8bde17ac42240ff80161904015888f0a9e1d8c17281ab014233d47a78d7b0a5619cc0d482571ee23c5435e8201011218dc22885f31ece03fc3e38f55073e3d84599949683571d8c32080150022223c2a7838303560d2c1b48d3686974a7c1a582d886d308dc78841ab83560884175cfc9034e36a2110c2210c120b649f3929f0d6e1acc04b86af10990b9632080150022223c3b182e5066e069c2958c9307060ca2172c00b0c820054008888f0ec60e5c12b82eb06d206a41728c92872f14ac68d8fa91b1e0fd41c1815d1de6039c94642eb8016223c3b1825706d20b941758d3486d333d47a78d7b1e2a05742a280e7072e20ec7b08055073e3d52175c25700161d8c32080150022223c1c182e51a4a324c6718751209a0e5c3c78d2f2046203c1e48d2a85cb190400880150706095c447876302ba0ca407382eb01120b92194c2371ae10b960ae802f0e320b946b842eb9e4a3b5c172c545251900be38c85450da9002e3b18641002a00440058f6d070616c2005c88f1b4a069c7e187631a66039c0d48ff905fa00bc7fd86bd0ce613f421182e502420bac005895285d7108c19488331042199c005895085cb26349b68070805f36940d181a9034e31cc63a8fe511460b0401741578a8a4992028c15d0cb500be1b485f7005e03f482692ad0f1e1e540ab876d102a1b6490d86270de6014210ec4852895067e01e83690bee03f4175837b255a450434e86990f1e1e540f8819f0eda205427b86d9243604ec381863f0f061e143c0913903c21ff417280850afa0872028c183242644448078835124201440f041ab8a6e06ac0d38da68a6f363c0d48fc68a573d140d38d7a8a1317dc88a44fb8b060b6a226c74d07c90fd629f85451f510eae6ca81a71f450e1e20b91dc86df1a8429f886286db0bac28c85ec869b122408142eb8a7e189c896837a85bb) (ReplayFast.packedGroup 6 0x1402083cd04ca00043cd878f01021e7c3d484ef09d61f8428883ac81034abc62b4001800a01041e684ef09d613b41a0838b07120024000850f06fe1e3c81283af074a2c9a020c265000a13bc27684d1081e119c2a081df008206841bb83690f1e05543cd838b009e0202132c00509de13ac27683d907a6134421f82650a22143c1d690210711099627784eb09da1f841b6838b00120eba0efc4d10976150499d8340839700141ec83cd065230ba0d4c3cd000905ae1a284d0800b0ed427584e909de09942678005085205aa002c1a9039605ac1a58115000906a62cf83e3076e077c1cb845a800b077c0028b89035231ea0e5c1cb066a13ac27484ef15ca14940ef816b0792110422d433589d613a42778ae5031e149426a844883bf0cd40ef816308ae115425986db113e12941b2433589d613a41da84ef04cb072c57241df82d6105c0b5826502c611541c88425197a13bc27584e9158a2b944839207077e2b441c1847b09d213bc0b5826502c611541c8842509d62b949038ad1077e241c65e8ac50732077c2ee833481c3127436e80e087230e441dac42502d50e4627584ed09d214941db8aee8707058c27784e90c6618d419acaa115ce310c5744265879205aa0e5c41702d7058c19a84d308ae0cd426981cb02c613ac27684e92252119c1c1816b04ca1154235843324be1e3c3e08439087649842f980fb093642f4805929f0e0e32f49038aee870744a4233849f0396001401c84eb09d206b426487e70fca1cb43ca92cd24be11b412d846a866b058c19a843308a200140e5803909d613a424f81a909921f9494d4335800a072c5f087c30f3a1ea43f1879506f6119c27584e9162210fc1e79467093d038636d80e08397134420b8391000a0cd4268838309de13ac2748ae5031e13540e54391884a13421c1cb77084a13bc2748417148a06a427784e9185613ac2678ae4869713bc2748425082e291219ac33509a10d161a08344866b0cd41a2c3a5163d0cd60b1823d1b7e2e72002cb4b000a2d3c1a5834516aa0cd459e846902c613bc27584ed07062cfc92f878f204a1f04930843908762d1c28c800d254222dc1da9207197a2d441fb8ade800b0e443cd878f0f421e7419a8b3d02c613ac276845516aa10e421d8513000a0dfa1c8c3db066a2cf41c8834116860b9458443db96b2055427684e9091e1f4c3ca925f167e0e0e19a90f716790d2e19a8b3d08ae058a1a2c335167a11540b1433596b211a41d2839f16122d3c27684e902ba47dc1a04329a8fe30720b1c3db0652058c19a432987b60e0c1a5834507ea0ca219ac3db07060d2c1a28329066a0fd65a58c2f18561edc1e68c1c866b0ff41ed8383068a0cd463d8421170a43dc5d8803f07e910861a283db18f60e0c01e83f587ea108219ac383068a0cd41d28b34866b0ca42a2833487fb0ca42a283db06960d145b08b5d066b0cd4a41416382c600cc1c1832908560fd41fe8421879a314a1fec5450841058e1a2832918ea0ff40b18c0b001608f45da442b865215141a5834516c22d74210c5f529050ff627684e9251e513a1b4c4ef09da13a424787cf0fa61e6c3ca836887eb4ac4a3f43db87060d2c1a2832907ae0f245b08b4b16a251fc3d590250f3a1e3c8268b3d2912522a1c1c4d107060ca41a284670a7e0d2c23483f508d600fc1ed837e87eb0d2c234838306520d1423390f709a641341edc78f204a51fc1e8843e87070ca41a28467093e1344a4187e50f2a497c826846b21ee134a1a5c34506520e0c23383db093e1a7c1a584d087b70e0c194834508ce103c29f84d100720dfc3ca87d307b60fd423543db89a200e429f837f0f321d7c1ed84330fba114c26943f589da13a4247876321ee12ec0ae84d287b7134401c9480872f1104292439189de13b41c8438389de13ac2748425082e4ea4572436d89de13b43d390250e2a1e3c1b4d2dd07150d2e27584e9287e13721a2c34504060d1427784eb09d204540d08421073e10c49a2852506e22b921a2c32904c213ac27483d907a60f6c236843f09a2127c3df87ab204a1f943c784c724be1a8c235826502d50ca61948c8102b210aa194c42b073e312419484ef09da01541c5879b0f1e2274619434189de13b45b1432996720e9421541cd831a0d140e6431f918a07220ecc80503b20af611382bd0141076615f81d8861f060c18f42eb8d124ffa172c1a1220503860708441288109fe13f847485b3082425a41b5898a07d48af908d03690b5e9d982d685770b2c11342a58132095214ec3a507c10a6611f823519310a5e15c82bb044d0a0e096920e8453004c0118228849301fc03383ea8473310c52a422180ce0c6a100c2d30d420db20adc51f042901860308e0680eb1504922880e80c3018403a83a51941018603a8ca102b6048c13b82011c26150470685e300c2350499780eb0f321dac14b40619c1a080470985e302b601d465080190aca27d40918061004a0104124828310ca15dc2d687b30532211c74e8db1007e088491790c70b0208e214cc85b054a19da141c0751942056c00c89f5220a0c5c1af424982b601d4650854f0a9a36c41109229108e06f20adcdcb02b608bc6d8415b80ea1d8c6504075847a36c42a780330402384c2a08b7116e6009440c878f0f321e4c3b687250e5a416c1248d4101ce163400780a724f2)))) (q (q (q (ReplayFast.packedGroup 6 0xfc44d401b803647ba011c23d047e36ba00dc01b0e120c540a185bb062a439c03586730046006c1f389d50032107420b8115091a01ec41b864d11f619e42dc83770f221ee4208407ba1ee190400a84ae80d7006c20b80230036045438491fb0bb6174c37286e9002e27543bb80c50ce601ec06b80cb00d61f241f083dd08a602f422f406b802e006422e83e10c92112c03540cb911e0f82062c0230036005c2e985750c95024614c8c9f046e372203dc57707f2275403ac019074d008e00d89d500324d0200dc3fb0aee45148f786730cde15d418a804501f22754384801b004601d411484e5012209bc14281e9018a01ec00a88c7032a14d40f240c5803220dc24083790c9a0e7ca2f409180ea450c00d8229004614c44ea8019008a20dc38491fb23de19cc33785710aea005c18a80f90cba097404891c30cf216e406286150dca1b8442c810f08fe0dfc1bc87990e5a032a087c039006600fc64340cb8b72043c08981db24f2032a089c23d046e15546a7410f852a043c11e823701ce353a087c3252506032e67780cb19710316298810f08a6111c0cd862307c5024603a9143003608a401189d50032011441b870923f647bc339831501f219741348ffd273a20e422e85b908c201341b98375088e14bc98b83a701221b341bc4091847a08dc1a38e5280eb006c01185310e1247ec8f78673002e27549d982d702c21a3403a82550f92117203ad1ef07d627540228709062a03e4137826d00f60074048886080471c248f786730cde005c18a804501f227543bb840307d601d4137826d00f60054011801d012202940898631077901ee00c85b52936220a03ac5990d1d006e2ba801723de0c5441f90e70022007400d877704a205e200dd1ef0e120c5441f801d0b6a439c8a189d523f6225c2b884070ce619bc2ba804501f20064315807b0b46006c24080c4803720fc00e801b10224d4403a40c584da238c12187ad052a25fc4ab89870482263203dd1ef0e120c5441f801d0b6a27548fd88970ce6011403d805d06f101ee8f78709062a20fc00e85b5003615c440893510ce619bc2ba8075802e01ec34593a6808b03e44ea80190e1215dc3208015008a1e8c84185b500ea002c2f48235047e335203ac7a321ee15dc0928075060e052c6758cfb0ce6031469340758f461904015801321ee223c2bb820503260a6464e8c85193201d464f90ab0f1e0fec81183eb233e0a5c64d82bb00c1064e3d186410056004c87b888f040a19740ff82a70682335c3398cd1032633221a0c577046a01d46858c9521561e3c1fd902307d6467c14b8ce51a3a0aee6f4868e80eb15dc2f2866d0ce60b643bb8cdb0b8e09e403a8cfe854f02846638673046a339a0ffd04d03ae1e3c6448cc7204608048cf8ce904ae3362092c7a30c82004c87b85770ae215d4102865d046e08fc09290870dc205840808dc91db23bbc77281d78bee0d2a092c23f046e1e8c320802b21ee223c32e81250a820a9c33981d71a7607fc6e742a79ac607fc77341d78a8208dc0eb8f051ae607fe07388c283af1504826878f0f321e543c990230e5a205482d8345030240ac14a82910d4249e41a08d6504ae3582092c23f046e15dc772814b1db619cc78080c587f60b041f540458c8200ac00a801300221c2487b888f0aee15d410280f913aa006432e827710060a9c84180c5080616d437486e50d2617cc1b28673001618542218447008a0f1c092814b03ae08dc76d8f011ace3bf416080e702ba25020ebc1d7199a347c6938d2119d6323c0ff855d00b614fc2c080fd0116427a092c54106fe1e3c15d834706d207fc1b6834b1a5a0494694436d83fe33bc67681258b0204921b4ccd7198e0d2e1609422868f15041bf8795102a1e643968237068a4a0c14a92791ade35a427f43459dba1bac7824341901e4ca46b542bb8a820dfc3c79023044e476c350806104ae0aec11b8dc5101e373a15dcca5194e32644488c9a854f19040089083107d05fe15382bb02fd0a9e658931b192d052e0a58dcc84d30ca464b822f19310316062828681f305644ea8019022a03e413484e4828b0514974407f80320d9438289d500ce44f400c898b00320d741a1807f054e05040bd407f86ca1b7c4ea90d700ce01fc42d876303b20e941d1830d0cd210044d441db992a32242fb8c8703b649a490c42c98eba36147cd8f9910123dda018c031284107b60f688d685770b2415d4335997a151c82a4329847a08dc6d54265a0ba1bfa0d9c6bd068e4fc20cfc27703661a4a000c001033d0986000847683c300048cd41df8002485a06fc00101bd072e00087f8835300040f041a180021d3a0b5c0010ff9058e00087fa810300043ab404193ea2152002cf9f1d0a0afc79e4001800200141cf840e8003000461f8005800a058c97181a100820e7c2354041834206a4020839f09750106020816b02ba02020d4c3a3034300040d08b23074a106a0d0c001083601040b5803d000a13b4274815d091e1f3c3e990250f2a0dfc2a08c4504c206a45eb87bf186d05ae0008c1909a20e8458f81cb0082057427684e928fa1eaa020c04100022dec1cf84d28083010411e816b000206841d1841a83430e940b5c00109760e7c591408189da13a4947925e8083010487b846a8083000487b839f17410006020800103961e9c38a816a8003) (ReplayFast.packedGroup 6 0x35c1f040f382b600441dc40a183b2028416580f2825b0c24038405782fa05ec03c80568163133c8c740759042072a023c12d008e02c40e0802500ea45941cf83630dba4e5436d82f32162070c8b68165079a1d82096c1c10cea0d8a03ac1c1004a05b4096807482db02c40d74163890a478c883821c82c30d3c0ea415984da07041374151901605aa0a5c3bb0b6d024604888c88287004416241258a86418a08ac1b325c900c601f8030803f153c882401d803a007a087c15d065100f601e81b8821308240fe40f3856a0b346d640a1844e028415981d881ab47ec36f94a301aa180c0e740b5912e012c1504097880a0f7204ac62d05b10166176827d0129012e05a80f3062a012c02380b50dda1cf408a805903220d6c04b871303561c2a04bc0b50dda012c079831300b2010c08486e905de196432b888b074e109404b4109816a012c02386ed0e7a04542b3805904de09340798015002604243728327024a043c0df819b09620f8a092c1e90fe5043e14582ed0129042605a86ed022a011c025873d01e60d6c02c826f04a2004c36086531142109405a86ed009603cc1898043012f0e7c8e08189106d0166023804b016a025c009805917a6092a04bc04b008e004c21181150e7a09bc6f4870d0b2209bc04b8595049502d639480b50096010c37840b5808e012c137827501e6010c01580150026004419a8125049645340a180b52106200c86b85390af212dc0a5800f0212043c300414b83d608fc2f38378816b0044023804b04de02d41268015256a07b438482f28287012c021856a824b09bc298825111ae421407b88cb17a503ce02580430022163c097801b0635034e72b81e71d2900de069803f006e3652069c7c51d2d027e0698029013e409a06bd20d013f027c04a40bb8c2215a4200409b862e006203dc46325b101a6091860a80af026c34d402d81721be2007c00f1a0a00b409180190aca45344ea93c6805b191400787631a09003e016800f00ae099c7cd4057805a3e0c019800f0a820dfc3c9905b04b2098c78f8f770b0616a416d8f9907ae3e42016c06f03d5003e0378877001e3e6c101800f02b23e6a007c59f1b0a00b4037875d001e3e247c180571e3e0e7c11b8f911dd6178c3dd83e701ad015e2a088b2801f01bc2cf80691e3e095c7bb807b05920154037875d0b3e36140168c051f06015c2a08501103248bc0418087011602140aa878f0f3214542bd8f8f001e1e6c396838d071e0f2405383e7027a133405d81a703c101ee0348f1f04ae01bc12385df085a0d7c882406980de1d746c2808900af36143558f82801f028c377400580d2449c02b80050a9e4534882400583d201a42b2822b0292449c2868365001e1b7c00240578aca01a4841822a800b049400c800500d2159402686a721090016092850d00f6143403481250aca08ac178815105ca00140f4820700ae00ac025804701e60454084908309210426123853d04560b7c084845307ca10941bc4109821239f47408e6510be0dfa084c21324521d64798887b1f01015e103810900d200a4286856504560bc4893824f00ae152c2a794a480af449c35385d50dbe081c2b2822b00ae1242092c5652761043e0228d8701ce35dc15f8d52808b1ab4658400f86ca0d7436f87d4800b1594034822b05e2449c28681e9000a003c2a780450e2209ac12b8289229e12aa022c565276207a4007854f00d2449c286810f00f64412007c50d000a001c2b293b10032050c034822b05e2052489381e91cca076415c854d021e052c73d40058aca4ec400c814300d208ac178814905be449c28681e9026a43dc0928cb12002526c0798d5302c20a24121825f1d0e039c0168e891cca17dc1578b971cfa0dec3c787990f261db43e0872d20b6029c93c800f0b1a0a8c0428045000a061c22992611d0101160d288290afe01120b0c1150a4d050e106856500d208ac178850d024a050c0ec414ba20a453c343825d0099043e2a6810e828715949d882e500d208ac178850d024a08f4356412580d2449c0f481138aca15348a68579021f09fc316819f051103e60dd809481d700fc467403b807a00ec9a640e189960382074c2d519ad032e16782d1044d024616582b080f7006407b4045830606a43c283208047275400c40078046001c6fe8427082e0e942a78091008a4412011c0071bfa008c0b640079bf2001c701840500f6099c101407b81d2001e2f1807b1a7e001c6eb80cb193e09646d7807f2451032e0038dd700f634fc11e82591b5d001e00380cb01d3380c3c68023193d032e0038daf018b00fc38d4007818a327c3c68e030a82160c2d287ff204648bc003827704f2048c6e440c58066031427d8e02818b01ec1338d3e80f701ec64f80e90072028c202823d1b5e03146fd80cb1bae096c70187bb046e0f9c6e480d789462e1a065d48704ee09e43088dc8818b01ec64f823d1b5e031470180cb00f6327c11e8daf290e08dc13b87a31b91032e12d8dd6818b01ec64f805501d200e405184050b3e150485582db0a020f9420a878f0f26145425e879b20b6487c8b485a680f700e4051840516da1e34701854101d6208c6eb932f245e10543dd918b0f1e1e643c985150a3615f42bf83e7001202143cd872d20b60e8c25180a70b4e37ec6ff81f50dee0e3c237816308e21194130406b8bee)) (q (ReplayFast.packedGroup 6 0x344c02a8cb30ed20f942f1871b04b2337202acd131a1a00fc3948d1b047633e401c8d1d00aa3464993879320b6194202ac0550e52083413a40559a1a344c3948d1b07a217046884037847633e2015c26521550046049809d04dd002e00586d102b5002e36885df0016015401b801100d600ac75e8ebb19763afc6aa852d100e1e5c9938012805700ac01bc0c500261b4401b823d1a5e006405c93791c6205d403440378026031412e87d1006e08f46704037807e00da062c01304ba002c36885df1d7a124c72e405581be097402a87d10da2177c0798d2f19c2031400940f3847a015206fc02b00ab002c36880df229a0154368826e81bf002c00986d11d7a1f4412e83d11cba160c36885df07c2098c3bc8cba81731b447fa803900d308ec7c940378bbe1c6a015c013002200ac035823d1a6100ae01580110016453491482bf0c9a439c173823d19e100ae008800b0bad004601580112452004a015c06b00224534091802b045e3c22015c02b0022453409182d5051a08bc6e8402b801600da008c0130da201ac7ed800b229a177c0088ebd1d7e0dec3c9905b20c64184746806900163974368806b1d7e3af45d380131fb6453400882fd003205d40b98db9000239bc19185290549002e8a6876301361e8c368800b0c8200ac00985df245e160c8b282571daa08dc670409b8ec603da035c06b0072422407b406b817200e401bd14d00d10046008806b1b41004601b8c910022052201bc0371b0236540088d59003205d408a40379b3e19840088d59059600dc2bb8070806f00dc035c06b00723602035c01101e900de6ca80111ab200dc6a393791b4100de01b83a700223564146823b1b0100de01b83a302a100de1d180371b2a32440088d59046635b42b6908f096e05ec9144037807219746ca80111ab2152401b80df1b4201ac648809b003205d46a3814d224a078c6ce85ab1af101ae6ca865d00223564119806b1ada423c6bc4011802235b42a78e9d046e3242008cd9502ba43dc6a380391b42190400880df01e620fc6bc82df0bee0b04853415d8ec60546648823f1b0100f616f803c829308f46ac4115a6f2351a06fc0df1b3d03d611d8d5881bf055400c8c9102ba351c11e90f71ab102a64c68987097e2612036c2ab04de094c92a40498e5253a2016c1210672037a009c149229a00b41d18d2300260b1c02440138292004c84188d0802700b403686c3002643dc0544013805a0e8c6918013009308f474b40138e52054401c8641002601241f0845d088203d41e3406d805a0e8c691806d0229052601683a31a46184408a40558bfa219a029c0390e1500b6054802d0ec6348a016cfcd00aa02a40a8836b005a190444790f700a600440158d951c323f740738177109e08dc77d80f3107e3d2c0a480fd0ede1c7439580891e42095c1d580a682ef014c7ee90f71c320b047a580f3022905467bf8151047e348a0a8c76301533a5c054823b1efd02a674b80a9047a348a0a4c2df05ce13dc7a540a99d2e02a43e68018822b08dc77d400185820002080c18905e9026654c8a9b156500a6014809911d90146028826c81e3011c9d740db9ce60ad476540cfa6920a1a064c03918aa44f205ec0d9079502e607b80398ce600e435d90af2279022e37d8663220e140a01cc0670071014e87b80392112237c339920f00ce05dc029943505e644f42d984ad110d00e604586730072459489e40398116009401c86730e52153426f862f0e0a1a948b790b703de09cc25693f10ac6159418d82fb238207a40a488870f924ebc3a280ce8117022c35d403380660b6a045c6730a9a04543948701063600641ad808b0d7a109c35f85f0811721140d585d1074e126406d403b80960ec201cc4e1069e1534339803922ca15e201cc6730aca0c6c0bc9173253e47fc0c5804729a5003601d8db2800b003468087291a1233ec0028541191600e42b085e323161eec917808307ce0322006cb190c2e33ec0028c8b0072003c00684bd07aa0f246848cff011616041cf837b108648bc67e878f0f321bd481287c10e5a49c4a3b83ed0cfa115c22880071a062454232835321a217e40a8400d801a02563948d08801b00142cf800d07c5001600283cd19fe0f64684858119f6153405e80f70c8232c401f925f245e1e3c1e282912046203c04a8cda800b00146808cfb19fe1ca468485810bc606044038797245e497c27190f71961001605c80bd01ee005c0028641196100162a6820d10fa0f142b280050ce219b41d384990b8e09fc3ed832e801b322c67d85410a9a167c1e480f1265e1e3c3e0800d0aca43d430386091a06339c93084950899003667d854119160f24683932f0f2a1f943c7879b01e2167c6648101230600341cf844d001e33f424a887f0e3e1324681848708aa08c40034101991606b467c82570ad503c61e68c8b01ee00e42a0859f19b604040788cc8820315341038565000a067c29d8609034a181408041a58a9a1ba413782f70ea9067e2a685970b260406080801f0789064e1a88192832b104c15641938a96515a0c8c64f21cd062600282f6830f12f40f7417d8de64aca0bdcda10ef635620a0c97d060a250208dc9f1060a2a42032c8d100c902ee0a0811a80cb089403280ba82f3073402390e482db101437341658e961e2c97f91972241056e40687f481af) (ReplayFast.packedGroup 6 0xd0c03b819e80d3466401f4053803600fc0348053233200a2029c03f00d2014c03391990311014e03081210036009c0aa803f0da2109c3548053000e02d4080406980c200fc00d806900ce0d0c0798027024201ec0bb8801085e060203dc06701e607c409081b30d2e01ec10b93ef0b16024a03dd0d70b160882034c061007e0c3430f86f300d201eca5c812103e2475c217817a80f7187c186803f0de6019c1a181ab022a18f403a881d25fa10bc08c40758cfe0d643bf808104f61c0a034c03f00d2019c1a181ab1886162c07a406b82ca20d2034c34300c200fc21786972972162c1024061807e1b4400d81a7013a0d6403391990e1a0d0c05c8061018a310c33f80a7083201a42e480750b1601aa03ac6f30c7a122403a8156807f0d3c1a8834303de016c01f81a70522032201fc01b03da1bcc30f830d00ee0a440dd8c43010e01ec18981d7297220ac09081f102ba00fc8eb80e102d501ee0dd90d705f2057403d816a80ef187c0ea8c43034a01dc0a6831321ae0be40c8815100f712141e140778de6187ca5c882b024207c40c881a923ae03840a8405b803607b430f830d052a0a3c4728a71188629a402d89e3297220ac0be88d31506038453d405b83e60a3c14a801b03da1bcc189858b21ae29ec46984c502c5015602593cc807b0444140843c801700f401c80190a9a002c011910500fa0854305403d8ec60e8c01e802f261d00f600980550e523f6c3b1943906fe1e3c3cd92291d7e36e4752805b007a118c38f8e4c80b7004c02a87291fb61d8ca1c837f0f2a20543c7879b1d7e36e475c8ea5007a393438f85351d7e01dc737834d0c4900f63b18013108e27d401e8e6e80ab004c02a92290026016c3b1943900aa3afc6dc8eb902be4a4c33080fb20be041c2f9807a80b71d8c1ef40558ec6229a028c10d01e100c61ac80c3034100a68a28135104e1fdc06f8031019a18fc02d86fb03160624055848500aa051c88c866301d6073404f920f05060184014839b06e201441d38405281900a6094812f00ce08ac01481ee813f019c30b814700fa01e40ba8763074a0e8c8df82e30d221ba4987809f044d03ae0a3866b01be1a1402b856f00f220c48068109039a186c31080eb1db23cd4789821904361c3a0c5c05b091602aa09ac7870efa037c01880cd066e451402d86fb069e0d0c0758061035e4c7c9c091b3061e41dc0fa81dd026a062402a86d300a2019c220847d07020e6c1c9818b015a0fcc25e819703c6116a075c343039a0a6c0d74031819a0c0c0e6400d81d600c40064237947e295c51b82391485005e00b83f081530fec054423587f6148a014c017005108ce00b84448463005c365414187f60502113c3fb0661015e00b8056844b0fec479409f802e027a111c01710a1087600b839c842f0fec111421387f6120a095c0170255082600b8216840f0fec477420587f623a2101c3fb06f903061fd80c083f30fec0fc40ad87f602b20ffc3fb090107f61fd83ea83df0fec46041ed87f622f20f5c3fb0c0107a600b87a483cf0fec28541e587f64dca0f1c0170d3507861fd89a883b70fec42941d987f6213a0ebc3fb129d07561fd896c839f0fec4bf41cd87f626320e5c3fb12f9070e1fd898283830fec4c341bf87f625020ddc3fb133d06e61fd898e83670fec4d041af87f6268a0d6c3fb133506ae1fd894483530fec4b941a787f625520d2c3fb12d5068e1fd8968833f0fec4bd419187f625d20c5c3fb135506261fd895283030fec4df417b87f626ba0bbc3fb136505ae1fd89b082bb0fec4de415b87f626220a8c3fb12e105361fd893e82930fec4bc412387f6255a08cc3fb129904561fd894881eb0fec4a140f387f6254206fc3fb132d03361fd89c681930fec4b140c587f6256a05cc3fb1279029e1fd8958813b0fec4b2409387f62652043c3fb132502161fd897680d70fec4af406987f62572030c3fb12cd016e1fd89c080ab0fec4da405187f626ea01fc3fb137100de1fd898480570fec4a5401787f6005a012ce7d05aa3e12001c03f0d3e00aa000c037004a0004686839f000632cc01c8d1d24520afc67483cd05c60f5c24b4037800600dc65940258002000c214873c8007000421380030cba43dc0308d0d00020e7c1aa8d1d03ae00bc6744003911e32346868641002a43dc2a78001073e44142bc82f31a1e332c394855700b6346c1bd878f0f360e3c23180c925b1000600087291a3500062cf80551966153c0018ce9163a009417e8039111e43dc68e8051191a018429f8d0d04860002012cc7f00aa32cc0018cf909e2007c012865d00aa32cc2a790f700a209fc030800319d234740eb8d0c804b0644066400380aa32cc87b872900aa32cc2a78d13004a346c6868769000618242f1922f074e15ec2b1853a800734343b4806900d60f4468687691a3a018468d8d13209a01ac1d487990e5a01a425e80551966153c58e8025191a1ccc2f192c9230e029c9178cdd010e02140d1857b0afe02740d087df0fd2000c68a861309464e7c04986b90ac6354204ecd1b1a3a01846898d0d209a1e4c82d80690ed21e3c03585e30b4e1a74917857f0afa15ec6468733230e021c1d487c1097a0154659854f163a04d40498d152466410423984a10fb205aa049c61302324e7c87d92d880d7346c6898d0d0c523442034cd0d1a36))) (q (q (ReplayFast.packedGroup 6 0x1c202812f038200741c9875b26461a441d381cb00de005c279815a803b001c2028729025e02c401b81c1003a0194260807a80cb007426f80070cba084c2f1806480f742c40a340658e523fe200ec007038618f432e8213080a1ca409780b1006e07040e680a90cfa01942f1807b0b7e170c00e81a3070e0ffc1c083a907760f0421b80af028e06642a840af833a138409580af1c8101ee2028729025e02c4054803700f613847fc407b839a07040a3820303ea031c1ac9143034501962f18729000e19741098fe4800f303c097840d0cba1014032839326461d6c34883a7002e27c418d800680cb303c2068aa9025e1ca42028ecd02b6010c02b8065236a23aa02bc14520f201e40f140438166052a017c07b04e1001e00284052146001c0a0840d0235001e0028301000a001c18589f8800f0014206830b01e90016021802f00de001400c885b24be1e643af8057000e153403ec01b0bb2009a003c0070fba197a02bc02f00de00140218019074a0e8c42d807924521d8c24c85c5022614d4050402f803600bc021801910b61534088810700f900be021801902aa1d8c003806f000a3a24081802f1cc9010e00c816f00f2010c10e805705fe1ca414e40cf81ba033a06bc0b301ad027e04f82950381056e4f881bf081a02f20abc0270452093c420402d805a08da029c02d00a50266016809882a300b4113414f805a205a00fc02d003d052601685bc828f00b410340c1805a03020a1c02d0f5902b601680ac826b00b489e412f805a07fa096c02d05e504960168bd2824300b4a1a411f805a2872088c02d0abd042601681e0820f00b48824101805a075a07dc02d146d03de0168a9281d700b454c40e1805a27fa06fc02d14c1036e0168a16819b00b456a40c9805a2b22061c02d02b502f601689f2815700b4555409f805a2ada04dc02d13a1025e0168ac2812b00b455f4093805a2352048c02d11b102360168a1e811700b457f4089805a2b3a043c02d15b902160168ab280fb0a2c013402f874600ba03dc88f04d901160e681c1024609040e7403f856e0002016d14d004d00960169000802709dc01340058006001401f83a50036004c2a687d1220a1832009c3a31ef6009c8ee8277002600643948e7d008a0b0c0128f751efa0f8412e83e929223c62022c7d103fd0096012800702de015a01fc003181e0e9400940058ec6000e67d809500f6021487b8cb10006000401f92288007021487b8cb1000a341c12e8cdb0006021a002c085011233fc03e90f7000a32c432a8d0b24be1e3c3cc879320461d7c82d90730002097466d8125219648a42ef831d008a4ad420f89d505e501f60448cff0b020214645845706f6342c3c9905b203e01f2044c3d100f501f603e800080f701ec87b808480fb01f412b807a810b0214043c0051a15021604280890002021c12b807c8113001c67d82011916021e042800719f60014685904d0f2a1e4c40a905b010e098c000408785a60dba042ccb119f648a4002817e80fb336c67d8c8b0112160c1bd8723230e1e3c8118293265101ee2cf801b004e09bc1268cb119f600146859379000e03dc1799229256a011203bc40b09cd01d637d816280db1ca404b40698e521b9a033c5db0179001601c800480c315340c9405b8e5239da022c5e7008900f6137803d00d9014e56681e5081a04b2007c00f0122036a024c19b094e0c62016c1bd089e012c0a1820a804f016c0168027003600e4024805303da07f40309307062607bc873861f05220a3c0648087067e086477a40618036016c18d805303fa009c85a81ed009200e439482fd005a0a44147815d0192075c11a81f90df60d9c09081ef207210242c5816a8093009c8b28729004e006c5e98049111e43dc18f82708093009c024405b804e0d72016c02d00a7009c8b2403f800a0b44685402d804e42d401688d3032100b6013802d003200fc14a89e300e6000400d81ed09160c4437d805303de42c4472872903fa048419c832d030e29c2029c1fd004e00b400c803f052a278c0398001003607b4245831103f652e430f833b11ca29c4a518179097a4eaca25403f805a006c0f6814d062200fc85881ef0e5207f430f816d0e7d00fe013803f215e07ba01fc1a7005a053400d81ed297207f2016c01b03da009c1ae8161260e0bf4394831303de07f430f802d010a069c0d281f5067e131431f808b227a178c7e4402d804e0d8c36e81fd260e07bc1ae82fd02c2006c0f6829511ca016c9bd9003090a29ec8df814704660e8c8d14027805a0cdc00d834f06a20d0c0fe80710492177c01f828f039e073409181d903b606fc0138053085e1ef2029c6f3098a0ccc24587ef0fd60f0c0b383ef0efe01d430c861d023e1c0c900863b053e0914046403f805a07f4124801b00e20d440d18a6513ae05f40348a5c805b00fc25c803f2332014c147803f003600b45178a2d00ce0d0c30f86f3061a2724513807303ee310c1ca8a250b1628a2016c053051e00fc00d806100ce0d0c4f28a73004e00b409d813d14d6162c53e406180a60a3c01f830d00ce0d0c03089e714ea0e140168a6d027a162c53f4061807e019c147801b00c201a4217884a80d3019c00c83430b1608840a7809b0ad5018630f830d26f60184412866680c3019c147874302e24f12029c01b00c2014c0a4830d00d2) (ReplayFast.packedGroup 6 0xc4c0b9804100160aa406b8683002e178c037802d00be0424056949d00ad000600d80010a9e1904090801f024a04b403e801500ea00dc1568223234a0c6a000c039000e0004004810500061ca4a2b80450146524c85a804b0cf200dc002831b112e04cc02a88f9197a0f441eb80670b5d001601f806310321e4c82d811d02aa0c4c0f1804f10760a54076800480070144189812d10f100061a8834f0012012c01c8729000200ec18d88970266015400188f9197a16bc20283d704de010c1e48837228a007401281ea8003004c1a18007001204b495a8351069e012c08e8729007219e41898129004e00440cd849528160124051825d099e00d49ae8459022e01b400083770f26416c002829506a20d3c1a18053044a00c40144005805a017c0db80870b4e022414d80048013001c01c800900ba117401b81b080130d0c00380390e52118422e81b126c61a0c5ef800904ba0f5c1e8805b00664c3a004c729007219e4003834303622f7c9b188190f321cb42d18683069e0034026826f00e2039c2c692790012020c03b850103d221d408780590635009614a8073004a00f43b8802e808f047c14a81ea803b007414a80db008e0232013c061004d00d601a802680f7033c013406780ce009a000c00101a5016602c802680ef0004085407590b2009a038c0010b0901be8da802680cb3ffc013405b8002396a021c27d004d00f60008cb4805f000465c40258002330a002c00100b5000e06c802680031ca40018001000a08340128039047a00fc003402580020014106802f023a00e40038211041e009c00d823d045e0c940e3850d0086054c1bf879320b6019405f825d152a0d0c9fc80250a720bbc10f80f127c200f447c4025814608f400d80070422001480983a7079a1014012829500a600a40db822480cb00e4025826f049a093c13e80f9016e0294024c04920d2066a01ec3d70b5d00be00380390002001411e927c804b418c8338cde8003009401c8025000e009c01e820d0002043439480ff005e03c412691c3256a0c5c0964001800a032c11e8000804b001c013803d041a1ca4a49802f049a0194012406181a202da01ec061007a4034034c01b025900f6030803d05d2009c034806e807b01bc0308729041a07140ac8065007901be030800500d741e405a40698dae03e2030c06100720184032c005041a15ac2a6801b020d0186001800700c2145c22e4061847a0014106822f01d209a2001c005047a08ec001403d8a8e1162002c01913aa1ca4030806f041a0e9409283a3004e08ec082834304de0e1c1278005094612a400b817506260d6c01e80ba80c308ec037800505ba006400b828d07460e9401c800b181e006c01391dd260e104c00381510579017e0a7808a80af13140fa861f00ae033404b830300e9015e30f8c4307861214064403183ea00c40d981ad03720c0ca094053805202740538c430189011e1a1834f01c2001c3a3809a80571ca400d90f7008e00ac0ac4047a16204d2015c13121ee006c023834f0055011e09692b5201a0c8c0c683610dba09341298076808b011ca51404380c2041a005c3a5001500d606c85db014a0822015d001000d00860508006803b00d4010802b003a02e426084c30232206c0c44035806a0d0c1758189008642d408c4043803a040401a9143029a170c1ac8729004200ac05c8043080a006c07980070cfa0cfc03590e280870084015867d003a040437e80b9281a50dc3f584350102010c00d80f2808718fc31e80f5197a045201ad145023206ac003801d01724c1c0c4833d004200ac3408729020200c420281650f0a20d483b90d121c6079c30b822d01e50086010802680631d1c00340218042017c0c440218042502c08c402189f2008488d80c08043007405c915f0fda422c3f5877f098a07e413b9143035606d43ba82410042480499487670e8e00d407e8738803b1a5400e808f0055007628390b10312046408086fd0e5219f425f801d106a1384a688069075210140e9401d8a0e04648588189097e19f400380f309c2187c08090d106760d240d54007a28a4c1c02980370062073400e8007013e048c8af87eb0efe131402181db03b21bf40e7804503060cf43ba8583076616842f081df006a48042fd923b01fa1c9c3b691490a39010e0188043260e0732021c09f0062014c091801d000e06d40e791430085014e34a816101aa00c400e80438522068a018c295003b014c01880f706ae027c00e86fb0cba019409784050e5202c4034808501f6010c03880ab029204fc02b407187261a4400b83a680af030c072900480a700c407b8357013e007437d865d00ca04bc20280c303f61ca405e8053091604ec0588069010a03ec44490050fde038c8324031813e007437d865d00ca04bc20280c303f61ca405880690eb6021407d8043015605240c288890fde1fdc3e5803100ae02f2018c0c3027a11e4018838123ba037a032c09f260e025403280930122030c013914301d6538c07d8161069e02f400c807300010196983801b00e2019405e8161006e050a032c0c300e6027c28287f10e5e1fac3eb87ef0e82122c19b9307012a024c04880c3006e050c0ce94a305fa455c0b481dd027204dc08e80ef014600d40e881c9097a063c0938098806f450c0134005800a000a003c007003b006c0384007981e)) (q (ReplayFast.packedGroup 2 0x1ac80640058006012c00090d7000e00ac87b801b001e001444b81330b1e0cac0234005800214e417090c504620d94032815680070004034801b006e000c00f807a8007065401040018002008c00087630072000c14680190626207c0034003800204b41d290a30ec600e43948343000e0d3c1a88019051a) (ReplayFast.packedGroup 1 0xc00c8003074a0004394800700f201fc0b780d703c5000e000800318aa006c09a400380060004034802b000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28771 : (runProg 6 (evenMask 217) (s28771,get4 s28771 0) p28771).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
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
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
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
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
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
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 17] [30] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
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
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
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
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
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
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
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
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6681 := (m.poolC false [43, 53] [30] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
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
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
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
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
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
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h20 h24 h80 h86 h88 h90 h96 h100 h102 h106 h108 h116
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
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
  have u22 := (R u86 Z1076 86)
  have u32 := (R u96 Z1606 96)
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
  have good : Claims4 f s28771 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3811,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5000,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2028,Z6464,Z2028,Z2028⟩,⟨(R u49 Z2932 49),(R Z7113 u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z188 u84 84),Z4072,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1171,Z5499,Z1171,Z1171⟩,⟨(R Z2240 u108 108),Z6711,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3140 63),Z7232,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u1 Z421 1),Z4508,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1397,Z5886,Z1397,Z1397⟩,⟨Z2477,Z6822,Z2477,Z2477⟩,⟨(R u127 Z3292 127),(R Z7361 u98 98),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z618,(R Z4818 u90 90),Z618,Z618⟩,⟨Z1765,Z6148,Z1765,Z1765⟩,⟨(R u49 Z2706 49),Z6975,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3591,(R Z7646 u98 98),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3860,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z961,Z5056,Z961,Z961⟩,⟨(R u100 Z2063 100),(R Z6543 u98 98),(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨Z2980,(R Z7136 u98 98),Z2980,Z2980⟩⟩,⟨⟨(R u65 Z239 65),Z4168,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1260,(R Z5562 u90 90),Z1260,Z1260⟩,⟨Z2319,Z6737,Z2319,Z2319⟩,⟨Z3195,(R Z7256 u98 98),Z3195,Z3195⟩⟩,⟨⟨Z471,Z4694,Z471,Z471⟩,⟨Z1471,(R Z5992 u98 98),Z1471,Z1471⟩,⟨(R u113 Z2526 113),(R Z6840 u98 98),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3327,(R Z7446 u98 98),Z3327,Z3327⟩⟩,⟨⟨Z679,Z4847,Z679,Z679⟩,⟨(R u100 Z1851 100),Z6199,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2764,Z7021,Z2764,Z2764⟩,⟨Z3647,(R Z7688 u98 98),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3885,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u20 Z994 20) u52 52),Z5134,(R (R u20 Z994 20) u52 52),(R (R u20 Z994 20) u52 52)⟩,⟨(R u106 Z2110 106),(R Z6584 u108 108),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u63 Z3031 63),Z7168,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z300,Z4358,Z300,Z300⟩,⟨Z1298,(R Z5586 u90 90),Z1298,Z1298⟩,⟨Z2352,Z6760,Z2352,Z2352⟩,⟨Z3225,(R Z7278 u108 108),Z3225,Z3225⟩⟩,⟨⟨(R u79 Z539 79),(R Z4737 u90 90),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R (R Z1526 u22 22) u32 32),Z6036,(R (R Z1526 u22 22) u32 32),(R (R Z1526 u22 22) u32 32)⟩,⟨(R u49 Z2547 49),Z6890,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3434,(R Z7578 u98 98),Z3434,Z3434⟩⟩,⟨⟨Z714,Z4900,Z714,Z714⟩,⟨Z1911,(R Z6256 u98 98),Z1911,Z1911⟩,⟨(R u63 Z2814 63),Z7051,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3697,(R Z7723 u108 108),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4020,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u86 Z1112 86),(R Z5428 u90 90),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R (R u106 (R Z2188 u98 98) 106) u108 108),Z6639,(R (R u106 (R Z2188 u98 98) 106) u108 108),(R (R u106 (R Z2188 u98 98) 106) u108 108)⟩,⟨Z3087,(R Z7197 u108 108),Z3087,Z3087⟩⟩,⟨⟨(R u24 Z359 24),(R Z4420 u90 90),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1363,Z5824,Z1363,Z1363⟩,⟨(R u106 (R u102 Z2392 102) 106),Z6786,(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨(R u127 Z3251 127),Z7330,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z583,Z4764,Z583,Z583⟩,⟨(R u96 (R (R Z1655 u80 80) u95 95) 96),Z6095,(R u96 (R (R Z1655 u80 80) u95 95) 96),(R u96 (R (R Z1655 u80 80) u95 95) 96)⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6917,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3510,Z7616,Z3510,Z3510⟩⟩,⟨⟨(R u15 Z741 15),Z4962,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u102 (R Z1973 u98 98) 102),Z6347,(R u102 (R Z1973 u98 98) 102),(R u102 (R Z1973 u98 98) 102)⟩,⟨(R u24 Z2863 24),Z7080,(R u24 Z2863 24),(R u24 Z2863 24)⟩,⟨Z3742,(R Z7758 u98 98),Z3742,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3817,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z5033,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2039,Z6480,Z2039,Z2039⟩,⟨(R u113 Z2947 113),Z7119,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4100,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1179 u88 88) u95 95),Z5505,(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2252,Z6718,Z2252,Z2252⟩,⟨(R u127 Z3154 127),Z7237,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4636,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1404,Z5955,Z1404,Z1404⟩,⟨(R (R Z2503 u80 80) u108 108),Z6827,(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨(R u127 (R u96 Z3297 96) 127),Z7382,(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4823 u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1786 u36 36),Z6163,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2719 49),Z6983,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3601,(R Z7655 u108 108),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3866,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z966 u84 84),Z5096,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u102 (R u100 Z2069 100) 102),(R (R Z6552 u98 98) u108 108),(R u102 (R u100 Z2069 100) 102),(R u102 (R u100 Z2069 100) 102)⟩,⟨(R Z2991 u42 42),Z7146,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4180,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R Z1283 u90 90),(R Z5573 u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2330,Z6746,Z2330,Z2330⟩,⟨Z3200,(R Z7260 u108 108),Z3200,Z3200⟩⟩,⟨⟨(R u106 Z489 106),Z4704,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1482,Z6003,Z1482,Z1482⟩,⟨(R u113 Z2530 113),Z6855,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3375,Z7478,Z3375,Z3375⟩⟩,⟨⟨Z689,Z4881,Z689,Z689⟩,⟨Z1871,Z6207,Z1871,Z1871⟩,⟨(R (R Z2778 u22 22) u38 38),Z7036,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3665,(R Z7695 u98 98),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3978,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1046 u22 22),Z5179,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u106 Z2116 106),Z6599,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3045 127),(R Z7178 u98 98),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4372 u90 90),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1302,Z5640,Z1302,Z1302⟩,⟨(R (R Z2370 u38 38) u42 42),Z6767,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3229,(R Z7285 u108 108),Z3229,Z3229⟩⟩,⟨⟨(R u79 Z550 79),Z4745,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u86 Z1534 86),Z6052,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2551 49),Z6895,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3454,(R Z7588 u98 98),Z3454,Z3454⟩⟩,⟨⟨(R Z718 u80 80),Z4906,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u102 Z1952 102),(R Z6276 u108 108),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u63 Z2826 63),Z7056,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3718,Z7732,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4034,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u86 Z1122 86),Z5440,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2193,(R Z6656 u108 108),Z2193,Z2193⟩,⟨(R Z3096 u52 52),(R Z7217 u98 98),(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨Z366,Z4452,Z366,Z366⟩,⟨Z1370,Z5834,Z1370,Z1370⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6807,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3257 127),Z7336,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z589,(R Z4799 u90 90),Z589,Z589⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6108,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2633 113),Z6923,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3525,Z7622,Z3525,Z3525⟩⟩,⟨⟨(R u79 Z751 79),(R Z4966 u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1978,(R Z6412 u98 98),Z1978,Z1978⟩,⟨(R u116 Z2886 116),(R Z7097 u98 98),(R u116 Z2886 116),(R u116 Z2886 116)⟩,⟨Z3756,(R Z7764 u98 98),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3842,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z879 20),Z5047,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R (R Z2052 u36 36) u38 38),Z6497,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u113 Z2956 113),Z7124,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4112,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 (R u20 Z1189 20) 24),(R Z5517 u90 90),(R u24 (R u20 Z1189 20) 24),(R u24 (R u20 Z1189 20) 24)⟩,⟨(R (R Z2266 u36 36) u42 42),Z6724,(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨(R u127 Z3165 127),Z7247,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4648,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u20 Z1414 20),Z5963,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u49 Z2510 49),Z6831,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3317,Z7397,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z656 79),Z4834,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1791,Z6172,Z1791,Z1791⟩,⟨(R u113 Z2733 113),Z6991,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3633,(R Z7668 u108 108),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3875,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u20 Z972 20),(R Z5109 u90 90),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R u100 Z2074 100),(R Z6564 u98 98),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u106 Z3003 106),Z7156,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u102 Z282 102),(R Z4316 u90 90),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1290,(R Z5577 u90 90),Z1290,Z1290⟩,⟨Z2341,Z6752,Z2341,Z2341⟩,⟨Z3208,(R Z7267 u108 108),Z3208,Z3208⟩⟩,⟨⟨(R u106 Z503 106),Z4716,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R Z1496 u95 95),Z6015,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u113 Z2534 113),Z6868,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3403,(R Z7568 u98 98),Z3403,Z3403⟩⟩,⟨⟨Z693,Z4891,Z693,Z693⟩,⟨(R Z1894 u38 38),Z6219,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u102 (R u86 Z2789 86) 102),Z7042,(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩,⟨Z3683,Z7704,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3994 u90 90),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u86 Z1053 86),Z5187,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u106 Z2168 106),(R Z6612 u108 108),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u127 Z3056 127),Z7184,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4404 u90 90),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1306,Z5683,Z1306,Z1306⟩,⟨(R u106 Z2380 106),(R Z6774 u108 108),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u63 Z3237 63),(R Z7297 u98 98),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4749,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u96 (R u86 Z1541 86) 96),Z6071,(R u96 (R u86 Z1541 86) 96),(R u96 (R u86 Z1541 86) 96)⟩,⟨(R u113 Z2572 113),Z6904,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3462,(R Z7596 u98 98),Z3462,Z3462⟩⟩,⟨⟨(R Z723 u80 80),Z4918,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨(R u102 Z1959 102),Z6300,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u127 Z2841 127),Z7061,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3726,(R (R Z7736 u98 98) u108 108),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z4042,(R u20 Z155 20),(R u20 Z155 20)⟩,⟨(R (R u86 Z1126 86) u88 88),Z5451,(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2204,Z6672,Z2204,Z2204⟩,⟨(R u116 Z3108 116),Z7221,(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨Z380,Z4464,Z380,Z380⟩,⟨Z1381,Z5857,Z1381,Z1381⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6811,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3264,Z7346,Z3264,Z3264⟩⟩,⟨⟨Z594,Z4807,Z594,Z594⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6125,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u116 (R u100 Z2681 100) 116),Z6930,(R u116 (R u100 Z2681 100) 116),(R u116 (R u100 Z2681 100) 116)⟩,⟨Z3561,Z7628,Z3561,Z3561⟩⟩,⟨⟨(R u15 Z759 15),(R Z4975 u90 90),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2001,Z6424,Z2001,Z2001⟩,⟨(R Z2909 u88 88),(R Z7102 u108 108),(R Z2909 u88 88),(R Z2909 u88 88)⟩,⟨Z3761,Z7807,Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3854,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z922 20),Z5052,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u102 Z2059 102),(R Z6535 u98 98),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z2966,(R Z7130 u98 98),Z2966,Z2966⟩⟩,⟨⟨(R u65 Z232 65),(R Z4136 u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1235,(R Z5529 u90 90),Z1235,Z1235⟩,⟨Z2312,Z6732,Z2312,Z2312⟩,⟨Z3182,(R Z7251 u98 98),Z3182,Z3182⟩⟩,⟨⟨(R u65 Z452 65),Z4682,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u96 Z1439 96),Z5981,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u49 Z2518 49),Z6835,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3322,(R Z7424 u98 98),Z3322,Z3322⟩⟩,⟨⟨(R u79 Z660 79),Z4841,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u100 Z1799 100),Z6188,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2744 113),(R Z6999 u98 98),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3641,(R Z7678 u108 108),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3880,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z978 20),(R Z5113 u90 90),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R Z2104 u42 42),Z6572,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3018,Z7162,Z3018,Z3018⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z4348,(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨Z1294,(R Z5582 u90 90),Z1294,Z1294⟩,⟨Z2345,Z6756,Z2345,Z2345⟩,⟨Z3216,(R Z7273 u108 108),Z3216,Z3216⟩⟩,⟨⟨(R u15 Z517 15),Z4728,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1506,Z6027,Z1506,Z1506⟩,⟨(R u113 Z2539 113),Z6884,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3418,Z7572,Z3418,Z3418⟩⟩,⟨⟨Z702,Z4895,Z702,Z702⟩,⟨(R u102 Z1900 102),Z6231,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u102 (R u86 Z2795 86) 102),Z7046,(R u102 (R u86 Z2795 86) 102),(R u102 (R u86 Z2795 86) 102)⟩,⟨Z3690,Z7717,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4000,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u86 Z1108 86),(R Z5419 u90 90),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R (R u106 (R Z2183 u98 98) 106) u108 108),Z6628,(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108)⟩,⟨(R u127 Z3063 127),Z7193,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4411 u90 90),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1311,Z5702,Z1311,Z1311⟩,⟨(R u106 Z2386 106),Z6780,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u63 Z3247 63),Z7320,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z569,Z4755,Z569,Z569⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6083 u108 108),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2606 49),Z6910,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3488,(R Z7607 u108 108),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z731 15),Z4953,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u102 Z1966 102),Z6323,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u127 Z2850 127),Z7071,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3735,(R (R Z7749 u98 98) u108 108),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4052,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R u24 Z1130 24),Z5495,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2214,(R Z6688 u108 108),Z2214,Z2214⟩,⟨Z3124,Z7226,Z3124,Z3124⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4496,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R Z1392 u95 95),Z5863,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2454,Z6818,Z2454,Z2454⟩,⟨(R u63 Z3269 63),(R Z7354 u98 98),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4811,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R Z6132 u98 98),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u116 (R Z2695 u84 84) 116),Z6964,(R u116 (R Z2695 u84 84) 116),(R u116 (R Z2695 u84 84) 116)⟩,⟨Z3575,Z7642,Z3575,Z3575⟩⟩,⟨⟨(R u15 Z765 15),Z4987,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2015,Z6444,Z2015,Z2015⟩,⟨(R u49 Z2926 49),(R Z7108 u98 98),(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3765,(R Z7844 u108 108),Z3765,Z3765⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3813,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5001,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2029,Z6472,Z2029,Z2029⟩,⟨(R u113 Z2940 113),Z7116,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z194,Z4076,Z194,Z194⟩,⟨Z1174,Z5500,Z1174,Z1174⟩,⟨Z2241,Z6712,Z2241,Z2241⟩,⟨(R u127 Z3151 127),(R Z7233 u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u1 Z424 1),Z4512,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1398,Z5890,Z1398,Z1398⟩,⟨Z2478,Z6823,Z2478,Z2478⟩,⟨(R u127 Z3293 127),Z7368,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4820 u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1782,(R Z6152 u108 108),Z1782,Z1782⟩,⟨(R u49 Z2707 49),Z6976,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3593,(R (R Z7647 u98 98) u108 108),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3861,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z963,(R Z5088 u90 90),Z963,Z963⟩,⟨Z2066,(R Z6544 u98 98),Z2066,Z2066⟩,⟨(R Z2986 u42 42),Z7137,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z247,Z4172,Z247,Z247⟩,⟨Z1261,(R Z5563 u90 90),Z1261,Z1261⟩,⟨Z2326,(R Z6738 u98 98),Z2326,Z2326⟩,⟨Z3196,Z7257,Z3196,Z3196⟩⟩,⟨⟨(R Z481 u42 42),Z4696,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1478,Z5995,Z1478,Z1478⟩,⟨(R u113 Z2527 113),(R Z6841 u98 98),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3352,(R (R Z7448 u98 98) u108 108),Z3352,Z3352⟩⟩,⟨⟨Z682,Z4848,Z682,Z682⟩,⟨(R u116 (R u100 Z1854 100) 116),Z6200,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R Z2774 u38 38),Z7026,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3651,(R Z7690 u98 98),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3886,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1023,Z5135,Z1023,Z1023⟩,⟨(R u106 Z2112 106),Z6588,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u63 Z3036 63),Z7172,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z308 15),Z4362,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1299,Z5595,Z1299,Z1299⟩,⟨Z2358,Z6762,Z2358,Z2358⟩,⟨Z3226,Z7281,Z3226,Z3226⟩⟩,⟨⟨(R u79 Z543 79),Z4738,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u96 (R u86 Z1528 86) 96),Z6039,(R u96 (R u86 Z1528 86) 96),(R u96 (R u86 Z1528 86) 96)⟩,⟨(R u49 Z2548 49),(R Z6891 u98 98),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3437,(R Z7583 u108 108),Z3437,Z3437⟩⟩,⟨⟨Z715,Z4901,Z715,Z715⟩,⟨Z1912,Z6260,Z1912,Z1912⟩,⟨(R u63 Z2815 63),Z7052,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3701,(R Z7725 u108 108),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4026,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u86 Z1119 86),(R Z5429 u90 90),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2189,Z6640,Z2189,Z2189⟩,⟨(R Z3093 u52 52),Z7200,(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨Z360,Z4424,Z360,Z360⟩,⟨Z1364,Z5826,Z1364,Z1364⟩,⟨(R u106 Z2393 106),Z6791,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3253 127),Z7331,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z585,Z4765,Z585,Z585⟩,⟨(R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96),Z6099,(R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96),(R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96)⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6920,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3514,Z7617,Z3514,Z3514⟩⟩,⟨⟨(R u79 Z747 79),Z4963,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 (R Z1975 u98 98) 102),Z6348,(R u102 (R Z1975 u98 98) 102),(R u102 (R Z1975 u98 98) 102)⟩,⟨(R u24 Z2875 24),Z7081,(R u24 Z2875 24),(R u24 Z2875 24)⟩,⟨Z3745,(R (R Z7759 u98 98) u108 108),Z3745,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3823,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5034,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2040,Z6487,Z2040,Z2040⟩,⟨(R u113 Z2952 113),Z7120,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z201 1),Z4104,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1180 u88 88) u95 95),Z5506,(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2261,Z6719,Z2261,Z2261⟩,⟨(R u127 Z3162 127),(R Z7238 u98 98),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4638,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u20 Z1408 20),Z5959,(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R Z2504 u80 80),Z6828,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨(R u127 Z3298 127),Z7386,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4824 u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1787 u36 36),Z6164,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2727 113),Z6985,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3613,Z7659,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z35,Z3868,Z35,Z35⟩,⟨(R Z967 u84 84),Z5099,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u102 Z2071 102),(R Z6555 u98 98),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z2992,(R Z7147 u108 108),Z2992,Z2992⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4184,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R Z1285 u90 90),(R Z5574 u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2331,Z6747,Z2331,Z2331⟩,⟨Z3201,Z7263,Z3201,Z3201⟩⟩,⟨⟨(R u106 Z492 106),Z4708,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1483,Z6007,Z1483,Z1483⟩,⟨(R u113 Z2531 113),Z6861,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3378,(R Z7482 u108 108),Z3378,Z3378⟩⟩,⟨⟨Z690,Z4882,Z690,Z690⟩,⟨Z1886,Z6208,Z1886,Z1886⟩,⟨(R (R Z2779 u22 22) u38 38),Z7037,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3666,(R Z7696 u98 98),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3980,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1048 u22 22),Z5180,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u106 Z2119 106),Z6600,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u127 Z3049 127),Z7180,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4376 u90 90),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1303,Z5647,Z1303,Z1303⟩,⟨(R u106 Z2375 106),Z6768,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u63 Z3232 63),(R Z7286 u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4746,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u86 Z1535 86),(R Z6063 u98 98),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u116 (R u113 Z2568 113) 116),Z6899,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨Z3456,(R Z7590 u98 98),Z3456,Z3456⟩⟩,⟨⟨(R Z719 u80 80),Z4915,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u102 Z1953 102),Z6280,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u127 Z2834 127),Z7057,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3719,(R Z7733 u98 98),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4036,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R u86 Z1123 86) u88 88),Z5441,(R (R u86 Z1123 86) u88 88),(R (R u86 Z1123 86) u88 88)⟩,⟨Z2197,Z6667,Z2197,Z2197⟩,⟨(R Z3097 u52 52),Z7218,(R Z3097 u52 52),(R Z3097 u52 52)⟩⟩,⟨⟨(R u24 Z369 24),Z4456,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1371,Z5835,Z1371,Z1371⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6808 u98 98),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3258 127),(R Z7338 u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z590,Z4800,Z590,Z590⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6120,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2635 113),Z6924,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3551,(R Z7623 u108 108),Z3551,Z3551⟩⟩,⟨⟨(R u79 Z753 79),(R Z4971 u90 90),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1984,Z6416,Z1984,Z1984⟩,⟨(R u116 Z2891 116),Z7098,(R u116 Z2891 116),(R u116 Z2891 116)⟩,⟨Z3758,(R Z7768 u98 98),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3843,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z889 u22 22),Z5048,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R (R Z2053 u36 36) u38 38),Z6507,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u113 Z2958 113),Z7126,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z225 65),Z4116,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u24 Z1192 24),(R Z5518 u90 90),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R (R Z2268 u36 36) u42 42),Z6729,(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨(R u127 Z3166 127),(R Z7248 u98 98),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4676,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1426 96),Z5964,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u49 Z2511 49),Z6832,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3318,Z7411,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z657 79),Z4835,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u100 Z1796 100),Z6176,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2738 113),(R Z6992 u98 98),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3635,Z7671,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3876,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z973 20),(R Z5110 u90 90),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u100 Z2075 100),(R Z6567 u98 98),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u106 Z3005 106),Z7157,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z4318,(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨Z1291,(R Z5578 u90 90),Z1291,Z1291⟩,⟨Z2342,Z6753,Z2342,Z2342⟩,⟨Z3209,Z7270,Z3209,Z3209⟩⟩,⟨⟨(R Z506 u90 90),Z4720,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R Z1497 u95 95),Z6016,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u113 Z2535 113),(R Z6876 u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3412,Z7569,Z3412,Z3412⟩⟩,⟨⟨Z694,Z4892,Z694,Z694⟩,⟨(R Z1896 u38 38),Z6220,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2790,(R Z7043 u98 98),Z2790,Z2790⟩,⟨Z3684,Z7706,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3995 u90 90),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u86 Z1057 86),Z5189,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u106 Z2169 106),Z6615,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u127 Z3057 127),Z7186,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4408 u90 90),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1307,Z5684,Z1307,Z1307⟩,⟨(R u106 Z2381 106),Z6775,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u63 Z3238 63),Z7299,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z562,Z4750,Z562,Z562⟩,⟨(R u96 Z1542 96),Z6075,(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R u113 Z2574 113),Z6905,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3463,Z7601,Z3463,Z3463⟩⟩,⟨⟨(R u15 Z726 15),Z4919,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u102 Z1960 102),(R Z6311 u98 98),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u127 Z2846 127),Z7066,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3729,(R Z7740 u98 98),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4044,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u86 Z1127 86),Z5452,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2205,(R Z6681 u108 108),Z2205,Z2205⟩,⟨(R u116 Z3112 116),(R Z7222 u108 108),(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4468,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R Z1388 u95 95),Z5859,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6813 u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3265 63),Z7351,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z599,Z4808,Z599,Z599⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6127,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u116 (R u100 Z2685 100) 116),Z6931,(R u116 (R u100 Z2685 100) 116),(R u116 (R u100 Z2685 100) 116)⟩,⟨Z3566,Z7632,Z3566,Z3566⟩⟩,⟨⟨(R u15 Z760 15),(R Z4976 u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2002,Z6428,Z2002,Z2002⟩,⟨Z2912,Z7105,Z2912,Z2912⟩,⟨Z3762,(R Z7811 u108 108),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3855,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z926 20),Z5053,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u102 Z2060 102),(R Z6536 u98 98),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨Z2969,(R Z7131 u98 98),Z2969,Z2969⟩⟩,⟨⟨(R u65 Z233 65),Z4140,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1236,(R Z5530 u90 90),Z1236,Z1236⟩,⟨Z2313,Z6733,Z2313,Z2313⟩,⟨Z3184,(R (R Z7252 u98 98) u108 108),Z3184,Z3184⟩⟩,⟨⟨Z455,Z4684,Z455,Z455⟩,⟨(R (R Z1444 u84 84) u90 90),Z5984,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u49 Z2520 49),Z6837,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3324,Z7425,Z3324,Z3324⟩⟩,⟨⟨Z669,Z4843,Z669,Z669⟩,⟨(R u100 Z1800 100),Z6192,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2745 113),Z7008,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3642,(R Z7680 u108 108),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3881,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 (R u20 Z981 20) 24),(R Z5114 u90 90),(R u24 (R u20 Z981 20) 24),(R u24 (R u20 Z981 20) 24)⟩,⟨(R Z2105 u42 42),Z6575,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3023 63),(R Z7163 u108 108),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u102 Z291 102),Z4350,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1295,(R Z5583 u90 90),Z1295,Z1295⟩,⟨Z2347,Z6757,Z2347,Z2347⟩,⟨Z3221,Z7274,Z3221,Z3221⟩⟩,⟨⟨(R u15 Z518 15),Z4732,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1507,Z6028,Z1507,Z1507⟩,⟨(R u113 Z2540 113),Z6885,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3420,(R Z7573 u108 108),Z3420,Z3420⟩⟩,⟨⟨Z703,Z4897,Z703,Z703⟩,⟨(R u102 Z1901 102),Z6232,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u102 (R u86 Z2798 86) 102),Z7047,(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩,⟨Z3691,(R Z7718 u108 108),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4002,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u86 Z1109 86),(R Z5423 u90 90),(R u86 Z1109 86),(R u86 Z1109 86)⟩,⟨(R (R u106 (R Z2184 u98 98) 106) u108 108),Z6631,(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R u106 (R Z2184 u98 98) 106) u108 108)⟩,⟨Z3068,Z7194,Z3068,Z3068⟩⟩,⟨⟨Z349,(R Z4412 u90 90),Z349,Z349⟩,⟨Z1313,Z5704,Z1313,Z1313⟩,⟨(R u102 Z2389 102),Z6781,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3248 127),(R Z7322 u98 98),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z574,Z4756,Z574,Z574⟩,⟨(R u96 Z1645 96),(R Z6084 u108 108),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u49 Z2608 49),Z6911,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3493,Z7608,Z3493,Z3493⟩⟩,⟨⟨(R u15 Z734 15),Z4954,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u102 Z1970 102),Z6328,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u127 Z2852 127),Z7073,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3737,(R Z7752 u98 98),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4062,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u24 Z1133 24),Z5496,(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨(R Z2236 u108 108),Z6695,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3125 63),Z7227,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z406,Z4500,Z406,Z406⟩,⟨(R Z1393 u95 95),Z5867,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2465,(R Z6819 u98 98),Z2465,Z2465⟩,⟨(R u63 Z3270 63),(R Z7355 u98 98),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4812,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R (R Z1735 u36 36) u38 38),Z6135,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2700,Z6969,Z2700,Z2700⟩,⟨Z3578,(R Z7643 u98 98),Z3578,Z3578⟩⟩,⟨⟨(R u15 Z767 15),Z4988,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2024,Z6448,Z2024,Z2024⟩,⟨(R u49 Z2927 49),Z7109,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3773,(R Z7848 u108 108),Z3773,Z3773⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3814,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z5030,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2030,(R Z6473 u108 108),Z2030,Z2030⟩,⟨(R u113 Z2943 113),Z7117,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4092,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1176 u88 88) u95 95),Z5503,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2248,Z6713,Z2248,Z2248⟩,⟨(R u127 Z3152 127),Z7234,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4628,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u20 Z1402 20),Z5902,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2479,(R Z6824 u108 108),Z2479,Z2479⟩,⟨(R u127 (R u96 Z3294 96) 127),Z7376,(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4821 u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1783,Z6155,Z1783,Z1783⟩,⟨(R u49 Z2712 49),(R Z6977 u108 108),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3595,(R Z7651 u98 98),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3863,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z964 u84 84),Z5089,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u102 (R u100 Z2067 100) 102),(R Z6545 u98 98),(R u102 (R u100 Z2067 100) 102),(R u102 (R u100 Z2067 100) 102)⟩,⟨(R Z2989 u42 42),Z7143,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4176,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1277,(R Z5564 u90 90),Z1277,Z1277⟩,⟨Z2327,Z6739,Z2327,Z2327⟩,⟨Z3197,Z7258,Z3197,Z3197⟩⟩,⟨⟨(R Z483 u42 42),Z4698,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1479,Z5996,Z1479,Z1479⟩,⟨(R u113 Z2528 113),(R Z6846 u98 98),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3359,(R Z7451 u98 98),Z3359,Z3359⟩⟩,⟨⟨Z686,Z4877,Z686,Z686⟩,⟨(R u116 (R u100 Z1863 100) 116),Z6204,(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z7029 u108 108),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3661,(R Z7691 u98 98),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3974,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1038,Z5168,Z1038,Z1038⟩,⟨(R u106 Z2113 106),Z6595,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u63 Z3037 63),Z7175,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z309 15),Z4364,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1300,Z5628,Z1300,Z1300⟩,⟨Z2364,Z6763,Z2364,Z2364⟩,⟨Z3227,Z7282,Z3227,Z3227⟩⟩,⟨⟨(R u79 Z544 79),Z4739,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u96 Z1529 96),Z6040,(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u49 Z2549 49),Z6892,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3451,Z7586,Z3451,Z3451⟩⟩,⟨⟨Z716,Z4902,Z716,Z716⟩,⟨Z1917,Z6264,Z1917,Z1917⟩,⟨(R u63 Z2823 63),Z7053,(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3703,(R Z7726 u108 108),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4028,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u86 Z1120 86),(R Z5430 u90 90),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨Z2191,Z6647,Z2191,Z2191⟩,⟨Z3094,Z7215,Z3094,Z3094⟩⟩,⟨⟨(R u24 Z363 24),Z4440,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1366,Z5828,Z1366,Z1366⟩,⟨(R u102 Z2394 102),Z6792,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3254 127),(R Z7333 u98 98),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z586,Z4766,Z586,Z586⟩,⟨(R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96),Z6100,(R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96),(R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96)⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6921,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3517,(R Z7618 u108 108),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z748 79),Z4964,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 (R Z1976 u98 98) 102),Z6408,(R u102 (R Z1976 u98 98) 102),(R u102 (R Z1976 u98 98) 102)⟩,⟨(R u24 Z2879 24),Z7095,(R u24 Z2879 24),(R u24 Z2879 24)⟩,⟨Z3746,(R (R Z7761 u98 98) u108 108),Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3829,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z864,Z5043,Z864,Z864⟩,⟨Z2050,Z6492,Z2050,Z2050⟩,⟨(R u113 Z2953 113),Z7121,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z206 1),Z4108,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1181 u95 95),Z5507,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R (R Z2263 u36 36) u42 42),Z6720,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨(R u127 Z3163 127),Z7241,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4640,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u20 Z1409 20),Z5960,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R (R Z2505 u80 80) u108 108),(R Z6829 u98 98),(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,⟨(R u127 (R u96 Z3299 96) 127),(R Z7390 u108 108),(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4825 u90 90),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1788 u36 36),Z6168,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2731 113),Z6986,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3620,Z7661,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3873,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z969,Z5100,Z969,Z969⟩,⟨(R u102 Z2072 102),(R Z6556 u98 98),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u106 Z2994 106),Z7150,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u86 Z276 86),Z4188,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R Z1286 u90 90),(R Z5575 u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2338,Z6748,Z2338,Z2338⟩,⟨Z3202,Z7264,Z3202,Z3202⟩⟩,⟨⟨(R u106 Z498 106),Z4710,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R Z1494 u95 95),Z6008,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u113 Z2532 113),Z6862,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3380,Z7488,Z3380,Z3380⟩⟩,⟨⟨Z691,Z4889,Z691,Z691⟩,⟨(R Z1892 u38 38),Z6212,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2781,Z7040,Z2781,Z2781⟩,⟨Z3668,Z7697,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3990,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R u86 Z1051 86),Z5183,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2125,Z6603,Z2125,Z2125⟩,⟨(R u127 Z3050 127),Z7181,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4392 u90 90),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1304,Z5650,Z1304,Z1304⟩,⟨(R u102 Z2376 102),(R Z6769 u98 98),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u63 Z3233 63),Z7289,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4747,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1536,(R Z6064 u98 98),Z1536,Z1536⟩,⟨(R u116 (R u113 Z2569 113) 116),Z6900,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3458,(R Z7591 u98 98),Z3458,Z3458⟩⟩,⟨⟨(R Z720 u80 80),Z4916,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u102 Z1954 102),Z6288,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u127 Z2837 127),(R Z7058 u98 98),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3722,(R Z7734 u98 98),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4038,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R u86 Z1124 86) u88 88),Z5442,(R (R u86 Z1124 86) u88 88),(R (R u86 Z1124 86) u88 88)⟩,⟨Z2198,Z6668,Z2198,Z2198⟩,⟨(R u116 Z3099 116),Z7219,(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨(R u24 Z372 24),Z4458,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1375,Z5836,Z1375,Z1375⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6809,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3260 127),Z7341,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z591,Z4801,Z591,Z591⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6121,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2636 113),Z6925,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3553,(R Z7625 u108 108),Z3553,Z3553⟩⟩,⟨⟨(R u79 Z755 79),(R Z4973 u90 90),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1989,Z6420,Z1989,Z1989⟩,⟨(R u116 Z2897 116),Z7100,(R u116 Z2897 116),(R u116 Z2897 116)⟩,⟨Z3759,Z7775,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3847,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z5050,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z2056 u36 36) u38 38),Z6528,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨Z2961,Z7127,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z226 65),Z4120,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 (R u20 Z1201 20) 24),(R Z5519 u90 90),(R u24 (R u20 Z1201 20) 24),(R u24 (R u20 Z1201 20) 24)⟩,⟨Z2295,Z6730,Z2295,Z2295⟩,⟨Z3175,(R Z7249 u98 98),Z3175,Z3175⟩⟩,⟨⟨(R u65 Z449 65),Z4678,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u96 Z1427 96),Z5968,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u49 Z2514 49),Z6833,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3320,Z7421,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z658 79),Z4836,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u100 Z1797 100),Z6184,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2739 113),(R Z6994 u98 98),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3637,Z7672,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3878,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 (R u20 Z975 20) 24),(R Z5111 u90 90),(R u24 (R u20 Z975 20) 24),(R u24 (R u20 Z975 20) 24)⟩,⟨Z2083,(R Z6568 u98 98),Z2083,Z2083⟩,⟨(R u106 Z3008 106),(R Z7158 u108 108),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u86 Z285 86),Z4322,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1292,(R Z5579 u90 90),Z1292,Z1292⟩,⟨Z2343,(R Z6754 u98 98),Z2343,Z2343⟩,⟨Z3210,Z7271,Z3210,Z3210⟩⟩,⟨⟨Z512,Z4724,Z512,Z512⟩,⟨(R Z1499 u95 95),Z6023,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2537 113),Z6879,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3415,Z7570,Z3415,Z3415⟩⟩,⟨⟨Z695,Z4893,Z695,Z695⟩,⟨Z1897,Z6227,Z1897,Z1897⟩,⟨(R u102 Z2793 102),Z7044,(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3688,(R Z7707 u108 108),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3996 u90 90),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1075,Z5190,Z1075,Z1075⟩,⟨(R u106 Z2172 106),Z6616,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3061 127),Z7187,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4409 u90 90),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1308,Z5695,Z1308,Z1308⟩,⟨(R u102 Z2383 102),Z6777,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3239 63),Z7300,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z565,Z4753,Z565,Z565⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6079,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2576 113),(R Z6907 u98 98),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3465,Z7603,Z3465,Z3465⟩⟩,⟨⟨(R u15 Z727 15),Z4920,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u102 Z1964 102),(R Z6312 u98 98),(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R u127 Z2847 127),Z7067,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3730,(R Z7742 u98 98),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4046,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R u86 Z1128 86) u88 88),Z5453,(R (R u86 Z1128 86) u88 88),(R (R u86 Z1128 86) u88 88)⟩,⟨Z2210,(R Z6683 u108 108),Z2210,Z2210⟩,⟨(R u116 Z3115 116),Z7223,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4484,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R Z1389 u95 95),Z5860,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6816,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3266 63),Z7352,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z605,Z4809,Z605,Z605⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6128,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u116 (R u100 Z2687 100) 116),Z6945,(R u116 (R u100 Z2687 100) 116),(R u116 (R u100 Z2687 100) 116)⟩,⟨Z3572,(R Z7633 u98 98),Z3572,Z3572⟩⟩,⟨⟨(R u15 Z762 15),(R Z4977 u90 90),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2003,(R Z6432 u108 108),Z2003,Z2003⟩,⟨(R u49 Z2920 49),Z7106,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3763,Z7832,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3858,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z937,Z5054,Z937,Z937⟩,⟨(R u100 Z2061 100),(R Z6539 u98 98),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z2976,(R (R Z7132 u98 98) u108 108),Z2976,Z2976⟩⟩,⟨⟨(R u65 Z237 65),Z4144,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1248,(R Z5560 u90 90),Z1248,Z1248⟩,⟨Z2316,Z6735,Z2316,Z2316⟩,⟨Z3188,(R Z7253 u98 98),Z3188,Z3188⟩⟩,⟨⟨Z459,Z4688,Z459,Z459⟩,⟨Z1447,Z5985,Z1447,Z1447⟩,⟨(R u49 Z2524 49),Z6838,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3325,Z7428,Z3325,Z3325⟩⟩,⟨⟨Z671,Z4845,Z671,Z671⟩,⟨Z1817,(R Z6195 u98 98),Z1817,Z1817⟩,⟨Z2750,Z7016,Z2750,Z2750⟩,⟨Z3644,(R Z7681 u108 108),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3882,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 (R u20 Z982 20) 24),Z5123,(R u24 (R u20 Z982 20) 24),(R u24 (R u20 Z982 20) 24)⟩,⟨(R Z2107 u42 42),Z6580,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3024 63),(R Z7165 u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z4354,(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨Z1296,(R Z5584 u90 90),Z1296,Z1296⟩,⟨Z2348,Z6758,Z2348,Z2348⟩,⟨Z3222,Z7276,Z3222,Z3222⟩⟩,⟨⟨(R u15 Z519 15),Z4733,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1510,Z6031,Z1510,Z1510⟩,⟨Z2541,Z6886,Z2541,Z2541⟩,⟨Z3432,Z7574,Z3432,Z3432⟩⟩,⟨⟨Z706,Z4898,Z706,Z706⟩,⟨(R u102 Z1905 102),Z6244,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u102 (R u86 Z2799 86) 102),(R Z7048 u108 108),(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩,⟨Z3694,Z7721,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4004,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u86 Z1110 86),(R Z5425 u90 90),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u108 108),(R Z6635 u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108)⟩,⟨Z3071,Z7195,Z3071,Z3071⟩⟩,⟨⟨Z353,(R Z4414 u90 90),Z353,Z353⟩,⟨Z1314,Z5706,Z1314,Z1314⟩,⟨Z2390,Z6782,Z2390,Z2390⟩,⟨(R u127 Z3249 127),Z7324,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z580,Z4760,Z580,Z580⟩,⟨(R u96 (R (R (R Z1653 u80 80) u88 88) u95 95) 96),Z6087,(R u96 (R (R (R Z1653 u80 80) u88 88) u95 95) 96),(R u96 (R (R (R Z1653 u80 80) u88 88) u95 95) 96)⟩,⟨(R u49 Z2610 49),(R Z6912 u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3495,Z7610,Z3495,Z3495⟩⟩,⟨⟨(R u15 Z735 15),Z4960,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u102 (R Z1971 u98 98) 102),(R Z6332 u108 108),(R u102 (R Z1971 u98 98) 102),(R u102 (R Z1971 u98 98) 102)⟩,⟨Z2855,Z7076,Z2855,Z2855⟩,⟨Z3739,(R Z7753 u98 98),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4064,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1167,Z5497,Z1167,Z1167⟩,⟨(R Z2237 u108 108),Z6696,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3127 63),(R Z7228 u98 98),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4502,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1394,Z5869,Z1394,Z1394⟩,⟨Z2471,Z6820,Z2471,Z2471⟩,⟨(R u63 Z3272 63),(R (R Z7357 u98 98) u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z4813 u90 90),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R (R Z1736 u36 36) u42 42),Z6136,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u49 Z2701 49),Z6970,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3579,(R Z7644 u98 98),Z3579,Z3579⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4998,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2025,(R Z6456 u98 98),Z2025,Z2025⟩,⟨(R u49 Z2929 49),Z7111,(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3816,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z5032,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2038,(R Z6476 u108 108),Z2038,Z2038⟩,⟨(R u113 Z2946 113),(R Z7118 u98 98),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z199 1),Z4098,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R (R Z1177 u88 88) u95 95),Z5504,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2249,Z6714,Z2249,Z2249⟩,⟨(R u127 Z3153 127),Z7236,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z429,Z4634,Z429,Z429⟩,⟨(R u20 Z1403 20),(R Z5914 u98 98),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R (R Z2502 u80 80) u108 108),Z6825,(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,⟨(R u127 Z3296 127),Z7379,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4822 u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1784,Z6156,Z1784,Z1784⟩,⟨(R u49 Z2717 49),Z6981,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3596,Z7652,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3864,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z965 u84 84),Z5090,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u102 (R u100 Z2068 100) 102),(R Z6548 u98 98),(R u102 (R u100 Z2068 100) 102),(R u102 (R u100 Z2068 100) 102)⟩,⟨(R Z2990 u42 42),Z7144,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4178,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R Z1282 u90 90),(R Z5565 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2328,Z6740,Z2328,Z2328⟩,⟨Z3199,Z7259,Z3199,Z3199⟩⟩,⟨⟨(R Z484 u42 42),Z4700,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1480,Z5999,Z1480,Z1480⟩,⟨(R u113 Z2529 113),(R Z6847 u98 98),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3372,Z7460,Z3372,Z3372⟩⟩,⟨⟨Z688,Z4879,Z688,Z688⟩,⟨(R (R u100 (R Z1866 u98 98) 100) u108 108),Z6205,(R (R u100 (R Z1866 u98 98) 100) u108 108),(R (R u100 (R Z1866 u98 98) 100) u108 108)⟩,⟨(R (R Z2777 u22 22) u38 38),Z7032,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3663,(R (R Z7692 u98 98) u108 108),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3976,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1045 u22 22),Z5169,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u106 Z2115 106),Z6596,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3042,Z7176,Z3042,Z3042⟩⟩,⟨⟨(R u15 Z320 15),Z4366,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1301,Z5639,Z1301,Z1301⟩,⟨(R (R Z2369 u38 38) u42 42),Z6766,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3228,(R Z7283 u108 108),Z3228,Z3228⟩⟩,⟨⟨(R u79 Z545 79),Z4743,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u96 Z1530 96),Z6051,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u49 Z2550 49),Z6894,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3452,Z7587,Z3452,Z3452⟩⟩,⟨⟨Z717,Z4903,Z717,Z717⟩,⟨Z1923,Z6272,Z1923,Z1923⟩,⟨(R u63 Z2824 63),Z7055,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3706,Z7728,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4032,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u86 Z1121 86),Z5439,(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2192,Z6651,Z2192,Z2192⟩,⟨(R Z3095 u52 52),Z7216,(R Z3095 u52 52),(R Z3095 u52 52)⟩⟩,⟨⟨(R u24 Z365 24),Z4448,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1369,Z5833,Z1369,Z1369⟩,⟨Z2401,Z6806,Z2401,Z2401⟩,⟨(R u127 Z3255 127),Z7335,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z588,Z4767,Z588,Z588⟩,⟨Z1659,Z6104,Z1659,Z1659⟩,⟨(R u113 Z2632 113),(R Z6922 u98 98),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3524,Z7621,Z3524,Z3524⟩⟩,⟨⟨(R u79 Z750 79),Z4965,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1977,(R Z6411 u98 98),Z1977,Z1977⟩,⟨(R Z2880 u52 52),Z7096,(R Z2880 u52 52),(R Z2880 u52 52)⟩,⟨Z3749,(R (R Z7762 u98 98) u108 108),Z3749,Z3749⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3830,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z878 20),Z5044,(R u20 Z878 20),(R u20 Z878 20)⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z6495 u98 98),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u113 Z2955 113),(R Z7123 u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z213 1),Z4110,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u24 (R u20 Z1188 20) 24),(R Z5515 u90 90),(R u24 (R u20 Z1188 20) 24),(R u24 (R u20 Z1188 20) 24)⟩,⟨(R (R Z2264 u36 36) u42 42),(R Z6721 u98 98),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨(R u127 Z3164 127),(R Z7243 u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4644,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1410,Z5961,Z1410,Z1410⟩,⟨(R u49 Z2509 49),Z6830,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 (R u96 Z3300 96) 127),(R Z7391 u108 108),(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4826,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1789 u36 36),Z6171,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2732 113),Z6990,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3632,(R Z7662 u108 108),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3874,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 (R u20 Z971 20) 24),Z5101,(R u24 (R u20 Z971 20) 24),(R u24 (R u20 Z971 20) 24)⟩,⟨(R u100 Z2073 100),(R Z6563 u98 98),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u106 Z2997 106),Z7151,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u102 Z277 102),(R Z4314 u90 90),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1289,(R Z5576 u90 90),Z1289,Z1289⟩,⟨Z2339,Z6751,Z2339,Z2339⟩,⟨Z3203,Z7266,Z3203,Z3203⟩⟩,⟨⟨(R u106 Z500 106),Z4712,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R Z1495 u95 95),(R Z6012 u108 108),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u113 Z2533 113),Z6867,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3395,Z7567,Z3395,Z3395⟩⟩,⟨⟨Z692,Z4890,Z692,Z692⟩,⟨(R Z1893 u38 38),(R Z6216 u108 108),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u102 Z2782 102),Z7041,(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3682,Z7699,Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z88,(R Z3993 u90 90),Z88,Z88⟩,⟨(R u86 Z1052 86),Z5184,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2135,Z6608,Z2135,Z2135⟩,⟨(R u127 Z3051 127),(R Z7183 u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4400 u90 90),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1305,Z5651,Z1305,Z1305⟩,⟨(R u106 (R u102 Z2379 102) 106),Z6772,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨(R u63 Z3235 63),Z7292,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4748,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u96 (R u86 Z1540 86) 96),Z6067,(R u96 (R u86 Z1540 86) 96),(R u96 (R u86 Z1540 86) 96)⟩,⟨(R u116 (R u113 Z2571 113) 116),Z6901,(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩,⟨Z3460,(R Z7595 u98 98),Z3460,Z3460⟩⟩,⟨⟨(R Z721 u80 80),Z4917,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u102 Z1958 102),Z6292,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u127 Z2840 127),Z7060,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3725,(R Z7735 u98 98),Z3725,Z3725⟩⟩⟩,⟨⟨⟨Z141,Z4040,Z141,Z141⟩,⟨(R (R u86 Z1125 86) u88 88),Z5450,(R (R u86 Z1125 86) u88 88),(R (R u86 Z1125 86) u88 88)⟩,⟨Z2203,Z6669,Z2203,Z2203⟩,⟨(R u116 Z3106 116),Z7220,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z375,Z4460,Z375,Z375⟩,⟨Z1376,Z5853,Z1376,Z1376⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6810,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 (R Z3263 u95 95) 127),Z7342,(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨Z593,Z4805,Z593,Z593⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6124,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u116 (R u100 Z2679 100) 116),(R Z6927 u108 108),(R u116 (R u100 Z2679 100) 116),(R u116 (R u100 Z2679 100) 116)⟩,⟨Z3560,(R Z7626 u108 108),Z3560,Z3560⟩⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u95 95),(R Z4974 u90 90),(R (R (R u79 Z757 79) u80 80) u95 95),(R (R (R u79 Z757 79) u80 80) u95 95)⟩,⟨Z1990,Z6423,Z1990,Z1990⟩,⟨(R u116 Z2902 116),Z7101,(R u116 Z2902 116),(R u116 Z2902 116)⟩,⟨Z3760,Z7786,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3848,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z917,Z5051,Z917,Z917⟩,⟨(R u102 (R u100 Z2057 100) 102),Z6532,(R u102 (R u100 Z2057 100) 102),(R u102 (R u100 Z2057 100) 102)⟩,⟨Z2965,(R Z7128 u98 98),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z227 65),Z4130,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R u24 (R Z1206 u22 22) 24) u32 32),(R Z5526 u90 90),(R (R u24 (R Z1206 u22 22) 24) u32 32),(R (R u24 (R Z1206 u22 22) 24) u32 32)⟩,⟨Z2300,Z6731,Z2300,Z2300⟩,⟨Z3177,(R Z7250 u98 98),Z3177,Z3177⟩⟩,⟨⟨(R u65 Z450 65),Z4680,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1430,Z5980,Z1430,Z1430⟩,⟨(R u49 Z2515 49),(R Z6834 u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3321,Z7422,Z3321,Z3321⟩⟩,⟨⟨(R u79 Z659 79),Z4837,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u100 Z1798 100),Z6185,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2743 113),(R Z6995 u98 98),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3639,(R Z7673 u108 108),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3879,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 (R u20 Z976 20) 24),(R Z5112 u90 90),(R u24 (R u20 Z976 20) 24),(R u24 (R u20 Z976 20) 24)⟩,⟨Z2096,Z6571,Z2096,Z2096⟩,⟨(R Z3013 u90 90),Z7161,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u102 Z288 102),Z4346,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1293,(R Z5581 u90 90),Z1293,Z1293⟩,⟨Z2344,Z6755,Z2344,Z2344⟩,⟨Z3215,Z7272,Z3215,Z3215⟩⟩,⟨⟨(R u15 Z513 15),Z4726,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1500,Z6024,Z1500,Z1500⟩,⟨(R u113 Z2538 113),Z6883,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3417,Z7571,Z3417,Z3417⟩⟩,⟨⟨Z697,Z4894,Z697,Z697⟩,⟨(R u102 Z1899 102),Z6228,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u86 Z2794 86),Z7045,(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3689,Z7712,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3998,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u86 Z1107 86),Z5191,(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R u106 Z2181 106),Z6623,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u127 Z3062 127),(R Z7192 u98 98),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4410 u90 90),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1310,Z5697,Z1310,Z1310⟩,⟨(R u106 (R u102 Z2385 102) 106),Z6778,(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨(R u63 Z3240 63),Z7305,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨Z567,(R Z4754 u90 90),Z567,Z567⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6080,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2594,Z6908,Z2594,Z2594⟩,⟨Z3467,Z7604,Z3467,Z3467⟩⟩,⟨⟨(R u15 Z730 15),(R Z4952 u90 90),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u102 Z1965 102),Z6315,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u127 Z2849 127),Z7070,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3733,(R (R Z7743 u98 98) u108 108),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4048,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1129,Z5482,Z1129,Z1129⟩,⟨Z2212,(R Z6684 u108 108),Z2212,Z2212⟩,⟨(R Z3120 u108 108),Z7225,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4492,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R Z1390 u95 95),Z5861,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6817,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3267 63),(R Z7353 u98 98),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z612 u80 80),Z4810,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R Z6131 u98 98),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u116 (R u100 Z2690 100) 116),Z6959,(R u116 (R u100 Z2690 100) 116),(R u116 (R u100 Z2690 100) 116)⟩,⟨Z3574,(R Z7638 u108 108),Z3574,Z3574⟩⟩,⟨⟨(R u15 Z763 15),(R Z4978 u90 90),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2004,Z6436,Z2004,Z2004⟩,⟨(R u49 Z2921 49),Z7107,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3764,(R Z7836 u108 108),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3859,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z960,Z5055,Z960,Z960⟩,⟨(R u100 Z2062 100),(R Z6540 u98 98),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z2978,(R Z7135 u98 98),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z238 65),Z4160,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1259,(R Z5561 u90 90),Z1259,Z1259⟩,⟨Z2318,Z6736,Z2318,Z2318⟩,⟨Z3194,(R Z7255 u98 98),Z3194,Z3194⟩⟩,⟨⟨Z460,Z4692,Z460,Z460⟩,⟨Z1470,(R Z5991 u98 98),Z1470,Z1470⟩,⟨(R u113 Z2525 113),(R Z6839 u98 98),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3326,(R Z7429 u108 108),Z3326,Z3326⟩⟩,⟨⟨Z676,Z4846,Z676,Z676⟩,⟨(R u116 (R u100 Z1850 100) 116),(R Z6196 u98 98),(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨Z2753,(R Z7017 u108 108),Z2753,Z2753⟩,⟨Z3645,Z7684,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3883,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 (R u20 Z987 20) 24),Z5124,(R u24 (R u20 Z987 20) 24),(R u24 (R u20 Z987 20) 24)⟩,⟨(R Z2108 u42 42),(R Z6583 u108 108),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3025 63),(R Z7166 u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z4356,(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨Z1297,(R Z5585 u90 90),Z1297,Z1297⟩,⟨Z2351,(R Z6759 u108 108),Z2351,Z2351⟩,⟨Z3224,Z7277,Z3224,Z3224⟩⟩,⟨⟨(R u15 Z531 15),Z4736,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1519,Z6035,Z1519,Z1519⟩,⟨(R u49 Z2546 49),Z6889,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3433,Z7577,Z3433,Z3433⟩⟩,⟨⟨Z707,Z4899,Z707,Z707⟩,⟨(R u102 Z1906 102),Z6248,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2806,Z7049,Z2806,Z2806⟩,⟨Z3696,Z7722,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4018,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u86 Z1111 86),(R Z5427 u90 90),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨(R u106 (R Z2187 u98 98) 106),(R Z6636 u108 108),(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨Z3083,Z7196,Z3083,Z3083⟩⟩,⟨⟨(R u24 Z356 24),(R Z4416 u90 90),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1341,Z5823,Z1341,Z1341⟩,⟨(R u106 (R u102 Z2391 102) 106),Z6785,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨(R u127 Z3250 127),(R Z7327 u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z581,Z4762,Z581,Z581⟩,⟨(R u96 (R (R Z1654 u88 88) u95 95) 96),Z6088,(R u96 (R (R Z1654 u88 88) u95 95) 96),(R u96 (R (R Z1654 u88 88) u95 95) 96)⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6916,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3496,Z7611,Z3496,Z3496⟩⟩,⟨⟨(R u15 Z737 15),Z4961,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u102 (R Z1972 u98 98) 102),Z6336,(R u102 (R Z1972 u98 98) 102),(R u102 (R Z1972 u98 98) 102)⟩,⟨Z2859,(R Z7077 u108 108),Z2859,Z2859⟩,⟨Z3741,(R (R Z7754 u98 98) u108 108),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),(R Z4068 u90 90),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1168,Z5498,Z1168,Z1168⟩,⟨(R Z2238 u108 108),Z6700,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3128 63),Z7231,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4504,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u20 Z1396 20),Z5870,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2475,Z6821,Z2475,Z2475⟩,⟨(R u127 Z3291 127),(R Z7360 u98 98),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R Z4814 u90 90),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R (R Z1737 u38 38) u42 42),Z6143,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u49 Z2705 49),Z6973,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3589,(R Z7645 u98 98),Z3589,Z3589⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4999,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2027,Z6460,Z2027,Z2027⟩,⟨(R u49 Z2930 49),Z7112,(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3810⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28771 ok28771)
