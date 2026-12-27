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
private def s19056 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138546787385360) (lf 57349) (lf 57349)) (node (lf 135802102669479) (lf 7305577260705321746440) (lf 135802102669479) (lf 135802102669479)) (node (lf 7315742795) (lf 9002947947960004640806) (lf 7315742795) (lf 7315742795)) (lf 3244363)) (node (node (lf 9887652997285959254020) (lf 963865983540641820) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1459221259480481796) (lf 6051198665889813790732) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 16577896691) (lf 10939293712)) (node (node (lf 319523) (lf 9150666020136072118318) (lf 319523) (lf 319523)) (node (lf 1513262256791076880) (lf 6272640663966070390804) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 16846250171) (lf 963877534184423468)) (node (node (lf 103915460059277) (lf 1098955282677751820) (lf 103915460059277) (lf 103915460059277)) (node (lf 778327) (lf 6936777502612443775012) (lf 778327) (lf 778327)) (lf 3326211) (lf 117653515730960))) (node (node (node (lf 1204363) (lf 963864884028997656) (lf 1204363) (lf 1204363)) (node (lf 66524279119897) (lf 6789149491433807593480) (lf 66524279119897) (lf 66524279119897)) (node (lf 68726792429613) (lf 9003074050948594499626) (lf 68726792429613) (lf 68726792429613)) (lf 3277145)) (node (node (lf 1204243) (lf 1080983764853276700) (lf 1204243) (lf 1204243)) (node (lf 14027382921) (lf 8117306059743079727116) (lf 14027382921) (lf 14027382921)) (lf 13724918087124272316468) (lf 113260637044752)) (node (node (lf 56628540137479) (lf 1117024657037197364) (lf 56628540137479) (lf 56628540137479)) (node (lf 8929206034056095482002) (lf 801722102096216084) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 139105067245789) (lf 1080959579020197934)) (node (node (lf 11745444006) (lf 891806191083634730) (lf 11745444006) (lf 11745444006)) (node (lf 1990885) (lf 7674692301558441803812) (lf 1990885) (lf 1990885)) (lf 3408153) (lf 138546786828304))) (node (node (node (lf 4630814725) (lf 131948911951896) (lf 4630814725) (lf 4630814725)) (node (lf 1548349) (lf 7305712368694143107080) (lf 1548349) (lf 1548349)) (node (lf 9298240007368016167084) (lf 1098976173398622258) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3162467)) (node (node (lf 3691192343) (lf 8043708252224643252268) (lf 3691192343) (lf 3691192343)) (node (lf 14832771275) (lf 8707628891700623392780) (lf 14832771275) (lf 14832771275)) (lf 16712130803) (lf 107213926793240)) (node (node (lf 466953) (lf 1135020364117311566) (lf 466953) (lf 466953)) (node (lf 16510542034) (lf 8707709960891962720276) (lf 16510542034) (lf 16510542034)) (lf 1056891) (lf 138551552344116)) (node (node (lf 92487031301390908245950482) (lf 936857580520210502) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 7315693605) (lf 909817290588504100) (lf 7315693605) (lf 7315693605)) (lf 3326245) (lf 95663954444304))) (node (node (node (lf 1122313) (lf 138546787385368) (lf 1122313) (lf 1122313)) (node (lf 516155) (lf 8117414143935113560072) (lf 516155) (lf 516155)) (node (lf 1974385) (lf 9003002003250161090620) (lf 1974385) (lf 1974385)) (lf 3449251)) (node (node (lf 15944730714125) (lf 1080959575597154350) (lf 15944730714125) (lf 15944730714125)) (node (lf 44535523139655) (lf 9002857861673805905932) (lf 44535523139655) (lf 44535523139655)) (lf 16712130745) (lf 94568939094044)) (node (node (lf 3020251149) (lf 945830694914506760) (lf 3020251149) (lf 3020251149)) (node (lf 120960977617098) (lf 6936723459416915230756) (lf 120960977617098) (lf 120960977617098)) (lf 8658034801) (lf 1080981571400237142)) (node (node (lf 31339638464533) (lf 1099008059235991647) (lf 31339638464533) (lf 31339638464533)) (node (lf 1892519) (lf 828753595465138214) (lf 1892519) (lf 1892519)) (lf 3522875) (lf 963872580610506768)))) (node (node (node (node (lf 155655) (lf 94560953008152) (lf 155655) (lf 155655)) (node (lf 135252279746738) (lf 6125057697579801018376) (lf 135252279746738) (lf 135252279746738)) (node (lf 16846266603) (lf 8707664936990316838954) (lf 16846266603) (lf 16846266603)) (lf 3211601)) (node (node (lf 94567463469188) (lf 1135002771930857500) (lf 94567463469188) (lf 94567463469188)) (node (lf 12027736550504854511682) (lf 666609715228344332) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 16577880275) (lf 13086457872)) (node (node (lf 1368227) (lf 1080966172666970164) (lf 1368227) (lf 1368227)) (node (lf 16174948559) (lf 747678906567671828) (lf 16174948559) (lf 16174948559)) (lf 68727732084845) (lf 1080958479508570156)) (node (node (lf 130304812884133) (lf 891794096455729172) (lf 130304812884133) (lf 130304812884133)) (node (lf 12986944728738600517712) (lf 801730899531415588) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3326217) (lf 136347495104528))) (node (node (node (lf 1597587) (lf 1116987273641295896) (lf 1597587) (lf 1597587)) (node (lf 1531963) (lf 747672310840082440) (lf 1531963) (lf 1531963)) (node (lf 13429788191944845590572) (lf 846774592386596914) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3178845)) (node (node (lf 12013707411) (lf 783720896652492844) (lf 12013707411) (lf 12013707411)) (node (lf 1663051) (lf 6789149493632830849036) (lf 1663051) (lf 1663051)) (lf 16980549875) (lf 119857706909712)) (node (node (lf 1035923583015338118) (lf 963870382258569270) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16443482261) (lf 8707664924895688933396) (lf 16443482261) (lf 16443482261)) (lf 141304224719069) (lf 107214866432052)) (node (node (lf 385069) (lf 936846585403932722) (lf 385069) (lf 385069)) (node (lf 1990887) (lf 8707709969688055742500) (lf 1990887) (lf 1990887)) (lf 3375389) (lf 837764092583575568))) (node (node (node (lf 10000375941) (lf 1116994970222805016) (lf 10000375941) (lf 10000375941)) (node (lf 68723570860077) (lf 6936804508817045258248) (lf 68723570860077) (lf 68723570860077)) (node (lf 7449927727) (lf 846777890921480248) (lf 7449927727) (lf 7449927727)) (lf 3195245)) (node (node (lf 48929945346057) (lf 8855401020266358947884) (lf 48929945346057) (lf 48929945346057)) (node (lf 14832722061) (lf 8707664920497642422284) (lf 14832722061) (lf 14832722061)) (lf 16577880279) (lf 107214597963800)) (node (node (lf 90068884478223274941366282) (lf 9150666042126304673878) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 53332287348761) (lf 8707754996888236507156) (lf 53332287348761) (lf 53332287348761)) (lf 1007711) (lf 1080963977066709046)) (node (node (lf 837769598262853778) (lf 936859779543466058) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1941733) (lf 8707800041680603316260) (lf 1941733) (lf 1941733)) (lf 3162419) (lf 100059182432272))) (node (node (node (lf 1006739467) (lf 819749693805658140) (lf 1006739467) (lf 1006739467)) (node (lf 17248526521) (lf 909801896486141960) (lf 17248526521) (lf 17248526521)) (node (lf 13577380161132323242064) (lf 111056580591684) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3219847)) (node (node (lf 51131384569877) (lf 9150404811357684154414) (lf 51131384569877) (lf 51131384569877)) (node (lf 114912858300615) (lf 8707854071681992327180) (lf 114912858300615) (lf 114912858300615)) (lf 1153058410315284664) (lf 13086654492)) (node (node (lf 4094009381) (lf 666609717040283660) (lf 4094009381) (lf 4094009381)) (node (lf 1810525) (lf 8117315080136474017828) (lf 1810525) (lf 1810525)) (lf 17249050865) (lf 131952334995552)) (node (node (lf 64325524299813) (lf 6936606350433440595976) (lf 64325524299813) (lf 64325524299813)) (node (lf 15503777959) (lf 8707691956389057855526) (lf 15503777959) (lf 15503777959)) (lf 3178821) (lf 1135009369000722448)))) (node (node (node (node (lf 1138821) (lf 131948911755288) (lf 1138821) (lf 1138821)) (node (lf 3825655861) (lf 6936714436824497684488) (lf 3825655861) (lf 3825655861)) (node (lf 16040943787) (lf 846770192997908522) (lf 16040943787) (lf 16040943787)) (lf 3162451)) (node (node (lf 1140973581) (lf 136347495333916) (lf 1140973581) (lf 1140973581)) (node (lf 98531217821735768159698950) (lf 6272631652368769122316) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16309182643) (lf 3489947664)) (node (node (lf 3557138469) (lf 1080977167783411764) (lf 3557138469) (lf 3557138469)) (node (lf 12470512453668972421186) (lf 9002758786880050085908) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 68727329235005) (lf 107214061076526)) (node (node (lf 1062952877763674276) (lf 1098959680724262932) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 843877) (lf 6936804524210208047140) (lf 843877) (lf 843877)) (lf 3293453) (lf 3489890320))) (node (node (node (lf 1409359877) (lf 963865983540641816) (lf 1409359877) (lf 1409359877)) (node (lf 94905178124557991190806554) (lf 6567806576947399835656) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 15906726061) (lf 1062947375842623538) (lf 15906726061) (lf 15906726061)) (lf 3318163)) (node (node (lf 15944596496403) (lf 9150368781461153497132) (lf 15944596496403) (lf 15944596496403)) (node (lf 12175328513094792527882) (lf 7453232280287582666764) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 16980549861) (lf 131952334995472)) (node (node (lf 3825524773) (lf 9298122885732774887482) (lf 3825524773) (lf 3825524773)) (node (lf 134155184259220) (lf 7305739396888977145876) (lf 134155184259220) (lf 134155184259220)) (lf 139104664395965) (lf 13087014964)) (node (node (lf 7583686673) (lf 936852082962071612) (lf 7583686673) (lf 7583686673)) (node (lf 1925315) (lf 936838887815807012) (lf 1925315) (lf 1925315)) (lf 3522845) (lf 94564442800144))) (node (node (node (lf 1105927) (lf 1080977167783411736) (lf 1105927) (lf 1105927)) (node (lf 68723570810909) (lf 8707691939896383438856) (lf 68723570810909) (lf 68723570810909)) (node (lf 16175194319) (lf 936849883469054008) (lf 16175194319) (lf 16175194319)) (lf 3457393)) (node (node (lf 48932092846089) (lf 1116987273641721900) (lf 48932092846089) (lf 48932092846089)) (node (lf 15906513037) (lf 8707691942095406694412) (lf 15906513037) (lf 15906513037)) (lf 16577650871) (lf 117660831105048)) (node (node (lf 129205167055019) (lf 630578720997998600) (lf 129205167055019) (lf 129205167055019)) (node (lf 1794139) (lf 9002947938064399990804) (lf 1794139) (lf 1794139)) (lf 2105583) (lf 981891933633462330)) (node (node (lf 31339638579221) (lf 114355585351760) (lf 31339638579221) (lf 31339638579221)) (node (lf 15906676901) (lf 9003001990056021557284) (lf 15906676901) (lf 15906676901)) (lf 3359031) (lf 119852807651344))) (node (node (node (lf 5033517067) (lf 94564442800156) (lf 5033517067) (lf 5033517067)) (node (lf 581699) (lf 8707773004689676255240) (lf 581699) (lf 581699)) (node (lf 16175177937) (lf 1062970465587003460) (lf 16175177937) (lf 16175177937)) (lf 3441021)) (node (node (lf 10478164998020038606868) (lf 9297996778346138517550) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 130855844044998) (lf 6789140490831622602772) (lf 130855844044998) (lf 130855844044998)) (lf 8255135803) (lf 13087014940)) (node (node (lf 7315365933) (lf 76972189843468) (lf 7315365933) (lf 7315365933)) (node (lf 68725987057693) (lf 6936741473815424745508) (lf 68725987057693) (lf 68725987057693)) (lf 3162371) (lf 1135039058432458864)) (node (node (lf 93091568025198314593222676) (lf 9002641686692668473352) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16712081637) (lf 8707709970787567370278) (lf 16712081637) (lf 16712081637)) (lf 3293509) (lf 1117005965339246608)))) (node (node (node (node (lf 1138823) (lf 94561490010136) (lf 1138823) (lf 1138823)) (node (lf 8120639543) (lf 8117306057544056471560) (lf 8120639543) (lf 8120639543)) (node (lf 1941613) (lf 8707709972986590625834) (lf 1941613) (lf 1941613)) (lf 3342675)) (node (node (lf 44531361882121) (lf 113256140750876) (lf 44531361882121) (lf 44531361882121)) (node (lf 15503909063) (lf 738667309266403340) (lf 15503909063) (lf 15503909063)) (lf 68727329415221) (lf 100066497314832)) (node (node (lf 125355399856260) (lf 119853210615860) (lf 125355399856260) (lf 125355399856260)) (node (lf 14698602707) (lf 8707628896098669903892) (lf 14698602707) (lf 14698602707)) (lf 114852675792889672121417788) (lf 963877534318641198)) (node (node (lf 1433647) (lf 990882084351082532) (lf 1433647) (lf 1433647)) (node (lf 942187) (lf 9002839860469435924516) (lf 942187) (lf 942187)) (lf 3227925) (lf 117653515763728))) (node (node (node (lf 2483134469) (lf 1135002771930857496) (lf 2483134469) (lf 2483134469)) (node (lf 103366643826858) (lf 9002776794681489833992) (lf 103366643826858) (lf 103366643826858)) (node (lf 16175177901) (lf 8707800049377184710706) (lf 16175177901) (lf 16175177901)) (lf 3473761)) (node (node (lf 10182728842672787832836) (lf 1080958476085526572) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 15772278987) (lf 9002758782482003574796) (lf 15772278987) (lf 15772278987)) (lf 8121147479) (lf 138549404860432)) (node (node (lf 3825524745) (lf 963883576398102606) (lf 3825524745) (lf 3825524745)) (node (lf 65426781003799) (lf 9002839851673342902292) (lf 65426781003799) (lf 65426781003799)) (lf 9445872513900345000124) (lf 136347495333923)) (node (node (lf 925713) (lf 120952655151172) (lf 925713) (lf 925713)) (node (lf 8929278100447367282850) (lf 7674737337554715590692) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3490079) (lf 95661001654288))) (node (node (node (lf 4765048839) (lf 119853210615832) (lf 4765048839) (lf 4765048839)) (node (lf 16980091067) (lf 7453331357280361742344) (lf 16980091067) (lf 16980091067)) (node (lf 16040911055) (lf 1098979471933505592) (lf 16040911055) (lf 16040911055)) (lf 3252619)) (node (node (lf 10330573028832560971784) (lf 927837185984856110) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 129756332376204) (lf 7674692288364302270476) (lf 129756332376204) (lf 129756332376204)) (lf 13872496543863466033208) (lf 131954482479128)) (node (node (lf 8633913991695749628042) (lf 74773166587912) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 121510733439179) (lf 8707854076080038838292) (lf 121510733439179) (lf 121510733439179)) (lf 140754267586798) (lf 113262784675918)) (node (node (lf 64325524299827) (lf 129749620555839) (lf 64325524299827) (lf 64325524299827)) (node (lf 6912794663) (lf 6789203551122010554406) (lf 6912794663) (lf 6912794663)) (lf 3359035) (lf 138546787024912))) (node (node (node (lf 24740957921293) (lf 95661001654300) (lf 24740957921293) (lf 24740957921293)) (node (lf 1663171) (lf 1062924286098604040) (lf 1663171) (lf 1663171)) (lf 7852679251) (lf 3383707)) (node (node (lf 188431) (lf 9298122879135705120814) (lf 188431) (lf 188431)) (node (lf 53331750412305) (lf 7674584206371291693076) (lf 53331750412305) (lf 53331750412305)) (lf 16980598971) (lf 138551552344092)) (node (node (lf 59927477723149) (lf 945832893937762316) (lf 59927477723149) (lf 59927477723149)) (node (lf 16980353243) (lf 8117333094534983532580) (lf 16980353243) (lf 16980353243)) (lf 3252619) (lf 3489857552)) (node (node (lf 93696104730989123407855638) (lf 6567707497755597504520) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 136355549855972) (lf 1098969576328691750) (lf 136355549855972) (lf 136355549855972)) (lf 3227975) (lf 1135024762163740688))))) (node (node (node (node (node (lf 90117) (lf 1117024657037197328) (lf 90117) (lf 90117)) (node (lf 135801968418983) (lf 7453151213295266594824) (lf 135801968418983) (lf 135801968418983)) (node (lf 7315742763) (lf 1062940778773020710) (lf 7315742763) (lf 7315742763)) (lf 3260747)) (node (node (lf 9887652997286160605188) (lf 95663954444316) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1459221259480481796) (lf 6124985642184786214924) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 16846332147) (lf 10938941456)) (node (node (lf 352291) (lf 9298239972726016966702) (lf 352291) (lf 352291)) (node (lf 1513271052884099088) (lf 6567788569145960087572) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 16846119099) (lf 981891932693938220)) (node (node (lf 130304812884139) (lf 846758098034458644) (lf 130304812884139) (lf 130304812884139)) (node (lf 778319) (lf 801730898189238308) (lf 778319) (lf 778319)) (lf 3211529) (lf 119852807421968))) (node (node (node (lf 1335435) (lf 981879282806915096) (lf 1335435) (lf 1335435)) (node (lf 8120639513) (lf 6936723444023752441864) (lf 8120639513) (lf 8120639513)) (node (lf 13429788193594314408036) (lf 7674674294856513683506) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3359067)) (node (node (lf 3422724115) (lf 131948912312348) (lf 3422724115) (lf 3422724115)) (node (lf 1630345) (lf 8707601870102859120652) (lf 1630345) (lf 1630345)) (lf 13724936101522781798452) (lf 113262784528400)) (node (node (lf 127005875364007) (lf 1135039055815114804) (lf 127005875364007) (lf 127005875364007)) (node (lf 16443482323) (lf 7305712375291212873748) (lf 16443482323) (lf 16443482323)) (lf 139105067245757) (lf 1116988376039227438)) (node (node (lf 130853629149350) (lf 936842187357421610) (lf 130853629149350) (lf 130853629149350)) (node (lf 1876163) (lf 7748479277853414228004) (lf 1876163) (lf 1876163)) (lf 3424537) (lf 783720896249823248))) (node (node (node (lf 9463472261) (lf 100062001020952) (lf 9463472261) (lf 9463472261)) (node (lf 33539064504349) (lf 7453286321284087955464) (lf 33539064504349) (lf 33539064504349)) (node (lf 1957999) (lf 8707854092572713254962) (lf 1957999) (lf 1957999)) (lf 3309923)) (node (node (lf 5838675991) (lf 927836087681400876) (lf 5838675991) (lf 5838675991)) (node (lf 15906513099) (lf 9002776796880513089548) (lf 15906513099) (lf 15906513099)) (lf 16712130791) (lf 95668450738200)) (node (node (lf 1400875) (lf 9150666037728258162766) (lf 1400875) (lf 1400875)) (node (lf 16510542022) (lf 9002857866071852417044) (lf 16510542022) (lf 16510542022)) (lf 1056887) (lf 878304194132918326)) (node (node (lf 92487031319405306755432466) (lf 108858027212870) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 7852564549) (lf 7748569349845961801764) (lf 7852564549) (lf 7852564549)) (lf 3162411) (lf 1080959575597105168))) (node (node (node (lf 1677860873) (lf 1117024657037197336) (lf 1677860873) (lf 1677860873)) (node (lf 516151) (lf 8707709954294892953608) (lf 516151) (lf 516151)) (node (lf 7584211053) (lf 9003074060844199149628) (lf 7584211053) (lf 7584211053)) (lf 3506553)) (node (node (lf 51129237069837) (lf 1116988373152989230) (lf 51129237069837) (lf 51129237069837)) (node (lf 44535523106831) (lf 1062926485121695756) (lf 44535523106831) (lf 44535523106831)) (lf 17249018101) (lf 107213926793244)) (node (node (lf 7315234859) (lf 990866691188293640) (lf 7315234859) (lf 7315234859)) (node (lf 137453719216338) (lf 747687702660694052) (lf 137453719216338) (lf 137453719216338)) (lf 8658034785) (lf 1117010366271782998)) (node (node (lf 64325255864357) (lf 5460866824533992112136) (lf 64325255864357) (lf 64325255864357)) (node (lf 16040911047) (lf 7453313359374526644262) (lf 16040911047) (lf 16040911047)) (lf 3244349) (lf 102261024309264)))) (node (node (node (node (lf 155659) (lf 95660598853656) (lf 155659) (lf 155659)) (node (lf 135252279746726) (lf 6272631650169745866760) (lf 135252279746726) (lf 135252279746726)) (node (lf 15906726091) (lf 9002812842170206535722) (lf 15906726091) (lf 15906726091)) (lf 3244369)) (node (node (lf 3154255887) (lf 119852807651356) (lf 3154255887) (lf 3154255887)) (node (lf 12027664488512300269574) (lf 8707529812508821061644) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 16577880243) (lf 94568939094032)) (node (node (lf 1400995) (lf 1116994970222805044) (lf 1400995) (lf 1400995)) (node (lf 16174948559) (lf 7453232284685629177876) (lf 16174948559) (lf 16174948559)) (lf 70926889558125) (lf 1080971124496269356)) (node (node (lf 130303739076749) (lf 936830092729516052) (lf 130303739076749) (lf 130303739076749)) (node (lf 12987084341976450695256) (lf 8117369123332002562084) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 3178765) (lf 138546786795536))) (node (node (node (lf 7158066364012550996100) (lf 1135001672419213336) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 94902964506261946789871642) (lf 8117315064743311228936) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 13429788193594314358828) (lf 8117414167024857743410) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3244381)) (node (node (lf 14161191059) (lf 7600842279266732589100) (lf 14161191059) (lf 14161191059)) (node (lf 50033081278475) (lf 6936723446222775697420) (lf 50033081278475) (lf 50033081278475)) (lf 139104933028069) (lf 119859854393360)) (node (node (lf 1035927981061849222) (lf 1080963973644025910) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16376365266) (lf 9002812830075578630164) (lf 16376365266) (lf 16376365266)) (lf 141304224719037) (lf 113262784528436)) (node (node (lf 3154485265) (lf 101160975851576) (lf 3154485265) (lf 3154485265)) (node (lf 1892547) (lf 9002857874867945439268) (lf 1892547) (lf 1892547)) (lf 3391773) (lf 927836086473162768))) (node (node (node (lf 11074117765) (lf 1135009369000722456) (lf 11074117765) (lf 11074117765)) (node (lf 68723570860061) (lf 828737102790721544) (lf 68723570860061) (lf 68723570860061)) (node (lf 7449731119) (lf 936849882932084792) (lf 7449731119) (lf 7449731119)) (lf 3244397)) (node (node (lf 31337759285257) (lf 9150548925446248644652) (lf 31337759285257) (lf 31337759285257)) (node (lf 15906463885) (lf 9002812825677532119052) (lf 15906463885) (lf 15906463885)) (lf 16577880247) (lf 107214866432024)) (node (node (lf 102816082665643) (lf 9298239996915272777818) (lf 102816082665643) (lf 102816082665643)) (node (lf 66526426882073) (lf 9002902902068126203924) (lf 66526426882073) (lf 66526426882073)) (lf 115457138689183988937637950) (lf 1116999922186387510)) (node (node (lf 1089971177395601554) (lf 990902975072010314) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 2007269) (lf 9002947946860493013028) (lf 2007269) (lf 2007269)) (lf 3309875) (lf 102258474123280))) (node (node (node (lf 1812045835) (lf 927836086473162780) (lf 1812045835) (lf 1812045835)) (node (lf 2105533) (lf 1062924286098440200) (lf 2105533) (lf 2105533)) (node (lf 16175194349) (lf 114355115524164) (lf 16175194349) (lf 16175194349)) (lf 3375485)) (node (node (lf 51131384569869) (lf 9297978763947629002798) (lf 51131384569869) (lf 51131384569869)) (node (lf 131405532717255) (lf 9003074034455920082956) (lf 131405532717255) (lf 131405532717255)) (lf 2056315) (lf 107214597963804)) (node (node (lf 3020201997) (lf 738667311078342668) (lf 3020201997) (lf 3020201997)) (node (lf 68725987057755) (lf 8707610890496253411364) (lf 68725987057755) (lf 68725987057755)) (lf 2105597) (lf 131954482479200)) (node (node (lf 64325524299797) (lf 630578719186059272) (lf 64325524299797) (lf 64325524299797)) (node (lf 16712081639) (lf 9002839861568947552294) (lf 16712081639) (lf 16712081639)) (lf 3195205) (lf 963883575726948368)))) (node (node (node (node (lf 1204357) (lf 136347495137304) (lf 1204357) (lf 1204357)) (node (lf 31339772813337) (lf 738665110243147784) (lf 31339772813337) (lf 31339772813337)) (node (lf 16846250187) (lf 7305757423382114566186) (lf 16846250187) (lf 16846250187)) (lf 3227987)) (node (node (lf 1140973577) (lf 138546787024924) (lf 1140973577) (lf 1140973577)) (node (lf 14430101703) (lf 6567779557548658819084) (lf 14430101703) (lf 14430101703)) (lf 9224480056519836713138) (lf 10939170832)) (node (node (lf 88255274414894044026257412) (lf 1117005965339246644) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12470404365078690807826) (lf 6567806583544469602324) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 68726792364093) (lf 819750800632234030)) (node (node (lf 1062944631225090188) (lf 90166329376804) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 876645) (lf 7674674287159932289060) (lf 876645) (lf 876645)) (lf 3326221) (lf 100059182235664))) (node (node (node (lf 2483101701) (lf 95663954444312) (lf 2483101701) (lf 2483101701)) (node (lf 103916399648939) (lf 6789167505832317108232) (lf 103916399648939) (lf 103916399648939)) (node (lf 16175177957) (lf 1098976173398458418) (lf 16175177957) (lf 16175177957)) (lf 3375457)) (node (node (lf 29139004465171) (lf 9297942734051098345516) (lf 29139004465171) (lf 29139004465171)) (node (lf 12175328519691862294538) (lf 7674593209172499939340) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 1135043461982863588) (lf 131954482479120)) (node (node (lf 2617548809) (lf 1080966172667281466) (lf 2617548809) (lf 2617548809)) (node (lf 16376365204) (lf 7674674278363839266836) (lf 16376365204) (lf 16376365204)) (lf 139104127525053) (lf 131948911951907)) (node (node (lf 368657) (lf 108858027065412) (lf 368657) (lf 368657)) (node (lf 1925283) (lf 90165859614756) (lf 1925283) (lf 1925283)) (lf 3359007) (lf 1080958476085461008))) (node (node (node (lf 1006706695) (lf 1117005965339246616) (lf 1006706695) (lf 1006706695)) (node (lf 68723570745373) (lf 9002839845076273135624) (lf 68723570745373) (lf 68723570745373)) (node (lf 16175194287) (lf 9002947957855609290808) (lf 16175194287) (lf 16175194287)) (lf 3482023)) (node (node (lf 10330428896601853558792) (lf 9150666019036560490540) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 15906611341) (lf 9002839847275296391180) (lf 15906611341) (lf 15906611341)) (lf 2039929) (lf 10939531288)) (node (node (lf 8633913991695816810658) (lf 666607518017028104) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 51133398278219) (lf 8707809040083765051412) (lf 51133398278219) (lf 51133398278219)) (lf 2056439) (lf 1080966176089964602)) (node (node (lf 64325255864371) (lf 990906273606893648) (lf 64325255864371) (lf 64325255864371)) (node (lf 16443547813) (lf 9003074047650059616292) (lf 16443547813) (lf 16443547813)) (lf 3408183) (lf 6442876944))) (node (node (node (lf 11476770955) (lf 1080958476085461020) (lf 11476770955) (lf 11476770955)) (node (lf 614467) (lf 9002920909869565952008) (lf 614467) (lf 614467)) (node (lf 17248952529) (lf 1099008059235991620) (lf 17248952529) (lf 17248952529)) (lf 3506557)) (node (node (lf 10478164998020038606860) (lf 963865984212058158) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 130855776895174) (lf 6936714443421567451156) (lf 130855776895174) (lf 130855776895174)) (lf 16980599027) (lf 131952334995484)) (node (node (lf 7315234829) (lf 891789698409218060) (lf 7315234829) (lf 7315234829)) (node (lf 1567320846489067610) (lf 765702101170208804) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 3187075) (lf 1879244816)) (node (node (lf 1499191) (lf 6051198663690790535176) (lf 1499191) (lf 1499191)) (node (lf 1974501) (lf 936839987327434790) (lf 1974501) (lf 1974501)) (lf 3342661) (lf 117654187327504)))) (node (node (node (node (lf 1204359) (lf 819749693805658136) (lf 1204359) (lf 1204359)) (node (lf 66524279136281) (lf 8707601867903835865096) (lf 66524279136281) (lf 66524279136281)) (node (lf 68726792478765) (lf 93464394498090) (lf 68726792478765) (lf 68726792478765)) (lf 3424599)) (node (node (lf 5435957261) (lf 1080977167783411740) (lf 5435957261) (lf 5435957261)) (node (lf 14430036103) (lf 7674584201973245181964) (lf 14430036103) (lf 14430036103)) (lf 68727597867109) (lf 107214597963792)) (node (node (lf 1026915284114751620) (lf 1080983764853276724) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 16309215443) (lf 9002776801278559600660) (lf 16309215443) (lf 16309215443)) (lf 114852565098911132447113276) (lf 981880387217866798)) (node (node (lf 3154468903) (lf 1062939679261450276) (lf 3154468903) (lf 3154468903)) (node (lf 106994141370981130044981282) (lf 846766894463025188) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3277077) (lf 6442680336))) (node (node (node (lf 4630618117) (lf 100059182432280) (lf 4630618117) (lf 4630618117)) (node (lf 137451571470514) (lf 6789203534629336137736) (lf 137451571470514) (lf 137451571470514)) (node (lf 16980484325) (lf 9002947954557074407474) (lf 16980484325) (lf 16980484325)) (lf 3490145)) (node (node (lf 10182836929063844724740) (lf 1116987273641361452) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 15772377291) (lf 6789167508031340363788) (lf 15772377291) (lf 15772377291)) (lf 8121147447) (lf 138551552344080)) (node (node (lf 466981) (lf 9150548944137946316878) (lf 466981) (lf 466981)) (node (lf 103367511432038939215052822) (lf 846758098370002964) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 9445872513899808129212) (lf 136350381572148)) (node (node (lf 1369155862459154448) (lf 129749620613188) (lf 1369155862459154448) (lf 1369155862459154448)) (node (lf 1876069) (lf 891802892078989348) (lf 1876069) (lf 1876069)) (lf 3522847) (lf 819750793317302288))) (node (node (node (lf 11208302727) (lf 1135026961187029016) (lf 11208302727) (lf 11208302727)) (node (lf 139100906021037) (lf 7674692286165279014920) (lf 139100906021037) (lf 139100906021037)) (node (lf 16040911023) (lf 1062952873400762428) (lf 16040911023) (lf 16040911023)) (lf 3375481)) (node (node (lf 3959660571) (lf 963865983540690990) (lf 3959660571) (lf 3959660571)) (node (lf 129757137682572) (lf 7748479264659274694668) (lf 129757137682572) (lf 129757137682572)) (lf 13872528070710259286072) (lf 136350381572120)) (node (node (lf 1417261) (lf 891787499385962504) (lf 1417261) (lf 1417261)) (node (lf 138003542139091) (lf 9003074038853966594068) (lf 138003542139091) (lf 138003542139091)) (lf 8658067577) (lf 1135020368882270286)) (node (node (lf 29140480991253) (lf 129749620613208) (lf 29140480991253) (lf 29140480991253)) (node (lf 1958119) (lf 801731997700866086) (lf 1958119) (lf 1958119)) (lf 3391803) (lf 100062001020944))) (node (node (node (lf 80999653353768227677749252) (lf 819750793317302300) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1728707) (lf 1098953083654438920) (lf 1728707) (lf 1728707)) (lf 7852679219) (lf 3408255)) (node (node (lf 778263) (lf 1080959575597514798) (lf 778263) (lf 778263)) (node (lf 62127843434513) (lf 738671708655091732) (lf 62127843434513) (lf 62127843434513)) (lf 16846315739) (lf 783720904101576748)) (node (node (lf 103915460059301) (lf 76972190007308) (lf 103915460059301) (lf 103915460059301)) (node (lf 2072797) (lf 8707628904894762926116) (lf 2072797) (lf 2072797)) (lf 3285391) (lf 100059182202896)) (node (node (lf 93696104730989123407757334) (lf 6789068426640514777096) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1925227) (lf 9002920926362240368678) (lf 1925227) (lf 1925227)) (lf 3260743) (lf 119853210615824))))) (node (node (node (node (node (lf 155653) (lf 1135039055815114768) (lf 155653) (lf 155653)) (node (lf 101167352135846) (lf 8707529810309797806088) (lf 101167352135846) (lf 101167352135846)) (node (lf 7181262891) (lf 1098969576328855590) (lf 7181262891) (lf 7181262891)) (lf 3457359)) (node (node (lf 11610988683) (lf 1080959575597105180) (lf 11610988683) (lf 11610988683)) (node (lf 1459221259480481796) (lf 6789068428839538032652) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 16443662547) (lf 13086425104)) (node (node (lf 417827) (lf 100062001020980) (lf 417827) (lf 417827)) (node (lf 1513271053890756624) (lf 6789149498030877360148) (lf 1513271053890756624) (lf 1513271053890756624)) (lf 9298289549712696230074) (lf 94568939520044)) (node (node (lf 130303739125901) (lf 846758100181942292) (lf 130303739125901) (lf 130303739125901)) (node (lf 53332555800657) (lf 7305712384087305895972) (lf 53332555800657) (lf 53332555800657)) (lf 3227913) (lf 6442647568))) (node (node (node (lf 1597579) (lf 94564442800152) (lf 1597579) (lf 1597579)) (node (lf 16711622839) (lf 747672309497905160) (lf 16711622839) (lf 16711622839)) (node (lf 13429734148749317144620) (lf 828760193877082162) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3391835)) (node (node (lf 5570207763) (lf 138546787385372) (lf 5570207763) (lf 5570207763)) (node (lf 1712265) (lf 9002749775282748817420) (lf 1712265) (lf 1712265)) (lf 139104933028083) (lf 117658683621392)) (node (node (lf 819750800901554310) (lf 1135043453861691444) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14832787605) (lf 7674647256766074994708) (lf 14832787605) (lf 14832787605)) (lf 139105067180253) (lf 1135002774548742190)) (node (node (lf 15973343402) (lf 1098971775352168490) (lf 15973343402) (lf 15973343402)) (node (lf 1876131) (lf 846766895805202468) (lf 1876131) (lf 1876131)) (lf 3473689) (lf 94561490010128))) (node (node (node (lf 10000343173) (lf 1080963973643681816) (lf 10000343173) (lf 10000343173)) (node (lf 68723570860085) (lf 8707664918298619166728) (lf 68723570860085) (lf 68723570860085)) (node (lf 7584211023) (lf 9003001997752602951730) (lf 7584211023) (lf 7584211023)) (lf 3342691)) (node (node (lf 5838921751) (lf 8855364991469339918380) (lf 5838921751) (lf 5838921751)) (node (lf 14027415693) (lf 6789203536828359393292) (lf 14027415693) (lf 14027415693)) (lf 16712130775) (lf 107214061027352)) (node (node (lf 58827831894059) (lf 981902372954128470) (lf 58827831894059) (lf 58827831894059)) (node (lf 135254360342726) (lf 1062930883168206868) (lf 135254360342726) (lf 135254360342726)) (lf 1056863) (lf 927848737836482614)) (node (node (lf 92487031319406406267060242) (lf 1062958370959122502) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 7852564517) (lf 936838888352776228) (lf 7852564517) (lf 7852564517)) (lf 3326251) (lf 1116988373152940048))) (node (node (node (lf 9739988966106397196292) (lf 1135043453861691416) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 516143) (lf 9002857859474782650376) (lf 516143) (lf 516143)) (node (lf 7584194641) (lf 909835981346619460) (lf 7584194641) (lf 7584194641)) (lf 3539321)) (node (node (lf 33537050976269) (lf 1135002771930906670) (lf 33537050976269) (lf 33537050976269)) (node (lf 100949364644900102929465358) (lf 936825694213242892) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16712114361) (lf 95668450738204)) (node (node (lf 33538124898317) (lf 1062924286098661384) (lf 33538124898317) (lf 33538124898317)) (node (lf 137453719216330) (lf 7674593222366639472676) (lf 137453719216330) (lf 137453719216330)) (lf 8657969249) (lf 119857706958938)) (node (node (lf 64325255864341) (lf 6051162634893771505672) (lf 64325255864341) (lf 64325255864341)) (node (lf 16040911015) (lf 7674674288259443916838) (lf 16040911015) (lf 16040911015)) (lf 3350935) (lf 1080966172666970128)))) (node (node (node (node (lf 77978150488493595035746308) (lf 119852807454744) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 135252212596902) (lf 6567779555349635563528) (lf 135252212596902) (lf 135252212596902)) (node (lf 15906726059) (lf 828755795830571050) (lf 15906726059) (lf 15906726059)) (lf 3293521)) (node (node (lf 5301739535) (lf 6442876956) (lf 5301739535) (lf 5301739535)) (node (lf 12027736546106338197510) (lf 9002677717688710758412) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 16846315731) (lf 107213926793232)) (node (node (lf 1466531) (lf 981897974504865844) (lf 1466531) (lf 1466531)) (node (lf 1974481) (lf 7674593213570546450452) (lf 1974481) (lf 1974481)) (lf 68727329366109) (lf 1135014320024813612)) (node (node (lf 130304812884109) (lf 990873288258060308) (lf 130304812884109) (lf 130304812884109)) (node (lf 12987084341976450695248) (lf 8707664933691781955620) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3244301) (lf 94560953008144))) (node (node (node (lf 1089541) (lf 95661001654296) (lf 1089541) (lf 1089541)) (node (lf 94905178124558541550665754) (lf 8707610875103090622472) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16175177963) (lf 8707709977384637136946) (lf 16175177963) (lf 16175177963)) (lf 3277149)) (node (node (lf 14161436819) (lf 783720899605282860) (lf 14161436819) (lf 14161436819)) (node (lf 12175328519692063694914) (lf 747674508521160716) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 16980582645) (lf 10939531280)) (node (node (lf 8486322024707295297670) (lf 9150666024534118629430) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14765670548) (lf 6936804515414115024916) (lf 14765670548) (lf 14765670548)) (lf 141304224653501) (lf 117660831105076)) (node (node (lf 385041) (lf 1062950674377728056) (lf 385041) (lf 385041)) (node (lf 1892515) (lf 891802890871013412) (lf 1892515) (lf 1892515)) (lf 3440925) (lf 963864884028997648))) (node (node (node (lf 11074183301) (lf 963883575726948376) (lf 11074183301) (lf 11074183301)) (node (lf 33538661785629) (lf 7453313342881852227592) (lf 33538661785629) (lf 33538661785629)) (node (lf 16175194347) (lf 101160975892536) (lf 16175194347) (lf 16175194347)) (lf 3309933)) (node (node (lf 48929945329673) (lf 9298140892434703007788) (lf 48929945329673) (lf 48929945329673)) (node (lf 15906611409) (lf 7674674273965792755724) (lf 15906611409) (lf 15906611409)) (lf 16577781975) (lf 113262784528408)) (node (node (lf 129204361732267) (lf 1117024657037197408) (lf 129204361732267) (lf 129204361732267)) (node (lf 66526963769369) (lf 8707773011286746021908) (lf 66526963769369) (lf 66526963769369)) (lf 2105595) (lf 1135014320695902262)) (node (node (lf 1089973376418857106) (lf 1062960569982378058) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1876133) (lf 1062939679261392932) (lf 1876133) (lf 1876133)) (lf 3326259) (lf 113254932578320))) (node (node (node (lf 2885787659) (lf 963864884028997660) (lf 2885787659) (lf 2885787659)) (node (lf 17181409464) (lf 1098953083654275080) (lf 17181409464) (lf 17181409464)) (node (lf 16175194321) (lf 1098992666072973380) (lf 16175194321) (lf 16175194321)) (lf 3391869)) (node (node (lf 10478020865789331144716) (lf 8855274920576303972398) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 114363102478534) (lf 6272631656766815633428) (lf 114363102478534) (lf 114363102478534)) (lf 8389615707) (lf 107214866432028)) (node (node (lf 7315234853) (lf 747674510333100044) (lf 7315234853) (lf 7315234853)) (node (lf 53332555816989) (lf 9002758795676143108132) (lf 53332555816989) (lf 53332555816989)) (lf 2105593) (lf 136350381572192)) (node (node (lf 64324987297813) (lf 630578720528236552) (lf 64324987297813) (lf 64324987297813)) (node (lf 1974503) (lf 7674692302657953431590) (lf 1974503) (lf 1974503)) (lf 3227973) (lf 113256140750864)))) (node (node (node (node (lf 1335429) (lf 138546786828312) (lf 1335429) (lf 1335429)) (node (lf 66524279136309) (lf 7674584199774221926408) (lf 66524279136309) (lf 66524279136309)) (node (lf 16846250155) (lf 7453331375972059414570) (lf 16846250155) (lf 16846250155)) (lf 3277139)) (node (node (lf 44531361898505) (lf 100062001020956) (lf 44531361898505) (lf 44531361898505)) (node (lf 15503843527) (lf 6789140486433576091660) (lf 15503843527) (lf 15503843527)) (lf 2007157) (lf 4496719888)) (node (node (lf 94569074278532) (lf 117654187327540) (lf 94569074278532) (lf 94569074278532)) (node (lf 12470512451469747699730) (lf 6789167512429386874900) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 114852675792889672658419772) (lf 837765199141748782)) (node (node (lf 1062952877763674252) (lf 891802892548751396) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 942181) (lf 828752497295687716) (lf 942181) (lf 942181)) (lf 3457297) (lf 102258473926672))) (node (node (node (lf 4630585349) (lf 1080959575597105176) (lf 4630585349) (lf 4630585349)) (node (lf 138001394393267) (lf 6936741458422261956616) (lf 138001394393267) (lf 138001394393267)) (node (lf 16980517101) (lf 8707755013380910923826) (lf 16980517101) (lf 16980517101)) (lf 3408225)) (node (node (lf 29139004497941) (lf 819749693805723692) (lf 29139004497941) (lf 29139004497941)) (node (lf 99740291233317385788735498) (lf 747674509863337996) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 2023543) (lf 136350381572112)) (node (node (lf 466983) (lf 1135009369001033786) (lf 466983) (lf 466983)) (node (lf 1761367) (lf 828743701202665492) (lf 1761367) (lf 1761367)) (lf 9445872513900345131228) (lf 131952334995508)) (node (node (lf 925741) (lf 111057050353732) (lf 925741) (lf 925741)) (node (lf 1990851) (lf 1062939679261229092) (lf 1990851) (lf 1990851)) (lf 3408159) (lf 1116987273641295888))) (node (node (node (lf 2617319431) (lf 117654187327512) (lf 2617319431) (lf 2617319431)) (node (lf 11658900734476825231388) (lf 846751501300236296) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 16040943823) (lf 990893079266000952) (lf 16040943823) (lf 16040943823)) (lf 3277173)) (node (node (lf 10330573028832560988180) (lf 9298239971626505338924) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 129757137731786) (lf 7305757406889440149516) (lf 129757137731786) (lf 129757137731786)) (lf 13872528070710259515448) (lf 13087014936)) (node (node (lf 8633859947400709554314) (lf 738665112055087112) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 104576584825608357357961242) (lf 1062930883168370708) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 2056431) (lf 1135014320964337722)) (node (node (lf 33538661834789) (lf 1062963868517261392) (lf 33538661834789) (lf 33538661834789)) (node (lf 1892455) (lf 6936741474914936373286) (lf 1892455) (lf 1892455)) (lf 3424567) (lf 131948911951888))) (node (node (node (lf 13624500363) (lf 1116987273641295900) (lf 13624500363) (lf 13624500363)) (node (lf 680003) (lf 936823495189987336) (lf 680003) (lf 680003)) (node (lf 1153054011731837136) (lf 1062970465587003480) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 3539325)) (node (node (lf 10478164998020038557708) (lf 8855401021365870575662) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 1712209) (lf 738671707312914452) (lf 1712209) (lf 1712209)) (lf 16980599019) (lf 131954482479132)) (node (node (lf 59927477723173) (lf 909804096918732812) (lf 59927477723173) (lf 59927477723173)) (node (lf 1567305453124927516) (lf 7674611236765148987428) (lf 1567305453124927516) (lf 1567305453124927516)) (lf 3219847) (lf 94560952975376)) (node (node (lf 31339772796967) (lf 6124985639985762959368) (lf 31339772796967) (lf 31339772796967)) (node (lf 2040037) (lf 91265371242534) (lf 2040037) (lf 2040037)) (lf 3162439) (lf 1080981565829988368)))) (node (node (node (node (lf 1335431) (lf 837764092583575576) (lf 1335431) (lf 1335431)) (node (lf 3825639449) (lf 9002749773083725561864) (lf 3825639449) (lf 3825639449)) (node (lf 68727060930661) (lf 1062942977796112426) (lf 68727060930661) (lf 68727060930661)) (lf 3178841)) (node (node (lf 5435957257) (lf 117654187327516) (lf 5435957257) (lf 5435957257)) (node (lf 8486466157489704943750) (lf 7748371178268217606156) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 68727597867061) (lf 102265520603152)) (node (node (lf 1368103) (lf 131948912312372) (lf 1368103) (lf 1368103)) (node (lf 16309248211) (lf 6789203541226405904404) (lf 16309248211) (lf 16309248211)) (lf 114852675792886373586534460) (lf 95668451147822)) (node (node (lf 7449468971) (lf 1098968476817285156) (lf 7449468971) (lf 7449468971)) (node (lf 1892581) (lf 7305757420083579682852) (lf 1892581) (lf 1892581)) (lf 3326229) (lf 131948911755280))) (node (node (node (lf 2483200005) (lf 117653515960344) (lf 2483200005) (lf 2483200005)) (node (lf 137451571470506) (lf 6936777487219280986120) (lf 137451571470506) (lf 137451571470506)) (node (lf 15906676909) (lf 8707809056576439468082) (lf 15906676909) (lf 15906676909)) (lf 3514795)) (node (node (lf 10182836931262867980292) (lf 7896026213243641315372) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 129207314800843) (lf 6936741460621285212172) (lf 129207314800843) (lf 129207314800843)) (lf 7986798647) (lf 13086457880)) (node (node (lf 303113) (lf 981897974907617358) (lf 303113) (lf 303113)) (node (lf 135254360342726) (lf 7453331363877431509012) (lf 135254360342726) (lf 135254360342726)) (lf 9335178535360133824700) (lf 136347495456820)) (node (node (lf 1466419) (lf 134148203995204) (lf 1466419) (lf 1466419)) (node (lf 7852630117) (lf 8707755005684329529380) (lf 7852630117) (lf 7852630117)) (lf 3260709) (lf 927837185984806928))) (node (node (node (lf 13355786375) (lf 131948912312344) (lf 13355786375) (lf 13355786375)) (node (lf 16980091053) (lf 7748479262460251439112) (lf 16980091053) (lf 16980091053)) (node (lf 16040714415) (lf 1062952873400926268) (lf 16040714415) (lf 16040714415)) (lf 3408249)) (node (node (lf 6107144219) (lf 981880382318608430) (lf 6107144219) (lf 6107144219)) (node (lf 129757137731724) (lf 8117414146134136815628) (lf 129757137731724) (lf 129757137731724)) (lf 13872528070710125068344) (lf 136352529055768)) (node (node (lf 3020251173) (lf 909801897895477256) (lf 3020251173) (lf 3020251173)) (node (lf 138003407855819) (lf 6567788577942053109796) (lf 138003407855819) (lf 138003407855819)) (lf 8658067569) (lf 117658683703382)) (node (node (lf 64324987412517) (lf 134148203995224) (lf 64324987412517) (lf 64324987412517)) (node (lf 2023655) (lf 7453286337776762372134) (lf 2023655) (lf 2023655)) (lf 3440955) (lf 1116992771199516688))) (node (node (node (lf 9887652990688889487364) (lf 837765192095219740) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 178127595151426) (lf 8707854069482969071624) (lf 178127595151426) (lf 178127595151426)) (lf 7986896947) (lf 3441023)) (node (node (lf 10551960982613441822734) (lf 1116988373153349678) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 62128917192721) (lf 8707601874500905631764) (lf 62128917192721) (lf 62128917192721)) (lf 16846315707) (lf 878301994438541356)) (node (node (lf 95119232770189) (lf 990868890211549196) (lf 95119232770189) (lf 95119232770189)) (node (lf 794719) (lf 9002776810074652622884) (lf 794719) (lf 794719)) (lf 3293443) (lf 102258473893904)) (node (node (lf 101717107957927) (lf 6936642379230459625480) (lf 101717107957927) (lf 101717107957927)) (node (lf 7449976939) (lf 936839987864404006) (lf 7449976939) (lf 7449976939)) (lf 3162443) (lf 131948912312336))))) (node (node (node (node (node (lf 90119) (lf 1135043453861691408) (lf 90119) (lf 90119)) (node (lf 1107986675685277862) (lf 9002677715489687502856) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 16040960235) (lf 9003074048749571244070) (lf 16040960235) (lf 16040960235)) (lf 3178833)) (node (node (lf 11610988677) (lf 1116988373152940060) (lf 11610988677) (lf 11610988677)) (node (lf 1630279) (lf 6936642381429482881036) (lf 1630279) (lf 1630279)) (lf 16443662515) (lf 10938974224)) (node (node (lf 1351843) (lf 1080963973643681844) (lf 1351843) (lf 1351843)) (node (lf 1712335) (lf 6936723450620822208532) (lf 1712335) (lf 1712335)) (lf 2072701) (lf 107213927219244)) (node (node (lf 103915460010125) (lf 81370236354580) (lf 103915460010125) (lf 103915460010125)) (node (lf 106390194929471084095537232) (lf 7674647265562168016932) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3260681) (lf 131948911722512))) (node (node (node (lf 1335443) (lf 1080958476085461016) (lf 1335443) (lf 1335443)) (node (lf 16644513974) (lf 7674593206973476683784) (lf 16644513974) (lf 16644513974)) (node (lf 13429788193594314407980) (lf 9002839868166017318962) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3539291)) (node (node (lf 5570453523) (lf 1135039055815114780) (lf 5570453523) (lf 5570453523)) (node (lf 13960265864) (lf 6272640659568023879692) (lf 13960265864) (lf 13960265864)) (lf 16712114419) (lf 117660831105040)) (node (node (lf 1035927981531652258) (lf 927841585239539766) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 16443400341) (lf 801722103438393364) (lf 16443400341) (lf 16443400341)) (lf 139105067180221) (lf 107214597963828)) (node (node (lf 15973343398) (lf 97862910771250) (lf 15973343398) (lf 15973343398)) (node (lf 1925351) (lf 8117414159328276348964) (lf 1925351) (lf 1925351)) (lf 3490073) (lf 819749693805658128))) (node (node (node (lf 11074084997) (lf 102261024309272) (lf 11074084997) (lf 11074084997)) (node (lf 33539064438813) (lf 9002812823478508863496) (lf 33539064438813) (lf 33539064438813)) (node (lf 7584210991) (lf 9003074055346641010738) (lf 7584210991) (lf 7584210991)) (lf 3178861)) (node (node (lf 13745439023113) (lf 963864884700430380) (lf 13745439023113) (lf 13745439023113)) (node (lf 15906611403) (lf 6936777489418304241676) (lf 15906611403) (lf 15906611403)) (lf 16712130743) (lf 13086654488)) (node (node (lf 90068884532267570048622626) (lf 1080981565830070358) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 66526963769431) (lf 1098959680724041748) (lf 66526963769431) (lf 66526963769431)) (lf 1007735) (lf 963877534855512118)) (node (node (lf 133603213631667) (lf 1098987168514957382) (lf 133603213631667) (lf 133603213631667)) (node (lf 6778560549) (lf 8117504231320823922724) (lf 6778560549) (lf 6778560549)) (lf 3326257) (lf 1135002771930857488))) (node (node (node (lf 9195012228) (lf 783720896249823260) (lf 9195012228) (lf 9195012228)) (node (lf 1548473) (lf 891787497708224520) (lf 1548473) (lf 1548473)) (node (lf 8657969233) (lf 108857557303364) (lf 8657969233) (lf 8657969233)) (lf 3187075)) (node (node (lf 51129237020685) (lf 8855256906177794457646) (lf 51129237020685) (lf 51129237020685)) (node (lf 100949364644900102929432590) (lf 1062926485121859596) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 17249018041) (lf 107214061027356)) (node (node (lf 59926403964941) (lf 1098953083654496264) (lf 59926403964941) (lf 59926403964941)) (node (lf 137453652033738) (lf 747687704002871332) (lf 137453652033738) (lf 137453652033738)) (lf 17249050873) (lf 119859854442586)) (node (node (lf 33538661720085) (lf 6567671468958578475016) (lf 33538661720085) (lf 33538661720085)) (node (lf 16577781927) (lf 828753596807315494) (lf 16577781927) (lf 16577781927)) (lf 3547567) (lf 1116994970222805008)))) (node (node (node (node (lf 1106053) (lf 6442680344) (lf 1106053) (lf 1106053)) (node (lf 1515577) (lf 6789140484234552836104) (lf 1515577) (lf 1515577)) (node (lf 16040943819) (lf 8707691958588081111082) (lf 16040943819) (lf 16040943819)) (lf 3342673)) (node (node (lf 5301985295) (lf 131948911951900) (lf 5301985295) (lf 5301985295)) (node (lf 12027736550504384708614) (lf 6125057699778824273932) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 16846315699) (lf 95668450738192)) (node (node (lf 1351717) (lf 113256140750900) (lf 1351717) (lf 1351717)) (node (lf 1728595) (lf 8707610881700160389140) (lf 1728595) (lf 1728595)) (lf 68727329366077) (lf 95668450787374)) (node (node (lf 846771849111306380) (lf 1062930883168428052) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12987084341976450662480) (lf 9002812838871671652388) (lf 12987084341976450662480) (lf 12987084341976450662480)) (lf 3260685) (lf 95660598853648))) (node (node (node (lf 872488965) (lf 819750793317302296) (lf 872488965) (lf 872488965)) (node (lf 94905178124558541550600218) (lf 9002758780282980319240) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16980484331) (lf 9002857882564526833714) (lf 16980484331) (lf 16980484331)) (lf 3342685)) (node (node (lf 1220629) (lf 8855220876281263800364) (lf 1220629) (lf 1220629)) (node (lf 12175256455500754599946) (lf 7305658327697637818380) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 16712114405) (lf 13087014928)) (node (node (lf 319525) (lf 927843784262795322) (lf 319525) (lf 319525)) (node (lf 16376283284) (lf 828743699860488212) (lf 16376283284) (lf 16376283284)) (lf 139104664527037) (lf 119859854393396)) (node (node (lf 925743) (lf 103360468910140) (lf 925743) (lf 925743)) (node (lf 1990891) (lf 909817289648930852) (lf 1990891) (lf 1990891)) (lf 3490077) (lf 981879282806915088))) (node (node (node (lf 738671712145571973) (lf 113256140750872) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 68723570810925) (lf 828737104132898824) (lf 68723570810925) (lf 68723570810925)) (node (lf 16175194343) (lf 891813887195267128) (lf 16175194343) (lf 16175194343)) (lf 3285391)) (node (node (lf 48932092846101) (lf 1080958476085887020) (lf 48932092846101) (lf 48932092846101)) (node (lf 14832771213) (lf 828739303156154380) (lf 14832771213) (lf 14832771213)) (lf 16577781943) (lf 117658683621400)) (node (node (lf 129205167038635) (lf 1135039055815114848) (lf 129205167038635) (lf 129205167038635)) (node (lf 1549291054346977304) (lf 9002920916466635718676) (lf 1549291054346977304) (lf 1549291054346977304)) (lf 2105591) (lf 927848738104918074)) (node (node (lf 31339638579237) (lf 945870277333106768) (lf 31339638579237) (lf 31339638579237)) (node (lf 16443613413) (lf 1098968476817227812) (lf 16443613413) (lf 16443613413)) (lf 3424565) (lf 117653515960336))) (node (node (node (lf 5033271307) (lf 981879282806915100) (lf 5033271307) (lf 5033271307)) (node (lf 565315) (lf 9002902895471056437256) (lf 565315) (lf 565315)) (node (lf 17248952557) (lf 129749620555844) (lf 17248952557) (lf 17248952557)) (lf 3416479)) (node (node (lf 10478164980977407000588) (lf 9150422825756193669166) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 130855844045002) (lf 6567779561946705330196) (lf 130855844045002) (lf 130855844045002)) (lf 8389615675) (lf 117660831105052)) (node (node (lf 4094009357) (lf 801717705861644300) (lf 4094009357) (lf 4094009357)) (node (lf 68725718605853) (lf 6789167521225479897124) (lf 68725718605853) (lf 68725718605853)) (lf 2105585) (lf 136352529055840)) (node (node (lf 93091568025196665124454420) (lf 8707493781512778776584) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 2040039) (lf 846767995316830246) (lf 2040039) (lf 2040039)) (lf 3260741) (lf 1080977167783411728)))) (node (node (node (node (lf 1597573) (lf 783720896249823256) (lf 1597573) (lf 1597573)) (node (lf 3825655833) (lf 738665111585325064) (lf 3825655833) (lf 3825655833)) (node (lf 15772246187) (lf 7674692304856976687146) (lf 15772246187) (lf 15772246187)) (lf 3293523)) (node (node (lf 1140957193) (lf 102261024309276) (lf 1140957193) (lf 1140957193)) (node (lf 13893165191) (lf 6936714439023520940044) (lf 13893165191) (lf 13893165191)) (lf 68727597867123) (lf 13086654480)) (node (node (lf 125355869642914) (lf 1080981565829988404) (lf 125355869642914) (lf 125355869642914)) (node (lf 12470512453668770955282) (lf 6936741465019331723284) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 114852675792889672658288700) (lf 963865988708352046)) (node (node (lf 1062952877763625100) (lf 936838888822538276) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 876647) (lf 8707691955289546227748) (lf 876647) (lf 876647)) (lf 3178773) (lf 113254932381712))) (node (node (node (lf 1409392645) (lf 1116988373152940056) (lf 1409392645) (lf 1409392645)) (node (lf 138001394393259) (lf 8707628889501600137224) (lf 138001394393259) (lf 138001394393259)) (node (lf 139104396091565) (lf 9002902918560800620594) (lf 139104396091565) (lf 139104396091565)) (lf 3440993)) (node (node (lf 29139004465157) (lf 94564442865708) (lf 29139004465157) (lf 29139004465157)) (node (lf 14698537163) (lf 8707610877302113878028) (lf 14698537163) (lf 14698537163)) (lf 8121147495) (lf 136352529055760)) (node (node (lf 319497) (lf 8043744299713359953998) (lf 319497) (lf 319497)) (node (lf 48934106587207) (lf 8707691946493453205524) (lf 48934106587207) (lf 48934106587207)) (lf 9445872513900345131196) (lf 131948912074804)) (node (node (lf 7583670289) (lf 114355585286212) (lf 7583670289) (lf 7583670289)) (node (lf 1990819) (lf 1098968476817063972) (lf 1990819) (lf 1990819)) (lf 3440927) (lf 1135001672419213328))) (node (node (node (lf 4764803079) (lf 1080981565829988376) (lf 4764803079) (lf 4764803079)) (node (lf 12685107373) (lf 7305757404690416893960) (lf 12685107373) (lf 12685107373)) (node (lf 16040943791) (lf 1062950674377670712) (lf 16040943791) (lf 16040943791)) (lf 3309941)) (node (node (lf 10330573028832560988168) (lf 819750793317351470) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 120960239353996) (lf 7453331359479384997900) (lf 120960239353996) (lf 120960239353996)) (lf 113643749955258445950812216) (lf 131952334995480)) (node (node (lf 8633913990596238000266) (lf 846751500964691976) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 104576584825608357357895706) (lf 1098959680724205588) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 2023663) (lf 113260637192270)) (node (node (lf 33538661834773) (lf 1098992666073096272) (lf 33538661834773) (lf 33538661834773)) (node (lf 7986798663) (lf 8707628905994274553894) (lf 7986798663) (lf 7986798663)) (lf 3522871) (lf 136347495333904))) (node (node (node (lf 1155085) (lf 1135001672419213340) (lf 1155085) (lf 1155085)) (node (lf 1630403) (lf 8707800026287440527368) (lf 1630403) (lf 1630403)) (node (lf 1990771) (lf 1099008059235991640) (lf 1990771) (lf 1990771)) (lf 3359103)) (node (node (lf 221207) (lf 9150548926545760272430) (lf 221207) (lf 221207)) (node (lf 62128917192783) (lf 7305649324896429572116) (lf 62128917192783) (lf 62128917192783)) (lf 16980599003) (lf 136352529055772)) (node (node (lf 59926403915789) (lf 936825694683004940) (lf 59926403915789) (lf 59926403915789)) (node (lf 1810651) (lf 765702102512386084) (lf 1810651) (lf 1810651)) (lf 3227907) (lf 95660598820880)) (node (node (lf 93696104730989123407855654) (lf 6272559592575707807752) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 2040049) (lf 1062940778772856870) (lf 2040049) (lf 2040049)) (lf 3211591) (lf 1117010363385823248)))) (node (node (node (node (lf 1597575) (lf 927836086473162776) (lf 1597575) (lf 1597575)) (node (lf 8120639541) (lf 6567788562548890320904) (lf 8120639541) (lf 8120639541)) (node (lf 68727060930605) (lf 1062942977796276266) (lf 68727060930605) (lf 68727060930605)) (lf 3211609)) (node (node (lf 10035389073414974177288) (lf 119853210615836) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1712327) (lf 738667310608580620) (lf 1712327) (lf 1712327)) (lf 13724936103172250681444) (lf 107214866432016)) (node (node (lf 3691372583) (lf 136347495694388) (lf 3691372583) (lf 3691372583)) (node (lf 16309182611) (lf 6936777493816350752788) (lf 16309182611) (lf 16309182611)) (lf 139105067245805) (lf 107214061436974)) (node (node (lf 131403384971431) (lf 93464864260138) (lf 131403384971431) (lf 131403384971431)) (node (lf 1925349) (lf 7453331372673524531236) (lf 1925349) (lf 1925349)) (lf 3375385) (lf 136347495137296))) (node (node (node (lf 4630683653) (lf 6442876952) (lf 4630683653) (lf 4630683653)) (node (lf 137451504287914) (lf 801715505026449416) (lf 137451504287914) (lf 137451504287914)) (node (lf 16980484269) (lf 1062947375842787378) (lf 16980484269) (lf 16980484269)) (lf 3539297)) (node (node (lf 10000416900) (lf 8855256905078282829868) (lf 10000416900) (lf 10000416900)) (node (lf 8634058124478159274122) (lf 765688907030675468) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 7986667575) (lf 94568939094040)) (node (node (lf 3825508361) (lf 1117005965339394126) (lf 3825508361) (lf 3825508361)) (node (lf 14430126278) (lf 846758099712180244) (lf 14430126278) (lf 14430126278)) (lf 9445872510601273245884) (lf 136352529055796)) (node (node (lf 32439284441139) (lf 909835982755938374) (lf 32439284441139) (lf 32439284441139)) (node (lf 7315693637) (lf 9002902910864219226148) (lf 7315693637) (lf 7315693637)) (lf 3309861) (lf 963865983540641808))) (node (node (node (lf 13356032135) (lf 136347495694360) (lf 13356032135) (lf 13356032135)) (node (lf 138551150198956) (lf 846751502642413576) (lf 138551150198956) (lf 138551150198956)) (node (lf 8855513644349823500462) (lf 8707854098070271393852) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3424633)) (node (node (lf 6107389979) (lf 95663954493486) (lf 6107389979) (lf 6107389979)) (node (lf 1695823) (lf 8707709956493916209164) (lf 1695823) (lf 1695823)) (lf 16712130805) (lf 138551552344088)) (node (node (lf 4094009387) (lf 936823495659749384) (lf 4094009387) (lf 4094009387)) (node (lf 1126020867820241098) (lf 6789149506826970382372) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 8658067553) (lf 117660831187030)) (node (node (lf 64324987412501) (lf 1062970465587028060) (lf 64324987412501) (lf 64324987412501)) (node (lf 1892551) (lf 801731999043043366) (lf 1892551) (lf 1892551)) (lf 3506491) (lf 1135007169977434128))) (node (node (node (lf 9887652997286160605194) (lf 927837185984806940) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 178125514752004) (lf 9003074032256896827400) (lf 178125514752004) (lf 178125514752004)) (lf 7718199347) (lf 3506559)) (node (node (lf 303139) (lf 1135002771931267118) (lf 303139) (lf 303139)) (node (lf 1513271053890756686) (lf 9002749779680795328532) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 16846250203) (lf 927848737165393964)) (node (node (lf 130303739125925) (lf 1062926485121916940) (lf 130303739125925) (lf 130303739125925)) (node (lf 778331) (lf 6789203550022498926628) (lf 778331) (lf 778331)) (lf 3318163) (lf 113254932348944)) (node (node (lf 135802102669491) (lf 666607516205088776) (lf 135802102669491) (lf 135802102669491)) (node (lf 8255283307) (lf 8117504232420335550502) (lf 8255283307) (lf 8255283307)) (lf 3195211) (lf 136347495694352))))))
set_option maxRecDepth 524288 in
private def p19056 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9c414741fb84c607ea158c273056107de13181f6822703fc08941c5820a07120e1c1050385179601f827e862b09d418a428b84e20a2a146c27105190a461388290862309d4188431384ea0c4a1abc37f06ad0b961c182e48b6f179c2db45e18bce17822ebc5e70bad03f631e80fc8b5f18f42d745a78c7a169a006c5e50019171e2f285c68b8317942e045938bca164a2c4c5e50b1117362f285cc8afb18c42be460d8c6218322c8c6310b21185e31886168ca3194c32846058ca618122e7c6610b9d186e330861a8cab19bc33646258cde18922edc66f0bb5190633c86408b0319e42c046238cf2188a2ecc6790bb1174633c85d08c9f193c32a462d8c9e18b2310c64f0c4118ae32c862a8c17196430546018cb218022f1c6590bc5163632c858c8c3f19a430f46098cd218221cdc667073515c633385708c23199c308454b8cf6152a322c67f0a95190e33e854a8c8319dc2a5439b8c820e6a2ddc645073516e6321839a81fb16e407e45b78b7603f22d9c5b701f916062d980fc801b1604006457d8afa00322bbc577001915c62b8800c8b570df41c686350cde16ac06d80f10cda13bc28b86330cf217640ef822c82eb03fc1de817484630984118422b84c208aa116c261045908be130822e86ab0dfc1aa433b87020cea173c38305cd0abe13982ae856709cc15942ad84e60ab218bc275062d0e2e1be838a870f0df41c3438986fa0e22688c1091a21338e0858d18822b041c08a4cc58922338a657c26f195d0f061e08cc49973098465c4c95820e32522bcc2710af104660838118822f041c08b4155821605520a9c10b02a50afe13c82be8257042409541278212049a0abc10b02ad072608681c8839704340e5432184f60c820e6c10d039905660858158853b09dc14e4d2f84ee34ba68bc3d11a2d34260858d089aa30f4c6744583821a160a6a7c1b3117535361e584b29a97028c0e085970179352606a8d478c6e168e33085a2824b049409583e5034935161f0812a9a8716a40784d41835a06e447189211a7f114c0d24d3d861a08a269dc1b90fad16d62da80fc9a7302f467e82849a6f0f2c1fc83a90965175633085d49a6b03944f74d3389420a1432bc5f10cad34c605182829a5f017c1f4829c9a5b005c1d18c849a570eac00f81289a53041c1f08c8d001e04aa693c63f01e216c62f385b0871f0df41c74d25889e11341dc4d238c6e197e330865e9a430f841fc4d1f80b634760228066850709bc01f80bb19fa0a0a68dc4cd05320d0a687c5690c96343c1dc4d1984f2105c1dc4d178096062c64245c58bca171268ac017003e019a689c01b00cd344602d812a9a1f0f9c1f28558838304140e04d0d89f208ea325c5690c95342e08483e1024d342620b807502ad341e2ad849d0a2d046e08383d3023534160d18d0388b6115c1dc4d018aba145a140c03b050133fe242832c8be318c42f841158096045267ec5f30b3b17942ce4cfb873e0e842824c7f87d231fa67cc3c907c213ca67bc56b0a7533d61378281877e0a02679c47b014602ec0e085978b92165a678c4f30ace1562677c4e109ce1562676c0cd017533ae03881488b93199c2e44ce9820e013408c4ce799ce0f141e08c7299cf2ed41de8bb699cb04f409b8b6299c702b419041f984c607e2670c035050201942b9c5730bd5337e01a828099bb0f340be8cdb8096321266cc63519af19bc2d54cd5869a325a279c4f509e60ee2669c40f08bd04a6084812898ff042463f4cd1879613941fc4ccf81ba0d5a666c4fb063a0d8a31dc63d0c7533062b684f3094a097429b4cb989e2037c1164cb78a02192e22685588b87046402683328b07124405681ca8aff077c05180bc8af30f6402c828e8ae719a42c1422988a611d20a3c3a1074a0eec1e683c907962e5462b8c4d18b203fc020857f199a312465b81131982077465c8c250bd217b40e685730af208a411985c30c9630342018147035e109265bc3cd172a0f2465b4ccd81fe05d60f48175022515fe2df857f0be232e662683cd04de2e540208cb8999715a429a4cc98a1a10a2663c5f50bd109f6137827c998b03fc01c81770225330e2008424998303fc0898cab03ba2cd40548c24850b09bc1424cbf8806059c2124cbd8bda32ee32c864a99730eec1414cb39966170a65bc16d18ad32d626882088bfb17f4659c6670bd132c604b8a4e995f0f0c01f8284995b11bc235855899570f140f68112995313441a04ca781fa0e2c2d986790c65329613a8479014a0c5a2cdc64f0b35328e26f84e30ab1328606184b901ae327e26d8c9d8b4e18f433143098612326e22884749933114c0d34c9784c6030425d81fb09b6174433c865a992b0f3408b4c93992605b40b589ee992727940b98a1a885701cc044442788560e4c2134c91880210a2647c3b908be120c2ac4c8d820e0452645c45d05dd14fe22e82f28a7b14f42a6853e98f7043463d4c898cce17f22fac5730be9185633385c28bef15d42ff457b8af618522bac5750bed321e30086590c253216083811a990718e42cac6530b2932061e4847498ff017c095466b8bb219e43354ac182da05ac0ae8ac098fb2f340b98a9e98f702a424381ca825b04241d481c7025931e65638a9703ba2b8213fc26f04fd00ce63c8c7b005e00cc5404c7b98f227cc01c89e298f300c401b803d13c9) (ReplayFast.packedGroup 6 0x33d2708c3bf04f90a0e1e182828177384405d4e1780ea105c15f4e158152384e24381cc9c23166c707c5ef04fd336e057832e90b70f4c66d480d901a383c42c837110b5383e1b6836f10c1383667e80b88c3f0d3c30f85ea9c171fe412887989c1333d439d8df89c0f015433d4e05869624526f6c47b01460a142f485f30bde17242ce8dec998b09ec6624d6d87a235b26c7c18907a2363a701c401102b0efc6f5480f86160bc2406c80d102a203a323cdd90c8d38061f08df49bff05dc3184dfd8bb608b26fdcdfb03ba077c4f94dfb93f207b4506458f8b36163a30bc6170b9537e6037807c9bef08cc0e64df583fa04aa6f9c4f90a6d37c60fe81ca9bdf13441a24ded8c9e070c2bf824b09451936053847f062d17361e38041050916ee2e685ba8b2f028c01f80bb0b2e07022f8c5f10c9a10a26f5c285197a10922f8c5f1195d37a61e88ce89bcf19342c88ddc856317dc1584cb399660a126f2c0a70ae1378e0618db31bc3327406a4ddf80e605626eec06d00f9376e0528479062937661a5834d0fe5191e3fb878906921ffa089c3c70082044a159c071080a0aca089c6470225375e03680809bab015c1474dd388fe029c18a45bd8b7a044a6e8c0130231128623d84a08b7b16f432784a09b9f09842778640891f042c08481a28917123c24541f7897606fc10a81f69b9b13bc28c4dcb9666314c0f68b929b170dac276855f1b1209446c542e5811a0b941c745738ae609fa64fcc9f01a9372628183629b2f157c6cb4dc781b613bc1164dc5899e08326e1c55f06d60e326e0c4bf018a07ea6dfc5d50bb936f65d4813d14c519d612586749b7712ec10d84d49ad703741b68d6b071536b610d8dac9b7305cc0b68a9495a32b440b58b96919b36dc466836d10ed36de1b5837110dd31f663e816d02d62b9a40ac36b102936d62768d5c9b6712e426b48bd8182030c45e4dad818236b26d8c0c31b5936be18c833c9b5b158c1a68d829903153427e850119020ee24a1c565083e13b41b585188fe31fc44a6880305f2250a3f8c7f105fa0bec49f47f18ffe0bdc3f84dab88ba0bc26d4c3c3050a127e32b849e9aff03146bf4da780e616b6206815481270c641a0409181b6098404980ed0122025c2d985a301a5024e2d685a90b46160404980d29b4b0f3c2594da388ba069a6d0c41502ad367e07880f701a5367605a80f09b3713b428c4925924a03c2172c2e50c0b181431c4d5b837e32e2680cd5b1a01366605481c89b2f0e2c6c5cd5b0a2d35762af8d5c9aff12fc0fc4d79991634246b34d4f803602fa667c92101ad16862d080ec95bb16c407949258b5e177a33ac0db09de19d407949218b4616ca48fc049011116ae1b885aa9227176411688bb837a0822448c2571afd1f5e03e873b8b2617ca39cc5f3050909ae3eb826b1122333c49087390ade247c17c873b122624941848253087222ea135cccf124209ac49285690e7509ae4488d4f199e248439c809b05ea09ac2b7891f06e20be456e8913061211446bc4d4f999e248439c82f51a9e244c22882ef0e720bd42b782c708e9353e39c82f9123d34ee280814f04791cfe6ad838a852f0a5c176473b84d61cfc39d843507da0fcc279837b0a75333e39c82fd123d242e02388e387a2321239ec6250c69191e32382848e731f5c4488d3b1a9e09ac490856f123e333c39e873902b606b447182291afe10dc4858d8b124935fe0a58d7e9b0f036c1258d869b2b0e3c6a380d89b27153c2a9853a9b2313f411d848b8916156208dc04d0235363e0268c849b1b15440d34d8b9b12112612584489b130dc42af838c9aff35fc2aa823c9b0f13bc1174d85881a054a6c1c38f1a8e035a653c1a1034e115c0ab46478b8217ca25ec50306cd112627780db04c20dc42af837d0c6618d42ec8cd70caa08bc11680f101e6146428b8ca700da100c23d80a3084a191c30a85c9073605240e084bd089219026c0c4bd038105460a881a29aff052c0d245b599ae16d233ac5190b6316c433a4d7d81be13c41174d7b895214d26bcc2cb05dd333e1868cce9abb35741c64d7787c204a26bac3d1022d333e69d892084d709ac6674d7388320b726b8c50306c935be18684749adb011c08c4d69887612c429a4ccf9ad2333a6b5ccd901e535a63eb81b304ba22ea2d0ccd70b41359e22e81a49a230f846884d65830e04526b1c57b0bdd35862768354999f333c4924d5f8716357628c8d5b8caa18d22e2c5c50b7535660268cd48b731904319457d8afa16e26abc3df1aab0f241fc4ccf999e22426a9c0891a8b00640334d33878634ca6a0c3c91a41333e120891f0fae157c1b881ad037235040d988e31242050c45d82570306242c11480db09de0bd46674d1985260d0a687c047191933e62af8cf386e20e2a676c1a7193233ae22d83f899c310e41144cdf808e33561e68118999f0e3411785e18bc218fa664c0ad09220732655c5a301ad329e28b83bd0a3132860848d0e992f0df465341258212049233fc1091a8919f60828cf28cf709bc67045c3820e170a33cc34b194119de0188cec8cdf086c64b466d877a3322334c21b19a9192e27a864a8ccf042467c466184de337a32cc40519d5194e2b784748c7b0dfc6674631807a32aa2f3c043011115fe01f857e8293040c0a442b584e60ad21c6c37d07190a261388288851f)) (q (ReplayFast.packedGroup 6 0x2e140468383119e0be441380b51b3e22fc11288d30ac60d346ca4d9f84c60304069859f0b4a168c2e885810b2a18dc0fd809f0a86038c1c64651827a04ec3d1845d0aa2155c3288dd91b3e13a2328c3cb0ca1367e2578dd88ca304f409d8267115e06d473281b90f4a02d43d585550aa214dc3d88dd90ca20bdc6c482250c6e1e9c2d180c101a503d61b88d8901ea18dc31a80970b46335c6cf4e0981ee03c24a6c1f5129a24b4726813b027a29444fd83cb02da294c5258ca783da044a4a6c1f504ce253207ac3711b12336407a494d841e1e8c22e894d044a04f46ec8b8502221ecc41388d3118a233c43980b5069a158c6534dd9915e06d40dc8e651cbe1e943d887ab016a15841a682f71b29329e17c8d94970b22e40d987d4929b0e841ce8555129a003c00880130256072c11d8ca6915f06d470447a38f861e8c3d981ad115d253621580890342006409245ab8abe16aa4a4cd2f0341218e4a6886306922522468c9110faa0be448e423d82c62dba0face6911a207d41e68aa31ca208f409a8e8a83eb07d4496c0431aa507d673488d103ea24b2505ca0b170a1de410a877a970b086c11087c894171f7413582130f1124b61e68c93028208f66dc8b9683eb39a446881f504792116422826b120e086c4204845925a088410a8844925b24b4109886283eb155c6b283cb03ea0b3c14f8343141601cc48f833294170fd474181b50366200c6ec878683eb0f2c3e18d6508ba0e7c50581a11cc2390c024823303ea0fd43f881b503662e145dfc78704421f520facb93142a2f2c5d88b6515f22e1c0f280cb03ea11ec2cb4a0b9ca2282c0a08b85972e283c0b18b6f1ca22d7e09b8b5e9413050409a8a08954739fc5514af7977e2bdc0ef8b849d1b33241064e8b96d605cc54747c3836a1f0a744c05f02513a1e50b813716cd3a161a687869d072f340b18b7695472dec0b08aa29d03058c5be4a0b9436058c5054e7f82e6058c5484e7d9bf6287273dc49d1b651f0e0d981a90f8539e63ea81ab11c139d61a684bb0182158c73a4e7786ee0c641954e75871e18dc739c5a30baa197c0fc80d503be135a738c34d1ad5394e2ad849d09ad234646883cd07ea234c1e588cf1ce22f3c72988b89ce30d344134e6f869a233a735c563069a0e3a468c3cd1cd20f2c2ab8e6507ea397c7358b9711a20a7c0a3834303723762736c825068e2082735ce650446397a734c2670479399e0dc87b0918f0d341a588c69ad3077c5ae48d188ca15542a88bcb037235a43d248cb905223441a488ca8f4706bc0dc87a29c9b01247264dc18baa3702732c1b90ee9398e03981a09cc310ac0d04d499a920e3a6b4c49d1ad2194272fc1b90f69394e2aa8551093a35a446a45b989e216e2726c0bf00420222127c37b0a6908f611e824e9a47348c1c7423d879608f2704c1b90f192db60dc87750f620d243d6423d8aaa154429b83cd047a3822041c4bb09b501fe041800300fd08f60b88e5302e2155423286510a26143c5e88bcb059e0a945528a1d012e393409b823d1ca22db2704c3cd0aaa154429b8bab1c12395c0b18b71073e01cc0aa819f16c2179c72ec1371421331e66386609c13382432888d49c13382446788270f66018c0d68a11115e0a9422e8ba11cb70be44624e09973611945d081b90a1a2e9c16782c1152e2e7c01d8e089cb302d445c465183721eda127c3cb0aaa154429b8e590ca206d412746518aaa154429b8e59079a394c0dc87750f622f341fa834d0f6911a631c865108d139661e68ba8914f11ec05181c2849f229c1278253111d229e491824d114d395e72b817102de2a8a72bca9702e62ea2728c39f073a394272ac0a31c6d394e46a88b904a221ca728c19f025200640aa4e4d8f1a1ea412587b69bc70d2c6f14c818aaa320214dc4c90535059603681649b6b0dac6da42e585f20b922d5c2450b5519f60ef867c9bff06b47264a7587b629d207fc0ff1bfd393e01d828499230efc6484d6986f635a2334c5630cd139260b38e48901f11444074dc78496371a140c26f0501196608186588c6303fc3184da7830a369a60bc16902ba305a726c1a90d15392e00a80171a49392603684030291391e1e1828485370edc1da802b05360d0a61dc4d1068530de1ed83dd0ab107e625d81f88c0b01cc0d242e7871a18141734ae5881e0afa53ac40707920ee24f6ca75013a026c4f64a7594ea025c5724b4b9696076c0f68c3a96972d440ee8b2496472c8c0ee81db16952c8e59181ed186d38e624581cc8da30db41c546cf8d9e1b441dc476d868e38e23b1c76306921db2722c4550771390e03981569c8315442aa85349c7f036c121856306da0e2c31b86330c6a197c2ec8cd709ba32e40ef80f09c7b1fac17b87f49c770be46e14e398ac636ca71bc47b038138d624283209c67121c2594e3187a638be02581189ad7158c6b54e2d869202e2715c001050938a6190832e9c0b01cc0aa483d907a381441f483d868e0d3441e494b9296229a0b2c16501d60202713c03b050a17cc2c98161129f026c6ee494b92960db44a74e2585c20a322fec5fd05091ce601d80810b261ce2711c40d088138861a9864c9c3f02a40e6411b82fe046a023c04719090a3602c83d9051924ee1a6893a9c3b158c1c58d239a46136a70dc0c30692157c6a4838a8cf3088c33c4e198bfa) (ReplayFast.packedGroup 6 0x1e626b845b00f222c444280f50dce113c22686e5070d01e626b845b00f2045c11082e58436235a08bc2e508b6045c26b4387870e0ee2172c45b1162135c03c834d0ac6238442288e7016a030438280d5092a167c6ec85d104b207e40df88ec83ef2bb40b18afc80f30d342b180e301ea15542a884430aae1e8c2268451089e045c107822104da1ee446c824100f20b941048d6b05521c1c1b388dc822f038c1a6856301ea045c74b824d016a37041b484dd04b2327c21a81f7154612a47258089004614d226ec5551d49135e458845b09ae083c110821b0aa209b407180f51cf2235c2ab8e4504121c4426e825e89af22c422d88df09ae2214441878f08a221ec43f8e7510f1135e0718ca1069a135a46fc8df11fd32860d987c091ff328407148df81ea32e4666871d0e3e23fc46f8d250ab6127405a8de31d3a23ca666c34d01c6135e2b18e9709ae06cc3e34cb981c623ec481834d045639e2650c1b30f1d327e208815297fb12e40618c9e970f05b40b58a8a96df0c746e44ad19b722b42513c5550aa214dc1698538922705b40ae8b189167030425d8e72916306d407148af915e39fa456cb8716dd22ae5e2812f17f9038e67583f701c52086513813d16c9207e09e8a288f6b0ea41d7845e8e0b030425d8de08e0309ec13b8def0e011afe2aa85571a4a3284086820c89bb071c6924387895207de2aa855103ed093e2af80b506e237020fbc435049d03b610687070681038e07180ed0f6903be121809081db038c45680ef1156154413682410ac636c407a85550886155c07688270eea1afc360844d08a2113c692881f05f20e1c172838f03ee0aa431982150bb2206c10481bd0e0e071c1b3881d1972208a1c3c3471d4620820fbcdb1104e114440f82f901c6205c227844d0aa2202413682410ac603d42aa84430aae0b941c78387055218cc4158259103a036c0fb881b0412244c38384f10e0903b62a8826d0482158c1a6822101d90e1e12085630aaa110c115886b05f20b941c382a906d20d946db40ed81c603d43d18e95089a114422780b501da3704748836906da3332077c4dd01de22ae07188a88a6b009469244dd81c622c2077c0e31d2a0d34107856309ae22cc05a820f01c603d42aa85510f46089c2268451089e03bc1208dc106d203b474884a9086a14d2076c8ab01d903be227844d016a03d42aa8ea71b820e2c12186370c6a168c66b80d901aa03dc07780970f5213747484ea78aaa0da4752c43519ed22ce07188b29ceb0be473a422b8ab6135a0fbc1bf0c6e18cc2ea85d903ee066c1154d479a8e0e2a745c31d056e0d7a741c049017d399620384409c8b042408682069c1310447024dd98aaa15441bd853889af094426b4dc1871618dc31a85a319ae382406a44d786e2127426b838a87b70f6c1fc49259b8e092c06d89249b631184675c0e30f45333666687ae918b0a4c750445988b2391245ec4a707711c1e086827b09220ee2382c3671045169635f86c10771150e3828707077113760e3823a86ab077c5c440df89e2037c1aa44d989220cba22dc0f508a633aa1c4c4dd0a861362071c4531cca116c22e85510aae3a0c1be8e8b1b62129c274820f044a3a946e088c9117a1ecc46288bf0692018c046826301ae167c2d285a30b02165431b809f0712038c4394dc18aca06e43d380c10f5a0d246ec8d830c6e04dc6e04ea58aae3a8e18d83409b63114c6d88e8288b7114c22b845b01ea3a440dc87090e16340a748c68d0d160ee26d8c4531cca115c22d845d01ea3a2c72f8e6b0c6e197c1a6856304463a446d881b90f5a12e426d4e919cbe0d347458e6b0c6e158c1118e931d4606e47484ea38d1a1a2c74f87a69d430c6c19e4db18f6623240318db09d231c243858e911d3f0ee474ec31b19513a2e3d58e8a9ccb39944134e839cce233a72fce5f11a50e1e24e8563070d151e0d981a90f890e1e1c384d78c6e18d432f865509ae151c6834c1f983e3a0a74dc4ed01ba145c2d8c5b101e137ee2ad8dfb09b91cfe39f8dcc983f05740b68c1e9583157c6c14aa395822a8a6fdcdfb0a3937866f084d69d33156c6e7466f823e19ba07ac3f301e93a5e0d981a90f7122ae0d682f9115522b63d881ad115922c63ba81ad102d22a63d281ad11511ed63da81ad11613a563c681ad10cd22ce3db81ad116539960da8e649d27197c0414e918f6622fc74588d31b5b018c6d640ed871e18d466b80b51a92365407b809701d9349e693838c8f570bf43d54e8f96fa05845524e8b9cb61eca73fc87303661e7273ec7fd0366233a3d5c2f70f552e1e0da8e5e8b43036c2d04b4b96962f2c57c81df170d07d60fa8e7c96df06cc4014abb96de2a540ae8aba96df05ac0b08b6e9ca3036c7284e6982c22a6207ac3c901e9398606081f89ca302d42d0433b89720cea6fdc6550cb937662b2838e9647030406a4af796462bda2d0c5a101a9367e25d821b09b5248649080d49907327406b4b8585ee36b2148c3d9052125360df87a8918f320c04f4651918e232a0fac10f1bf6281c0ed8a4681eb07d44a6812f01ea05b4560816b1ca22ada07ac651027a04bc09d87a308ba0e842a885570f6623141c1808d1bb209b412088cf05f2209c4398b85016a03d46cf88d5117e09641048e1f16660a944fd4dd98ca21ecc3d1845d118a04f4097813b10e6))) (q (q (ReplayFast.packedGroup 6 0x24a07dc29507060dfc1be893d05ea0a9c0308381127230ec493805d092a03ec2a2884f042e0f3c262893f1b76198c2d380d3063202bc1bb832c879f0e0c1be838112720dfc6d7893c857b2b7428b4295852a0a4c14a8e29057a0dfc1be83650eca1d9c17a895286cb0f2c02e42bd852a0bd415b829305d90a56307837d07021d743af837f128a017417a829509860adc16a83cf05790a561bf837d0702251415b82f5052a0bb215ec4fb07720af41b2460f87020df41bf837712890f0615b82d4831709e41e783c080bb0174307818a80bb18a40c5805d07020df417a827b118a0c643ae831d12a7116417848c584f618a40c5805d07020df417a8293052a1d7418e845907720af4177463186fa0e0c1c08e77127118a61c1837d070224e473b818a8c1f0ddc195435f85760d7a303c2b705dd062e1bf838106fa181c4a2818b067d181e1be837f0eca0e0c49e8381128a09ec02e82f50316231417844fb89f613fc1dc45fd87863ada264c3dd09920ee22dfc38306fe18c21e0c40b07710bfe01d85fd077506de1c1837f00e2101415a418b87060dfc1c0837d128a0a4c49e4177801601ea0bac9810c52267202ec3c905fe01741c1837d137605d40bb8607036d05de6448981059226d20bac05d1376062c4b8838306fa0f344c98175130e03fc2df860d01360c020bac3cd13260e8404d803902ee0e0c1be83010c1e164c2e08ddd078205d44cf81dd135e269c0548df685ff01740c583c913760f344c989b90a1a0e0c1be846502da36c417f48e385260a9a318c5f90bea18042f482af00060a121ddc38306fe3aba02ec18b00ba0f241e683bb0bd217cc3188c890b82238c4b28955130201044c8895d12c20b24192895101fe254a471c5eb0c120e0c1be809d06011926192897887770eec330896512aa010467a46318bde18b43188965133a258a318c3bb013a277202ec18b077601741c1837d04fa17ac30481b788ca0bfa02eceb311c6173432485e90be617042fa83c900ba34740db898e80bb0e0c1c0805100ba0a2c4e241b7836e18c275bc2851ac63ad61bf838108f20c42759c3c9079a266a4eec38306fa0c04241827c933b0dfc1be899c93230dfc1c08479132233d24cec50d06e526466b1831093030e0c1bf84010559062e4de818b13220e0c1c0837d13ba17942f485ef0bd617d43108609069e0c040668967133a019c021809b13013ac6310834e9d5f01bc1574ea581ce0dd2646c37f070202941894629991218a20c5c18b1379269602b828a91c70e0c1be88e2933b0e0c1c0805100ba0a2c4e348e38b9a120c180418b831626741c1837d0b9a19242f5860903720c02324c38306fa3a920c5c8e313020134646838306fa056c0be818b134a27842018465077e109432482fe91c7013404d803b07060df4180860f0c12164c2f58cf513c2238c0ad817f1bba269223fc47f03813a3e2b5826c97070bf417d890e8b8b040c2e24b21898e156233cc0630cf12b0e747816b02ba2b0a2dec5bd03da077459044cd899a0d0a57ac2371b4116f657a81df17050f161e285bc9d5b0064755c12b19313aa603181f48913123424485589d4f13242ac848d06893a962e6848305fd3a8e0bd8c949d170c14241c60b0bd9120624184810ab1130e27d8e8a8983130c26083b89d43131468c433b81860d2c19d4e9d87de0fd42794e95852636aa748ca8103be2a4a746c4c506853a2620582be891f123c0158e7f80b6069a71ac3331c6a0cb21cec39d074e110273cc7a5037222e273ac409088139ce1f683f309e539b61bd853c9cc330ec65483e91d1915362aa854d08e9348e20c8d229c9713247514e4184363982714c4c91d4137f601a8e469197134410543e987d23a22328c8cb0ca239b23b1c56307151b6e65e827c8c93182432446d38da61d8c36d46d39bfa1b4c1a5875c9bfb0d341a386ce91eb20d41a488f49bb30a4c61d4db9869624fa6dbc3731b6718ac2f64db18c12192421349298182030c49445c5880a171432c44698aca11a41c64d7b80b215f222dc26108b504ce5278b9502662f9a6b5cafb01962e52175c2eb19a52abe02b8055155d34ce01f8d329a470efc6734cf38822117a675c0ad065d16c627780db0a3316c428c45e19b1217846c34ccd879e38ca116ca53012e2b4a0fcc1f901ee08b2641c0c3190636ca65cc55b069a33ca650c221069a093a2e9c0b50182086c0df80db01de39842a48dfd0ba514d629a8d86993f0d2c6d94c97816a218a60bc25d087e0dec67b48c7918e0e325c6c56309720d1c691429180b20a42173c55f05cd2dd61bb8e28918b155c462845895470d2447b48f3869a0d2c479492581560caa47fccc91c2a0cb2473c5550aa235ea431c1bf12491cfe1b8873e90af218c473885710b9239e1a6834b128d215e1a3885691bf0f8c14e48dd95fa077c5c648d9890e072a46bc555030208ec458c41102b1220e01081cc90ff010470147118216041c0c94705832a08ec0ac46e789623902335c1bf1afd16e61968333090a12ca26ec0ab017d135e60b8ba102be2dd21afc37706bd116e25f84dc80f3135c22d807901c606cc3bb407988b6038c03c85468a6b19ac6e644dd86fa16e436844d78352038a03cc0e3035201e21c3c36d01ba325a08bc1731b3501e622d8079116223ec26b80f50e3e113c226871d070d) (ReplayFast.packedGroup 6 0x2b744ee401f803e1bd40f98eaa805300940148ecc811b080409540298d7a007c04680c51a2a1bdc01482250dd500a61d18017023200a437480bf00c608744fd8a0f03ce07b4524853114a5031600f836904ee09ec3758def0dd21bbc11080c30696018c06b85a30c6e1d8c378408d811a007c0d986e2811b1ba444886ed076a00a444881cd0dd6152437b86eb04ee09ec6f786f904420da412284ef0ab6127468386710cbe327c37740259d9a007c1b48ecb076a00a400b827704f600940798891018a03bc0e680bf022e09343a287270e860e0c0468245016a098406d84ef01e216a42d785810ce6030c68387470e9613141a2424d876a00a40e68ecb074609dc13d8def0a92345425980630746005c08c8029017e0ed40e681f50e561ca4396826b0706023413080db0186088c1a58cce822f0ed41d180170e821d342a48d15023212cc75440ef818a03cc448801f1d96045c3ad8755070603ba08bc369022e1d3c3948383011a09440fc80dd06ee1d420fcc0c104c616d46ce411786d2036c64b872b070602344cf863f06ee1cc471d872e818b007c76580c5011a1b32062c0f31122007c1b480c50d92345436580db0dbe092c27783b500520e8c00b81cd017e1b1c08c85490dba12cc2ad849d03ea025c15e40c59d96045c44880c501b61b2a08bc3830d99031644882630dbe1b2c12580c501fa177c6e381bf0d8d03161da83a307620eac13b827b018a1b3c1a284c50dba07e436340f3803e03cc3868369022e007c6968ecb0dfe02341c183b507460ec41d580970372026c38585430abe362431f8d150b4a093409d83770e0603744cf86fd0e02030c1a48d82849b0c3450a41179d961bfc046870d076a0e8c1d883ab0a860be42af88c700c61b02079c1b3003d00961bd8ecc803f1abc00f83ab04ee09ec34483670d6615bc01280f3022e1aec462820f193204ac6f782250d4e2e3435b41178ade03cc448869f0b561a5a079c2f519c100961b386b3004a0ec4768868d06ce1acc2b78689049a03cc31a811712c21a1464c8d3d0d12007c1d58ed302561aec1128cb90d6d045e344827b04f212f435580dd06ce1acc2b78369076a0e8c12c86bb0abe13b46c482f5045210641fb85190966336a079c6890d1a093413d8279097a1aac06e836919ae1954079837b0d76157c08b43678d123b2c3518369088a159417b838d0c6a18ec66b86551db21adc1b3868d083e1a7c25f824d849a1a5a25fc27b04f212f435589431dad107e2b28369048e3b5c20f8dcc86cf15b476586a3070609dc13d88910d3e1a1413080db06ce191425a8edb1d921a6c25f83450d4d3b6e1208d9d0d2d3b662b283691d961a8c17b838d0c7611141c1827704f63b6434f826106ce191425d84b90d3637bc353436784f209ec27584f106ce1aaa76cc891036a1a3276bc37b0d753aae00f83ab1d553b36014801704f63b3237ac1b90de93b562b086789da7007c1d584371da6096468689611bea3262769c02507623b460ab8d3e9d9f36242d5844881df1d0437c86df018202d410980ee9a1b09646864ecd817e0cb2765c45d04ee09e41794ec9844a09b22a4c2250a91358e63f8da2862f358c18b4ec79d8e07a44ee4ec79d8e2bfc0ec8aee9d8f075c0f58b8e8a6b092c29a4ec589060c0a761c36d1a4d35761b88d5c8eb3105411b81588a0b0d6c28245bd8b7a1d62204c40708121562650c34d0182086c06b4b5784a23282076c29909a203b257dcb5715f607745934e5f887a10c41dc48ad915a397a760c2c70665396e3d98e5b119d3afe0568ca88957129425583b89cdf39bc4134ebd842623a26f9c56b1be51f5e140803b0fad3aee04d80e500fd253e0b0894e9d73069c64c8eb781ea39924a7c03b129d37de2068df69ab70ebc6ad4eb3858e0caa74fc27705323a7a742ce850ff93abe23d81c296eb2dd4199418b890a062a73bc19700e6064205dc03f0146033c05d4e43886e06426fbc1a702a536fe04d8dbb807601b403e858b0b2618542f9814907260a126d8c3e918fe359c65a8d2e9a7300fc69c4daf88a2237a6cbc4c5068135fe1b6838c9af710340c28e42976f134410647598eb22eda6adc14d1a09347612281bf1ab636fc6bf46298c5234ba67fc3f10981186675885fa862b0694685400d84ea015c19b800d0c320c5256ec1dd03d207b458f49dd93ba076c0f38c2e93bb2d0c0ea8b2a935f036c12580f2934f33fc259457183363922090c5c9020211ec051839b0ae2048471b499f84c603042db4963871a1cf41ab49618ade09b24aac30d0ca5254e27c8cf6918b0974747439d873a355245ec24503f11d9e2aa85510ecb30dc668475f875e0734104447f814e11fa3aec2d71d120b723acc10f0b7a30cc0ed8b468e770e9c1cf83f88c5332a463f460f98760fa44654549898e08222a2c09700f9145e0108011017d13560ad8c94898700ec13f43cf8e7609fa1bcc10300da15c21b2c1011af50a563eb866083f308540df84bb09de156c24e81f90cb613520fcc5d10bb207e207dc3711b2d024e25788bc80bb0a5402e838307020df449c8365113203ec14c838306fa0e0449c884f1c960df41c1838112720dfc49e83191952249c24a85490a8a024c49f8dbb0cb619742e886551c8206f43ac875709f60d9c1b18ce306d20de411f8941125e092c28b4093898a)) (q (ReplayFast.packedGroup 6 0x60c220411f836606a43e3411781863522088c42d08660ee2084c0111a8902de2b78488816702cc1fb80b710a60d1c42640b7869224ea059c939109e0fdc6dc408f81523a0a044c3cb022d0076446836f1231005600e80150616114404484750872140a044c56f0039008e0f68b1c803b11a400f81af0d610056234869300461ae400f86a10896023c02e8027002a1a7412b8502802b043408480150d322edc1c680b30d4a1ad432d84b91d31005600f810d003a041c0848015023e06fc5ae806704c1008e05b86b1011e0bd421a837b05ba008c00a8111011102de222808f8a32023a059c10d02122edc1c686a50d061ad41a584b90442394a047c469097e009c120801f04ca1a1c35086810d5a1a741c1808f089608fc35480dd06da1ba434582590d721a4c6c4855f1b6a13b41738d8b0c661b6476184210836190424c86a3055602dc05983d706c91ba612b8026897f007c0d685030dd21a1c3568111097d1ba637987690d62009c00f81ab0e12097412b87710e6a16ac3a94469835a007a222c46908891b961e484408dc70fd41f783b88dbf0c7419546dd9756077c5c046d981ba258a1a9c4ed06d6190431983528d570f8408486aa895710541dc43d387a637447094017802e12aa36bc0171cbd1b5600b8cfe8da7005c6ad4093802e024a27dc01709f5132600b84c8891f005c24744c1802e1302367c0171ce5116600b84588d7f005c35f46cd802e29d2365c0171a051b2600b8c808d8f005c69246c5802e3412333c0170ccd1b0e00b8cf089e7005c27946c1802e323a015c01700550ee600b83b88d7b119470146bb82da119443f46b7907a09aa359ce9115491abe246835b06411aae00b8ca3082a024a353c50d084d1a8e0868107021207b46b4460d8c1a172a34fc3bf0cf51836306830286c70d8c3ae469b84823b1a28ac0730a291a5e2b68ec88d1f0f0c72742298ade08a21d1c07307451a3602e898a8d1301744db468580ba257a32ec05d13a5195602e89a88c8b01744d1463b80ba265a31ac05d12ed174e02e89d48b6b01744e445b180ba273a2d7c05d13ad16a602e89c08b4b01744e845a1842e3a4a2a1c24b0b61150612185d28a3b157c39f451b842a22ca28ac8d71c11093e128824e8303060421543b79ace25221d6c36d0c790e9602e89b0871b043408483b6804f1454281838d0a321ac400f810d074a04241d683f90dae1cd4031821d004e2884103811f0e91009e39a83ad021a009c083801519a202fc0fa4519835e007a28ac01d002a019a281cdff003d0ede1128206871b041c085838c827304e45b343b3821a04245db83b7074a0ecc1d682070da512fe35c85ab0d2512f66d9827c803f007c08581090341111622286ac88d30bf417d8756888b0bdc3504161952e05845b8427782ba05ac55e4213816a018c06c420598c22e9c0ee8c2a82230974083810b1c85007e08886fb003e1c9412e8107021610fc0c8401f8dca1c3c361801f0e2609dc38a8469192d0446109801f0e2609dc38a870f044e111200fc6c3097a007c13b8715076e043408383a50212042c5db8717040a083c11287230e1e12e41a584bf0e4a12cc277855b1ca6197432a85150a061bec0888e808a0712f410282250e4612fc392855b003e09dc38a84ef0e1e083c0868109176e1c5c25c86c30696394c32e86550a2a106406187110dca01dc72844bf8d8604340848bb70e2e08141128723069612f400e8015097e1bec12e868f00ce018c52f44bf8d8604340848bb70e2e0814112872306961c3c10780c3097a09dc38a8027020e042c00a81110dca02fc05a8aed02c21682102c10d02120812222c1bf0889007e00f84bd84ee1c5438782430dc9034e03180d2803f007c3724445821a041c108811116fd084e0da83f70e41007e38786c304261c9424a810d004e041c0858015016a02fc00f844515e6097437d816311ba10d40da8720888b042c0868495020e007c56e825d02ba1bea109c027002a111436180bf042511a61b8871c842709dc38a810d020e042410982250e261c3c0df80b515de04bc5814213821a042410387130e1e084c0df80b516391116391849d0e1d09de086810b04721c3c086810b0dca08fc38d80dd004e041c00a824104b2095c39286fb06de1b0c05f8d9d016a16bc3398277092a007c38e855f02c6366a13bc23f0e361b9413b871c883f14742a0851a876b0dc43b140838ac6020a1d8c0171d390eae01f8e0d050908fe086810b0a0608fa1d1c18115e90e3621c81908717155429c4367898e082a1a9c55f07150af62a98538803f2bb458981dd1635005e00f801685670874111826a84ef0db42af8e9a803f09dc00f82b3068e0d2415e42b3803e09dc1fb876f06961b5200fc01f04ee1dac1a486d884f7065c0c9825702b1007e13d801f035e1c7a13dc27706920acc0d8801f0d8909de13d8276868b0bdc222846884ef1a9c00f871904ee06c4186876084ef09dc68a82a6857b0fdc36e42b386921a1213dc27704f60cfa13cc4c709d1098609e812f143d093609d813516cd081e263820682cf0f0c1de8c6e823330940ee8c58822f139471940179a2a005a079cba5027a297a078c56d04d903be1df8660802f0e8c00b801f1a56046406bce87025e207a014c3bf02ce109465e8660804b0d4c159401f9d9a009400f8028818b) (q (ReplayFast.packedGroup 6 0x3d418680f5004a08a403a82d301ea00942298605004e056c1f0846f02221224240891f066103d607a815f02c205a40b181710259058e1738a1a82bf01d40ad80250dee03d607a816100ea05a40ad82d102c6057c0b88b7b14362ed401a824715fa09fc14f85f3179a2ef42c480cd00ae06cc032424780e6247a0b1c0f500ea0b3c16282d102c205a45088ba917362e7c5d3840101de17b465d83bf02b606d473e842306e222ba07ac0f502d2058c0b8815b00ea057c5bd82470855058e12380f500ea05a40ad8ba902c610ac5b8424781ea058403a8169001e012413b81711792286c04e81b50f3a094c12388050fca3a3c7008d0c84ef28445cd8af317520efc33081410bd22e442e483e11c0204ac6688b8103e6199c5d540f582b601d407a827707920f8425f86f11c4509de0ad8075004a069407ac02701ea01e420383e482c305840ad8075004a398c2f3424983c22be20b0c0750086016c033407582d201d40b781611cae11c4152833713c905860b4807502de2a640b4807502de395c1e48161081a0094013827713ca00d419b845308de0fb41dc8477090212242458aa5153a2a4c1e180a703b2391c2f485ef0b92193c757824909450cde0b4807502de0cdc09b8a8e866f056c0b48e57079205842068441004a067c1f084bf0de109de0b48e57079205842068025004e056c13b84531932146402d81570022019a13bc16900ea05bc54f8a9b036a05a472b83c902c210340ad844100ea05bc73e838506f62a8203ac16900ea2d8413b82a51cb909de0b4807516c239740b4802500ea32645d082a3036a05a454b809b1cae0f2401280751b460584206815b08821fbc1d38d09058e1bba03ac16902c200940cf8e57081a056c1e483e100ea11c4306407582d209dc508848302d22e840128dab02d22e7402b8271152e00bc04b8e5702c210341e4802707c20ee4012819f02b606d40a08b91066e122c2448b81174601d408280a7173e0e9c03783030c1615da241c16917422a5c13b8a11005e025c72b8161004a067c5cd8ba50d9a0b7c1778483058e2e9a241c3850602120c13f46cd82d2395c0b0840d0792009c1f083b9004a067c0ad84d70c1b12fc378844089af11bc2448628866f0f24273846f1a4109de15282a31a2205a472b8161081a0f2401383e1077200940cf8169152e2e8404d80251b562e740b08e5702b62e9461d8075074e06d413b407580ea3a2468482c716dd09de3f787eb066e02dc5d1416982da05a40ae8277183205ac56f815b00e6179c6de4277804a09dc26b860d193211bc1e48d7b08a6103401383e10dd518360b581690d9a009426b845304ee10340b58169004e0f2423783e1077212042458c7908a605ac0b4846f0792103401383e10772122456d848b158e029c2408ae108e22b64230815b036604f44f48d110a320a8c0f98d090dda183471b46f7804e3ae40d3843b00f21b2c2528a268deb130436144d784ee135c6bd840d02b60f2422082d3004a1bd4377c15b0dde15ac0d387670a711bd613b84d71af610340ad83c9088213e4012819f07c21bc66aa8cef1d1d1bbe7478eb889af056c13b840d079211040b5816909ae04f44f444d782d605a436683e11a2235541128e8e84ef009469f816904ee057460882d109ae05740b48277059630542e685e90bea1bbc0ae81690546304c7128bd51a220f8434b8d5487cb39941f28017144d0b9e09b8b6a825b284409b8b60804b056c3e183f70ade01e46b7815b0f860fdc03c856f07da0b9c013812d02c210d408882d30596122c2448481004a057c5bc8b7d0a22047a012cb71174e2e7c5c08ba3004a321c710412d881a04b43798df68dd323ec1a68834874f2e7c1708b9c82c305840af816f15210b9e37486f502da05740b4815b0de20b4460c8e091c0a0e9c1cf841519de0b9a378c6e90dea056c3788da71c1238141d3839f082a33bc32983f88de31bd40ae81690de21bba37ac16b02da05a40ad827715be10340a987c30de70f2401383ed0ade11ac37546f18086056c6a946ef827a28d2366c12f155508ee3da86cc825b0f8401385ad081a0f2400c8153077204b427e823a8ddb2b5c56a82e115b11bae6c883b88dd325843e146dd815200aa36cc4fb0d490b9613582e51059149e2938c368d93153c2ab847483c307840f28bca8d4f11943534469812611a21ebc44d07ad1ae65ca812f17cd1ad65c9812f17c91ac609a813b16c91ab624581ca8d53246c48c82f712191a9620982be8d473a5c45446a1999235c466241ed95f607b40ed8c408d3b1a740f081cf16491a7659981db18451a665e380e71535151601785448d27031436e8af28d1713241a1435f86320d7a343c23319911a0e17b87848d0305f442d466783be39522bfc57f19fa391a29cc4f904b214e228cc3e11a2211bc36483b909961562281c34d0ac6367c64e8ca081f713bc12580fa897f0f243338e7489571524590848b0955126624c84bf01a2033457844bf941e033c4f944999ad6285a234c4c109d101f6005800500f9114602d8d76888b0f641cd4433859a0a9a210c2a707be0fe220dc3a107f10c2e1e1830a87af10b423a438d8f0a1e041a3878886df003c6a74365879a38ba185c1df1a61007600e837106d6222a173c30d07f10a761ef829c8557011405f4261866e15e211fc40d0a5e) (ReplayFast.packedGroup 6 0x200a26ac49f035e06e43de87c10f762e143bb44cf835e06e43de82f70f81127e74281ad0dd111660dc885686bb1164178435b86ba0d6c16b448382460ee2215c0131a2510961db83e8882739bc4694405861a01c2105c2250415045e1a481168743007c35e423b88d608ea1afc03f0afd0a561cf86d28467005436241bb803e06ea0b7c4ff06bd055e2b5853882ab08cc1d0817b073e220c0ab4111806a0a52014c403005103b60b78eba816f03b461d40b384e61712039c4d11cc101c615183ed07ee02cc235846f0826242c084801502220f5c240848b016e10940aa845100e2007c2024071803e01c40398113025e2f7c0ee8c04816f00541f680b3022211ac2378481016e3aca1b1c2c70db20d8a212ce7f00ce01140b64413887202ca0fbccb502461c1a059c0b303ed101671486508167337c0594071983631a45fa8c6700e231aa1f8c30b075e2dd21f5c3eb025e2c240ed8bda80e72ddc0398bc487d72ebc5b18bad176201c45b9438d95e62e7c5d48ba1007e1af2059c3f7071a089c2b78c9b0452114415183f70d920d0c0b8827f016606cc0d682f90c190e36114845107e61b2400a86530d8e082c1c683e784ce06421d6cbb3025e2fd21c6c44d04ce065c28a81c71bbd00ce0198dca86170b6415f837705b907a60f481d917150c160c98233032d0b96244834085c32f9c09b8a4e85632fa40978b968493229444a888d113a225c68e889e847f12c43634025804a0cca11bc73d0759080e125851c83eb06d45af8a0e83c311bc216811105ce122c10641b5825e04f409d8a2083671ac435a41ab87e60ee2071c01f01c506a6524813d172105ce2808a2b025e28620b8c24d0d7105ae33481370a0505a6527813d1729057627b855882a7155429d413f9bce32fa098c3bf0db6109208fc13f026228a208ec6e711ce1b1a08ac55f1abd032e7458e4e80f33b1467a407396ce2eec5e08071880a01c417082b11c49017e6318c5b16820c2c61640258d5e0cba010c5690a6d007e0ad8025002a01cc1e4801f0f8614b42698c950042017c27281a508261b2c283847700f23934561816b0786127c13e4079803e01cc0ad87c300420094296805f082614cc272833280bf008400f815b004a01cc29687c30ada06942ab8eb70a5e13a2010c01f02b6009403983c9081a388c11f853304b2055c0088021017e0cca019c24903c2078c5a8401f804a099c00f811502b634fc06583f70a8e135455d82210d45007e012826700be01cc206846b08de0f2400a8c9907c20ee424580331a22007a019c2e70411007e02f815b004a00540398c9907c20f2420683b907ee11bc235801f1d4e120c4078481016e122c08e811508e23ab40ae8d290cfe2bd412c838500a20dbc25a836306d206cc08a803300e611c42308a0b02e2080c03c81f50b7a0f0c723867b0bd605a43048e1d060901e6215826b0f9219a43e9405f80e610340ad8025079200542d68d8502a6096465686d505ce099c039846b08de0e34008815b0792321408a81ab02e23a5c03c8546803f0f241f6840d077211ac23784711932017c26b801f046e35e208ac15b1c9a01cc235846f02da0fb40398015022101e624e811e80e7009413381a90ada04540ad8079192a01cc56881b5002a31f406880cf192605cc68f83f507de11a422b81a683531354012815b022a22b4133807307ce2b420aec15719320f847564115899e01e60ad87a307ee056c64a802500e601e41338ad0819706cc0d4877680f301cc0ad87a30ade01e423a82a50282324a039c02504ce032c01282e50c0a0fac0da801900e6398c0ae8125011e1522065c02505ca18141f581b502b6045448f85e701950fae2b6801507e20fac2298d3f193212ac0c0800f0cfd1816172815b07ee1e8a172c02504ce056c03c811505ca181448f85e7019606d4267c30d04510b960ad89550f4506ae50581ab05ca133c1108ebc899f133c41b452d873a14b4293839c8a0304f409b8b6889fb140427e86e28c2f0f2422045278a4e3552306c83311e623f20fbc65307ee01e20aec15b022a07dc0ae80cf183d0f1e1e183c71a462f4a24cc3cb090212ca0b6c48109120cba0b0c333065602ae0558e82819712640b680cb02c1182e4a5837106d622822bbc5570aa213a22a9cebf19690e162ac8cb70709146630b8dd28883102422044cf842a20ba0a9c41502a508f642e80b51145057611e8c0f02ba2e5a11ec16d04790e362408da482d70e340ae816b157d054e11b815289970dec16e44bf828204d45144483836609fa215c1b30ef1108e2a982350411104e75b81a4836b06cc0da8786880f2e645bf81df15e10f9e0d981b5177d007e0cc801f0ab2069c17383e702550f961b88e1a876b0ed42d08636874f160c19f438d9cd22dca1c2c4fd07710d5641f821b120907b657d81ed06aa2f3a1acc2cd06650cde6bc8d2e8197032c50280cf14f10cc61ac8e1685cf133c26583b884ff191c1c641f7922607da13bc4130ab1091e25883b882e72e1c540817315f9080e566816b1725068e6fb81a282e32b4c0b58b9882d3201c3ff824f0f3d009626a802482c736341364161966e29440668c56825b04b456c415f94462c1c0668bee825b026c04b8a5a811b0f9c04640f58dea1102065c0d101962d5203ac48b040610241dc402580ea009464c80f480eb))))) (q (q (q (ReplayFast.packedGroup 6 0x5c600f8017030207d209cc017003e060409c8413026504e600b801f030204cc09c834d002e22b209cc01f1ccd04ce0a38d210265047e350832a802f007c00b8171192a07dc0b4401787de0fd464a81f7098e391411d856d09d2093408f81b1094a1b0c00b86cb04ee0964136411f823e04e20d8c3f507ee1254146881910561dd441381b105fa205c14d8ca30a92121c365428d843a0982126c8b7043a209211dcc9502d107de00f823b03ee05c211dcc9503ee093411d41f7851a07dc11d429b87ee209c1f783f509d613f427d881d104609141b58d011b850a362b684e9098a08ee1fb823a84ef35dc00d875e849b08f40fa41f787ea0ecc465860f196a154c65481f71c26115c27e8ca2847b31fc7464211995231fc19f41b38276285a0c6c60f07d213340934181856620a410f881882e305c410e8211103504e609c8a1682e3206410b88b4818b212c49a8349126101c634d869280b7117446f4033802a15fc062803304ee056c15280710546010c215806700b6337c0b884e309ca0d9c46c826d030206340d081b3094e068c26f84e509c60f2c371835d07f6072426783eb02620ac409a813b16d505c621580c5079609dc152807105461cec20d868b09660c0c084c4f7182d0316019804300ce0dbc019804319aa00cc021806700b610ac151810907de0fd413b82a500e23a340ad833316ea136416482d3075e0bb42b6846904ce031416b81e711550426019804300ce0dbc019804300ce016c21582a500e2106c39d82770212056c151806106660b241768b7505360dec61d83430d16155c1e6848f09ae13fc28e84d502e209341d68267047a044c1c68bcd0a1e2f3a13bc92d006508f624e84cf0a020944115823d168503162de80c50d360e32019c2a500650866111821884c3007c73c423b803e2db400f8e7d104e0d2446442338fc21e643fc85ab0fe5079e06781b902c71f4c3bc83490f9d033e48e88410692245a01ec25d032d00e607185588067101401c80330212337c06782a3007a058c185839f075e105c11941639a220c2c15d873b0ada0b8a067c2770f4502060bd8162807b0ae46d5827b0f4500ce01980391ada00f4202842b058e0aac09d8bc515f2033c34c877303722042019c039081635b400f803d002a10ac0408c4b17260aac5998ca70226314c34e8033078a1b8c6664081810210141e483dd1ada00f45d8812f17e5020620283c907ba10ac08480151ada0a8c01e8039010215fc0f38bb915f22d945e285e50bd217d4146857904c20b7c19a8bc31d1208ec1ad8cef05ed079e16381e6810310141e483dd085604246b682a3003e00f401c8dab1d120b1c1a882ab03ce2a6c5dc8af916ca2f145e3803b0d3217942f485f30bde17d42ce85930c5a15e40408375001638b20f3c01f022604bc5ff8ab3003e2c3465381e701ce30045f688af09ca097469b43dd9a22089469040338066121c34e43c58a5e3a3a01eccdf05460f1401c8405007a36ac00a810908561e8c15c88c504ee10f415582c70b720d8e2b6818b87de11a201ec2a3078a00e4084842b007a0fbc1fa8e8d055600542b6818b0db20fc4651840f08d1062e20583630982062c274403d880a0b5c0848cdf078a1fc439d821f007a0c2c20d801f079235546908d1b093e19440b18183046509de0c9841704f505762b5815c83971ed424041c9881e09da0a8c6ad0392072c0a880e2878b0f1408482250072101466f83dd0a6e15fc3d182b904f6139476043dd878a042400a803909ca0fd41f786d919de038c2078ae50a660c2a1e2c2a3007210140848cdf0e760f146d5857f0f4609ec1e482c7087e16e21e2c2a3044e101461d842b021200e415582f6860738d45ba837b1a990bde39d841b05ee0c2c6a6830199a215ac28f8c3685ef3b041f842e38d4a2b9459042d791a22e0c3e682f70fa509266a380d881eb02a46754039802a10141ee83f507de0b642a380f50862024c00a83dd19be0a8c1fa82d9080a0fbc2a380f50dae15fc21585391c520bb401c41f986020c0c0d787bf06921dda0d1c1a3035a06e447041a38faa01760d787b88073005416c80f50862130416b843f0ada13a410786d709a600e416c843f05ae0da426c837702da2d2c0f68af70f6a224402e81a30372214417c885c83471e1c341877e80bb1a6c0fc86b30136068c02e82e30fd907e606281830341017602e81a304921fec3ed80dd03f1068e1a48e3c807305b401c815191221ed201cc477003e0ddc0b6844302a2068c01c8113078a31b20d1caf9179634cc5d84151803e1aa40a881b908ce1f3c3e487cb0ef21f4c3c8834908b50546491888f0faa244448e87330e6e24242248e3a81eb00543d180e30346054407a454785b20f7400a85391a21082e263820a8a73131c2b682250a9214e427484870dc50f76151842b080a0b6416b8d550afe151c1ee843f0686106c6d28b74860b0c140e64219843220ea2bfc42b0555151e1bd839c8a73131c2044039808200e224fc27f0372127a29bcd631b55120e0a6848289b313645ba403d828e348435c4039807200f4544433185b20cc416e441b8752106a012c02519dd14ce1bb86df0dad14b61f786d68a3b14740d781b90f8d0a6e14d8d1b0dad147640281ad1205140644d879d05f2228a27fc8ab09aa135e26b81af03721f1226bc901035a) (ReplayFast.packedGroup 6 0x2b8a0b0c03b13c504ce61d83a6807304cc00a84e109ce05841d880d309ce138401c416187ee0f240698440826700cc0998161048904e62ab820c826710d4019801507920fb4237846b044e04cc09c81e0826704cc069801508d60f2423783ed044e10b4173838504bd04ce113846b07da0f240f0846f01a611ac0b082010de604cc1534139879204e4100c40d0812080418a411584a604520b0c16104d20c3429380d3061a0e720b0c0d3061a0584180839c82c30c340b0429d84de09c46324189853a09aa0c1c37d07020e0c49c40d38066034a0b1c10d0925034e0b18183003a0b340c483c901a610c40da83ef054e36c421287071b2d0b3606983c908721082069c0150792034c218801d06c5034e23883c9003a058c0c480d2857b139469b4163887e058c21c8d37094e0054296401d887200720b1c43902c508c606d8230853b1f4c1a387ce852b0dbc6d7416382c60fdc00e80f0847309646f94233802a0a52086c10d0db9078600a81e08243077c09041e98ada12aa0eac37f06a5063e1e18e2680eb043403a41738696320a0b0c03302e6005419583eb031e10bc21d856b057a0d0c0ae848902c20c820c7c163073905ce1e4817282c700cc21e816305a210820b1c16302fe00cc21e801d01a505ce166842082c7063c6f48033087a0d6421041619a360ee20afce5b0f561ec417d88c282571b2c0d24125853e0bca069cd210369033e0cf8d76803b00cc00e40c59be20ea46fa40af826e27fa00ec01d06ce13941698160803b10fc1e48419041e00541b384e509ce13841128409015e35640bf81890b8633541978369059a0ddc0078583024a08e40d0833f186e33bc36b845f1a3200741f889ec803b00743e987fd0f3620043c287e30aba02d42a1401d865e160c1d9801d03aa0d140af8349026e1e6405a89fc815f0d9c27384e1081200543718e4b041e10fc1b384e5044a0fbc09580d7002a14cc0b180cf02e603140c1825706160dac494820f076e0ccc05780d30b3e17440dc838a818b0f5c062830b00c6288c0978a1082e70d9c272843f02c6005411283ef0256035c29981e903060fc41db817283d30d9c2728163044a0fbc09580d707e20d9c11284e5087e058c00a83ef0256035c29980cf03d20dbc6d1829d02e710cc0b981b90c15033e0dc80ce82c70d9c27384e1081200543718e4b083210fc1b384e7002a138420486e309ca0fbc29982250256035c00e816304650d163c0878b0ef61df468e8782846708cc3fe81af0f8108ce11983490fea06bc3df42338f0e06bc3bb41d583aa0d2470541d58f1609443b94163841e22440ea8183076e0a9c21982f502c605ca0eacda3034e07a42aa836f1b32124c46f8325054e075417a8163901a08cc1a487db10021f8c68e87fa803b1f4c3ea8163003a38a414983450f9904ae0958c7f06de0cca1b3c43f06ce356469b8d5507be0cca1b3c42b002a089c1b38459082110ae113801506ce09fc208cd4101ad080e3e987d90f22080c3e5438d8c1a10441c68836882318344798aa2803b00743ec433388660cca207c137025e2852202c347122d0fc60d681b911ea0daa1d9c1a30766301409b8a7a87d7249419943dd801e33521ebc89106d50f16446879105fa223a1b3c36719510e7e0dc839e87670ecc0f581df18510ece59381d9167d0eb640087db117a1f8a1cfc1ad11090e361a3834d10610e2e499892b0cd6251a1b5c1b9035a23ea1b3cd1b06361b5a1aec06f02210d6e63d858306590d461b88806868715441c542bd8a9e0af219fc525091a1412122cd57054d0816036811081670f6405941d583aa0812062c0c5114a091444b40c584a2090c06241e9865e160c03841d583d22f440ea8c44866f223c491824b12110c2e421885510c2211c68e8858805300a421c8016825b00fc01a89fc813b04b404d809d13d10c0e0a08135144502a60548e3885f332c456742f790e21e3417c886a85db164403f42e5945a066c51b42bb81c611d2123c403102905c625482468273346c1dc84c905c904c609881e303a62832098ca47039e2872076c13502822892014c3f7061a04c40148229030212fa014c3f308c20c3452780291892314462b8c4d006a04f467a8b950be633a41b28593166a03b45674029949e005c09e8b9506ca05ec0144131802e04c409c826b118a25842b7825705662194424885f102616ac17a8c9b02e1013e043804e82630c3409882a704520fa2098c461002e056c0da82e319aa003c008804b054e0aec09883fb05da36bc32942ed91c60c2a171ca51026e2fa215dca4b026e2f82014cc4d149e315c567802918190ac6183853685570a74153429b88ae024a0fac67f036906ce0b481b3028205a20dac1f5036a2822146cc37077105c63c4817110bd0936197833306ee331211dc2091a15086601a806483ef0f2c1fc41b18dc6104420a8ca283030fa41534133866e0fa200bc017003e060411d8133061a005c00f8c95030204cc1f98651054e00542b781f507ae3a7c63f417185f2214a09cc56f002a0fcc1f6821f04321adc30784d1195232d42298385199104ce64a8017003e060409980170e76007c3288139104e2064412877505fa05c4690821107920f2c18c8823036220ac108831906f60ccc72684cb05b60a7c18382bf1876006433f41b19052209424e8d8b1011)) (q (ReplayFast.packedGroup 6 0x1cec146405599aa003c272803119be0d940ea8c95079a065402a867f019e35dc69080850ade12020eacd3514c5015606681fb01ca025c5f88c5b00aa097a090c00d037a32541b2812102062baa090cea3001a06f466f8c9502b63354007812114fe31cc610809703aa35dc0cc8dba82433254081c25d01d3139475183cd19be12cc15e8485014a0a9c074856f04a61262074c21108490296239846d093100360188cd5005a0d941e68cdf024203a400e8a4518622b2417384e501ce3a8c6218c090a62040c03684b3064611dc61e80a5001a30d414f8c39079e253a074ccdf19aa004c0078c9506ca0f3406280e904b6075453f425b9c26096c04441d5826e301a074c0e902ce063e63180e515d5059e0ea84870112236429485210ab21afc3b2412199aa004c007836519be048412080e505ce27bc06281fa824300c466a8013001e0d9466f826f1d46059c0c780e7024227ba137c2e714c6316c56f8275018a03345f880971c0d059e018836519be3a8c0c7812102ce29f20c7ca4518622b2460480cd0786025c0c7867b1872015c14f8c3482cf3a8c0188cdf192a056c66a8013001e0d94062812114d627bc51b82e5195e063c2f48a770c2a19641608a70824333540078013018a3a8c64a815b06ca337c06681fb012e059c036812083f704dc55b4121819a031c18b8121156d059e60e8bd702430f0c70340c7862e0f0c088403199be3354009800f006230fc062820080630d9457380e518ba337c53c809701ce31d4107803118ee14c427280c7016a1e2c20f86710cbe0e243c440c78fb237ec135403195ce039c07289d913b631bc0b381df0061017e1e18dec80a7033402f403184de11ec01880a3195e0a0c2f485ef018e172432783430942128c2ad805281c300fc137847b014609c414082831a72142c28485e90bde03842e4864f0cce0d0c25080c11b0e12ec2ee85df0bb6175407e854b03f601a41fe812080a7036c6e686750a6a19cc1bc805301f903a61d880e901ca2ba21d8cadf01ce317a173cc2d01ca2b2214ec47b1a9509de201821c84eb0ef41e18c5a84e709c41cc82e684e30ef4251865705010876232881483e309c422241ef83e207bc10788ba84270ee427984090a7507fe0f98666820b09d408240038786000a0f4c3bf198507562ab81fe838709644a941bb84e60a720bec2771a1505b608581e882c3157c0ea412b802a04aa09fc21d04250216085848280570214015410d8a2e0432025c033140e04f457f83cd009638bc546404b809600cc5038141167204f457f8137162205e40cc83cd1a42139c1f0801f168e0ecc5ad83bf012e04446dd806f16362d3c671819f02d9049e0698d74809700cc50383b108c20ecc5ad801f00962a340198a07005e025c5a3813f163604dc0a08b1116720f847518b4300962a341d98b5b077e00cc5038097005e007c23081611bd604442f485f30bda0e6400585c90b26171c65d807f084e094412581c3037600740cc81fd024d04fe1df813e80970edc57f804b07662d6c0198a0708c20f345a3817d19090ede019813d140d0ece0198a07028200e459c417d877e056c01a8deb08062c6c0be83b1827a2bfa1d4ccef002d0e9e160853e839f073c00e4105820a37921cec5510aae11ac30b438f94a6077451d433f867e2d120ffc54f03fe1ab213cc56d044a09e21c5c0d3007200cc00b433d89920cf208ac37102290e161f081b486cf033433d40bb83a202ea00ec033148e007409e8b8e803b007466f8a46803b00740a08c2682f30f746bb401d82f2007464a41799ab2337c5238c4702f230bc6b28acb192a3a8c0ad8c0b186601b404b832a82f30d945958cdf148e311c565817901ca30cc1df86610be6164c04b807e86b313bc1258d5c82c30a143308160824b0494177435381a6065a1a4c4f502b10a36294852109020a32010c54d00410c5e535830f826e2fda17bcdb30509085e7428802800711e40058003062e0a1207bc809115e0d4c17b878d10e2085c43b80f710da030c1a6806304462b0207bc2f70f1a21c410b88770abe0d341c786330c46018c1118dad158221a407b8ca906320c3c43788cd1ac1085e45782170dc21b3a10bc3590692085c43a822310e2158c071838f0c6e197c26d84b50ad6156210bc34910e2038c370856707622c8443480c1042e0fdc6778873002e159403083591b050d2643880e30dc20d341a4887510da159c1d884c50ab10d663c6887105fa21cc17bc80905ee21c417a835910da3a8474a8dd910ea219c4348563069a19ba1acc78d07ee21d42b1867886a70fdc43a435183be12821a3c57707b5054e2a88152868b144c214434383be229a175c3e305d50cfe0728ae28667103c410432b877e0442190c3ef19e633ba185c3c719cd0c062c780b885f729fc0f58a0485e72d140f58c7285cf0ef42f842cd895a39b214ac40504d5097e01a8573043100962728024848b0d443ff40b784be00e418683f7002a02dc122414f829e064205bc229030215bc1f983ed044e07fc166844d016e00cc14a82a6859b0e1405442958ade0a5423a425f861a00e41fb8229030215bc23a82538272089a0c0c451030109161868039002a15bc197865307ee326c226844f07e60ee4383831b044e00cc1538d2f027104be6728a13025e2892100ca79026e300a0f0cc1d00da) (ReplayFast.packedGroup 6 0x322091c10b020603fc07e80c9024605264b889bb137205d416289b48247059c085810301fa05244ef815b131a35644cc80410245056e07e810b13be040c01f81238246056a0a4c10301fa05241528964829303241e1814882cf03241e1810b01fe03f44bf897d029312f44ce40d181a200d408180c902ce048c0a4815b858a272a0a4c3c302b5034607e80c913b6052406889ad001204f44cd416781920f0c07f80fd12fe25f40adc2f7133905261c0837d0c3e37f2091ce191301042e08180ff01fa032416782c112fe25c44ba89810c0632242bd85e9195e25a475a864882071a2408180c901fa174c1de80ff0c6a048c31d804102160a12091c0ff0c6a040c06480fd0ba635643468caf021717a46448981059216d2081c0c901fa174c32e8689133a18b42f785cd195e18ec6ac868c81ff03f4064810b0ba603fc32e850d02061a2207fc10b019203f42e985a5077a1a2401d82850bde188407f81490c7503fe344803b077a0a142f985c1024616c407f83250d1905261c0837d069e337c6ac8685019a1a32091c68900762642090c319030504461c183810521042e1c1837f06fa0c1c318893c81fb032407e80d3021604441c1837d060e007c4614111878618d401d82ff0bfa16d42d8840b058e1974081850707921b941ce801507da11bc24483b8821703f41c183810d1225c4152829f12b226cc02b828b0bf2180416183bb136904161c183810bfe32242ba85e91c560a2a081c37f06fa36dc34740fd819203bc1bf837d05a20b2c16986450b6a1a2432e81b70c06322431685e906e632bc2e685110d1a18ec6c783a481df007c1688da7030a0e0c1bf82cb191623046bd82d31ae1032606489e10b5e0e0c1be801f060e034c46140c98b5e0a7c4e380c907060e0402b828b0bea17a407789bc81d30e0c1c089a48193259c15285ae80f70af4295807a818f048c6e24023880e008c02581db0039008e0ee8022818b13e460b40bd802a332c32581708173067c35540a7821606c204dc3711b1233644d7408d8f6a1222044c141026a27d203ec1d703b2012a03dc7650a460af2032c1eb0a1e09ca023c0471675017e1df8cb30cb1011e023803313f9011e09e8af3079a007c01a804716820efc4c18985004e19842f485f30bda17242c485931976017c54380970a8a01f403f8df91bba04dc003806b00d22cf458b8b070432105c1f0814107722cb423b8cd5001e19fc700808d03e62c7c0e281c1167e03242c08d430b6603f42e785df03de08bc1ff866c80bf04f41b28af2808f00e4596813b15e60f44069805f008e27f202fc03902822cb202ac01f1b7d014e1108e7a806338bc0ca400d82660932004ccdf19aa003c009800914d6003461880c5061d0036004803118e60d9464a8cdf14d6003466a802d1d46015400780c718dd00c61b28c95001a1394029825d057a029416e400d86ca00245718cdf14d601540068cd5002635641e68c5b0062019404b805f1862075c3c8406598e2316c639853d05e6144444940318012316c1b28cdf00aa003466a8013079a00c40b38c3103ae2b8c53580970f2100c6004836515c6337c5358055001a32540ad8cd5001e31cc04b813717ee19fc70081f31862199c17685ca8013337c1b2800913de003464a815b19aa00b400780311d4628dc0368dd70e72162c1c98615029206646bb82e480a7325466a801304b614c4074403199be00240068d5914c600c453f82fb00a61e440d681b910f23264447405380aa003466a802d001e337c33f8e0103e60a74522403186ca32540048cdf14c627bc02a800d02b633540168013079a139402f8a450146075c05e85990bc601942728365192a065466a80111ab20f346908053006101963c8809b14ee095428380a480bf059c70981c3011100c64d3815319ee069c68683488013335402f803119be01540068c9502b600b404b80090401017e018836503f500c602a800d19aa003c64a83650cfe38040f9803115ce2b24066835f01460eac57583950b2e075c0818ade8013033402f8065000e0024180807a80bf161c2c2859b0b1a05dc05c4031992a3354016800d012e056c0184055801a32540ad8cd5005a0d946ac8cdf140a2d14545809700630f3c03f400d86ca356466f800d140a2a2c04b803080a70f3408384e5042100c66ac800d19be28140188137161d00c61e68d5919aa003c0068365151600c45a08053163232545a2867f1c0202346bb80cf03e62ca4042847700aa2d245aa805f020a2d4c05384c30bd217240e282430381041624284890096139c0ec8d190311017e314829f066101566ac800d00a62c6464a83cd19aa003c33f8d77010a38040188b2919be28141b28a8b168203ac5ac8b4502b600b4143805700aa017c5a6806f0a8a04442c583c3020a012c2428b5280bf335400780cf1aee0f8400883cd020e1b6467782c10452348202ac3a71b55014e1b28031192a050c0ca403186ca35640068a8b168a337c5028c9502b633540078ea31632025c6dd8199033635dc587400d99aa00b40078c9506ca356466f8031001a06f402a849500be014c75180c714d6077c23d8caf1a6617a426985c903fe089a063c1df0146056c06686770cfa166c0f985ef0cfe37f40fd81e1012e031a029c05303a9017e0ef805f067d01561b2812100aa063a108cd370ece))) (q (q (ReplayFast.packedGroup 6 0x2402d807103cd016e133802d801200cc2b6826d036a0e1400a83f507ee005c12b802d09be016c0be86c080b702e414d81a4805b15b400a827909d20d1c6858315029a1302004c38b006615b41fb8cd50026016c0bc820b02a200b400482e3026a0504516402d82f235641fb80b3005a03b40578a3f149613940378a6c805b05e466a802d002235641b283f7020e019404489f913c627d402f89fb19ea17a430a81a30ae201f44fb80a7008d01960bc8cd5005a004464a8d5906ca041c269806501c203ac51784e5145202ec51040eb87ee04d402f8a5313e233d42f48615034615c403e8a3914ca029e3ac832080bf0fdc00f81cb09be139405386e3146607240cd805f1499038600e8a1f09ca04d451d4065803e32bc06685e913ce287c30a80650ae228f40bd8a30816705e466a80111ab20fdc1f783f5020e134c09b81410166334c36c8cef19462c145ec8beb17c2033623d81028167050409b817919aa00b464a8d5906ca007c26980b3077e03ac27280cd1506038458540eb803e2aa40708be2819b0efc09b801f019a2fec55c80e1812e0d72066c3bf003e32bc2f485f30bde17b430a85930c9e32ec07e81e9192206e40d7850f1bf203bc555817b154d02ce0a0813707ee2f840578bdb09ca2fe4037c1df0345016e66a802d00260044007856d192a35641b283f707ea041c1c5803309a60664075820b034e08cc0a885570aaa1b2c23b80e109ca0024249831b063a016c15f80b3015e01bc09b8bdb17f22ab45fa81df012e03343bc406f837628945338a6d14d228fc4f5810107b201641de8401014601bc2be40b3877e0a142f480b301fe04140808111020629cc0858a6e822304045218a41021710040f84105945e287c081c1df1a6503fe1df82850bde193c2f98593003e04dc07e8e03037237e455a8aaf06cd03f65ee835117f503be32c8e49156102ce1df82850bd2185400f804b1b52143c023817b016604dc5808659161502ce5008a0313ea02cc4fb40e181c209b2075cc9511223354007867f0a920f4c13c40af815e2c2203ac3e1079201d2074cd0f002d039e00f86a681c305ec0d040d589160c12068cca90d0e32d2064c53104b223fa050c0150d8d000600080e08127000449040918002373a033c001012101460008642808700042db403f8002152a005c0010c81001e2b18775069a030410d84bb000e18dc3b1836900161edc07b87a5016a03546f0859f092a17440ab894d1c81002e67c80f6800f158c1a6851b0f4900161c582ba80030004002829f0b49000600089c3000b00140648e31007e001c14f863a800f00fc0288007053e1a12003c007008603340054051854600fe000803f12b60a942d4403f800216a40038043007e00141c0837d019a0d3c30e8621191217bc14283bf138a03bc04989a1036e26fa021c00113661a2415089590142001c066838106fa3ac43014007800e00044c4829f0d19001e003813d0086000402882a30b510146152804380021a1414f895a80170e041be861f0b99001e0038d590c75001e0008d59053e2652000c043000202842ff8575001500060028043058a039c00085f50bd2001c2fc860107060dfc2df83930559001e70889cc8003001402182c507060dfc1c080e905160a24003800107220a142f48c89055e0a944ae404381ce00141c183810d12174c1df80d1008609f42f485f50516014403340e7800a0e0c1bf838105a20b2c34485b501ce0e4c1c882ad0bee0a22073c38306fe0e042df81050516001c15740d18d121a141df8cc701d1028600282d1058a03444dd4093858a0012005c0fd0d1100161bf837d070602841bb801f0126002c1c1837d060e03fc46180d30009024e20c82db056e024c090832c800b024c002898f01ce277a049c0eb01260324194832706c103ae1bf837d07060286050893c8127002c18380eb01920c9c0888ca907060dfc1be8927127a1d5c6e4816f125e042c19e837d070603ac064832702220dfc49e8dc9125e05bc3ab8ca9124e0a640498171020504461bf838106fa060c15b8944821703241c1837d095e12c4081c90f127e22f44a040eb8582002a050c30700170324081868d0652040c346800b01920dfc1c0837d1ae6174c07583a51b1e0c9c31d85b10b9a17a430883130c9a028432a8c7b1c2632a46e4894481d735cc2e9865d0016040c3468005007603241bf837d01d60dd4317862d0b2617bc0b285cd0c8a046c31d41038192040c2d88323000a002c01d837f06fa197407383750c5a383a081c00500163234309857b0c0218ac2f782810ba60dfc1be83bb0b6a0b1c752865c801700140058689130e0e0c1be83071132039c1c1837d13720dfc1bb893c81ff0e0c1be83071131002e005868881fb03a407e400b801603f615289588017032409e8d51132500164b8800512e6040c07f897901fa25a431a80c907060dfc1c0810b12d617342f48c890c221934188831312de0e640058e1506b60ad46e48ca912ea0ba449b4005822217d42f485fb0af603f44b480c906fe0e04193897906220c4c1ca80050509044607e8969022203a44b68d1f12a1042e07e8d5912d1040e07e89690652032207fc0fd12d20c9c06440fd92f618d4152829f12a225cc1c0837d019a186407440d1930226d2064c10b0192034409140c98216040c07f80fd0292) (ReplayFast.packedGroup 6 0xfa03cc491015a1c1c68d8b7480ef298c52d8a5507422962020ca5514c6296c5308005142204b467a85ed19760b7400f846501ce091c53286811469001652d8a55008201dc531813b1492012c532800514c2391c2f68cbb01cd001603c8a5b00ee043c531819708ca001203cca5514b601dc53182c90d76296203bc03900eb04ec524406f86f60c341c580150d9e0fb436480bc8053337c0144067816a090c033406d809602da000c1df000100c6018819080bf2e240e98bce80b7012c07840178096005c4628d368097012c272805b1a6e1394008405b8096009c272803907960dec254856b1b26070c10988ff07c20834113404b80f613941e5804b00720054113826900b614c4186811d08e9016e24c80a508a6060409c405781ea073202ac4c71a1501161b481c2806b156c33c4021803e3b3a008c039061a004400381911cee065c0108015044e194c45880350a2900460108cd5079a0d94008830d000e00e41fb854d032a089c329844d116202840e38704804302dc010845307ee15bc24c4021800e10dc00a80208047086c591401d804600740f1804480a30d54135404f86ee0f0201ac1c7029e00d2026c65f00a100b60168118809703247194049879a3482022c1d303ca2bba00ec04b003a07440114021861a15a40108475095208fa01dc36f021a003e007804d0092001c1338352801f001c069800f009a01141c2400f800e01240268193032e013c02280130022003c068805b04f6009402f80cf00da015c1fc81f700de00bc02a803b04fd01be0d981410262079a036c00f000e01240268193019e052c0098e1f01aa15b420d405f809a01140da405b83260ebc0a68305025200a4103873a809f0134022800f009e07d202bc56d0d2e15245908235015100d61f681aa805f00bc0198a4e805f015c01780351a2e315a01ac057189a00d400f802f00c20efc14285ed1976005c66e8187181a31242018345043a31541678c5080af01840d9402f80c205a400f802f18ae034c074402f81d21064567802f00c20be402b8c4f189a016c606829f026e31445f3846500f20b7c02f405b877e081202bc06d181a05ec624806f00ae018417c8acf005e26ac626805b077e1a7c330881500d601a42f485f3072e17d42c9828f00fe030c072809280df01b4606817b00c2051c23082e101e23482036c06105f22b3c036805b959e0cac626405583ce051a01dc03b045a025c56281dd152900ee1c78a0e805b078c0e7402b8a3211fa012c56f071634f2004c02d004a2ccc1868307054a0f3402d80091a4100965978007004a034c59b402588ca00ec0158b15004a2a1409e8cdd15e100ae015802d806600b44fd402b805600ee01989fa8057007c01a802b04ee2cda015c0251a2e2a12012c03313f6026401d807705ea04f457880251662015458a802b166e01e409b82df160a017e198862880ab01540cc819b07d22c12012c03313f604f45788025166e017c01989fb027a2bc402a8137033205e4582405f962a00ae0bf8006804b00cc4fd8057003e026401d807705ea10641df8cf5043a1a7c16e80cb0bd217b41cb83690bea32ec6ea8e1b084d001e00c801f000a06e43d28775000a1184456821f003e06e43d8856101c60d3400387a7004a1edc2b580f7016a2ff43d684d10ab2057427c87af1c7e1ea2012c01f000a06e43d88461115a2d5c07b40058032007c012800511a600ac45c821f01ee096446a88cf082608aa015c019003e0014469802b117e017c74788d501ee007c4678563104e39bc1da405f8056013e00c82268057006400f8025000a234c45c821f192a013c01580331cde035a027cc950032007c00288d31172087c747803311aa03dc12881a88057007c45c88cf03fa39bc68688d5045603da012c01f01ee0094002c56f061a0012012c01f104e007c3d98019115a1e8c1118063004a35e4467841302be158c6ca80b504c1009617a88ad003e233c20985631cb2365200cc05f0ada00940158015003200cc02782f105de0fa415c81b5079a062a02fc025005600640278da307c2359c2b6826d0a6e181c2a4816d1642108c67d807502aa0e8c01e8d78809f0c1c00c402d827a05045784025803215b4112802d05620092016c38b061100961128d0b0056139400c82df00661e8c18380d31d42009406b833307e20c2c097827d0bd618240fc40259ab23354009802480570064183801901c6034c22e84550aaa155c00a86e300be1394016829700de00ac28b82d905aa0c94043816280570054019832f05b2013c18f802a80df0d9416c405f8032005422a83f506c5016e04489fb026e2c12016c3f705d6006e01982a680330fdc00a802d044a00cc00d80e307521e8c27e81a70cfe0c5400c8da08037016c037801b00be00cc00480d7005a139427082250716065c0d38555011a01f416b81e706660a7c746408d811e160c1a0824c80fb01c4055849280df006c02f83af0ada00b427280150f6a023467784fd00de056428b832e80df00b4004838b07cd017e016801500120e2c371823307ce1054190401b87ea005401682251a16006c371814d0255006e016856d044a19fc00d81511a1622441b7823d09ca00241c580331982017c0f6826705ae06440798143066e06e4032c7cb0f221f4c2f087d880bf00b42b682250cfe006c0a8836f09ca)) (q (ReplayFast.packedGroup 6 0x6c04d87cb11220172001c00307a6031a010c00d04ba00b2006c01f0f4a002e0dc8001801a0134131803d004a158c269800100b20bd4021838b0082002c1a680c1009e00bc02886d1070e18dc04a8caa801b00f4012856309a6000402c82f50716013c6ec802f00a200fc03380dd0da218dc31f861b0082010c061833b001a0a1c6d580448003001c01e8001007200d401880051122011c010805080bf22440024001807a010c00388c50022083c135804100a2158c1a68e6b0c6e18e42d185950002017c6c180d901f2039404f405f80c6010a000c051000e0104008826b008600f400080971ce204240174001800e097401980008037006c012c01904d5006e00d82f500b21f4c02f82931bb20a9c3e480610a06009202fc01b05ea0e2c02c804f0fa21f4c036836d00bd01b6036837b0036134c0c48465071631d2036c01b0f9e12e4269818905ea0e2c02c804f0fa21f4c3ec84ed08ca01b422387b919160aa402f823719f101b617a838b00b2013c3e887d909da1f4c02f8203022a05843d2826511221ee200dc05905ea01b4149801a80db0bf448a8ed50049004612e8010805300a40ca406b803233b400240698102068201ec03d03721f4a012c83f0ef20bf4020400b804a002a024c0250091019e012829480bf00941e2405b804a34da02cc02505ad0156012841a80a7009442b4051804a223a026c025120d011e0128908808b00944704043804a1f52020c025108100fe0128916807b009448e4039804a248a01ac0250e6500c60128736805f009448d402d871639b2014c3650321009e1c5837b02a639b425484b106ca064400888c5182e070c11384f51bbe02140d34025804a001200bc38b0079005622e812480230e2c166400b908a282c17e8050801300bc016805e800b006400282270016068c26b804b0072083c00481af035a1ff43ce8787042e158c12780b50a3a2ff411c80730fe9001600481ad001206bc002801912c2135c7428787044600ba004c0090017001400c801112c10026004836b0f8100260028033001206e441a80630002006426b834d0446158c003800b0a3a23141cf8039034602d41218249008a23b2005c1a3001206e441a801909ae2d5c1cf40098032135c3bb816b0f760d341118563000a001c3c780090a3a231401c81a3016a2ff43df80731a3608e469d800280131e3c3bb801909ae2d5c0d14005800a090400c800704ba095c1358009035a1f2c3ec87910d221a543bc82b30fa6156c1b88cb9069a18dc31980fb1b8216842ec800b092e126c0588d871b8e12dc0e081450b750026002800703460064135825d0f7223944168035002e236a002c01500de00140d68019000e0024444888704ae12742ad821f101621f403188bd02e621ec0398880801300140d68019000e002412b883711de0acc03380c1018623a403988f6801300140d68007043e095c004883911e2150403388eb018601cc47c4009800e00540d6801900120e3400bc03304ae01cc113818d005206d2004c49d043e08ac0048663071100260d685a7027e20ca002c019004e00143e28009002e1f1a004c06f0029001600c801500620024037800480130054018800900de1e2a004c027016a0064159801507160c34364806d001200ec1044031804e0064003803104ae1e2415980b5007e1fdc1f287fe807f1e2405a87e70a0e091443180730fb900c6013821f093a156c018803f16ae02d46f187f2807f127410f80070ab6095c3be87810972002c32d876d0f09002e27782650bb2002c0ce8d868063001c01882570efa22f4039877a8063001c12b80270a0e2d5c03983ac804f00541c58019000e1e3c3cf826500de15bc12b87730f421e5445e84ef0f260c243cb844b004e01cc3cc40278ab612e41a5804d00a50056003825d0a3a0054013878f035e1e72013c01909ae005c0d7878716ae1ff200bc77716ae1f0200ac01909ae06e40d6839f106a2d5c1b54013801e1372006c2650116010a002c00d0cca1f7c00288070f1620041a68082801b175c3ef880700260034720878a8027007c3db400d84ae1f640df87e8800b201c10a87d8800700540b84001801a00140008a55053e000c508804b14ca007c08981dd147a0b1409982cf023d00360018075142100160018353000d000e000830d0006134c6ac804714aa000414f805b14ca03340068a3c80070d944f48a5519aa004c6ac8c95079a000414f8d2107f2106c52b8a2301a60f5402c8a63050217a42fa828f066a005c5ba40018002009c5314001800e10640028a11079a000c51e8957007e083c02583651ab2299401889e9008e0ef452a8143000100fe4b080051422000c5248303009200fc269800514220f346ac80310172011c0018a3d14ca033452a403f80aa08ea001c005142235640018027800a049c5084003800a28441e68a5b004e298c52a812d0006121c00f8465102a0a9c1fd83df0771000e52a812d008201dc1648a55025a29940238a6314b632bc03b82a90be6164c0208369000a28441e6895713d2027400f84650fae01fc40a806b00d20fec1ff803f0086189c31e800300f2297201fca6314ca011c52d8a55195e17b465d8041025a17a403b801f08ca109c285881507fe0ff41fd89e9013a1f5c03582a90c220da40028a11079a255c03c8a5d1bb6329419c83570c4a) (q (ReplayFast.packedGroup 3 0x1c4197805f1991004602981b904fd00160348004801b0054002400b80320152001c01d00030004107800d118a005a000c0030016003401e80010aca006c1c58791002e004412e810904d600a43e8877902860db46bf834d0c6e18cc2d185d90c46007c3e584f11afa08c406f80e50046045c015401f818a003200bc00d00be002c3ec8001003600f43c88d890c6617641b880030d2a1a442b2801f0f96019406d824b06b2100c693841d08c6024401b8dc708fa3774051858b0b9236041cd40038016000402e800b004a1f6400c800d07160974014814d118a22440138227002e000c0104025807a002c3c8800d0002) (ReplayFast.packedGroup 2 0x1c019800d0002231400c805a8003000c01d8003001e00340008d59003200241b780bf03ea154c0084003801a002c00c805f00060124002400380ae000a006c033003200341e6804900d500360258267002a0d4c007822706de02fc00983eb19520b24167800d05550056000804b04ce))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19056 : (runProg 6 (evenMask 217) (s19056,get4 s19056 0) p19056).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1.H3 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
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
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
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
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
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
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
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
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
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
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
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
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6681 := (m.poolC false [43, 53] [30] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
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
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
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
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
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
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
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
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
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
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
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
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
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
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h20 h24 h80 h88 h90 h96 h100 h102 h106 h108 h116
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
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
  have u77 := (R u80 (R u79 Z742 79) 80)
  have u75 := (R u80 (R u79 Z743 79) 80)
  have u71 := (R u80 (R u79 Z744 79) 80)
  have u95 := (R u80 (R u79 Z745 79) 80)
  have u111 := (R u80 (R u79 Z746 79) 80)
  have u16 := (R u80 Z758 80)
  have u78 := (R u96 (R u80 (R u79 Z787 79) 80) 96)
  have u76 := (R u96 (R u80 (R u79 Z790 79) 80) 96)
  have u72 := (R u96 (R u80 (R u79 Z792 79) 80) 96)
  have u112 := (R u96 (R u80 (R u79 Z794 79) 80) 96)
  have u84 := (R u20 Z970 20)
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
  have good : Claims4 f s19056 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4900 u72 72) u112 112),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1376,Z6739,Z1376,Z1376⟩,⟨(R u49 Z2706 49),Z7382,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3665⟩,⟨⟨(R Z272 u38 38),(R Z5096 u78 78),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R (R Z1735 u36 36) u38 38),Z6884,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R u113 Z2940 113),(R Z3895 u72 72)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5506,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z2052 u36 36) u38 38),Z7053,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,(R u127 Z3165 127),Z4292⟩,⟨⟨Z1110,Z6099,Z1110,Z1110⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7216,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3327,(R (R Z4745 u72 72) u76 76)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4946 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1410,Z6767,Z1410,Z1410⟩,⟨Z2771,Z7488,Z2771,Z2771⟩,Z3729⟩,⟨⟨Z406,(R Z5184 u78 78),Z406,Z406⟩,⟨(R u100 Z1851 100),Z6913,(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R Z2989 u42 42),(R Z4018 u72 72)⟩,⟨⟨Z937,(R Z5584 u90 90),Z937,Z937⟩,⟨Z2135,(R Z7097 u98 98),Z2135,Z2135⟩,Z3209,Z4358⟩,⟨⟨(R (R (R Z1176 u71 71) u88 88) u95 95),Z6315,(R (R (R Z1176 u71 71) u88 88) u95 95),(R (R (R Z1176 u71 71) u88 88) u95 95)⟩,⟨(R u113 Z2527 113),Z7241,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3433,(R (R Z4767 u72 72) u78 78)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4976 u76 76) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1500,Z6809,Z1500,Z1500⟩,⟨Z2801,(R Z7626 u108 108),Z2801,Z2801⟩,Z3765⟩,⟨⟨(R u15 Z518 15),Z5392,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u102 Z1952 102),Z6944,(R u102 Z1952 102),(R u102 Z1952 102)⟩,(R u127 Z3045 127),(R Z4060 u76 76)⟩,⟨⟨(R u24 (R u20 Z987 20) 24),(R Z5834 u112 112),(R u24 (R u20 Z987 20) 24),(R u24 (R u20 Z987 20) 24)⟩,⟨(R (R (R Z2238 u75 75) u108 108) u111 111),Z7126,(R (R (R Z2238 u75 75) u108 108) u111 111),(R (R (R Z2238 u75 75) u108 108) u111 111)⟩,(R u63 Z3232 63),(R Z4420 u90 90)⟩,⟨⟨Z1259,Z6575,Z1259,Z1259⟩,⟨(R u49 Z2548 49),(R Z7267 u108 108),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3496,(R (R Z4809 u72 72) u112 112)⟩⟩,⟨⟨⟨Z141,(R (R Z5053 u76 76) u112 112),Z141,Z141⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6835,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2859,Z7729,Z2859,Z2859⟩,Z3861⟩,⟨⟨Z676,(R Z5428 u90 90),Z676,Z676⟩,⟨Z1978,Z6991,Z1978,Z1978⟩,(R u116 Z3106 116),(R Z4126 u78 78)⟩,⟨⟨(R u24 Z1079 24),Z6007,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R (R Z2343 u77 77) u111 111),Z7177,(R (R Z2343 u77 77) u111 111),(R (R Z2343 u77 77) u111 111)⟩,(R u63 Z3269 63),Z4684⟩,⟨⟨Z1302,Z6711,Z1302,Z1302⟩,⟨(R u116 (R u113 Z2624 113) 116),(R Z7333 u98 98),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,Z3596,(R Z4843 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4905 u76 76) u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1390 u75 75) u95 95),Z6748,(R (R Z1390 u75 75) u95 95),(R (R Z1390 u75 75) u95 95)⟩,⟨(R u113 Z2731 113),Z7421,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3690⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R Z5101 u78 78),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R Z1786 u36 36),(R Z6891 u98 98),(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u113 Z2952 113),(R (R Z3980 u72 72) u78 78)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5529 u90 90),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z2059 102),(R Z7058 u98 98),(R u102 Z2059 102),(R u102 Z2059 102)⟩,Z3182,Z4302⟩,⟨⟨Z1120,Z6135,Z1120,Z1120⟩,⟨(R Z2476 u16 16),(R Z7222 u108 108),(R Z2476 u16 16),(R Z2476 u16 16)⟩,Z3359,(R (R Z4749 u72 72) u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4950 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1447,(R Z6774 u108 108),Z1447,Z1447⟩,⟨(R Z2778 u38 38),(R Z7583 u108 108),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3742⟩,⟨⟨(R u65 Z440 65),(R Z5313 u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1871,Z6920,Z1871,Z1871⟩,(R u106 Z2997 106),(R Z4030 u72 72)⟩,⟨⟨(R Z966 u84 84),(R Z5639 u112 112),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u106 Z2181 106),Z7105,(R u106 Z2181 106),(R u106 Z2181 106)⟩,Z3215,(R Z4376 u90 90)⟩,⟨⟨(R u24 (R u20 Z1183 20) 24),Z6423,(R u24 (R u20 Z1183 20) 24),(R u24 (R u20 Z1183 20) 24)⟩,⟨(R u113 Z2531 113),Z7246,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3451,(R Z4787 u72 72)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5000 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1509,Z6818,Z1509,Z1509⟩,⟨(R u63 Z2824 63),(R Z7638 u108 108),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3811⟩,⟨⟨Z574,Z5405,Z574,Z574⟩,⟨(R u102 Z1959 102),Z6969,(R u102 Z1959 102),(R u102 Z1959 102)⟩,(R u127 Z3056 127),(R Z4072 u76 76)⟩,⟨⟨Z1046,Z5860,Z1046,Z1046⟩,⟨Z2249,Z7143,Z2249,Z2249⟩,(R u63 Z3239 63),Z4458⟩,⟨⟨(R Z1282 u90 90),Z6603,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u116 (R u113 Z2568 113) 116),Z7276,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,Z3553,(R (R Z4813 u72 72) u90 90)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z5075 u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u96 Z1645 96),(R Z6840 u98 98),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R Z2880 u52 52),(R (R Z7743 u98 98) u108 108),(R Z2880 u52 52),(R Z2880 u52 52)⟩,Z3868⟩,⟨⟨Z690,Z5441,Z690,Z690⟩,⟨Z2004,Z7032,Z2004,Z2004⟩,(R Z3120 u108 108),(R (R Z4136 u78 78) u90 90)⟩,⟨⟨(R u24 Z1087 24),Z6031,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2348,Z7184,Z2348,Z2348⟩,(R u127 Z3292 127),(R Z4710 u112 112)⟩,⟨⟨Z1306,Z6720,Z1306,Z1306⟩,⟨(R u113 Z2636 113),Z7341,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3632,(R Z4848 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4918 u76 76) u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z1396 20),Z6753,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u113 Z2739 113),(R Z7434 u98 98),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3697⟩,⟨⟨(R u24 Z356 24),(R (R Z5113 u78 78) u90 90),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1791,Z6902,Z1791,Z1791⟩,(R u113 Z2958 113),(R (R Z3993 u72 72) u90 90)⟩,⟨⟨(R u20 Z875 20),(R Z5563 u90 90),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R Z2104 u42 42),Z7067,(R Z2104 u42 42),(R Z2104 u42 42)⟩,Z3196,(R Z4316 u90 90)⟩,⟨⟨(R Z1124 u88 88),Z6167,(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨(R u49 Z2509 49),Z7227,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3378,(R (R (R Z4754 u72 72) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4960 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1473,Z6780,Z1473,Z1473⟩,⟨(R u102 Z2789 102),(R Z7595 u98 98),(R u102 Z2789 102),(R u102 Z2789 102)⟩,Z3756⟩,⟨⟨Z460,Z5325,Z460,Z460⟩,⟨(R Z1894 u38 38),Z6924,(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u106 Z3008 106),(R Z4038 u72 72)⟩,⟨⟨(R u20 Z972 20),Z5697,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R u106 (R Z2187 u98 98) 106),Z7109,(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,Z3222,(R (R Z4408 u90 90) u112 112)⟩,⟨⟨(R u24 Z1192 24),Z6507,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R u113 Z2535 113),(R Z7250 u98 98),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3458,(R (R Z4795 u72 72) u112 112)⟩⟩,⟨⟨⟨Z88,(R Z5033 u76 76),Z88,Z88⟩,⟨Z1519,Z6827,Z1519,Z1519⟩,⟨(R u127 Z2840 127),(R Z7668 u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3829⟩,⟨⟨Z585,(R Z5413 u112 112),Z585,Z585⟩,⟨(R u102 Z1966 102),Z6980,(R u102 Z1966 102),(R u102 Z1966 102)⟩,(R u127 Z3063 127),(R Z4100 u76 76)⟩,⟨⟨Z1064,Z5955,Z1064,Z1064⟩,⟨Z2295,Z7157,Z2295,Z2295⟩,(R u127 Z3250 127),Z4496⟩,⟨⟨Z1291,(R Z6635 u108 108),Z1291,Z1291⟩,⟨(R u113 Z2574 113),Z7289,(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3572,(R (R Z4821 u72 72) u90 90)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z5084 u78 78) u112 112),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6861,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u116 Z2897 116),(R Z7764 u98 98),(R u116 Z2897 116),(R u116 Z2897 116)⟩,Z3876⟩,⟨⟨(R Z694 u16 16),Z5453,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R (R Z2028 u71 71) u111 111),Z7041,(R (R Z2028 u71 71) u111 111),(R (R Z2028 u71 71) u111 111)⟩,(R u63 Z3140 63),(R (R Z4176 u78 78) u112 112)⟩,⟨⟨(R u24 Z1091 24),(R Z6063 u98 98),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2364,Z7191,Z2364,Z2364⟩,Z3317,Z4726⟩,⟨⟨Z1314,Z6730,Z1314,Z1314⟩,⟨(R u116 Z2684 116),Z7351,(R u116 Z2684 116),(R u116 Z2684 116)⟩,Z3639,(R Z4881 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4938 u76 76) u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z1403 20),Z6760,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2753,Z7442,Z2753,Z2753⟩,Z3706⟩,⟨⟨Z366,(R (R Z5168 u78 78) u112 112),Z366,Z366⟩,⟨(R u100 Z1799 100),(R Z6907 u98 98),(R u100 Z1799 100),(R u100 Z1799 100)⟩,Z2972,(R Z3998 u72 72)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5577 u90 90) u112 112),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u106 Z2110 106),Z7080,(R u106 Z2110 106),(R u106 Z2110 106)⟩,Z3201,Z4348⟩,⟨⟨Z1129,Z6219,Z1129,Z1129⟩,⟨(R u49 Z2518 49),Z7237,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3415,(R (R Z4762 u72 72) u78 78)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4965 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1494 u77 77) u95 95),Z6792,(R (R Z1494 u77 77) u95 95),(R (R Z1494 u77 77) u95 95)⟩,⟨(R u102 Z2795 102),Z7616,(R u102 Z2795 102),(R u102 Z2795 102)⟩,Z3761⟩,⟨⟨(R Z481 u42 42),(R Z5337 u90 90),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u102 Z1900 102),Z6931,(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R u63 Z3024 63),(R Z4046 u72 72)⟩,⟨⟨(R u20 Z978 20),(R Z5824 u112 112),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z2205,Z7117,Z2205,Z2205⟩,Z3226,(R Z4413 u90 90)⟩,⟨⟨(R u24 (R u20 Z1201 20) 24),(R Z6555 u98 98),(R u24 (R u20 Z1201 20) 24),(R u24 (R u20 Z1201 20) 24)⟩,⟨(R u113 Z2540 113),Z7258,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3465,(R (R Z4799 u72 72) u90 90)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5047 u76 76) u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u96 Z1530 96),Z6831,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u127 Z2849 127),(R Z7681 u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3854⟩,⟨⟨(R Z591 u16 16),(R Z5423 u90 90),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u102 (R Z1973 u98 98) 102),Z6985,(R u102 (R Z1973 u98 98) 102),(R u102 (R Z1973 u98 98) 102)⟩,(R Z3095 u52 52),(R Z4112 u76 76)⟩,⟨⟨Z1075,(R Z5991 u98 98),Z1075,Z1075⟩,⟨Z2326,Z7168,Z2326,Z2326⟩,(R u127 (R (R Z3263 u95 95) u111 111) 127),(R Z4636 u112 112)⟩,⟨⟨Z1295,(R Z6681 u108 108),Z1295,Z1295⟩,⟨(R u49 Z2610 49),Z7320,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3589,(R (R Z4825 u72 72) u90 90)⟩⟩,⟨⟨⟨Z261,(R (R Z5088 u78 78) u90 90),Z261,Z261⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6876 u108 108),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u49 Z2920 49),Z3881⟩,⟨⟨(R u15 Z735 15),Z5498,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2039,Z7046,Z2039,Z2039⟩,(R u127 Z3154 127),(R Z4188 u78 78)⟩,⟨⟨Z1096,Z6079,Z1096,Z1096⟩,⟨(R u106 Z2380 106),Z7198,(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3322,(R (R (R Z4737 u72 72) u76 76) u90 90)⟩,⟨⟨Z1364,Z6735,Z1364,Z1364⟩,⟨(R u116 (R Z2695 u84 84) 116),(R Z7361 u98 98),(R u116 (R Z2695 u84 84) 116),(R u116 (R Z2695 u84 84) 116)⟩,Z3645,(R Z4893 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4901 u72 72),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1382,Z6740,Z1382,Z1382⟩,⟨(R u49 Z2707 49),(R Z7390 u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3666⟩,⟨⟨(R Z273 u38 38),(R (R Z5098 u78 78) u112 112),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R (R Z1736 u36 36) u42 42),Z6885,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,(R u113 Z2943 113),(R (R Z3974 u72 72) u76 76)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5507,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z2053 u36 36) u38 38),Z7055,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,(R u127 Z3166 127),Z4296⟩,⟨⟨Z1111,Z6125,Z1111,Z1111⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7217 u98 98),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3352,(R (R Z4746 u72 72) u76 76)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4947 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z1414 20),Z6768,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R Z2774 u38 38),Z7571,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3733⟩,⟨⟨(R u1 Z414 1),(R (R Z5187 u78 78) u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u116 (R u100 Z1854 100) 116),Z6915,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,(R Z2990 u42 42),(R Z4020 u72 72)⟩,⟨⟨Z961,(R Z5585 u90 90),Z961,Z961⟩,⟨(R u106 Z2168 106),Z7098,(R u106 Z2168 106),(R u106 Z2168 106)⟩,Z3210,Z4362⟩,⟨⟨(R (R Z1177 u88 88) u95 95),Z6323,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨(R u113 Z2528 113),Z7242,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3434,(R Z4784 u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4987 u76 76) u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1506,Z6810,Z1506,Z1506⟩,⟨Z2806,Z7628,Z2806,Z2806⟩,Z3773⟩,⟨⟨(R u15 Z519 15),(R Z5393 u112 112),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u102 Z1953 102),Z6945,(R u102 Z1953 102),(R u102 Z1953 102)⟩,(R u127 Z3049 127),(R Z4062 u76 76)⟩,⟨⟨Z1023,Z5835,Z1023,Z1023⟩,⟨(R (R (R Z2240 u75 75) u108 108) u111 111),Z7127,(R (R (R Z2240 u75 75) u108 108) u111 111),(R (R (R Z2240 u75 75) u108 108) u111 111)⟩,(R u63 Z3233 63),Z4424⟩,⟨⟨Z1260,(R Z6583 u108 108),Z1260,Z1260⟩,⟨(R u49 Z2549 49),Z7272,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3517,(R Z4810 u72 72)⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z5054 u76 76),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6837,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u24 Z2863 24),Z7732,(R u24 Z2863 24),(R u24 Z2863 24)⟩,Z3863⟩,⟨⟨Z680,(R Z5429 u90 90),Z680,Z680⟩,⟨Z1984,(R Z6999 u98 98),Z1984,Z1984⟩,(R u116 Z3108 116),(R Z4128 u78 78)⟩,⟨⟨(R u24 Z1080 24),Z6015,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R (R Z2344 u77 77) u111 111),(R Z7178 u98 98),(R (R Z2344 u77 77) u111 111),(R (R Z2344 u77 77) u111 111)⟩,(R u63 Z3270 63),Z4686⟩,⟨⟨Z1303,Z6713,Z1303,Z1303⟩,⟨(R u113 Z2632 113),Z7335,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3601,(R (R Z4845 u72 72) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4906 u76 76) u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1392 u75 75) u95 95),Z6749,(R (R Z1392 u75 75) u95 95),(R (R Z1392 u75 75) u95 95)⟩,⟨(R u113 Z2732 113),Z7422,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3691⟩,⟨⟨(R u15 Z308 15),(R (R Z5110 u78 78) u90 90),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1787 u36 36),Z6899,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u113 Z2953 113),(R Z3986 u72 72)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5530 u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u100 Z2062 100),Z7060,(R u100 Z2062 100),(R u100 Z2062 100)⟩,Z3188,Z4304⟩,⟨⟨Z1121,Z6143,Z1121,Z1121⟩,⟨(R Z2477 u16 16),Z7223,(R Z2477 u16 16),(R Z2477 u16 16)⟩,Z3372,(R (R Z4750 u72 72) u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4951 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1468,Z6775,Z1468,Z1468⟩,⟨(R Z2779 u38 38),Z7584,(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3745⟩,⟨⟨(R u65 Z441 65),Z5319,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1886,Z6921,Z1886,Z1886⟩,Z3002,(R Z4032 u72 72)⟩,⟨⟨(R Z967 u84 84),(R Z5647 u112 112),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R u106 (R Z2183 u98 98) 106) u108 108),Z7106,(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108)⟩,Z3216,(R Z4392 u90 90)⟩,⟨⟨(R u24 Z1185 24),(R Z6473 u108 108),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨(R u113 Z2532 113),Z7247,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3452,(R Z4791 u72 72)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5001 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1510,(R Z6819 u98 98),Z1510,Z1510⟩,⟨(R u63 Z2826 63),(R Z7645 u98 98),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3813⟩,⟨⟨Z579,Z5406,Z579,Z579⟩,⟨(R u102 Z1960 102),Z6970,(R u102 Z1960 102),(R u102 Z1960 102)⟩,(R u127 Z3057 127),(R Z4076 u76 76)⟩,⟨⟨Z1051,Z5867,Z1051,Z1051⟩,⟨Z2252,Z7144,Z2252,Z2252⟩,(R u63 Z3247 63),Z4464⟩,⟨⟨(R Z1285 u90 90),Z6615,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u116 (R u113 Z2569 113) 116),Z7277,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,Z3560,(R (R Z4814 u72 72) u90 90)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z5080 u78 78),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u96 (R u80 Z1648 80) 96),(R Z6846 u98 98),(R u96 (R u80 Z1648 80) 96),(R u96 (R u80 Z1648 80) 96)⟩,⟨(R u116 Z2886 116),(R (R Z7749 u98 98) u108 108),(R u116 Z2886 116),(R u116 Z2886 116)⟩,Z3873⟩,⟨⟨Z691,Z5442,Z691,Z691⟩,⟨Z2015,Z7036,Z2015,Z2015⟩,Z3124,(R Z4140 u78 78)⟩,⟨⟨(R u24 Z1088 24),Z6035,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2351,Z7186,Z2351,Z2351⟩,(R u127 (R u96 Z3294 96) 127),(R Z4712 u112 112)⟩,⟨⟨Z1307,(R Z6721 u98 98),Z1307,Z1307⟩,⟨(R u116 Z2678 116),Z7342,(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3633,(R Z4877 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4919 u76 76) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1397,(R Z6754 u98 98),Z1397,Z1397⟩,⟨(R u113 Z2743 113),Z7435,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3701⟩,⟨⟨(R u24 Z359 24),(R (R Z5114 u78 78) u90 90),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u100 Z1796 100),Z6904,(R u100 Z1796 100),(R u100 Z1796 100)⟩,Z2961,(R (R Z3994 u72 72) u90 90)⟩,⟨⟨Z889,(R Z5564 u90 90),Z889,Z889⟩,⟨(R Z2105 u42 42),Z7069,(R Z2105 u42 42),(R Z2105 u42 42)⟩,Z3197,Z4318⟩,⟨⟨(R Z1125 u88 88),(R Z6195 u98 98),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R u49 Z2510 49),Z7231,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3380,(R (R Z4755 u72 72) u78 78)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4962 u76 76) u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1478,Z6781,Z1478,Z1478⟩,⟨(R u102 Z2791 102),(R Z7596 u98 98),(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3758⟩,⟨⟨Z465,Z5326,Z465,Z465⟩,⟨(R Z1896 u38 38),Z6925,(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R Z3013 u90 90),(R Z4040 u72 72)⟩,⟨⟨(R u20 Z973 20),(R Z5702 u112 112),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R (R u106 (R Z2188 u98 98) 106) u108 108),Z7111,(R (R u106 (R Z2188 u98 98) 106) u108 108),(R (R u106 (R Z2188 u98 98) 106) u108 108)⟩,Z3223,(R Z4409 u90 90)⟩,⟨⟨(R u24 (R u20 Z1194 20) 24),(R Z6535 u98 98),(R u24 (R u20 Z1194 20) 24),(R u24 (R u20 Z1194 20) 24)⟩,⟨(R u113 Z2536 113),(R (R Z7252 u98 98) u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3460,(R Z4796 u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5034 u76 76),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1520,Z6828,Z1520,Z1520⟩,⟨(R u127 Z2841 127),Z7672,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3830⟩,⟨⟨(R Z586 u16 16),Z5415,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u102 Z1970 102),Z6981,(R u102 Z1970 102),(R u102 Z1970 102)⟩,Z3071,(R (R Z4106 u76 76) u112 112)⟩,⟨⟨Z1071,Z5959,Z1071,Z1071⟩,⟨Z2300,Z7161,Z2300,Z2300⟩,(R u127 Z3253 127),Z4502⟩,⟨⟨Z1292,Z6639,Z1292,Z1292⟩,⟨(R u113 Z2576 113),Z7292,(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3574,(R (R (R Z4822 u72 72) u90 90) u112 112)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z5085 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6862,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u116 Z2902 116),(R Z7768 u98 98),(R u116 Z2902 116),(R u116 Z2902 116)⟩,Z3878⟩,⟨⟨(R Z695 u16 16),(R Z5495 u112 112),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R Z2029 u71 71) u111 111),Z7042,(R (R Z2029 u71 71) u111 111),(R (R Z2029 u71 71) u111 111)⟩,(R u127 Z3151 127),(R Z4178 u78 78)⟩,⟨⟨(R u24 Z1092 24),Z6067,(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z7192 u98 98),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,Z3318,(R (R (R Z4733 u72 72) u76 76) u78 78)⟩,⟨⟨Z1341,Z6731,Z1341,Z1341⟩,⟨(R u116 (R u100 Z2685 100) 116),(R Z7355 u98 98),(R u116 (R u100 Z2685 100) 116),(R u116 (R u100 Z2685 100) 116)⟩,Z3641,(R (R Z4890 u72 72) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4939 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1404,Z6762,Z1404,Z1404⟩,⟨Z2762,(R (R Z7448 u98 98) u108 108),Z2762,Z2762⟩,Z3719⟩,⟨⟨(R u24 Z369 24),(R Z5169 u78 78),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u100 Z1800 100),Z6910,(R u100 Z1800 100),(R u100 Z1800 100)⟩,Z2976,(R Z4000 u72 72)⟩,⟨⟨(R Z915 u90 90),(R Z5578 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u106 Z2112 106),Z7081,(R u106 Z2112 106),(R u106 Z2112 106)⟩,Z3202,Z4350⟩,⟨⟨(R u24 Z1130 24),Z6227,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R u49 Z2524 49),(R Z7238 u98 98),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3417,(R (R (R Z4764 u72 72) u78 78) u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4966 u76 76) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1496 u77 77) u95 95),Z6806,(R (R Z1496 u77 77) u95 95),(R (R Z1496 u77 77) u95 95)⟩,⟨(R u102 Z2796 102),Z7617,(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3762⟩,⟨⟨(R Z483 u42 42),(R Z5338 u90 90),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u102 Z1905 102),Z6934,(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u63 Z3025 63),(R Z4048 u72 72)⟩,⟨⟨(R u24 (R u20 Z981 20) 24),Z5826,(R u24 (R u20 Z981 20) 24),(R u24 (R u20 Z981 20) 24)⟩,⟨Z2214,(R Z7118 u98 98),Z2214,Z2214⟩,Z3227,(R Z4414 u90 90)⟩,⟨⟨(R (R u24 Z1206 24) u32 32),(R Z6563 u98 98),(R (R u24 Z1206 24) u32 32),(R (R u24 Z1206 24) u32 32)⟩,⟨Z2541,(R Z7260 u108 108),Z2541,Z2541⟩,Z3467,(R Z4800 u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5050 u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1535,Z6832,Z1535,Z1535⟩,⟨(R u127 Z2850 127),(R Z7695 u98 98),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3858⟩,⟨⟨(R u15 Z621 15),(R Z5425 u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u102 (R Z1975 u98 98) 102),Z6986,(R u102 (R Z1975 u98 98) 102),(R u102 (R Z1975 u98 98) 102)⟩,(R Z3096 u52 52),(R Z4114 u76 76)⟩,⟨⟨Z1076,Z5995,Z1076,Z1076⟩,⟨Z2327,Z7172,Z2327,Z2327⟩,(R u63 Z3265 63),Z4648⟩,⟨⟨Z1296,(R Z6683 u108 108),Z1296,Z1296⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z7322 u98 98),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,Z3591,(R (R Z4834 u72 72) u112 112)⟩⟩,⟨⟨⟨Z268,(R Z5089 u78 78),Z268,Z268⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6877 u108 108),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u49 Z2921 49),Z3882⟩,⟨⟨(R u15 Z737 15),(R Z5503 u112 112),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z2040,(R Z7048 u108 108),Z2040,Z2040⟩,(R u127 Z3162 127),Z4254⟩,⟨⟨Z1107,(R Z6083 u108 108),Z1107,Z1107⟩,⟨(R u106 (R u102 Z2391 102) 106),Z7200,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,Z3324,(R (R Z4738 u72 72) u76 76)⟩,⟨⟨Z1366,Z6736,Z1366,Z1366⟩,⟨Z2700,Z7376,Z2700,Z2700⟩,Z3647,(R (R Z4894 u72 72) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4902 u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1388 u75 75) u95 95),Z6746,(R (R Z1388 u75 75) u95 95),(R (R Z1388 u75 75) u95 95)⟩,⟨(R u49 Z2719 49),(R Z7391 u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3684⟩,⟨⟨(R u102 Z283 102),(R Z5099 u78 78),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R (R Z1737 u38 38) u42 42),Z6889,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,(R u113 Z2946 113),(R (R Z3976 u72 72) u76 76)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5517 u90 90) u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z2056 u36 36) u38 38),Z7056,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,Z3175,(R Z4298 u112 112)⟩,⟨⟨Z1112,Z6127,Z1112,Z1112⟩,⟨Z2465,Z7218,Z2465,Z2465⟩,Z3353,(R (R (R Z4747 u72 72) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4948 u76 76) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u96 Z1427 96),(R Z6769 u98 98),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R Z2776 u38 38),(R Z7573 u108 108),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3735⟩,⟨⟨(R u1 Z415 1),(R (R Z5189 u78 78) u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u116 (R u100 Z1863 100) 116),Z6916,(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,Z2992,(R Z4026 u72 72)⟩,⟨⟨(R Z964 u84 84),(R Z5586 u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u106 Z2169 106),Z7100,(R u106 Z2169 106),(R u106 Z2169 106)⟩,Z3211,Z4366⟩,⟨⟨(R (R (R Z1179 u71 71) u88 88) u95 95),Z6347,(R (R (R Z1179 u71 71) u88 88) u95 95),(R (R (R Z1179 u71 71) u88 88) u95 95)⟩,⟨(R u113 Z2529 113),(R Z7243 u108 108),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3436,(R (R Z4785 u72 72) u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4988 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1507,Z6816,Z1507,Z1507⟩,⟨(R u63 Z2814 63),Z7629,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3774⟩,⟨⟨(R u15 Z531 15),Z5394,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u102 Z1954 102),Z6959,(R u102 Z1954 102),(R u102 Z1954 102)⟩,(R u127 Z3050 127),(R Z4064 u76 76)⟩,⟨⟨Z1038,(R Z5853 u112 112),Z1038,Z1038⟩,⟨(R (R Z2241 u75 75) u111 111),(R Z7135 u98 98),(R (R Z2241 u75 75) u111 111),(R (R Z2241 u75 75) u111 111)⟩,(R u63 Z3235 63),Z4440⟩,⟨⟨Z1261,Z6595,Z1261,Z1261⟩,⟨(R u49 Z2550 49),(R Z7273 u108 108),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3525,(R Z4811 u72 72)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z5056 u76 76),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6838,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u24 Z2875 24),(R Z7733 u98 98),(R u24 Z2875 24),(R u24 Z2875 24)⟩,Z3864⟩,⟨⟨Z688,(R Z5430 u90 90),Z688,Z688⟩,⟨Z2001,(R Z7017 u108 108),Z2001,Z2001⟩,(R u116 Z3112 116),(R Z4130 u78 78)⟩,⟨⟨Z1084,Z6023,Z1084,Z1084⟩,⟨(R (R Z2345 u77 77) u111 111),Z7181,(R (R Z2345 u77 77) u111 111),(R (R Z2345 u77 77) u111 111)⟩,(R u63 Z3272 63),(R Z4694 u112 112)⟩,⟨⟨Z1304,Z6714,Z1304,Z1304⟩,⟨(R u113 Z2633 113),Z7336,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3613,(R Z4846 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4916 u76 76) u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1393 u75 75) u95 95),Z6751,(R (R Z1393 u75 75) u95 95),(R (R Z1393 u75 75) u95 95)⟩,⟨(R u113 Z2733 113),(R Z7429 u108 108),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3694⟩,⟨⟨(R u15 Z309 15),(R (R (R Z5111 u78 78) u90 90) u112 112),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1788 u36 36),Z6900,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u113 Z2955 113),(R Z3988 u72 72)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5561 u90 90),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 (R u100 Z2068 100) 102),Z7061,(R u102 (R u100 Z2068 100) 102),(R u102 (R u100 Z2068 100) 102)⟩,Z3194,Z4312⟩,⟨⟨Z1122,Z6155,Z1122,Z1122⟩,⟨(R Z2478 u16 16),Z7225,(R Z2478 u16 16),(R Z2478 u16 16)⟩,Z3375,(R (R Z4752 u72 72) u78 78)⟩⟩,⟨⟨⟨Z35,(R (R Z4952 u76 76) u90 90),Z35,Z35⟩,⟨Z1470,Z6777,Z1470,Z1470⟩,⟨(R u102 Z2782 102),Z7586,(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3746⟩,⟨⟨(R u65 Z452 65),(R Z5323 u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1892 u38 38),(R Z6922 u98 98),(R Z1892 u38 38),(R Z1892 u38 38)⟩,(R u106 Z3003 106),(R (R Z4034 u72 72) u112 112)⟩,⟨⟨Z969,Z5650,Z969,Z969⟩,⟨(R (R u106 (R Z2184 u98 98) 106) u108 108),Z7107,(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R u106 (R Z2184 u98 98) 106) u108 108)⟩,Z3218,(R Z4400 u90 90)⟩,⟨⟨(R u24 (R u20 Z1188 20) 24),Z6487,(R u24 (R u20 Z1188 20) 24),(R u24 (R u20 Z1188 20) 24)⟩,⟨(R u113 Z2533 113),(R Z7248 u98 98),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3454,(R Z4793 u72 72)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5030 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1517,Z6821,Z1517,Z1517⟩,⟨(R u127 Z2834 127),(R (R Z7647 u98 98) u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3816⟩,⟨⟨Z580,Z5411,Z580,Z580⟩,⟨(R u102 Z1964 102),Z6975,(R u102 Z1964 102),(R u102 Z1964 102)⟩,(R u127 Z3061 127),(R Z4092 u76 76)⟩,⟨⟨Z1053,(R Z5869 u112 112),Z1053,Z1053⟩,⟨Z2261,Z7150,Z2261,Z2261⟩,(R u127 Z3248 127),Z4468⟩,⟨⟨(R Z1286 u90 90),Z6623,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u116 (R u113 Z2571 113) 116),(R Z7285 u108 108),(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩,Z3561,(R (R Z4818 u72 72) u90 90)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5082 u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u96 (R (R Z1654 u88 88) u95 95) 96),(R Z6847 u98 98),(R u96 (R (R Z1654 u88 88) u95 95) 96),(R u96 (R (R Z1654 u88 88) u95 95) 96)⟩,⟨(R u116 Z2891 116),(R Z7753 u98 98),(R u116 Z2891 116),(R u116 Z2891 116)⟩,Z3874⟩,⟨⟨(R Z692 u16 16),Z5451,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R (R Z2025 u71 71) u111 111),Z7038,(R (R Z2025 u71 71) u111 111),(R (R Z2025 u71 71) u111 111)⟩,(R u63 Z3127 63),(R Z4144 u78 78)⟩,⟨⟨(R u24 Z1089 24),Z6039,(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2352,Z7187,Z2352,Z2352⟩,(R u127 (R u96 Z3297 96) 127),(R Z4714 u112 112)⟩,⟨⟨Z1308,(R Z6726 u108 108),Z1308,Z1308⟩,⟨(R u116 (R u100 Z2679 100) 116),Z7346,(R u116 (R u100 Z2679 100) 116),(R u116 (R u100 Z2679 100) 116)⟩,Z3635,(R (R Z4879 u72 72) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4920 u76 76) u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1398,Z6757,Z1398,Z1398⟩,⟨(R u113 Z2744 113),Z7436,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3703⟩,⟨⟨Z360,(R (R Z5123 u78 78) u112 112),Z360,Z360⟩,⟨(R u100 Z1797 100),Z6905,(R u100 Z1797 100),(R u100 Z1797 100)⟩,Z2965,(R (R Z3995 u72 72) u90 90)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5573 u90 90) u112 112),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z2107 u42 42),Z7070,(R Z2107 u42 42),(R Z2107 u42 42)⟩,Z3199,Z4322⟩,⟨⟨(R Z1126 u88 88),Z6199,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u49 Z2511 49),(R Z7233 u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3395,(R (R Z4756 u72 72) u78 78)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4963 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1480,Z6782,Z1480,Z1480⟩,⟨(R u102 Z2793 102),Z7603,(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3759⟩,⟨⟨Z471,(R Z5327 u90 90),Z471,Z471⟩,⟨Z1897,(R Z6927 u108 108),Z1897,Z1897⟩,Z3018,(R Z4042 u72 72)⟩,⟨⟨(R u24 (R u20 Z975 20) 24),(R Z5704 u112 112),(R u24 (R u20 Z975 20) 24),(R u24 (R u20 Z975 20) 24)⟩,⟨Z2189,(R Z7113 u108 108),Z2189,Z2189⟩,Z3224,(R Z4410 u90 90)⟩,⟨⟨(R u24 (R u20 Z1195 20) 24),(R Z6539 u98 98),(R u24 (R u20 Z1195 20) 24),(R u24 (R u20 Z1195 20) 24)⟩,⟨(R u113 Z2537 113),(R Z7255 u98 98),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3462,(R Z4797 u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5043 u76 76) u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1526 u32 32),(R Z6829 u98 98),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R u127 Z2846 127),(R Z7678 u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3847⟩,⟨⟨(R Z588 u16 16),Z5416,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u102 (R Z1971 u98 98) 102),Z6983,(R u102 (R Z1971 u98 98) 102),(R u102 (R Z1971 u98 98) 102)⟩,(R Z3093 u52 52),(R (R Z4108 u76 76) u112 112)⟩,⟨⟨Z1072,Z5963,Z1072,Z1072⟩,⟨Z2318,(R Z7165 u108 108),Z2318,Z2318⟩,(R u127 Z3254 127),Z4512⟩,⟨⟨Z1293,Z6647,Z1293,Z1293⟩,⟨Z2594,Z7296,Z2594,Z2594⟩,Z3575,(R (R Z4823 u72 72) u90 90)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z5086 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6864 u108 108),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2909 u88 88),(R Z7844 u108 108),(R Z2909 u88 88),(R Z2909 u88 88)⟩,Z3879⟩,⟨⟨(R Z697 u16 16),Z5496,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z2030,(R Z7043 u98 98),Z2030,Z2030⟩,(R u127 Z3152 127),(R Z4180 u78 78)⟩,⟨⟨Z1094,Z6071,Z1094,Z1094⟩,⟨(R (R Z2370 u38 38) u42 42),Z7195,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,Z3320,(R (R Z4735 u72 72) u76 76)⟩,⟨⟨Z1343,Z6732,Z1343,Z1343⟩,⟨(R u116 (R u100 Z2687 100) 116),(R (R Z7357 u98 98) u108 108),(R u116 (R u100 Z2687 100) 116),(R u116 (R u100 Z2687 100) 116)⟩,Z3642,(R Z4891 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4940 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z1408 20),Z6763,(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨Z2764,(R Z7451 u98 98),Z2764,Z2764⟩,Z3725⟩,⟨⟨(R u24 Z372 24),(R (R Z5179 u78 78) u112 112),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1817,Z6911,Z1817,Z1817⟩,Z2978,(R Z4002 u72 72)⟩,⟨⟨Z917,(R (R Z5581 u90 90) u112 112),Z917,Z917⟩,⟨(R u106 Z2115 106),Z7095,(R u106 Z2115 106),(R u106 Z2115 106)⟩,Z3203,(R Z4354 u112 112)⟩,⟨⟨(R u24 Z1133 24),Z6231,(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨(R u113 Z2525 113),Z7239,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3420,(R (R Z4765 u72 72) u78 78)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4973 u76 76) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1497 u77 77) u95 95),Z6807,(R (R Z1497 u77 77) u95 95),(R (R Z1497 u77 77) u95 95)⟩,⟨(R u102 Z2798 102),Z7621,(R u102 Z2798 102),(R u102 Z2798 102)⟩,Z3763⟩,⟨⟨(R Z484 u42 42),Z5346,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1911,Z6935,Z1911,Z1911⟩,(R u63 Z3036 63),(R (R Z4052 u76 76) u78 78)⟩,⟨⟨(R u24 (R u20 Z982 20) 24),(R Z5828 u112 112),(R u24 (R u20 Z982 20) 24),(R u24 (R u20 Z982 20) 24)⟩,⟨(R (R Z2236 u108 108) u111 111),Z7120,(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,Z3228,(R Z4415 u90 90)⟩,⟨⟨Z1235,(R Z6567 u98 98),Z1235,Z1235⟩,⟨(R u49 Z2546 49),Z7263,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3493,(R Z4805 u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5051 u76 76) u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u96 Z1541 96),Z6833,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u127 Z2852 127),(R Z7725 u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3859⟩,⟨⟨(R u15 Z622 15),(R Z5426 u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u102 (R Z1976 u98 98) 102),Z6988,(R u102 (R Z1976 u98 98) 102),(R u102 (R Z1976 u98 98) 102)⟩,(R Z3097 u52 52),(R Z4116 u76 76)⟩,⟨⟨(R u24 Z1077 24),Z5999,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2338,Z7175,Z2338,Z2338⟩,(R u63 Z3266 63),(R Z4678 u112 112)⟩,⟨⟨Z1297,(R Z6687 u108 108),Z1297,Z1297⟩,⟨(R u116 (R u113 Z2622 113) 116),Z7324,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,Z3593,(R Z4836 u72 72)⟩⟩,⟨⟨⟨(R Z270 u38 38),(R Z5090 u78 78),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z6879,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,(R u49 Z2927 49),Z3883⟩,⟨⟨(R (R u15 Z741 15) u16 16),(R Z5504 u112 112),(R (R u15 Z741 15) u16 16),(R (R u15 Z741 15) u16 16)⟩,⟨Z2050,Z7051,Z2050,Z2050⟩,(R u127 Z3163 127),Z4264⟩,⟨⟨Z1108,Z6087,Z1108,Z1108⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7201,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3325,(R (R Z4739 u72 72) u76 76)⟩,⟨⟨Z1369,Z6737,Z1369,Z1369⟩,⟨(R u49 Z2701 49),(R Z7378 u108 108),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3661,(R (R Z4898 u72 72) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4903 u72 72),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1389 u95 95),Z6747,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u113 Z2727 113),Z7397,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3689⟩,⟨⟨(R u102 Z292 102),(R Z5100 u78 78),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1765,Z6890,Z1765,Z1765⟩,(R u113 Z2947 113),(R (R Z3978 u72 72) u78 78)⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5518 u90 90),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u102 (R u100 Z2057 100) 102),Z7057,(R u102 (R u100 Z2057 100) 102),(R u102 (R u100 Z2057 100) 102)⟩,Z3177,(R Z4300 u112 112)⟩,⟨⟨Z1119,(R Z6131 u98 98),Z1119,Z1119⟩,⟨Z2475,Z7220,Z2475,Z2475⟩,Z3355,(R (R Z4748 u72 72) u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4949 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z6772,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R Z2777 u38 38),Z7577,(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3741⟩,⟨⟨(R u1 Z426 1),(R Z5191 u78 78),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R u100 (R Z1866 u98 98) 100) u108 108),Z6917,(R (R u100 (R Z1866 u98 98) 100) u108 108),(R (R u100 (R Z1866 u98 98) 100) u108 108)⟩,(R u106 Z2994 106),(R Z4028 u72 72)⟩,⟨⟨(R Z965 u84 84),(R Z5628 u112 112),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u106 Z2172 106),(R Z7102 u108 108),(R u106 Z2172 106),(R u106 Z2172 106)⟩,Z3212,(R Z4372 u90 90)⟩,⟨⟨(R (R (R Z1180 u71 71) u88 88) u95 95),(R Z6411 u98 98),(R (R (R Z1180 u71 71) u88 88) u95 95),(R (R (R Z1180 u71 71) u88 88) u95 95)⟩,⟨(R u113 Z2530 113),Z7244,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3437,(R Z4786 u72 72)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4998 u76 76) u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1508,Z6817,Z1508,Z1508⟩,⟨(R u63 Z2815 63),Z7632,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3810⟩,⟨⟨Z567,(R Z5404 u112 112),Z567,Z567⟩,⟨(R u102 Z1958 102),Z6960,(R u102 Z1958 102),(R u102 Z1958 102)⟩,(R u127 Z3051 127),(R (R Z4068 u76 76) u90 90)⟩,⟨⟨Z1045,(R Z5857 u112 112),Z1045,Z1045⟩,⟨Z2248,(R Z7136 u98 98),Z2248,Z2248⟩,(R u63 Z3237 63),Z4448⟩,⟨⟨Z1274,Z6599,Z1274,Z1274⟩,⟨(R u49 Z2551 49),Z7274,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3551,(R Z4812 u72 72)⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R Z5073 u78 78),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u96 (R u80 Z1644 80) 96),(R Z6839 u98 98),(R u96 (R u80 Z1644 80) 96),(R u96 (R u80 Z1644 80) 96)⟩,⟨(R u24 Z2879 24),(R (R Z7736 u98 98) u108 108),(R u24 Z2879 24),(R u24 Z2879 24)⟩,Z3866⟩,⟨⟨Z689,Z5440,Z689,Z689⟩,⟨Z2002,(R Z7029 u108 108),Z2002,Z2002⟩,(R u116 Z3115 116),(R Z4132 u78 78)⟩,⟨⟨Z1086,Z6027,Z1086,Z1086⟩,⟨(R (R Z2347 u77 77) u111 111),(R Z7183 u108 108),(R (R Z2347 u77 77) u111 111),(R (R Z2347 u77 77) u111 111)⟩,(R u127 Z3291 127),(R Z4696 u112 112)⟩,⟨⟨Z1305,Z6718,Z1305,Z1305⟩,⟨(R u113 Z2635 113),(R Z7338 u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3620,(R Z4847 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4917 u76 76) u78 78) u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1394,Z6752,Z1394,Z1394⟩,⟨(R u113 Z2738 113),Z7432,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3696⟩,⟨⟨(R u15 Z320 15),(R (R Z5112 u78 78) u90 90),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1789 u36 36),Z6901,(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u113 Z2956 113),(R Z3990 u72 72)⟩,⟨⟨Z864,(R (R Z5562 u90 90) u112 112),Z864,Z864⟩,⟨Z2083,Z7066,Z2083,Z2083⟩,Z3195,(R Z4314 u90 90)⟩,⟨⟨(R Z1123 u88 88),Z6163,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R Z2479 u16 16),Z7226,(R Z2479 u16 16),(R Z2479 u16 16)⟩,Z3376,(R (R Z4753 u72 72) u78 78)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4953 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1471,Z6778,Z1471,Z1471⟩,⟨(R u102 Z2787 102),Z7587,(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3749⟩,⟨⟨Z459,Z5324,Z459,Z459⟩,⟨(R Z1893 u38 38),Z6923,(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u106 Z3005 106),(R (R Z4036 u72 72) u112 112)⟩,⟨⟨(R u24 (R u20 Z971 20) 24),(R Z5683 u112 112),(R u24 (R u20 Z971 20) 24),(R u24 (R u20 Z971 20) 24)⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u108 108),(R Z7108 u98 98),(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108)⟩,Z3221,(R Z4404 u90 90)⟩,⟨⟨(R u24 (R u20 Z1189 20) 24),(R Z6495 u98 98),(R u24 (R u20 Z1189 20) 24),(R u24 (R u20 Z1189 20) 24)⟩,⟨(R u113 Z2534 113),(R Z7249 u98 98),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3456,(R Z4794 u72 72)⟩⟩,⟨⟨⟨(R Z87 u98 98),(R (R Z5032 u76 76) u112 112),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z1518,(R Z6824 u108 108),Z1518,Z1518⟩,⟨(R u127 Z2837 127),(R Z7655 u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3823⟩,⟨⟨Z581,(R Z5412 u112 112),Z581,Z581⟩,⟨(R u102 Z1965 102),(R Z6977 u108 108),(R u102 Z1965 102),(R u102 Z1965 102)⟩,(R u127 Z3062 127),(R Z4098 u76 76)⟩,⟨⟨Z1058,(R Z5870 u112 112),Z1058,Z1058⟩,⟨(R (R Z2264 u36 36) u42 42),Z7151,(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,(R u127 Z3249 127),Z4484⟩,⟨⟨Z1290,Z6631,Z1290,Z1290⟩,⟨(R u113 Z2572 113),(R Z7286 u108 108),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3566,(R (R Z4820 u72 72) u90 90)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5083 u78 78),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6855,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u116 Z2896 116),(R (R Z7761 u98 98) u108 108),(R u116 Z2896 116),(R u116 Z2896 116)⟩,Z3875⟩,⟨⟨(R Z693 u16 16),Z5452,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R (R Z2027 u71 71) u111 111),Z7040,(R (R Z2027 u71 71) u111 111),(R (R Z2027 u71 71) u111 111)⟩,(R u63 Z3128 63),(R Z4168 u78 78)⟩,⟨⟨(R u24 Z1090 24),Z6051,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2358,Z7190,Z2358,Z2358⟩,(R u127 (R u96 Z3299 96) 127),(R Z4716 u112 112)⟩,⟨⟨Z1313,Z6729,Z1313,Z1313⟩,⟨(R u116 (R u100 Z2681 100) 116),(R Z7348 u108 108),(R u116 (R u100 Z2681 100) 116),(R u116 (R u100 Z2681 100) 116)⟩,Z3637,(R Z4880 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4937 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z1402 20),(R Z6759 u108 108),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u113 Z2745 113),Z7437,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3704⟩,⟨⟨(R u24 Z365 24),(R (R Z5134 u78 78) u112 112),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u100 Z1798 100),Z6906,(R u100 Z1798 100),(R u100 Z1798 100)⟩,Z2966,(R (R Z3996 u72 72) u90 90)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5574 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z2108 u42 42),Z7071,(R Z2108 u42 42),(R Z2108 u42 42)⟩,Z3200,Z4346⟩,⟨⟨(R Z1128 u88 88),Z6207,(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨(R u49 Z2514 49),Z7236,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3412,(R (R Z4760 u72 72) u78 78)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4964 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1482,Z6791,Z1482,Z1482⟩,⟨Z2794,Z7604,Z2794,Z2794⟩,Z3760⟩,⟨⟨Z476,(R (R Z5336 u90 90) u112 112),Z476,Z476⟩,⟨(R u102 Z1899 102),Z6930,(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u63 Z3023 63),(R Z4044 u72 72)⟩,⟨⟨(R u24 (R u20 Z976 20) 24),Z5823,(R u24 (R u20 Z976 20) 24),(R u24 (R u20 Z976 20) 24)⟩,⟨Z2191,Z7116,Z2191,Z2191⟩,Z3225,(R Z4411 u90 90)⟩,⟨⟨(R u24 Z1198 24),(R Z6543 u98 98),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R u113 Z2538 113),(R Z7256 u98 98),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3463,(R Z4798 u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5044 u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u96 Z1528 96),Z6830,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u127 Z2847 127),(R Z7680 u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3848⟩,⟨⟨(R Z590 u16 16),(R Z5418 u90 90),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u102 (R Z1972 u98 98) 102),Z6984,(R u102 (R Z1972 u98 98) 102),(R u102 (R Z1972 u98 98) 102)⟩,Z3094,(R Z4110 u76 76)⟩,⟨⟨Z1074,Z5985,Z1074,Z1074⟩,⟨Z2319,(R Z7166 u108 108),Z2319,Z2319⟩,(R u127 Z3257 127),(R Z4634 u112 112)⟩,⟨⟨Z1294,Z6651,Z1294,Z1294⟩,⟨(R u49 Z2608 49),Z7305,(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3579,(R (R Z4824 u72 72) u90 90)⟩⟩,⟨⟨⟨Z247,(R Z5087 u78 78),Z247,Z247⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6867,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2912,(R Z7848 u108 108),Z2912,Z2912⟩,Z3880⟩,⟨⟨(R u15 Z731 15),Z5497,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2038,Z7044,Z2038,Z2038⟩,(R u127 Z3153 127),(R Z4184 u78 78)⟩,⟨⟨Z1095,Z6075,Z1095,Z1095⟩,⟨(R u106 (R u102 Z2379 102) 106),(R Z7197 u108 108),(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,Z3321,(R (R Z4736 u72 72) u76 76)⟩,⟨⟨Z1363,Z6733,Z1363,Z1363⟩,⟨(R u116 (R u100 Z2690 100) 116),(R Z7360 u98 98),(R u116 (R u100 Z2690 100) 116),(R u116 (R u100 Z2690 100) 116)⟩,Z3644,(R Z4892 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4944 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z1409 20),Z6766,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2768,(R Z7481 u108 108),Z2768,Z2768⟩,Z3726⟩,⟨⟨(R Z375 u16 16),(R (R Z5183 u78 78) u112 112),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u116 (R u100 Z1850 100) 116),(R Z6912 u108 108),(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,(R Z2986 u42 42),(R Z4004 u72 72)⟩,⟨⟨(R u20 Z922 20),(R (R Z5582 u90 90) u112 112),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u106 Z2119 106),Z7096,(R u106 Z2119 106),(R u106 Z2119 106)⟩,Z3208,(R Z4356 u112 112)⟩,⟨⟨Z1168,(R Z6311 u98 98),Z1168,Z1168⟩,⟨(R u113 Z2526 113),Z7240,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3432,(R (R Z4766 u72 72) u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4975 u76 76) u90 90) u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1499 u77 77) u95 95),(R Z6808 u98 98),(R (R Z1499 u77 77) u95 95),(R (R Z1499 u77 77) u95 95)⟩,⟨(R u102 Z2799 102),(R Z7625 u108 108),(R u102 Z2799 102),(R u102 Z2799 102)⟩,Z3764⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),Z5349,(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨Z1923,(R Z6936 u98 98),Z1923,Z1923⟩,(R u63 Z3037 63),(R Z4058 u76 76)⟩,⟨⟨(R u20 Z984 20),(R Z5833 u112 112),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R (R (R Z2237 u75 75) u108 108) u111 111),(R Z7123 u108 108),(R (R (R Z2237 u75 75) u108 108) u111 111),(R (R (R Z2237 u75 75) u108 108) u111 111)⟩,Z3229,(R Z4416 u90 90)⟩,⟨⟨Z1236,Z6571,Z1236,Z1236⟩,⟨(R u49 Z2547 49),Z7264,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3495,(R Z4807 u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5052 u76 76) u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1551 u78 78) u90 90),(R Z6834 u108 108),(R (R Z1551 u78 78) u90 90),(R (R Z1551 u78 78) u90 90)⟩,⟨Z2855,Z7728,Z2855,Z2855⟩,Z3860⟩,⟨⟨(R u15 Z634 15),(R (R Z5427 u90 90) u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1977,Z6990,Z1977,Z1977⟩,(R u116 Z3099 116),(R Z4120 u76 76)⟩,⟨⟨(R u24 Z1078 24),Z6003,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R Z2342 u111 111),Z7176,(R Z2342 u111 111),(R Z2342 u111 111)⟩,(R u63 Z3267 63),(R Z4680 u112 112)⟩,⟨⟨Z1298,Z6695,Z1298,Z1298⟩,⟨(R u116 (R u113 Z2623 113) 116),(R Z7327 u108 108),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,Z3595,(R Z4837 u72 72)⟩⟩,⟨⟨⟨(R Z271 u38 38),(R Z5094 u78 78),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z6883,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,(R u49 Z2932 49),Z3885⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5505 u112 112),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z2051 u36 36) u38 38),Z7052,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,(R u127 Z3164 127),Z4284⟩,⟨⟨Z1109,Z6095,Z1109,Z1109⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7215,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3326,(R (R Z4743 u72 72) u76 76)⟩,⟨⟨Z1371,(R Z6738 u98 98),Z1371,Z1371⟩,⟨(R u49 Z2705 49),Z7379,(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3663,(R (R Z4899 u72 72) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19056 ok19056)
