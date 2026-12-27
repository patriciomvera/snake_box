import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1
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
private def s33462 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440993) (lf 7674755338759085572108) (lf 57349)) (node (lf 56628003266567) (lf 981902379597906006) (lf 8707773037675025088580) (lf 56628003266567)) (node (lf 62128917192783) (lf 117661166649390) (lf 62128917192783) (lf 62128917192783)) (node (lf 2023543) (lf 1004396186532397094) (lf 2023543) (lf 2023543))) (node (node (lf 13490004103) (lf 136350381572163) (lf 936856480001851412) (lf 13490004103)) (node (lf 499769) (lf 1116992771199516688) (lf 499769) (lf 499769)) (node (lf 12765696389844702937114) (lf 113254932774976) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 14020102025499227619388) (lf 1098983324787834936) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 14161436819) (lf 109962102800412) (lf 7231952432688632627242) (lf 14161436819)) (node (lf 8389107771) (lf 1116976278525034520) (lf 8389107771) (lf 8389107771)) (node (lf 860261) (lf 8043744299713359953998) (lf 860261) (lf 860261)) (node (lf 3285391) (lf 122609640079442) (lf 3285391) (lf 3285391))) (node (node (lf 8043618171440365453450) (lf 102265520750650) (lf 9003074055346641010738) (lf 8043618171440365453450)) (node (lf 128107132035271) (lf 1008892084880785436) (lf 128107132035271) (lf 128107132035271)) (node (lf 68727060930667) (lf 1062954524547579912) (lf 68727060930667) (lf 68727060930667)) (node (lf 3473719) (lf 7231970428395444469768) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1204363) (lf 3342697) (lf 846767993437601812) (lf 1204363)) (node (lf 15637880969) (lf 1135026965952036954) (lf 936859779073704010) (lf 15637880969)) (node (lf 1728595) (lf 119854284357678) (lf 1728595) (lf 1728595)) (node (lf 9150697582724241866934) (lf 1098983323579875366) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 13624270987) (lf 113260637044752) (lf 1044949469739221012) (lf 13624270987)) (node (lf 93696104730989123407757334) (lf 136352864600080) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138553499271324) (lf 123152819290176) (lf 138553499271324) (lf 138553499271324)) (node (lf 16980484285) (lf 1099000917242314812) (lf 16980484285) (lf 16980484285))) (node (node (lf 5838921751) (lf 1134996726765027356) (lf 1098971775352111146) (lf 5838921751)) (node (lf 1564855) (lf 83567984508952) (lf 1564855) (lf 1564855)) (node (lf 7047274535) (lf 9298140915524447191126) (lf 7047274535) (lf 7047274535)) (node (lf 3375377) (lf 134148203995224) (lf 3375377) (lf 3375377))) (node (node (lf 846764701413228684) (lf 13086851136) (lf 8707746009480191049784) (lf 846764701413228684)) (node (lf 99740291233317385855918146) (lf 85767007764508) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7584211023) (lf 945832893937762316) (lf 7584211023) (lf 7584211023)) (node (lf 3178821) (lf 747674506507747340) (lf 3178821) (lf 3178821)))) (node (node (node (lf 565253) (lf 3252619) (lf 828760191729549332) (lf 565253)) (node (lf 1941645) (lf 837753097467133968) (lf 9003074085033454960744) (lf 1941645)) (node (lf 1728709) (lf 1008916279908368438) (lf 1728709) (lf 1728709)) (node (lf 136905775456441) (lf 891817741525762098) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 85771370446980) (lf 819738699561877528) (lf 6936777503711955402790) (lf 85771370446980)) (node (lf 66524279136281) (lf 117655261069328) (lf 66524279136281) (lf 66524279136281)) (node (lf 17248821457) (lf 1008923977697722454) (lf 17248821457) (lf 17248821457)) (node (lf 2105567) (lf 909835982755938374) (lf 2105567) (lf 2105567))) (node (node (lf 48929945329673) (lf 123156241842222) (lf 8560136024794692288562) (lf 48929945329673)) (node (lf 1459221259950268482) (lf 927825091357147160) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 66528037642341) (lf 127558314950719) (lf 66528037642341) (lf 66528037642341)) (node (lf 3490077) (lf 828737101985120264) (lf 3490077) (lf 3490077))) (node (node (lf 1269911) (lf 13423108208) (lf 1044936275599753272) (lf 1269911)) (node (lf 44535388921869) (lf 1116978477548535836) (lf 44535388921869) (lf 44535388921869)) (node (lf 1990771) (lf 97862910623764) (lf 1990771) (lf 1990771)) (node (lf 3342667) (lf 9002758782482003574796) (lf 3342667) (lf 3342667)))) (node (node (node (lf 11208302727) (lf 3359103) (lf 945857082320945172) (lf 11208302727)) (node (lf 63225878437907) (lf 1008892084880637968) (lf 63225878437907) (lf 63225878437907)) (node (lf 1108007568553951430) (lf 1116994970222854202) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8255332411) (lf 882806688410271800) (lf 8255332411) (lf 8255332411))) (node (node (lf 10035389073414974177288) (lf 1008895936929988632) (lf 9002893904764476096550) (lf 10035389073414974177288)) (node (lf 67623924883483) (lf 900805697581842456) (lf 67623924883483) (lf 67623924883483)) (node (lf 1876163) (lf 1008919572671742028) (lf 1876163) (lf 1876163)) (node (lf 8658034801) (lf 111057050468426) (lf 8658034801) (lf 8658034801))) (node (node (lf 1946378259) (lf 963870386754863158) (lf 7748542335944778924082) (lf 1946378259)) (node (lf 98531217821735768159698950) (lf 9298122867041077215256) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315742795) (lf 1004410478170505224) (lf 7315742795) (lf 7315742795)) (node (lf 3227943) (lf 7231925392399170682888) (lf 3227943) (lf 3227943))) (node (node (lf 4362346521) (lf 13087146060) (lf 8560199080687033729084) (lf 4362346521)) (node (lf 114912858300615) (lf 102258876825646) (lf 114912858300615) (lf 114912858300615)) (node (lf 16846315731) (lf 114355585286164) (lf 16846315731) (lf 16846315731)) (node (lf 3342675) (lf 9002839847275296391180) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 548871) (lf 3539297) (lf 8707773006888699510796) (lf 548871)) (node (lf 12282290311) (lf 117660831318102) (lf 9002947964452679057476) (lf 12282290311)) (node (lf 53331750395921) (lf 119852807847982) (lf 53331750395921) (lf 53331750395921)) (node (lf 7986896951) (lf 1004406082137194534) (lf 7986896951) (lf 7986896951))) (node (node (lf 13490135177) (lf 107212852920336) (lf 1062957271447273492) (lf 13490135177)) (node (lf 499733) (lf 102262098051088) (lf 499733) (lf 499733)) (node (lf 14698504347) (lf 7516815424) (lf 14698504347) (lf 14698504347)) (node (lf 139105067245805) (lf 1004410481660166204) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1946361877) (lf 927831143905607708) (lf 828755795830571050) (lf 1946361877)) (node (lf 68723839311901) (lf 819738700165857304) (lf 68723839311901) (lf 68723839311901)) (node (lf 7852564549) (lf 8265123242996786741326) (lf 7852564549) (lf 7852564549)) (node (lf 3350935) (lf 1062964968028889170) (lf 3350935) (lf 3350935))) (node (node (lf 33537050976269) (lf 963877535123947578) (lf 7674692312553558081592) (lf 33537050976269)) (node (lf 114912455598217) (lf 819740898383806492) (lf 114912455598217) (lf 114912455598217)) (node (lf 68727060930637) (lf 1098953083654496264) (lf 68727060930637) (lf 68727060930637)) (node (lf 3359035) (lf 7674728314962298044424) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597587) (lf 3309933) (lf 91265370996756) (lf 1597587)) (node (lf 58827831894059) (lf 1117015865977405536) (lf 8707809069770579001418) (lf 58827831894059)) (node (lf 63228026183699) (lf 136347495825454) (lf 63228026183699) (lf 63228026183699)) (node (lf 70926621122665) (lf 1044940128319766570) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1155085) (lf 119857706909712) (lf 1044950569250865172) (lf 1155085)) (node (lf 135801968418983) (lf 123151745384464) (lf 135801968418983) (lf 135801968418983)) (node (lf 778327) (lf 1135043453861691456) (lf 778327) (lf 778327)) (node (lf 1056863) (lf 936856481008582724) (lf 1056863) (lf 1056863))) (node (node (lf 14429659287) (lf 102265520603182) (lf 7305739413381651562546) (lf 14429659287)) (node (lf 11806492703664705601568) (lf 1008889885857677336) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 6912794663) (lf 1135024762163953750) (lf 6912794663) (lf 6912794663)) (node (lf 3522833) (lf 1062977070374420584) (lf 3522833) (lf 3522833))) (node (node (lf 221207) (lf 123156241842240) (lf 8560181064089500958776) (lf 221207)) (node (lf 99740291233317385788735498) (lf 1134992876326354972) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040911055) (lf 1044940126306500620) (lf 16040911055) (lf 16040911055)) (node (lf 3293509) (lf 846753699786293260) (lf 3293509) (lf 3293509)))) (node (node (node (lf 107761535877253) (lf 3449251) (lf 909824986230177812) (lf 107761535877253)) (node (lf 61026049810471) (lf 927825091356721168) (lf 61026049810471) (lf 61026049810471)) (node (lf 16376283332) (lf 1008906378532192310) (lf 16376283332) (lf 16376283332)) (node (lf 141303956185273) (lf 1004418177570586674) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 3154255887) (lf 89620398735384) (lf 6936804525309719674918) (lf 3154255887)) (node (lf 66524816023577) (lf 119854284357648) (lf 66524816023577) (lf 66524816023577)) (node (lf 843877) (lf 1008926176720978010) (lf 843877) (lf 843877)) (node (lf 2056415) (lf 108864469663814) (lf 2056415) (lf 2056415))) (node (node (lf 84626873552489231146975240) (lf 13087146030) (lf 7453367409167124955186) (lf 84626873552489231146975240)) (node (lf 11953940561512599404548) (lf 83570400526360) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1621361844068098150) (lf 105012487421960) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3440927) (lf 909801896485748744) (lf 3440927) (lf 3440927))) (node (node (lf 1237135) (lf 138551887888451) (lf 9003056044246666379320) (lf 1237135)) (node (lf 59928820162629) (lf 8265069172313467502620) (lf 59928820162629) (lf 59928820162629)) (node (lf 7852679219) (lf 122607894986772) (lf 7852679219) (lf 7852679219)) (node (lf 3457359) (lf 6936777489418304241676) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13356032135) (lf 3473791) (lf 1098979471933243412) (lf 13356032135)) (node (lf 837769598262853778) (lf 102258474074128) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9076798001593970114710) (lf 963872580610654266) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980598971) (lf 1004413779926663224) (lf 16980598971) (lf 16980598971))) (node (node (lf 1204243) (lf 1116982327987077144) (lf 936839987864404006) (lf 1204243)) (node (lf 103916399648923) (lf 8264843990133075312664) (lf 103916399648923) (lf 103916399648923)) (node (lf 1892547) (lf 1008923970718318668) (lf 1892547) (lf 1892547)) (node (lf 8657969217) (lf 1098989367538212938) (lf 8657969217) (lf 8657969217))) (node (node (lf 6107127827) (lf 1008906383028650038) (lf 7748569357542543196210) (lf 6107127827)) (node (lf 127008023060679) (lf 1008889886931681304) (lf 127008023060679) (lf 127008023060679)) (node (lf 7181262891) (lf 909832137216704520) (lf 7181262891) (lf 7181262891)) (node (lf 3195179) (lf 7748434226463977652232) (lf 3195179) (lf 3195179))) (node (node (lf 6510092321) (lf 138551552344140) (lf 9002947960054632546364) (lf 6510092321)) (node (lf 114912858267791) (lf 1116994970222805038) (lf 114912858267791) (lf 114912858267791)) (node (lf 68727597867123) (lf 122609640030228) (lf 68727597867123) (lf 68727597867123)) (node (lf 3211609) (lf 846753701665669132) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1138821) (lf 3260771) (lf 8707809035685718540300) (lf 1138821)) (node (lf 1368201) (lf 1135024766928781398) (lf 1062957271447437380) (lf 1368201)) (node (lf 12396644407632502292496) (lf 138546787221550) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16712130791) (lf 1004413778718703654) (lf 16712130791) (lf 16712130791))) (node (node (lf 2885787659) (lf 107214597963792) (lf 1044943972181000212) (lf 2885787659)) (node (lf 11363716799950966112276) (lf 7516717072) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 15101288605) (lf 113257214492736) (lf 15101288605) (lf 15101288605)) (node (lf 141304224719085) (lf 945859282216828988) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1237015) (lf 981874339434151964) (lf 7453331375972059414570) (lf 1237015)) (node (lf 139100906021021) (lf 8264961083723387158552) (lf 139100906021021) (lf 139100906021021)) (node (lf 16443580645) (lf 1008919573745631310) (lf 16443580645) (lf 16443580645)) (node (lf 3260681) (lf 1099000918718709842) (lf 3260681) (lf 3260681))) (node (node (lf 10478020867438799962124) (lf 1008913531397734458) (lf 8707709980683172020280) (lf 10478020867438799962124)) (node (lf 936859236700815496) (lf 9297978754052024352796) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 13429788191944845590604) (lf 122604941901836) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3350935) (lf 8560199052099731406856) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409359877) (lf 3408241) (lf 828755793682972692) (lf 1409359877)) (node (lf 15772115115) (lf 136352529055856) (lf 8707908148962381332554) (lf 15772115115)) (node (lf 12470512453668770955282) (lf 100060658925622) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 70926621024345) (lf 1098971775352168490) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 42332338626565) (lf 10939662352) (lf 134148203937812) (lf 42332338626565)) (node (lf 9076653869361651826838) (lf 963883575726948368) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827031) (lf 123158724870220) (lf 1827031) (lf 1827031)) (node (lf 1007679) (lf 122608700555332) (lf 1007679) (lf 1007679))) (node (node (lf 14429642887) (lf 13423370286) (lf 828760193877082162) (lf 14429642887)) (node (lf 581699) (lf 109961363947544) (lf 581699) (lf 581699)) (node (lf 15638257831) (lf 1117015860944175200) (lf 15638257831) (lf 15638257831)) (node (lf 3326229) (lf 1099008064269221996) (lf 3326229) (lf 3326229))) (node (node (lf 778263) (lf 136350381572160) (lf 909828285704781880) (lf 778263)) (node (lf 129207314768011) (lf 109961632677916) (lf 129207314768011) (lf 129207314768011)) (node (lf 70926084186217) (lf 1062926485121916940) (lf 70926084186217) (lf 70926084186217)) (node (lf 3227975) (lf 936825693675880460) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4764803079) (lf 3219847) (lf 1044932977064558612) (lf 4764803079)) (node (lf 3959873587) (lf 83570400100368) (lf 3959873587) (lf 3959873587)) (node (lf 48934106587159) (lf 9150593966940080570422) (lf 48934106587159) (lf 48934106587159)) (node (lf 1121531563521933496) (lf 1062972119552196658) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 5301985295) (lf 89620398833688) (lf 9002839861568947552294) (lf 5301985295)) (node (lf 136901614297241) (lf 1135030259721961488) (lf 136901614297241) (lf 136901614297241)) (node (lf 876647) (lf 123158725001312) (lf 876647) (lf 876647)) (node (lf 2023615) (lf 1044943972181205062) (lf 2023615) (lf 2023615))) (node (node (lf 101715631349897) (lf 138551552344110) (lf 8560172053591711318066) (lf 101715631349897)) (node (lf 1026930679425286276) (lf 8043708241229526974488) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638257865) (lf 1004393985495842824) (lf 15638257865) (lf 15638257865)) (node (lf 3178789) (lf 1062924286098046984) (lf 3178789) (lf 3178789))) (node (node (lf 1826959) (lf 117658683621452) (lf 7748515319844572790844) (lf 1826959)) (node (lf 12249124497688531386380) (lf 8265105201110486532124) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8255332403) (lf 122608700391444) (lf 8255332403) (lf 8255332403)) (node (lf 3211601) (lf 7231952416195958210572) (lf 3211601) (lf 3211601)))) (node (node (node (lf 9739988966106397196292) (lf 10939293742) (lf 936852081955274772) (lf 9739988966106397196292)) (node (lf 8929061901273685835922) (lf 113254932529168) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 66526963769369) (lf 9298167921729048674362) (lf 66526963769369) (lf 66526963769369)) (node (lf 16846250171) (lf 1004418177973239864) (lf 16846250171) (lf 16846250171))) (node (node (lf 5570224147) (lf 89620667023388) (lf 9003074048749571244070) (lf 5570224147)) (node (lf 9224227824150620029082) (lf 819738698689396760) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1925283) (lf 1008926169741606988) (lf 1925283) (lf 1925283)) (node (lf 17249018081) (lf 122609505861712) (lf 17249018081) (lf 17249018081))) (node (node (lf 10537361547) (lf 1116992774085738550) (lf 945853784188928050) (lf 10537361547)) (node (lf 8486466157489772093634) (lf 1134990677303492632) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15906726059) (lf 945830694914506760) (lf 15906726059) (lf 15906726059)) (node (lf 3359023) (lf 9002812823478508863496) (lf 3359023) (lf 3359023))) (node (node (lf 123156108116120) (lf 1008919577168183374) (lf 9003056046445689634876) (lf 123156108116120)) (node (lf 8191291231262545068174) (lf 113254932676654) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8121131109) (lf 127556167467028) (lf 8121131109) (lf 8121131109)) (node (lf 3359067) (lf 7453367388276404027404) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1138823) (lf 3211625) (lf 9003056020057410568204) (lf 1138823)) (node (lf 15637733513) (lf 119859854573658) (lf 8560199086184591867974) (lf 15637733513)) (node (lf 14027440328) (lf 117655261069358) (lf 14027440328) (lf 14027440328)) (node (lf 16577880247) (lf 122606687289382) (lf 16577880247) (lf 16577880247))) (node (node (lf 9597722763) (lf 13423108112) (lf 1044946171204288532) (lf 9597722763)) (node (lf 65424633258023) (lf 113263120072720) (lf 65424633258023) (lf 65424633258023)) (node (lf 2072801) (lf 117655261069376) (lf 2072801) (lf 2072801)) (node (lf 17249050813) (lf 122608163684412) (lf 17249050813) (lf 17249050813))) (node (node (lf 5838675991) (lf 89620667564060) (lf 7748515309948968140842) (lf 5838675991)) (node (lf 516155) (lf 837753098675372056) (lf 516155) (lf 516155)) (node (lf 16443547845) (lf 1135020364117442638) (lf 16443547845) (lf 16443547845)) (node (lf 3195149) (lf 129755190755416) (lf 3195149) (lf 3195149))) (node (node (lf 12684861595) (lf 1135009371618508858) (lf 7674728341350577111096) (lf 12684861595)) (node (lf 1663051) (lf 8264979100320919928860) (lf 1663051) (lf 1663051)) (node (lf 138554371817700) (lf 882782499154460684) (lf 138554371817700) (lf 138554371817700)) (node (lf 3473729) (lf 9002956938666584981512) (lf 3473729) (lf 3473729)))) (node (node (node (lf 106501) (lf 3506545) (lf 945849385739436052) (lf 106501)) (node (lf 1941675) (lf 1135043458626453624) (lf 9003056057440805912656) (lf 1941675)) (node (lf 16309248211) (lf 1008906378532094006) (lf 16309248211) (lf 16309248211)) (node (lf 113643749955258445950812216) (lf 882803388063408178) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 9887797105876965343236) (lf 878287699444989976) (lf 6936741474914936373286) (lf 9887797105876965343236)) (node (lf 3825655833) (lf 1117005965339246608) (lf 3825655833) (lf 3825655833)) (node (lf 12986944728738332016672) (lf 963883583377424462) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 115457138689183988937637950) (lf 1062957271447494724) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 48929945346069) (lf 117658683621422) (lf 7231970451485188653106) (lf 48929945346069)) (node (lf 1630403) (lf 1008916277895102488) (lf 1630403) (lf 1630403)) (node (lf 16577781927) (lf 14965792788) (lf 16577781927) (lf 16577781927)) (node (lf 3375389) (lf 7231754255613330292744) (lf 3375389) (lf 3375389))) (node (node (lf 1319063) (lf 13423108172) (lf 936849883469054008) (lf 1319063)) (node (lf 1053962173196812426) (lf 963856087936237596) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 13577312605488510992464) (lf 122606686879764) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3162443) (lf 1062926485121302540) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4764917767) (lf 3441021) (lf 882806686598234132) (lf 4764917767)) (node (lf 7718002739) (lf 837755296490422288) (lf 7718002739) (lf 7718002739)) (node (lf 103367511432038939215151126) (lf 963872580610555962) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8389615731) (lf 1099000916571226162) (lf 8389615731) (lf 8389615731))) (node (node (lf 18143082815497) (lf 963859940656201752) (lf 9002857875967457067046) (lf 18143082815497)) (node (lf 33539064487979) (lf 702645107840745496) (lf 33539064487979) (lf 33539064487979)) (node (lf 13060808272824844976194) (lf 138551887888496) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 8658067577) (lf 1098987173548294214) (lf 8658067577) (lf 8658067577))) (node (node (lf 101165338640520) (lf 109963377926198) (lf 891810588660383794) (lf 101165338640520)) (node (lf 12027736550504854511682) (lf 9298086838244058185752) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16712016073) (lf 828737104602660872) (lf 16712016073) (lf 16712016073)) (node (lf 3309861) (lf 7231889363602151653384) (lf 3309861) (lf 3309861))) (node (node (lf 2214830097) (lf 123156241842252) (lf 7453376421863937851452) (lf 2214830097)) (node (lf 61028331806791) (lf 100059853537326) (lf 61028331806791) (lf 61028331806791)) (node (lf 16443662547) (lf 111063492804628) (lf 16443662547) (lf 16443662547)) (node (lf 3162451) (lf 7748461250260765179916) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1188963496839159814) (lf 113260637044803) (lf 1062952873400696852) (lf 1188963496839159814)) (node (lf 4094058517) (lf 136347495284752) (lf 4094058517) (lf 4094058517)) (node (lf 1794139) (lf 123158724870208) (lf 1794139) (lf 1794139)) (node (lf 68727732084845) (lf 1044940129259290680) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12013723795) (lf 837759151358033948) (lf 801734198066298922) (lf 12013723795)) (node (lf 4362575931) (lf 927825091356901400) (lf 4362575931) (lf 4362575931)) (node (lf 1876069) (lf 1135030259721961548) (lf 1876069) (lf 1876069)) (node (lf 3195139) (lf 1062963868517261392) (lf 3195139) (lf 3195139))) (node (node (lf 14698111123) (lf 102265520652346) (lf 1062947375842787378) (lf 14698111123)) (node (lf 8486466157489704943750) (lf 109961632137244) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846250155) (lf 122604674023432) (lf 16846250155) (lf 16846250155)) (node (lf 3424565) (lf 7674674271766769500168) (lf 3424565) (lf 3424565))) (node (node (lf 19596607492) (lf 1117005970372755534) (lf 7674755369545411149892) (lf 19596607492)) (node (lf 1712209) (lf 7516717102) (lf 1712209) (lf 1712209)) (node (lf 16980582645) (lf 129757338238996) (lf 16980582645) (lf 16980582645)) (node (lf 3539291) (lf 8560172032700990390284) (lf 3539291) (lf 3539291)))))) (node (node (node (node (node (lf 155653) (lf 3473761) (lf 7748542315054057996300) (lf 155653)) (node (lf 1324087980348203014) (lf 1008923975214694486) (lf 936856480538820676) (lf 1324087980348203014)) (node (lf 53331750412305) (lf 123158724870190) (lf 53331750412305) (lf 53331750412305)) (node (lf 8121147507) (lf 860285396503117862) (lf 8121147507) (lf 8121147507))) (node (node (lf 10268778629) (lf 89620398407696) (lf 945863679390810132) (lf 10268778629)) (node (lf 4094107669) (lf 1135007169977434128) (lf 4094107669) (lf 4094107669)) (node (lf 14698569931) (lf 117653516156992) (lf 14698569931) (lf 14698569931)) (node (lf 14020102025499227553852) (lf 1098979471933562936) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 945853788618670227) (lf 89620667269148) (lf 7305739408983605051434) (lf 945853788618670227)) (node (lf 68723570860061) (lf 1134990677302951960) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852630117) (lf 8265105228598277226574) (lf 7852630117) (lf 7852630117)) (node (lf 3293443) (lf 1044950575089516626) (lf 3293443) (lf 3293443))) (node (node (lf 1286173) (lf 107214866579514) (lf 7231970454783723536440) (lf 1286173)) (node (lf 114912455614601) (lf 85769423536156) (lf 114912455614601) (lf 114912455614601)) (node (lf 62129722712141) (lf 1062924286098661384) (lf 62129722712141) (lf 62129722712141)) (node (lf 3506487) (lf 846751502642413576) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1335435) (lf 3178861) (lf 882796790993436692) (lf 1335435)) (node (lf 127555698213000) (lf 123156241973344) (lf 8560226109981379395658) (lf 127555698213000)) (node (lf 63228026216531) (lf 123152819290158) (lf 63228026216531) (lf 63228026216531)) (node (lf 2039929) (lf 1098969576328912934) (lf 2039929) (lf 2039929))) (node (node (lf 13624369291) (lf 113262784528400) (lf 1062963868517138452) (lf 13624369291)) (node (lf 101717107957927) (lf 138551887888400) (lf 101717107957927) (lf 101717107957927)) (node (lf 1826911) (lf 1117015860944044096) (lf 1826911) (lf 1826911)) (node (lf 9445872513900345131196) (lf 891820484734795844) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10268893331) (lf 1135014318951071772) (lf 9003056036550084984874) (lf 10268893331)) (node (lf 11806208975238779568160) (lf 927825091357048856) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7449927751) (lf 1008923971792142422) (lf 7449927751) (lf 7449927751)) (node (lf 3408145) (lf 134155384815704) (lf 3408145) (lf 3408145))) (node (node (lf 270363) (lf 113260637044800) (lf 9002893914660080746552) (lf 270363)) (node (lf 99739700883462732043010058) (lf 1008892084880932892) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584210991) (lf 105012756414476) (lf 7584210991) (lf 7584210991)) (node (lf 3195205) (lf 765688905285664780) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9463472261) (lf 3375481) (lf 846774590507466772) (lf 9463472261)) (node (lf 15906349197) (lf 83567178874896) (lf 15906349197) (lf 15906349197)) (node (lf 2007251) (lf 1117002670965456950) (lf 2007251) (lf 2007251)) (node (lf 141303956283625) (lf 1004411580500721714) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1171471) (lf 878301993096364056) (lf 7231925408891845099558) (lf 1171471)) (node (lf 4362543129) (lf 1117010363385823248) (lf 4362543129) (lf 4362543129)) (node (lf 15101206689) (lf 117661166862422) (lf 15101206689) (lf 15101206689)) (node (lf 2105535) (lf 1004413780866187334) (lf 2105535) (lf 2105535))) (node (node (lf 48932092846101) (lf 123151745310766) (lf 8707709977384637136946) (lf 48932092846101)) (node (lf 1459208065340948484) (lf 963853888912982040) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 13282196226605860044900) (lf 860264503768612872) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3522845) (lf 846751500763037704) (lf 3522845) (lf 3522845))) (node (node (lf 1269903) (lf 13423370352) (lf 1062950674377670712) (lf 1269903)) (node (lf 59928551710789) (lf 1134992876326453276) (lf 59928551710789) (lf 59928551710789)) (node (lf 7986913395) (lf 122607492284436) (lf 7986913395) (lf 7986913395)) (node (lf 3391821) (lf 6567806579146423091212) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13355786375) (lf 3383707) (lf 101160975794196) (lf 13355786375)) (node (lf 102816619585683) (lf 85769423388688) (lf 102816619585683) (lf 102816619585683)) (node (lf 999917328870719638) (lf 1135009369000771642) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8255135803) (lf 1004410481391730744) (lf 8255135803) (lf 8255135803))) (node (node (lf 10035389081661512728588) (lf 1008913529116033048) (lf 891803991590617126) (lf 10035389081661512728588)) (node (lf 94905178124558541550665754) (lf 702645109854011416) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876131) (lf 113257214492748) (lf 1876131) (lf 1876131)) (node (lf 8658034785) (lf 1044946171204460618) (lf 8658034785) (lf 8658034785))) (node (node (lf 3959660571) (lf 963877534855512118) (lf 909824987169898546) (lf 3959660571)) (node (lf 118211393167559) (lf 8265123213309972791320) (lf 118211393167559) (lf 118211393167559)) (node (lf 7315742763) (lf 891817738707189768) (lf 7315742763) (lf 7315742763)) (node (lf 3309863) (lf 7305712368694143107080) (lf 3309863) (lf 3309863))) (node (node (lf 6509830169) (lf 136350381572172) (lf 9002920938456868274236) (lf 6509830169)) (node (lf 131405666967755) (lf 102259682132014) (lf 131405666967755) (lf 131405666967755)) (node (lf 16846315699) (lf 122609505796116) (lf 16846315699) (lf 16846315699)) (node (lf 3424599) (lf 7231970430594467725324) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 155659) (lf 3162467) (lf 936825694213242892) (lf 155659)) (node (lf 15503646887) (lf 1117010366271782998) (lf 945863679793578052) (lf 15503646887)) (node (lf 62127843418129) (lf 123151745384494) (lf 62127843418129) (lf 62127843418129)) (node (lf 7986798647) (lf 882796792805621798) (lf 7986798647) (lf 7986798647))) (node (node (lf 900803497552822404) (lf 10939121680) (lf 1098986069003108372) (lf 900803497552822404)) (node (lf 958525) (lf 13422297104) (lf 958525) (lf 958525)) (node (lf 9224371956382669815962) (lf 136347495530560) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599029) (lf 891816086688284732) (lf 16980599029) (lf 16980599029))) (node (node (lf 1677893637) (lf 927848736091652124) (lf 8560118005998136262698) (lf 1677893637)) (node (lf 8389107741) (lf 7600878297068635340824) (lf 8389107741) (lf 8389107741)) (node (lf 958565) (lf 981897975981359182) (lf 958565) (lf 958565)) (node (lf 3178761) (lf 1062972121699680338) (lf 3178761) (lf 3178761))) (node (node (lf 85835946946058649289785356) (lf 981886984287633466) (lf 7748479288848530505784) (lf 85835946946058649289785356)) (node (lf 128106595131529) (lf 900819991501651996) (lf 128106595131529) (lf 128106595131529)) (node (lf 13429788193594314408036) (lf 1099000913752653832) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3391803) (lf 882780299661443080) (lf 3391803) (lf 3391803)))) (node (node (node (lf 7158066364012550996100) (lf 3342701) (lf 1044926379994693652) (lf 7158066364012550996100)) (node (lf 1342130966160039946) (lf 1135030262339436640) (lf 1044946171204403274) (lf 1342130966160039946)) (node (lf 12470512453668972421186) (lf 138546787516462) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 66528306077785) (lf 1044957720505810986) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 15944059559947) (lf 119859854393360) (lf 1098993765584617492) (lf 15944059559947)) (node (lf 7010591510958326464662) (lf 7516815376) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778319) (lf 113263120072780) (lf 778319) (lf 778319)) (node (lf 1007735) (lf 945863680263340100) (lf 1007735) (lf 1007735))) (node (node (lf 12282159251) (lf 10939269166) (lf 7453313365971596410930) (lf 12282159251)) (node (lf 11806492703664705568800) (lf 83570400428056) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040927463) (lf 1008926170815397978) (lf 16040927463) (lf 16040927463)) (node (lf 3391763) (lf 1099005865245966440) (lf 3391763) (lf 3391763))) (node (node (lf 221199) (lf 123158389325888) (lf 9002902921859335503928) (lf 221199)) (node (lf 129207314800843) (lf 109961632383004) (lf 129207314800843) (lf 129207314800843)) (node (lf 131407344877774) (lf 1044912086343999500) (lf 131407344877774) (lf 131407344877774)) (node (lf 3342661) (lf 882782497342128140) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1105927) (lf 3506553) (lf 936846584397053972) (lf 1105927)) (node (lf 11142328850567594852366) (lf 963853888912556048) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1761367) (lf 1116992771199696950) (lf 1761367) (lf 1761367)) (node (lf 1153058410315284712) (lf 105015306551346) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 5301739535) (lf 107212584779800) (lf 7231952430489609371686) (lf 5301739535)) (node (lf 11511308769138242404376) (lf 1135026961187029008) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 876645) (lf 119860190117978) (lf 876645) (lf 876645)) (node (lf 2056383) (lf 108858027212870) (lf 2056383) (lf 2056383))) (node (node (lf 84628054252200188107210772) (lf 136350381572142) (lf 7674728338052042227762) (lf 84628054252200188107210772)) (node (lf 15369576645) (lf 1116976278525280280) (lf 15369576645) (lf 15369576645)) (node (lf 1621361844068098148) (lf 74773166194696) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3473695) (lf 936823494652624904) (lf 3473695) (lf 3473695))) (node (node (lf 1564823) (lf 138551888470140) (lf 9003074058645175894072) (lf 1564823)) (node (lf 44535388872717) (lf 927827292662120476) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986896979) (lf 122608163454996) (lf 7986896979) (lf 7986896979)) (node (lf 3490127) (lf 801717705391882252) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1122313) (lf 3506559) (lf 882808885621522452) (lf 1122313)) (node (lf 1089973376620322978) (lf 4295344144) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 66526963769431) (lf 1008908577555447866) (lf 66526963769431) (lf 66526963769431)) (node (lf 16846315739) (lf 936853738202202168) (lf 16846315739) (lf 16846315739))) (node (node (lf 1543675923) (lf 1116999920173121560) (lf 9002947947960004640806) (lf 1543675923)) (node (lf 138001394393267) (lf 702645112269930520) (lf 138001394393267) (lf 138001394393267)) (node (lf 1892515) (lf 117655261069388) (lf 1892515) (lf 1892515)) (node (lf 8657838145) (lf 945870277333106768) (lf 8657838145) (lf 8657838145))) (node (node (lf 6107389979) (lf 1008913531129298998) (lf 936846584934170674) (lf 6107389979)) (node (lf 118210990497927) (lf 9150593950447406153752) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040960235) (lf 909801897895477256) (lf 16040960235) (lf 16040960235)) (node (lf 3244331) (lf 801715506368626696) (lf 3244331) (lf 3244331))) (node (node (lf 10805813401) (lf 963883583041880142) (lf 9002956967253887303740) (lf 10805813401)) (node (lf 131405532717255) (lf 1135009369000722478) (lf 131405532717255) (lf 131405532717255)) (node (lf 8121131123) (lf 12818513940) (lf 8121131123) (lf 8121131123)) (node (lf 3277145) (lf 8560136003903971360780) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1204357) (lf 3309923) (lf 1044912086343942156) (lf 1204357)) (node (lf 1908903) (lf 1008926174237950042) (lf 1098986069003272260) (lf 1908903)) (node (lf 123709085573321) (lf 1008919572671741998) (lf 123709085573321) (lf 123709085573321)) (node (lf 16712130775) (lf 1004417077253636134) (lf 16712130775) (lf 16712130775))) (node (node (lf 5033271307) (lf 102265520603152) (lf 1098987168514752532) (lf 5033271307)) (node (lf 1499191) (lf 136347495432208) (lf 1499191) (lf 1499191)) (node (lf 2072795) (lf 1117005965339246656) (lf 2072795) (lf 2072795)) (node (lf 17249050869) (lf 1004418178241675324) (lf 17249050869) (lf 17249050869))) (node (node (lf 1677910035) (lf 981891931620196380) (lf 8707709972986590625834) (lf 1677910035)) (node (lf 16980091037) (lf 819738702581776408) (lf 16980091037) (lf 16980091037)) (node (lf 15638241477) (lf 9150593980134220103758) (lf 15638241477) (lf 15638241477)) (node (lf 3293449) (lf 127556167467096) (lf 3293449) (lf 3293449))) (node (node (lf 10478020865789331144716) (lf 102265521045562) (lf 9002857885863061717048) (lf 10478020865789331144716)) (node (lf 1044945627757707400) (lf 837755296893321244) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13429788193594314358860) (lf 1004393985764278284) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3375425) (lf 9002920909869565952008) (lf 3375425) (lf 3375425)))) (node (node (node (lf 73733) (lf 3441009) (lf 846770192460890132) (lf 73733)) (node (lf 1053944578863022218) (lf 138549404860528) (lf 9003056054142271029322) (lf 1053944578863022218)) (node (lf 14698602707) (lf 927841584031465526) (lf 14698602707) (lf 14698602707)) (node (lf 66527500640313) (lf 860288695843356722) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 42333143965709) (lf 136350381572112) (lf 1062977062656868372) (lf 42333143965709)) (node (lf 9076653868811560468630) (lf 981897974504865808) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827023) (lf 13422690380) (lf 1827023) (lf 1827023)) (node (lf 974959) (lf 1044942878508122180) (lf 974959) (lf 974959))) (node (node (lf 14429905047) (lf 10939367470) (lf 8560118010396182773810) (lf 14429905047)) (node (lf 614467) (lf 927851484602286104) (lf 614467) (lf 614467)) (node (lf 16040911047) (lf 1135030259722092640) (lf 16040911047) (lf 16040911047)) (node (lf 3424537) (lf 1099008059235991647) (lf 3424537) (lf 3424537))) (node (node (lf 778255) (lf 136352529055808) (lf 8560199078488010473528) (lf 778255)) (node (lf 1053962173398212802) (lf 1117002669220626460) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 62129722695761) (lf 1098955282677751820) (lf 62129722695761) (lf 62129722695761)) (node (lf 3260743) (lf 945832893064839180) (lf 3260743) (lf 3260743)))) (node (node (node (lf 2617368583) (lf 3375485) (lf 1062947375842476052) (lf 2617368583)) (node (lf 3691405331) (lf 1116976278524854288) (lf 3691405331) (lf 3691405331)) (node (lf 48934106488855) (lf 1116992771199991862) (lf 48934106488855) (lf 48934106488855)) (node (lf 1153058410315186360) (lf 1098976173398417458) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 13892706443) (lf 83567984533528) (lf 7231970444888118886438) (lf 13892706443)) (node (lf 16711622809) (lf 136347495825424) (lf 16711622809) (lf 16711622809)) (node (lf 942183) (lf 1117015866312949856) (lf 942183) (lf 942183)) (node (lf 1958079) (lf 1044957722384859206) (lf 1958079) (lf 1958079))) (node (node (lf 828750302635278472) (lf 837769597188259894) (lf 9002893911361545863218) (lf 828750302635278472)) (node (lf 1630279) (lf 8265069170114444247064) (lf 1630279) (lf 1630279)) (node (lf 136904835899593) (lf 860280996443275272) (lf 136904835899593) (lf 136904835899593)) (node (lf 3195173) (lf 1098953083653881864) (lf 3195173) (lf 3195173))) (node (node (lf 8191210140627507527822) (lf 117660831105100) (lf 882808886963765308) (lf 8191210140627507527822)) (node (lf 12249124497688531337228) (lf 8265123215508996046876) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7718199347) (lf 108864469516308) (lf 7718199347) (lf 7718199347)) (node (lf 3244369) (lf 7305739392490930634764) (lf 3244369) (lf 3244369)))) (node (node (node (lf 9739988966106397196292) (lf 100066497421366) (lf 945859281344233492) (lf 9739988966106397196292)) (node (lf 466995) (lf 119852807602192) (lf 466995) (lf 466995)) (node (lf 1549304248956297302) (lf 13422395456) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 16846119099) (lf 101160975851576) (lf 16846119099) (lf 16846119099))) (node (node (lf 5570256915) (lf 107212853067804) (lf 6789203553321033809962) (lf 5570256915)) (node (lf 9224227824150619963546) (lf 83567179055128) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990851) (lf 1135026961187029068) (lf 1990851) (lf 1990851)) (node (lf 141304157634784) (lf 1044949475577888848) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 12550643867) (lf 1116999922186387510) (lf 8560235103986494619698) (lf 12550643867)) (node (lf 7896134315035445444742) (lf 9298275989428408090648) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040943819) (lf 1004418174752014344) (lf 16040943819) (lf 16040943819)) (node (lf 3457327) (lf 6936804508817045258248) (lf 3457327) (lf 3457327))) (node (node (lf 1368227) (lf 1008919579315667022) (lf 7453376426261984362564) (lf 1368227)) (node (lf 8781650092566125297806) (lf 117653516058670) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13724936103172250681444) (lf 127550328922132) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3391835) (lf 7674728317161321299980) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1204359) (lf 3228009) (lf 765703198936973332) (lf 1204359)) (node (lf 1515657) (lf 1117012565295038554) (lf 8707773038774536716358) (lf 1515657)) (node (lf 15034097870) (lf 1117010363385823278) (lf 15034097870) (lf 15034097870)) (node (lf 16577781975) (lf 1044926379995160614) (lf 16577781975) (lf 16577781975))) (node (node (lf 10403029131) (lf 13423370256) (lf 1062960569982205972) (lf 10403029131)) (node (lf 65424633159703) (lf 119860189937680) (lf 65424633159703) (lf 65424633159703)) (node (lf 1843357) (lf 1117010363385823296) (lf 1843357) (lf 1843357)) (node (lf 16980549869) (lf 1044940129527726140) (lf 16980549869) (lf 16980549869))) (node (node (lf 3691175955) (lf 107212853608476) (lf 8560172049193664806954) (lf 3691175955)) (node (lf 516151) (lf 9150422813661565763608) (lf 516151) (lf 516151)) (node (lf 1099008067021611204) (lf 8265123247394833252438) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3244301) (lf 129749620613208) (lf 3244301) (lf 3244301))) (node (node (lf 10805813389) (lf 13423108160) (lf 7748515317645549535288) (lf 10805813389)) (node (lf 50033081294923) (lf 837755300114546716) (lf 50033081294923) (lf 50033081294923)) (node (lf 1957999) (lf 1004410478438940684) (lf 1957999) (lf 1957999)) (node (lf 3506497) (lf 1098953083654438920) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630618117) (lf 3539313) (lf 93464394285076) (lf 4630618117)) (node (lf 15906349227) (lf 702645106632753168) (lf 9003074071839315427408) (lf 15906349227)) (node (lf 14698569875) (lf 100063074844726) (lf 14698569875) (lf 14698569875)) (node (lf 113643749955258445145505848) (lf 882810542271004722) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 9887797112474035109892) (lf 89620398587928) (lf 7231889380094826070054) (lf 9887797112474035109892)) (node (lf 8120639543) (lf 1135020364117164048) (lf 8120639543) (lf 8120639543)) (node (lf 12987084341976450662432) (lf 981897981886939214) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 2105595) (lf 1062972120760156228) (lf 2105595) (lf 2105595))) (node (node (lf 48929945346057) (lf 117660831105070) (lf 7305757427780161077298) (lf 48929945346057)) (node (lf 1663171) (lf 109961364242456) (lf 1663171) (lf 1663171)) (node (lf 15503777959) (lf 122606687084582) (lf 15503777959) (lf 15503777959)) (node (lf 3391773) (lf 9002641686692668473352) (lf 3391773) (lf 3391773))) (node (node (lf 1319055) (lf 13423370316) (lf 8707800052675719594040) (lf 1319055)) (node (lf 8634058124478159274122) (lf 981870486714155036) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13577380161132323242064) (lf 122606955347988) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3195211) (lf 1098955282677137420) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4765048839) (lf 3473789) (lf 891813885987192852) (lf 4765048839)) (node (lf 7717937171) (lf 85766202163216) (lf 7717937171) (lf 7717937171)) (node (lf 103367511432038939215052822) (lf 981886979388473402) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8389615707) (lf 846777891391242296) (lf 8389615707) (lf 8389615707))) (node (node (lf 44531361882121) (lf 963877532842246168) (lf 7674728331454972461094) (lf 44531361882121)) (node (lf 33539064422427) (lf 6715317487938654404632) (lf 33539064422427) (lf 33539064422427)) (node (lf 1892581) (lf 1135043458961997944) (lf 1892581) (lf 1892581)) (node (lf 8658067569) (lf 1098987168514957382) (lf 8658067569) (lf 8658067569))) (node (node (lf 828750302635278472) (lf 100066497495094) (lf 8560181060790966075442) (lf 828750302635278472)) (node (lf 12027664488512300269574) (lf 8265105198911463276568) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1117020816129425608) (lf 1004403881100640264) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3326245) (lf 9002776794681489833992) (lf 3326245) (lf 3326245))) (node (node (lf 4362346525) (lf 123151745384515) (lf 7748524327043827548220) (lf 4362346525)) (node (lf 100949364644900102929465414) (lf 1008906378532012078) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16443662515) (lf 111057050353684) (lf 16443662515) (lf 16443662515)) (node (lf 3195219) (lf 828739303156154380) (lf 3195219) (lf 3195219)))) (node (node (node (lf 1188963496839159812) (lf 119857706909763) (lf 1098981670956531732) (lf 1188963496839159812)) (node (lf 417813) (lf 138546786975760) (lf 417813) (lf 417813)) (node (lf 67626072694811) (lf 13422690368) (lf 67626072694811) (lf 67626072694811)) (node (lf 68727329366077) (lf 1044936275599810616) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14161207443) (lf 878304192388087836) (lf 8560090984400371990570) (lf 14161207443)) (node (lf 35738222026781) (lf 963853888912736280) (lf 35738222026781) (lf 35738222026781)) (node (lf 7315726437) (lf 136347495825484) (lf 7315726437) (lf 7315726437)) (node (lf 3219847) (lf 1098992666073096272) (lf 3219847) (lf 3219847))) (node (node (lf 12550627467) (lf 102259078201402) (lf 1098976173398622258) (lf 12550627467)) (node (lf 114912455614661) (lf 85767007617052) (lf 114912455614661) (lf 114912455614661)) (node (lf 15772246187) (lf 1044940126038065160) (lf 15772246187) (lf 15772246187)) (node (lf 3359031) (lf 828737104132898824) (lf 3359031) (lf 3359031))) (node (node (lf 1368103) (lf 1135020366734786638) (lf 7748542345840383574084) (lf 1368103)) (node (lf 53331750412365) (lf 136347495432238) (lf 53331750412365) (lf 53331750412365)) (node (lf 16712114405) (lf 134153237331988) (lf 16712114405) (lf 16712114405)) (node (lf 3318163) (lf 8707745985290935238668) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 90119) (lf 3490145) (lf 909804096448970764) (lf 90119)) (node (lf 1324114368627269638) (lf 1008923977362178134) (lf 8560226106682844512324) (lf 1324114368627269638)) (node (lf 62127843434513) (lf 136352864600110) (lf 62127843434513) (lf 62127843434513)) (node (lf 8121147479) (lf 1004400584578973734) (lf 8121147479) (lf 8121147479))) (node (node (lf 110511187370117) (lf 107212584452112) (lf 107758045659156) (lf 110511187370117)) (node (lf 466965) (lf 102258876825616) (lf 466965) (lf 466965)) (node (lf 14698569883) (lf 119852807848000) (lf 14698569883) (lf 14698569883)) (node (lf 14020088513050675347516) (lf 1099000916973879352) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1677893651) (lf 85767007789084) (lf 7453313361573549899818) (lf 1677893651)) (node (lf 4362575901) (lf 819738699360550936) (lf 4362575901) (lf 4362575901)) (node (lf 7315693637) (lf 963883577471844430) (lf 7315693637) (lf 7315693637)) (node (lf 3318163) (lf 1044950569250971730) (lf 3318163) (lf 3318163))) (node (node (lf 15944730714125) (lf 927843788759089210) (lf 7305757431078695960632) (lf 15944730714125)) (node (lf 128106595147913) (lf 1116978477548290076) (lf 128106595147913) (lf 128106595147913)) (node (lf 68727060930661) (lf 1062972116733624328) (lf 68727060930661) (lf 68727060930661)) (node (lf 3522871) (lf 8560136001704948105224) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1597579) (lf 3195245) (lf 891803990382395412) (lf 1597579)) (node (lf 1400875) (lf 123158389456992) (lf 8707800062571324244042) (lf 1400875)) (node (lf 50033618214931) (lf 1117015860944044078) (lf 50033618214931) (lf 50033618214931)) (node (lf 66528440393817) (lf 1099000915765919782) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 13624500363) (lf 117658683621392) (lf 1098992666072973332) (lf 13624500363)) (node (lf 101717107957911) (lf 113254932774928) (lf 101717107957911) (lf 101717107957911)) (node (lf 794719) (lf 1135030259721961536) (lf 794719) (lf 794719)) (node (lf 1056891) (lf 1004411581708681284) (lf 1056891) (lf 1056891))) (node (node (lf 10268893319) (lf 100066497314862) (lf 6936804531906789441586) (lf 10268893319)) (node (lf 11806492703664705601592) (lf 963853888912883736) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7986798663) (lf 9298167937122211463254) (lf 7986798663) (lf 7986798663)) (node (lf 3457297) (lf 1062977068226936936) (lf 3457297) (lf 3457297))) (node (node (lf 270351) (lf 117658683621440) (lf 7453376419664914595896) (lf 270351)) (node (lf 99740291179273090748661770) (lf 85769423683612) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449731119) (lf 76972190007308) (lf 7449731119) (lf 7449731119)) (node (lf 3227973) (lf 801717702841499660) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221568645) (lf 3408249) (lf 882803388063301652) (lf 13221568645)) (node (lf 129754989936780) (lf 109961363521552) (lf 129754989936780) (lf 129754989936780)) (node (lf 16443400389) (lf 1135017069474971702) (lf 16443400389) (lf 16443400389)) (node (lf 141303956283577) (lf 909832140035276850) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1140973579) (lf 837753098071392280) (lf 801731999043043366) (lf 1140973579)) (node (lf 8120705081) (lf 1135024762163740688) (lf 8120705081) (lf 8120705081)) (node (lf 141302345375905) (lf 1117010368754810966) (lf 141302345375905) (lf 141302345375905)) (node (lf 2056439) (lf 945864779774967878) (lf 2056439) (lf 2056439))) (node (node (lf 48930482233353) (lf 123158389325870) (lf 9002857882564526833714) (lf 48930482233353)) (node (lf 11953940561512599404548) (lf 981868287690899480) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1621357445551800420) (lf 630578720997998600) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3359007) (lf 882780298318872584) (lf 3359007) (lf 3359007))) (node (node (lf 1564827) (lf 136352864952440) (lf 1098979471933505592) (lf 1564827)) (node (lf 42336231399437) (lf 7896134290838605381660) (lf 42336231399437) (lf 42336231399437)) (node (lf 8255348851) (lf 105015708942356) (lf 8255348851) (lf 8255348851)) (node (lf 3359055) (lf 9002776796880513089548) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13355835527) (lf 3408255) (lf 1044936275599491092) (lf 13355835527)) (node (lf 133603213631667) (lf 1134992876326060048) (lf 133603213631667) (lf 133603213631667)) (node (lf 1108007568553951382) (lf 1117002671233892410) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980599027) (lf 891813887665029176) (lf 16980599027) (lf 16980599027))) (node (node (lf 10035389081661512728584) (lf 89620399128600) (lf 8707755006783841157158) (lf 10035389081661512728584)) (node (lf 94905178124558541550600218) (lf 7895909108658213191704) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1925351) (lf 1117005965339246668) (lf 1925351) (lf 1925351)) (node (lf 8658034753) (lf 1044957722653294666) (lf 8658034753) (lf 8658034753))) (node (node (lf 6107144219) (lf 981884785264377910) (lf 8560199075189475590194) (lf 6107144219)) (node (lf 127007486189767) (lf 9150566928849641881624) (lf 127007486189767) (lf 127007486189767)) (node (lf 8255266891) (lf 891787499385962504) (lf 8255266891) (lf 8255266891)) (node (lf 3326247) (lf 7453286321284087955464) (lf 3326247) (lf 3326247))) (node (node (lf 4362346513) (lf 136352529055820) (lf 936852082492309564) (lf 4362346513)) (node (lf 114912858300559) (lf 1008908577555300398) (lf 114912858300559) (lf 114912858300559)) (node (lf 16309182643) (lf 115461539381268) (lf 16309182643) (lf 16309182643)) (node (lf 3490135) (lf 7305757406889440149516) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 9518817189505810874372) (lf 3195235) (lf 8707800028486463782924) (lf 9518817189505810874372)) (node (lf 1035927981061849222) (lf 1117010368419266646) (lf 8707809066472044118084) (lf 1035927981061849222)) (node (lf 62128917192721) (lf 7516815406) (lf 62128917192721) (lf 62128917192721)) (node (lf 7986667575) (lf 1004410480183771174) (lf 7986667575) (lf 7986667575))) (node (node (lf 1138699) (lf 13086605328) (lf 909835981346619412) (lf 1138699)) (node (lf 7852236821) (lf 5100797968) (lf 7852236821) (lf 7852236821)) (node (lf 1843419) (lf 138546787221568) (lf 1843419) (lf 1843419)) (node (lf 139105067245757) (lf 1004411581171810364) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1946329093) (lf 963859940924637212) (lf 8707691958588081111082) (lf 1946329093)) (node (lf 12685107357) (lf 7896026202248525037592) (lf 12685107357) (lf 12685107357)) (node (lf 827461) (lf 9150566958536455831630) (lf 827461) (lf 827461)) (node (lf 3211529) (lf 1098993770618060882) (lf 3211529) (lf 3211529))) (node (node (lf 10477894764999764770828) (lf 981891933633462330) (lf 846777890921480248) (lf 10477894764999764770828)) (node (lf 128107132035209) (lf 819740899189112860) (lf 128107132035209) (lf 128107132035209)) (node (lf 13429734148749317144652) (lf 105012755857420) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3440955) (lf 9002893888271801679880) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1089541) (lf 3285391) (lf 1062940778772611092) (lf 1089541)) (node (lf 1342130966965346314) (lf 1135030264486920288) (lf 1062960569982320714) (lf 1342130966965346314)) (node (lf 12470404365078690807826) (lf 1135043453861691438) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 66528306077753) (lf 1062942977796333610) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 42332338626571) (lf 123156241842192) (lf 127550328864788) (lf 42332338626571)) (node (lf 9076653869361651925158) (lf 136347495530512) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1843423) (lf 117661166649420) (lf 1843423) (lf 1843423)) (node (lf 1007727) (lf 1004418178778546244) (lf 1007727) (lf 1007727))) (node (node (lf 14429642899) (lf 4496818222) (lf 7674674294856513683506) (lf 14429642899)) (node (lf 1597507) (lf 1116976278525181976) (lf 1597507) (lf 1597507)) (node (lf 16577798375) (lf 9150593986731289870426) (lf 16577798375) (lf 16577798375)) (node (lf 3277077) (lf 1099005860212703327) (lf 3277077) (lf 3277077))) (node (node (lf 778267) (lf 10939662400) (lf 7674755362948341383224) (lf 778267)) (node (lf 120410416439435) (lf 981894680399265820) (lf 120410416439435) (lf 120410416439435)) (node (lf 62129856946281) (lf 1044957718492545036) (lf 62129856946281) (lf 62129856946281)) (node (lf 3162439) (lf 891789696731086860) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1543577607) (lf 3539321) (lf 945853783786012692) (lf 1543577607)) (node (lf 11142328850567594819598) (lf 981868287690473488) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 48934106587207) (lf 9150512902146787754038) (lf 48934106587207) (lf 48934106587207)) (node (lf 9445854497302812360888) (lf 1044940128856637490) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 5301723147) (lf 109962102767640) (lf 828753596807315494) (lf 5301723147)) (node (lf 12416639129) (lf 123152819290128) (lf 12416639129) (lf 12416639129)) (node (lf 942181) (lf 1117012567778066522) (lf 942181) (lf 942181)) (node (lf 2023663) (lf 122608834773062) (lf 2023663) (lf 2023663))) (node (node (lf 84628054252200188107210760) (lf 136352529055790) (lf 7748515314347014651954) (lf 84628054252200188107210760)) (node (lf 13490495621) (lf 1134990677303197720) (lf 13490495621) (lf 13490495621)) (node (lf 136904835915977) (lf 122604673466376) (lf 136904835915977) (lf 136904835915977)) (node (lf 3490079) (lf 74772696432648) (lf 3490079) (lf 3490079))) (node (node (lf 1826967) (lf 113260637044812) (lf 7305793462074738245692) (lf 1826967)) (node (lf 59928820162573) (lf 9298086840443081441308) (lf 59928820162573) (lf 59928820162573)) (node (lf 7986896947) (lf 107764957872148) (lf 7986896947) (lf 7986896947)) (node (lf 3539279) (lf 8560090967907697573900) (lf 3539279) (lf 3539279)))) (node (node (node (lf 13745036271623) (lf 3539327) (lf 891816085010481172) (lf 13745036271623)) (node (lf 1089971177395601554) (lf 13422149648) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 53332287348761) (lf 102262098198586) (lf 53332287348761) (lf 53332287348761)) (node (lf 16846315707) (lf 936849883938816056) (lf 16846315707) (lf 16846315707))) (node (node (lf 3422724115) (lf 1134996726496591896) (lf 1098969576328855590) (lf 3422724115)) (node (lf 7010609527555859234970) (lf 9150287705672744402968) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990891) (lf 1117010363385823308) (lf 1990891) (lf 1990891)) (node (lf 17249050873) (lf 114362027802704) (lf 17249050873) (lf 17249050873))) (node (node (lf 85232590957988797898440714) (lf 100066497790006) (lf 8560226096787239862322) (lf 85232590957988797898440714)) (node (lf 127008023109831) (lf 9298167903037351002136) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846266603) (lf 936853734980976648) (lf 16846266603) (lf 16846266603)) (node (lf 3309867) (lf 8560090965708674318344) (lf 3309867) (lf 3309867))) (node (node (lf 15100813469) (lf 981897979403911246) (lf 1044938474623008828) (lf 15100813469)) (node (lf 113813078204559) (lf 13422297134) (lf 113813078204559) (lf 113813078204559)) (node (lf 8389566579) (lf 6376062996) (lf 8389566579) (lf 8389566579)) (node (lf 3293529) (lf 9002857861673805905932) (lf 3293529) (lf 3293529))))) (node (node (node (node (lf 1335429) (lf 3342691) (lf 1062926485121859596) (lf 1335429)) (node (lf 12416508041) (lf 1008926176385433690) (lf 8707908145663846449220) (lf 12416508041)) (node (lf 123159329751240) (lf 1135020364117164078) (lf 123159329751240) (lf 123159329751240)) (node (lf 16712130743) (lf 945847187588923430) (lf 16712130743) (lf 16712130743))) (node (node (lf 2885902347) (lf 10939269136) (lf 945866977925742612) (lf 2885902347)) (node (lf 31339772698647) (lf 138546787123216) (lf 31339772698647) (lf 31339772698647)) (node (lf 1794205) (lf 981902372551442496) (lf 1794205) (lf 1794205)) (node (lf 141304224719037) (lf 105015977639996) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1677910023) (lf 1008895937198424092) (lf 9002857878166480322602) (lf 1677910023)) (node (lf 138551150198940) (lf 9150404799263056248856) (lf 138551150198940) (lf 138551150198940)) (node (lf 16443613413) (lf 9298167932724164952142) (lf 16443613413) (lf 16443613413)) (node (lf 3326217) (lf 127550328922200) (lf 3326217) (lf 3326217))) (node (node (lf 10478020867438799912972) (lf 1116994973108994106) (lf 7305793459875714990136) (lf 10478020867438799912972)) (node (lf 1044949476249747592) (lf 900822190524940316) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16980484331) (lf 860285394758287372) (lf 16980484331) (lf 16980484331)) (node (lf 3408193) (lf 936823495189987336) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630585349) (lf 3457393) (lf 882798990016725012) (lf 4630585349)) (node (lf 1548459) (lf 138551552344176) (lf 1062963868517204048) (lf 1548459)) (node (lf 16309215443) (lf 963870381587300406) (lf 16309215443) (lf 16309215443)) (node (lf 113643749955258445950943320) (lf 1004403883919212594) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 9887580933094851559428) (lf 136352529055760) (lf 1099005860212703252) (lf 9887580933094851559428)) (node (lf 1515577) (lf 1008919572671741968) (lf 1515577) (lf 1515577)) (node (lf 1843297) (lf 136352864600140) (lf 1843297) (lf 1843297)) (node (lf 974943) (lf 1044942872669577284) (lf 974943) (lf 974943))) (node (node (lf 7896026202252887867526) (lf 13086851118) (lf 8707691962986127622194) (lf 7896026202252887867526)) (node (lf 680003) (lf 963880281621315608) (lf 680003) (lf 680003)) (node (lf 16040911015) (lf 1135043453861691504) (lf 16040911015) (lf 16040911015)) (node (lf 3490073) (lf 630578715964833800) (lf 3490073) (lf 3490073))) (node (node (lf 86441664369572614215221262) (lf 138549404860480) (lf 8707773031077955321912) (lf 86441664369572614215221262)) (node (lf 981897982089117834) (lf 1135017067730141212) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 111225898279995991999184976) (lf 105014500835348) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3293511) (lf 76971719688204) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4764852231) (lf 3391869) (lf 1098976173398310932) (lf 4764852231)) (node (lf 7717969971) (lf 1134990677302771728) (lf 7717969971) (lf 7717969971)) (node (lf 65426915254295) (lf 109963645550650) (lf 65426915254295) (lf 65426915254295)) (node (lf 1153058410180968632) (lf 1098983324385181746) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 13892706439) (lf 107212584878104) (lf 8560136018197622521894) (lf 13892706439)) (node (lf 136351858475160) (lf 138546787516432) (lf 136351858475160) (lf 136351858475160)) (node (lf 843843) (lf 1135030264822464608) (lf 843843) (lf 843843)) (node (lf 9445859000902036996286) (lf 1062958370959122502) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 87971199107208) (lf 100066497396790) (lf 7453376416366379712562) (lf 87971199107208)) (node (lf 47834057990151) (lf 927825093638864920) (lf 47834057990151) (lf 47834057990151)) (node (lf 16712016101) (lf 860285394489851912) (lf 16712016101) (lf 16712016101)) (node (lf 3227941) (lf 747672310840082440) (lf 3227941) (lf 3227941))) (node (node (lf 1318945) (lf 119857706909772) (lf 8560172059089269456956) (lf 1318945)) (node (lf 1695823) (lf 1008892085954936860) (lf 1695823) (lf 1695823)) (node (lf 16577896691) (lf 108858027065364) (lf 16577896691) (lf 16577896691)) (node (lf 3293521) (lf 7453313345080875483148) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1188959098322862084) (lf 10939293760) (lf 103359999082516) (lf 1188959098322862084)) (node (lf 3825623061) (lf 123151745138704) (lf 3825623061) (lf 3825623061)) (node (lf 1549291054346977304) (lf 117661166649408) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 9298289549712696230074) (lf 105015709204536) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5570453523) (lf 819744752848519196) (lf 6936777505910978658346) (lf 5570453523)) (node (lf 9224227823600260169882) (lf 109961363701784) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990819) (lf 123152819290188) (lf 1990819) (lf 1990819)) (node (lf 3162371) (lf 1044957723055947856) (lf 3162371) (lf 3162371))) (node (node (lf 14698127515) (lf 1135007172595253302) (lf 9002956961756329164850) (lf 14698127515)) (node (lf 8486430125394151096454) (lf 837755296490569756) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040943787) (lf 105012487979016) (lf 16040943787) (lf 16040943787)) (node (lf 3506479) (lf 7231952413996934955016) (lf 3506479) (lf 3506479))) (node (node (lf 1400995) (lf 113260637323342) (lf 891820484265033796) (lf 1400995)) (node (lf 8781650092566125265038) (lf 119852807749678) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16712114419) (lf 127558314950676) (lf 16712114419) (lf 16712114419)) (node (lf 3473755) (lf 7748515293456293724172) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1335431) (lf 3260777) (lf 801731996492808212) (lf 1335431)) (node (lf 1908921) (lf 1117012567442522202) (lf 9002956972751445442630) (lf 1908921)) (node (lf 123159329751240) (lf 1135024762163740718) (lf 123159329751240) (lf 123159329751240)) (node (lf 16577781943) (lf 1062940778773078054) (lf 16577781943) (lf 16577781943))) (node (node (lf 11476770955) (lf 10939367440) (lf 1098989367538040852) (lf 11476770955)) (node (lf 93694038668630720082395158) (lf 123158724870160) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16980385949) (lf 1135024762163740736) (lf 16980385949) (lf 16980385949)) (node (lf 139104664527037) (lf 1044957721713770556) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 3691175943) (lf 1116982328255512604) (lf 9002920928561263624234) (lf 3691175943)) (node (lf 516143) (lf 9297996766251510611992) (lf 516143) (lf 516143)) (node (lf 1892455) (lf 981902374027870294) (lf 1892455) (lf 1892455)) (node (lf 3293453) (lf 129757338239064) (lf 3293453) (lf 3293453))) (node (node (lf 12684894365) (lf 10939367488) (lf 882806687940509752) (lf 12684894365)) (node (lf 58829979639883) (lf 9297996768450533867548) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584211051) (lf 1004411577950584844) (lf 7584211051) (lf 7584211051)) (node (lf 3522881) (lf 9003056017858387312648) (lf 3522881) (lf 3522881)))) (node (node (node (lf 172037) (lf 3178869) (lf 1044928579017981972) (lf 172037)) (node (lf 1548429) (lf 83565970915344) (lf 1099005860212703320) (lf 1548429)) (node (lf 133605361377491) (lf 1116992771199598646) (lf 133605361377491) (lf 133605361377491)) (node (lf 136905775554793) (lf 882803389875388466) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10537246859) (lf 107212584632344) (lf 9002776811174164250662) (lf 10537246859)) (node (lf 35737953558553) (lf 981902372551442448) (lf 35737953558553) (lf 35737953558553)) (node (lf 12987084341976450596896) (lf 1008919579651211342) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 2105591) (lf 1098986074036666436) (lf 2105591) (lf 2105591))) (node (node (lf 48930482233365) (lf 119857706909742) (lf 7674692309255023198258) (lf 48930482233365)) (node (lf 1728707) (lf 1117002668952191000) (lf 1728707) (lf 1728707)) (node (lf 1908841) (lf 122609640030271) (lf 1908841) (lf 1908841)) (node (lf 3440925) (lf 765686706262409224) (lf 3440925) (lf 3440925))) (node (node (lf 1564833) (lf 123158725419104) (lf 9002947957855609290808) (lf 1564833)) (node (lf 44535388921925) (lf 1008892084881031196) (lf 44535388921925) (lf 44535388921925)) (node (lf 13577380161132323209296) (lf 97860763140116) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 3244363) (lf 6936723446222775697420) (lf 3244363) (lf 3244363)))) (node (node (node (lf 9597689991) (lf 3506557) (lf 909828284765110292) (lf 9597689991)) (node (lf 32439284424723) (lf 109961631989776) (lf 32439284424723) (lf 32439284424723)) (node (lf 135804116164807) (lf 1008908577555349562) (lf 135804116164807) (lf 135804116164807)) (node (lf 8389615675) (lf 1004406083345154104) (lf 8389615675) (lf 8389615675))) (node (node (lf 10035172900632860393480) (lf 981874339165716504) (lf 882796792335859750) (lf 10035172900632860393480)) (node (lf 32439015923739) (lf 6862891440528599253016) (lf 32439015923739) (lf 32439015923739)) (node (lf 1925349) (lf 963883575726948428) (lf 1925349) (lf 1925349)) (node (lf 8658067553) (lf 1099000917913403462) (lf 8658067553) (lf 8658067553))) (node (node (lf 101165808427144) (lf 107214598144054) (lf 9002902918560800620594) (lf 101165808427144)) (node (lf 12027736546106338197510) (lf 963853890657894424) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1925227) (lf 1004406080123928584) (lf 1925227) (lf 1925227)) (node (lf 3162407) (lf 6789203534629336137736) (lf 3162407) (lf 3162407))) (node (node (lf 6509830173) (lf 123158389325900) (lf 7748542341442337062972) (lf 6509830173)) (node (lf 100949364644900102929465358) (lf 100063074762798) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577880275) (lf 122609103093780) (lf 16577880275) (lf 16577880275)) (node (lf 3227987) (lf 8560117989505461846028) (lf 3227987) (lf 3227987)))) (node (node (node (lf 10268778631) (lf 123156241842243) (lf 891820483057057812) (lf 10268778631)) (node (lf 958515) (lf 100059853537296) (lf 958515) (lf 958515)) (node (lf 12765570287405265141786) (lf 136352864600128) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 14020102025499227619436) (lf 1062950674377728056) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 12013756563) (lf 89620667170844) (lf 9002812842170206535722) (lf 12013756563)) (node (lf 68723839311931) (lf 1008889885857529880) (lf 68723839311931) (lf 68723839311931)) (node (lf 7852597349) (lf 138546787516492) (lf 7852597349) (lf 7852597349)) (node (lf 3227907) (lf 1099000918584492112) (lf 3227907) (lf 3227907))) (node (node (lf 14698111115) (lf 107214866481210) (lf 8707908135768241799218) (lf 14698111115)) (node (lf 128106595147973) (lf 927827290380156956) (lf 128106595147973) (lf 128106595147973)) (node (lf 9224444023324234301610) (lf 1044909887320743944) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3408183) (lf 8707691939896383438856) (lf 3408183) (lf 3408183))) (node (node (lf 30239724199943) (lf 1135020368882270286) (lf 909834882774548548) (lf 30239724199943)) (node (lf 62127843434573) (lf 138546787123246) (lf 62127843434573) (lf 62127843434573)) (node (lf 16980549861) (lf 134148203995156) (lf 16980549861) (lf 16980549861)) (node (lf 3375457) (lf 7453376395475658784780) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 155655) (lf 3514795) (lf 8560199054298754662412) (lf 155655)) (node (lf 1324114369164140550) (lf 117658683834454) (lf 8707800059272789360708) (lf 1324114369164140550)) (node (lf 62128917192781) (lf 138551887888430) (lf 62128917192781) (lf 62128917192781)) (node (lf 8121147447) (lf 1004403883113906214) (lf 8121147447) (lf 8121147447))) (node (node (lf 13490004101) (lf 89620666875920) (lf 1044942872669356052) (lf 13490004101)) (node (lf 958521) (lf 1008908577555300368) (lf 958521) (lf 958521)) (node (lf 16846119115) (lf 123151745384512) (lf 16846119115) (lf 16846119115)) (node (lf 14020102025498824900668) (lf 882808887433527356) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 1946329107) (lf 107212853313564) (lf 7748461266753439596586) (lf 1946329107)) (node (lf 8389140541) (lf 900819991233216536) (lf 8389140541) (lf 8389140541)) (node (lf 893029) (lf 9150548944137946316878) (lf 893029) (lf 893029)) (node (lf 3326211) (lf 1044957723190165586) (lf 3326211) (lf 3326211))) (node (node (lf 18143888187405) (lf 963872585778118714) (lf 7453331383668640809016) (lf 18143888187405)) (node (lf 128107132035269) (lf 1134992876326207516) (lf 128107132035269) (lf 128107132035269)) (node (lf 62129722662989) (lf 1098983321566609416) (lf 62129722662989) (lf 62129722662989)) (node (lf 3277113) (lf 9002857859474782650376) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1335443) (lf 3244397) (lf 936839987327189012) (lf 1335443)) (node (lf 32438747488267) (lf 1117015863829921888) (lf 9002947967751213940810) (lf 32438747488267)) (node (lf 63227757748243) (lf 1135030259721961518) (lf 63227757748243) (lf 63227757748243)) (node (lf 66528440295513) (lf 105014769680426) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 7453250302387237781643) (lf 117660831105040) (lf 115454627168276) (lf 7453250302387237781643)) (node (lf 135802102669491) (lf 117653516156944) (lf 135802102669491) (lf 135802102669491)) (node (lf 778331) (lf 136347495825472) (lf 778331) (lf 778331)) (node (lf 1056879) (lf 909834883244310596) (lf 1056879) (lf 1056879))) (node (node (lf 12282175639) (lf 107214597963822) (lf 7231952437086679138354) (lf 12282175639)) (node (lf 96718788228421268288241696) (lf 981868287690801176) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7986798631) (lf 1117010363386036310) (lf 7986798631) (lf 7986798631)) (node (lf 3490065) (lf 1062977062656868447) (lf 3490065) (lf 3490065))) (node (node (lf 778273) (lf 119857706909760) (lf 891813887195267128) (lf 778273)) (node (lf 99740291233316286277107722) (lf 1116978477548437532) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040943823) (lf 122604942458892) (lf 16040943823) (lf 16040943823)) (node (lf 3260741) (lf 828739301008375820) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13221601413) (lf 3424633) (lf 891810587452260372) (lf 13221601413)) (node (lf 25841409253391) (lf 83567984181264) (lf 25841409253391) (lf 25841409253391)) (node (lf 2007237) (lf 963870381587398710) (lf 2007237) (lf 2007237)) (node (lf 136905641238713) (lf 945860937054306354) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1140973575) (lf 878304192119652376) (lf 9002812839971183280166) (lf 1140973575)) (node (lf 8120639513) (lf 1008926169741606928) (lf 8120639513) (lf 8120639513)) (node (lf 1153045214564843680) (lf 1135024767264325718) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 2056431) (lf 1004418178912763974) (lf 2056431) (lf 2056431))) (node (node (lf 48932092846089) (lf 10939662382) (lf 7305793456577180106802) (lf 48932092846089)) (node (lf 1459221259480481796) (lf 1008889885857775640) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1621361843598311524) (lf 1004379691844468744) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3408159) (lf 891787497707831304) (lf 3408159) (lf 3408159))) (node (node (lf 1826971) (lf 136352865214584) (lf 8707908139066776682552) (lf 1826971)) (node (lf 59928551710733) (lf 8043708243428550230044) (lf 59928551710733) (lf 59928551710733)) (node (lf 7852679251) (lf 101161445556244) (lf 7852679251) (lf 7852679251)) (node (lf 3408207) (lf 6789203536828359393292) (lf 3408207) (lf 3408207)))) (node (node (node (lf 13355901063) (lf 3441023) (lf 1062950674377408532) (lf 13355901063)) (node (lf 133603213598867) (lf 100059182383120) (lf 133603213598867) (lf 133603213598867)) (node (lf 1108007568553853078) (lf 1135017069743407162) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980599019) (lf 1004411580903374904) (lf 16980599019) (lf 16980599019))) (node (node (lf 10035389081661512712200) (lf 107212585173016) (lf 9002902911963730853926) (lf 10035389081661512712200)) (node (lf 103916399648939) (lf 8043483061248158040088) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990887) (lf 981902372551442508) (lf 1990887) (lf 1990887)) (node (lf 8657969249) (lf 1062960569982378058) (lf 8657969249) (lf 8657969249))) (node (node (lf 3959644179) (lf 981891933365026870) (lf 9002920932959310135346) (lf 3959644179)) (node (lf 113812943986823) (lf 9298140881439586730008) (lf 113812943986823) (lf 113812943986823)) (node (lf 8255266859) (lf 1004411577682149384) (lf 8255266859) (lf 8255266859)) (node (lf 3162411) (lf 7674647250169005228040) (lf 3162411) (lf 3162411))) (node (node (lf 6509830161) (lf 138549404860492) (lf 8707800054874742849596) (lf 6509830161)) (node (lf 131405666967751) (lf 102262098051118) (lf 131405666967751) (lf 131405666967751)) (node (lf 2007157) (lf 115455096930324) (lf 2007157) (lf 2007157)) (node (lf 3178841) (lf 7748479264659274694668) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1106053) (lf 3228003) (lf 9002947933666353479692) (lf 1106053)) (node (lf 1515687) (lf 1135024764781297750) (lf 1044942872669519940) (lf 1515687)) (node (lf 12396716473473078771788) (lf 136347495530542) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 16712130803) (lf 1004411579695415334) (lf 16712130803) (lf 16712130803))) (node (node (lf 1812045835) (lf 100066497314832) (lf 108857557303316) (lf 1812045835)) (node (lf 958485) (lf 123151745286160) (lf 958485) (lf 958485)) (node (lf 16980386011) (lf 981897974504865856) (lf 16980386011) (lf 16980386011)) (node (lf 16980599021) (lf 909830485197799484) (lf 16980599021) (lf 16980599021))) (node (node (lf 10182728842672787832836) (lf 963877533110681628) (lf 9002839863767970807850) (lf 10182728842672787832836)) (node (lf 16980091067) (lf 8043600154838469885976) (lf 16980091067) (lf 16980091067)) (node (lf 15906709733) (lf 9298140911126400680014) (lf 15906709733) (lf 15906709733)) (node (lf 3227913) (lf 1098993765584724050) (lf 3227913) (lf 3227913))) (node (node (lf 10478020867438799962132) (lf 1008908582051905594) (lf 8560136028093227171896) (lf 10478020867438799962132)) (node (lf 1044949476249747652) (lf 9150404801462079504412) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 13429788193594314408012) (lf 76972189450252) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3506491) (lf 9002902895471056437256) (lf 3506491) (lf 3506491)))) (node (node (node (lf 872488965) (lf 3375473) (lf 1098969576328445972) (lf 872488965)) (node (lf 12550758539) (lf 136350381572208) (lf 1098989367538155594) (lf 12550758539)) (node (lf 12470512451469747699730) (lf 109963377115190) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 66528305946681) (lf 1098983323848310826) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 15944059559941) (lf 123158389325840) (lf 129749620555796) (lf 15944059559941)) (node (lf 9076653869361651925142) (lf 138546787221520) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827035) (lf 119860189937740) (lf 1827035) (lf 1827035)) (node (lf 1007711) (lf 107758515585092) (lf 1007711) (lf 1007711))) (node (node (lf 12282159239) (lf 13086752814) (lf 7748461271151486107698) (lf 12282159239)) (node (lf 565315) (lf 1134990677303099416) (lf 565315) (lf 565315)) (node (lf 15638257863) (lf 9298167939321234718810) (lf 15638257863) (lf 15638257863)) (node (lf 3293461) (lf 1099005867393450088) (lf 3293461) (lf 3293461))) (node (node (lf 188431) (lf 13087146048) (lf 7748542339243313807416) (lf 188431)) (node (lf 129206509461643) (lf 1008916278163537948) (lf 129206509461643) (lf 129206509461643)) (node (lf 62129856946257) (lf 1062954524816015372) (lf 62129856946257) (lf 62129856946257)) (node (lf 3211591) (lf 909804095509004300) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2617319431) (lf 3187075) (lf 97862440861716) (lf 2617319431)) (node (lf 1466419) (lf 1008889885857349648) (lf 1466419) (lf 1466419)) (node (lf 65426915254355) (lf 8265123229802647207990) (lf 65426915254355) (lf 65426915254355)) (node (lf 1153058410315284664) (lf 1044957721042681906) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 5301723143) (lf 109964250251288) (lf 8560118003799113007142) (lf 5301723143)) (node (lf 16711622839) (lf 1117015860944044048) (lf 16711622839) (lf 16711622839)) (node (lf 827459) (lf 1135026966287581274) (lf 827459) (lf 827459)) (node (lf 2023647) (lf 1044943978019749958) (lf 2023647) (lf 2023647))) (node (node (lf 101715094462601) (lf 138549404860462) (lf 882803389405626418) (lf 101715094462601)) (node (lf 15369543813) (lf 7896134288639582126104) (lf 15369543813) (lf 15369543813)) (node (lf 16712016103) (lf 747672311309844488) (lf 16712016103) (lf 16712016103)) (node (lf 3522847) (lf 1044909887320129544) (lf 3522847) (lf 3522847))) (node (node (lf 1564815) (lf 113262784528460) (lf 7674728343549600366652) (lf 1564815)) (node (lf 59928551661581) (lf 8043744272225569259548) (lf 59928551661581) (lf 59928551661581)) (node (lf 8255332435) (lf 107758515421204) (lf 8255332435) (lf 8255332435)) (node (lf 3178833) (lf 9002812825677532119052) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13745036271621) (lf 10939293712) (lf 909830483788398612) (lf 13745036271621)) (node (lf 1089973376418857106) (lf 5100650512) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 66526426882073) (lf 9150566947541339553850) (lf 66526426882073) (lf 66526426882073)) (node (lf 16846250203) (lf 945857083193573432) (lf 16846250203) (lf 16846250203))) (node (node (lf 5570207763) (lf 1135014318682636312) (lf 9003056034351061729318) (lf 5570207763)) (node (lf 9224227824150620029098) (lf 9297861658262689251352) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1925315) (lf 1135024762163740748) (lf 1925315) (lf 1925315)) (node (lf 17249050849) (lf 114355585351760) (lf 17249050849) (lf 17249050849))) (node (node (lf 10537361555) (lf 107214598438966) (lf 9002947954557074407474) (lf 10537361555)) (node (lf 118211393151111) (lf 1116976278525575192) (lf 118211393151111) (lf 118211393151111)) (node (lf 15906726091) (lf 945860934235734024) (lf 15906726091) (lf 15906726091)) (node (lf 3326251) (lf 8707664918298619166728) (lf 3326251) (lf 3326251))) (node (node (lf 15100813465) (lf 981897981551394894) (lf 1098981670956761148) (lf 15100813465)) (node (lf 8781650092566125297862) (lf 5100797998) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8389599349) (lf 14965997588) (lf 8389599349) (lf 8389599349)) (node (lf 3342681) (lf 7305793435686459179020) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1597573) (lf 3178857) (lf 1098955282677694476) (lf 1597573)) (node (lf 15637880999) (lf 119857707090010) (lf 9003056050843736145988) (lf 15637880999)) (node (lf 123159329751240) (lf 1008923970718318638) (lf 123159329751240) (lf 123159329751240)) (node (lf 16577880279) (lf 1004418176765280294) (lf 16577880279) (lf 16577880279))) (node (node (lf 5033517067) (lf 13086752784) (lf 111056580591636) (lf 5033517067)) (node (lf 30239992635415) (lf 13422395408) (lf 30239992635415) (lf 30239992635415)) (node (lf 16980336797) (lf 1008923970718318656) (lf 16980336797) (lf 16980336797)) (node (lf 17249050861) (lf 103360469073980) (lf 17249050861) (lf 17249050861))) (node (node (lf 3691192343) (lf 1008913529384468508) (lf 7305793452179133595690) (lf 3691192343)) (node (lf 532543) (lf 837753097870065688) (lf 532543) (lf 532543)) (node (lf 15906676933) (lf 1117005965339525198) (lf 15906676933) (lf 15906676933)) (node (lf 3178765) (lf 127558314950744) (lf 3178765) (lf 3178765))) (node (node (lf 10537361549) (lf 1116999922454822970) (lf 7453367412465659838520) (lf 10537361549)) (node (lf 1044949476249731208) (lf 837755297698627612) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16980484325) (lf 860288693293219852) (lf 16980484325) (lf 16980484325)) (node (lf 3440961) (lf 9002947931467330224136) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1409392645) (lf 3482023) (lf 891806189405683732) (lf 1409392645)) (node (lf 1400973) (lf 1135043456478969976) (lf 1098992666073038928) (lf 1400973)) (node (lf 14430134419) (lf 981884780365217846) (lf 14430134419) (lf 14430134419)) (node (lf 113643749955258445950943288) (lf 846774592856358962) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 81000833945388945089052676) (lf 138549404860432) (lf 1099008059235991572) (lf 81000833945388945089052676)) (node (lf 4362543159) (lf 113257214492688) (lf 4362543159) (lf 4362543159)) (node (lf 12987084341976450662480) (lf 138551887888460) (lf 12987084341976450662480) (lf 12987084341976450662480)) (node (lf 909407) (lf 1044957722250641476) (lf 909407) (lf 909407))) (node (node (lf 1253401) (lf 113262784528430) (lf 9002839868166017318962) (lf 1253401)) (node (lf 1614019) (lf 981894680130830360) (lf 1614019) (lf 1614019)) (node (lf 16577781959) (lf 122604673818632) (lf 16577781959) (lf 16577781959)) (node (lf 3244315) (lf 6567671468958578475016) (lf 3244315) (lf 3244315))) (node (node (lf 1319067) (lf 138551552344128) (lf 9002920936257845018680) (lf 1319067)) (node (lf 1053955576127045770) (lf 927827290380402716) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13577380161132323242088) (lf 91265840758804) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3342663) (lf 1044912086343385100) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2617434119) (lf 3416479) (lf 846777889042399252) (lf 2617434119)) (node (lf 3959840787) (lf 85764994203664) (lf 3959840787) (lf 3959840787)) (node (lf 47834326425623) (lf 102259682181178) (lf 47834326425623) (lf 47834326425623)) (node (lf 2056315) (lf 1098976173398679602) (lf 2056315) (lf 2056315))) (node (node (lf 9346855575561) (lf 927848735823216664) (lf 8707709970787567370278) (lf 9346855575561)) (node (lf 1531963) (lf 1135043453861691408) (lf 1531963) (lf 1531963)) (node (lf 942187) (lf 136352864600176) (lf 942187) (lf 942187)) (node (lf 2105473) (lf 1062972120894373958) (lf 2105473) (lf 2105473))) (node (node (lf 101165808427158) (lf 107214598045750) (lf 7674737345251296985138) (lf 101165808427158)) (node (lf 56630687883271) (lf 9150512885654113337368) (lf 56630687883271) (lf 56630687883271)) (node (lf 15638241481) (lf 860288693024784392) (lf 15638241481) (lf 15638241481)) (node (lf 3260709) (lf 9002758780282980319240) (lf 3260709) (lf 3260709))) (node (node (lf 2214830105) (lf 119859854393420) (lf 9002893916859104002108) (lf 2214830105)) (node (lf 44535523139655) (lf 9298167905236374257692) (lf 44535523139655) (lf 44535523139655)) (node (lf 16846332147) (lf 122608834625556) (lf 16846332147) (lf 16846332147)) (node (lf 3342673) (lf 7674674273965792755724) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1188963496369373188) (lf 10939367491) (lf 1044938474622779412) (lf 1188963496369373188)) (node (lf 499763) (lf 7516569616) (lf 499763) (lf 499763)) (node (lf 1549304248486510616) (lf 119860189937728) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 2072701) (lf 122607895248952) (lf 2072701) (lf 2072701))) (node (node (lf 82814444134824463330082835) (lf 878301993364799516) (lf 7231925411090868355114) (lf 82814444134824463330082835)) (node (lf 1548349) (lf 83567984361496) (lf 1548349) (lf 1548349)) (node (lf 8929278100447367282850) (lf 1117015860944044108) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3187075) (lf 1062963874087403600) (lf 3187075) (lf 3187075))) (node (node (lf 12550627475) (lf 1135014320695902262) (lf 1044932977064869938) (lf 12550627475)) (node (lf 8486466154191170060422) (lf 85766202310684) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16846250187) (lf 74773166751752) (lf 16846250187) (lf 16846250187)) (node (lf 3522863) (lf 7453313342881852227592) (lf 3522863) (lf 3522863))) (node (node (lf 1466531) (lf 113262784806990) (lf 8707755023276515573828) (lf 1466531)) (node (lf 8781650092016033906830) (lf 123151745286190) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980549875) (lf 129749620613140) (lf 16980549875) (lf 16980549875)) (node (lf 3490139) (lf 882782498684698636) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1597575) (lf 3309929) (lf 828753594659684372) (lf 1597575)) (node (lf 1908873) (lf 1135026963804553306) (lf 1098987168514900038) (lf 1908873)) (node (lf 15034097864) (lf 1008926169741606958) (lf 15034097864) (lf 15034097864)) (node (lf 16577650871) (lf 1062972118746890278) (lf 16577650871) (lf 16577650871))) (node (node (lf 13624254603) (lf 13086851088) (lf 114355115524116) (lf 13624254603)) (node (lf 93696104730989123407855638) (lf 13422690320) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2072733) (lf 1008926169741606976) (lf 2072733) (lf 2072733)) (node (lf 16980549821) (lf 1098981670956818492) (lf 16980549821) (lf 16980549821))) (node (node (lf 5838659591) (lf 1116999920441557020) (lf 9002947950159027896362) (lf 5838659591)) (node (lf 1564859) (lf 109961363849240) (lf 1564859) (lf 1564859)) (node (lf 7047274567) (lf 9150566962934502342742) (lf 7047274567) (lf 7047274567)) (node (lf 3326221) (lf 134153237332056) (lf 3326221) (lf 3326221))) (node (node (lf 12684861581) (lf 5100822592) (lf 8560172056890246201400) (lf 12684861581)) (node (lf 50033081278475) (lf 109961632284700) (lf 50033081278475) (lf 50033081278475)) (node (lf 7584211047) (lf 936853735249412108) (lf 7584211047) (lf 7584211047)) (node (lf 3547567) (lf 9003074032256896827400) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630683653) (lf 3277173) (lf 1098971775351734292) (lf 4630683653)) (node (lf 1941693) (lf 819738698689216528) (lf 1099008059235991640) (lf 1941693)) (node (lf 8929206034056095482002) (lf 1135007169977516086) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905775554745) (lf 1004410480989077554) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10537246853) (lf 819744752580083736) (lf 6789203551122010554406) (lf 10537246853)) (node (lf 66524816023607) (lf 1008923970718318608) (lf 66524816023607) (lf 66524816023607)) (node (lf 106390194929471083827036192) (lf 113263120351310) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 2105583) (lf 1098986069003329604) (lf 2105583) (lf 2105583))) (node (node (lf 31337759285257) (lf 119859854393390) (lf 846774592386596914) (lf 31337759285257)) (node (lf 1613893) (lf 1135017067461705752) (lf 1613893) (lf 1613893)) (node (lf 66528037642343) (lf 14965997631) (lf 66528037642343) (lf 66528037642343)) (node (lf 3473693) (lf 801715503818244104) (lf 3473693) (lf 3473693))) (node (node (lf 1826977) (lf 123158725681248) (lf 9002956965054864048184) (lf 1826977)) (node (lf 59928820162635) (lf 85769423781916) (lf 59928820162635) (lf 59928820162635)) (node (lf 13577380161132188991568) (lf 105015306240020) (lf 13577380161132188991568) (lf 13577380161132188991568)) (node (lf 3293515) (lf 7231871351402665394188) (lf 3293515) (lf 3293515)))) (node (node (node (lf 10134560903) (lf 3539325) (lf 936849882931986452) (lf 10134560903)) (node (lf 63225878470707) (lf 85767007469584) (lf 63225878470707) (lf 63225878470707)) (node (lf 135804116066455) (lf 102262098100282) (lf 135804116066455) (lf 135804116066455)) (node (lf 8255332443) (lf 882806686598291512) (lf 8255332443) (lf 8255332443))) (node (node (lf 82209907356971112272592904) (lf 981891931351760920) (lf 8707745999584586399782) (lf 82209907356971112272592904)) (node (lf 67623924949035) (lf 702645109048705048) (lf 67623924949035) (lf 67623924949035)) (node (lf 1990885) (lf 981897974504865868) (lf 1990885) (lf 1990885)) (node (lf 8658067521) (lf 936859779543466058) (lf 8658067521) (lf 8658067521))) (node (node (lf 1269787) (lf 927841589735833654) (lf 7674755359649806499890) (lf 1269787)) (node (lf 12027736550504384708614) (lf 9150548914451132366872) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 8255283307) (lf 882780300131205128) (lf 8255283307) (lf 8255283307)) (node (lf 3211559) (lf 6936777487219280986120) (lf 3211559) (lf 3211559))) (node (node (lf 2214797329) (lf 10939662412) (lf 909830484728037436) (lf 2214797329)) (node (lf 100949364644900102929432590) (lf 1116992771199516718) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577880243) (lf 114362027737108) (lf 16577880243) (lf 16577880243)) (node (lf 3277139) (lf 8707691942095406694412) (lf 3277139) (lf 3277139)))) (node (node (node (lf 110511187370119) (lf 10939662403) (lf 909834881834975252) (lf 110511187370119)) (node (lf 7852154901) (lf 1008906378532012048) (lf 7852154901) (lf 7852154901)) (node (lf 12765696389844703002650) (lf 138551887888448) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 114852675792889672658419772) (lf 1062972119954849848) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14161240211) (lf 107212853215260) (lf 6936804527508742930474) (lf 14161240211)) (node (lf 4094124061) (lf 83570400280600) (lf 4094124061) (lf 4094124061)) (node (lf 7047258181) (lf 1135043453861691468) (lf 7047258181) (lf 7047258181)) (node (lf 3260675) (lf 115455096979538) (lf 3260675) (lf 3260675))) (node (node (lf 14698373275) (lf 109963646361658) (lf 9003056040948131495986) (lf 14698373275)) (node (lf 110514274869385) (lf 963856087935991836) (lf 110514274869385) (lf 110514274869385)) (node (lf 1941613) (lf 1044957718224109576) (lf 1941613) (lf 1941613)) (node (lf 3424567) (lf 9002839845076273135624) (lf 3424567) (lf 3424567))) (node (node (lf 56628540203047) (lf 981902377450422358) (lf 8560199085085080240196) (lf 56628540203047)) (node (lf 44535523155985) (lf 13422395438) (lf 44535523155985) (lf 44535523155985)) (node (lf 1135043461982863588) (lf 134155384815636) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 3408225) (lf 8707754992490189996044) (lf 3408225) (lf 3408225)))))))
set_option maxRecDepth 524288 in
private def p33462 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49f293cc31f24f10fde25983f686a30cdc1a843bb86760eea1dac33b07690ece19d83b287e312cc1f843ef89660fba1fac4b307e90ab619082ac85630c8415842b386420aca17ac31f05e90bbe18f82ee85db0c7c176420d83e60832134c1f704d109b60fb826c887f0cf421f437786720dda234c4b108d1119e258846688cb12c423242ab86420aaa157c321055d09c60fb827084d707dc135426f83ee09ba119c1f504650de619c837886eb0ce41ba437186720dc21b9c33906e50ede19d83b687730cec1dc446189621182231c4b108c5122e257848aa4ab0cec92a532b86724caa994c2d126514a2e258928aa56f07dc95b529786424a5a933c04724cd4cf628885fea677052c99cc8010e67212439953378356062a3a3c74703694cd601f8346a6671dac1a3533189ce17fa3f2c8070fc91dfe424877ea65f05cc0d0532d80c201a41c9532b80d214ec1bc4347865e0d1a994c3210c2a049c1575327894a1bac25d52d5880e4b52929c17b24a54c5e0949316a64b076c17d8163031d4c8e0ee8809031e1d0e3cf8742a62b07a498a53218cd20bba25fc4a5097d4c7e190812705554c7640088479092211a98dc33d066e112298cc171017a068298bc4b10c360da42335315894a1bac25d92bd06510bc618f82f08edf158c04884d90456205429cc7910edd14d629c85350da94c4e33482f0a4ef147c028854700ee207c389c7fb0e251dc62de92770ee14c46064824c8b9b149c2e6829909b2081c384881485e70c7c179530f863e19a4179530d8db217bc340530b889a11da984c09104594c1e1cb839307ce0de2982c46f08da334a981c4ff068d4c0636286bb0ca54bfe36d8680a5fb04a423252fb863e175c2ed82f48f7f0ccc2b487bf25e54be601d8344a5ef06dc0e08154a5eb0c7c2eb85db05dd4bce04b822c8def0f3c2828563065e024401d86f68f531fec3d452f1836e07040ad472f8ff61cba407c5150d3a17fa3b5c7ab0e631e44398467589ca139c33a476189ba137c33a4725881a079c37384a50b460c7406482d70ffa200c43188370e8a1dc44308725106a4bbc12680e301ca16ec2de82250a42013c048802f0ac613ec116876d0ed61fec4208703101e1d8400684d9040e046c30481b50d72057c32b82f2a5df168c18e80c9049520c636d865b0b121a0c2dd885510ae20c2976c6df064d4bae25286e7081a12f2974c32f07920d162828344a5cf024495552e5a4de1d42971c6650dda1b52970c339096612c41bc52df828e050482c46418c82192436a415d812e08aa0acc1590372057296ec101087d0a7e18d829ea5b71c343d152bb862e4aea96cc03506894b5e04f83b482eb05d40b883b4a5ab10342008aa4a5a71e4c968c8630ee14b3e25284bd031a4b363ff92cb90ae1cea964c12902b54b0e37384a50b420f7c912c5bd0ccf49dc3e246658cce199427b51f98ae616aa806c09f076d40068009207258647e2800d001078a0f0c8065001a44a0f3c80052c78356038a962c16509014b0e1e383c31fe54b0604f83b8a57f12940f492bb097a4af63cd8805900e201295dc1e906554ae6331816b05c54ade2f2810104d94aa626c92a90b214ad6294805b06bd4ace0fc92b180ea4a6e3a9870d90a21c32948d2912382144494d52af80860302942c13700ed195694290628ca3195435e8650a55b209c3aa52ab805e0f3406d80b8a53b1eb43d05291a522470c94e91c5047e0a2c8c64341865e0d02948c57f253a14f4948851aa553208c427880aa54f08448664349865e0d22952c5630b194a8e0f58156a5430a2c8e25295868a16443d288279082209a3b3d2950ecd4a7628c919d008213e494e81f88e0b1ea4382929f8eb207e294ec7590e0a1ea428c919d00820cbc27c8346a537471414790628def08b43b386f70f420d2294cc27d23894a5e30f8133055d1ee63dc9295909e1e82949c21f1ef54a46831851925054a3e1ea8418a51b00ec28681f8a517187c0998464a513039442a88570e451cb6416872ca50f06d43f988570e8d4a162239283851e4712940c7b9109e1c5a93fc63d0c861b5293ec04706a149ee39a88071095131e25684c68b270cec93d458f8b26132c2c7527b8af602941db52798ce20bba938c4d10a891d762a392710eb91d9619b837b07c20d4426e83b687e712cc1f947098e121d923dac7fb0f6949a69348766a4ef218c4175275909e1ee23d6c6f70f5949ce3d69271909e205a937c84f0ecd49b62b1926c8fbf04a40e947018e021f7a40cc51f06b91bee37d8818a4cf144c93347af8df61eba936c8230b211efe1d287bf0ed949ae3dc9269909e208a3afc8510ebd499e19b838706a11efe38287be8ed31d7c4288768a4cb213c3ae526390821daa930c80324bf20dc392525d825a04c4015525b825e04ac0155259824a048c0154c3d81920392194c31706512c5658a8c3d058e0aec5824c3d962a30f415c8b2c962b0b1415b82c31629495e5a58cf708da33b292ac17102ea0ee2928d251236a0f3c8cb5251878e0f148d0524fa4a249549275249a4920a04139913ca4ab0a1c1399144a4a71b0c35d822f05e549461409250a49f493c928c28b04ee44da927d12504fa464a926ccb1081a2a5a925ccd108122a7a924d12d04ee4622923c2cd024e05621a1c32f06854916019803d00723cd2921c1e9064d) (ReplayFast.packedGroup 6 0x50d6331937ca8670fec2048a98a85f50bc5678ad3080e2ab2a18c173262550bea178409081a33eaa17cd31081633daa16c2b7150150ae0f292ef0dd24b443c9832aa853076436d80b327a14b1e0ec87270e824b1aa13c0b303b210249d69425a4c2038aa11c1210c1a06d43c1829e8e8b1d14071542188661192a0fc5150bfd50760278206a83704240eb818ea833077420393aca82f196c34154158f92200aa09c2512571504612882e28f0b04843c2540f8f124ae2a06c13308cd502e0948466a81312eca03d3030d011e1625483190c1a094414f878510294dde36e9376a80b183414f54038ffa12f2a00c159010649640ab53ff8e6e1f329fec1210c1a4b129fdc06b01c94fe60e183f298df197432d8c6ea7ef4dfc0c853f582524aca9f9c6fb0e9d4fc6219928aa7df059c17153ed81721c7c3d553eb845a013c381876ca71b041c9c653e98ce208c417953e785e6034411293b6a7cb1e440b2865b036a114423f53cf824e055a117c22f279d4f8e3f18800a68f4d1c1ee53e186c60e3a9efc4bd24c24eba9eec7f30ffd4f6e19493d983224f5e3a0879aa7ab032c07153d38f7e12029cdd39b068d4f462c493b0a79f098c01553cd900a12f29e5c16f02e200aa9e4c11702991d1692f8744a78f1fcc3e353c586a60f7a9e1c0e324be200c97553c187361f141ee53bf8c2e1b529dec39b277716941ee53b98bbe1b529dbc5a504954ed637d8752a76719c417953b18192168c961537586124dd29a3d34701c54ebe06480e2a75b1b7425e539186124e423efc4b10fbd4eae36f93a986524e9e34193a5907e1e529d1c7cb10214e8637d8718a6b707a49ad534fa69e16ea99cc4bf26720532988c6e726224baa9cfc6fb10494e0e3749382a73b06ac9c3539b8eb61eaa9ccd2d10e414e5e331839b09014e5692d82b0a72703441ef539183b64e2a9c7c67309154e360b0818ea71710349ad53578b424d5a9c4c0c9270f0ca49b080e2a70b168c9c1d367107616ea9b6c5890db6059432d839b0d064db42405381a5961d1a9bfc74310bd1cfe0c8873f01c54df60b58480a6f706ec0e48154a6f3049c1585377a62212f2963d2c703214dd636f8328a6e716841ee53718a760dda9b7c65b09014db63c8885ca6d74ab42c8535d83ba4d722dfc36307ea1b3423345b98b7e1a9c2dc536983ba12f29b3c1db26cb1ba419453638d061ab42dd53618e4e1e6a9afc6eb06514d7697592cd03214d6e375832926b34af425e535781960f729aad25f01c94d4e41a85bca6a3064496684bc90771e7441d534fa69212fa39ac7350f354d361e380e6a69712f49a4c80510714d1e3e28720a68b16941265343a57e16f239fd25f0e7d4d0638087a6a67f196c23f53118d064c0e41f87fea5f34bac976d26101c91d2e29c874aa5b3017402f81d2a59f1c0c3a452c5836a2042961c0e30b764afe394883aa5670d8c23352958cb62062921c0cb01c930f6099861f251610d4159810104dd21b636e84ba90d704042f2826e90d320fc34348678d02140c3414725863e1c92432c32f2529218e0ee92ce90c300cc9594857862e4afa42ac401258521461e792f8909f00d498147bf812e1efa424c31d2621210618b92ec868b0cbc1a24837865e4b620aec56902b9206625392c4900f0cc440c432b862e0caa125c31d04950ea619983a88ff7079461e44bd894a12f21acc33106b10d7e198835e85430c6c150424d863a09321d2c33307490a7618d829c8fef0c5c9214327862e0c9a192c31706490c8e18b83228f3f00fc1a1442f866a10ba1adc33106b50d76198835c86c30cc41b0442b866a10aa216c335085911f6253847c8903129c24043dd89560f7239bc79f0e6d1e763cf879c8f0b1e7c3c247778f3e1dda394c79f0e5106d640381b48e83201c3a047cb900e1f2a3c8c8070fed1c9e40387268e6b201c39a400d8f2200323adc7910eb51c7e3c8871e8e2b1e4438a47038ff61c0a3f6c7fb0fd91f563fd87d48e3b1fec38e4835906e20d23e4c8370f911dce41b87728ef321243bc47e390921f8a07bc85701ed20fe42b88548fe7215c3f947c390ae1f0a3c5c8570f15202e431880a8e0f218c38347f190c61fc23e2c8630f891e2643187888ef7218c3bd482d905a20fa3f5c82d0fd51e1e416878682db21040b647d390821f4a3dec8410f791c6e420871a8fd321443f447d190a21f423a6c84f0e991bd642786f48fb3213c3ec46b990d21ae240ac86d0d71204e43286b8902321ac35c480d90ce1ae2405c8610d71136640884d88e9f203426c474d901613623a5c81509b11d2640984d8836b1d340da47458e9606d239bc74f03691cae3a481b48e0f1d140da416d8e6e05b207bc72b01ed0036383800c8e071c0c00646ff8dfe003237ec6fd00191be637c800c8deb1bd4006473b83ba129425e87ff10ae1cec0b1818f10aa197434087fd10c61e2413f82e386320b8a172c31905c911fe253847e88b312a422c445b8952116a1edc4ab07b50f7e25583de87470ccc1d143a786660e9a1d0c333074110c619a84308977129425d44b7894a12da25cc4a509714c9e0f49326a6430c7c99052fd89624bf2989c31f26254bae0f392eaa5771bac95d52f38ad24bca0bac33b02e94b5e19d92d6a5bb179496e52c186764b0295cc3192571403619d900ca56b0cc495a527d866e)) (q (ReplayFast.packedGroup 6 0x2d0c18f86c30642377c676864b0bea09aa634cd130da236d4a5781cb08ce2d0c0a086d11b6a52bc0e584670642311c18f8c6904a236fa6efc3210da236d4a5781cb08ce311c64186e528a611c43bd8ce90f26126424d832719de0c245dc4d139b6a344c6ef8351042253041c394c71c8e35246bd8d751cf2111c6c34e798a3e13f43158547102e1f6413f8d55292235bc22680ef0b8e10ba723cd131bbe0d4410894c1070e53140288e47088e39e46f88deb1bf6147c27e862b0a8e205c3d6835f089a3c4e2208de49cf30c8478994bb05aa0c8458a8e78a97700c40a094bb1e1a524413d8e549e2701447898f1f0a3e533c27e88210a8e52b610794aca99f00c4190871500ee04fc16a8e74a99b0d7c269842e9c8f014418f86c306421b44311864b0bea11141358e471be237ac6f28dbf0a3e113407a85d306be10bca65c7010f65391e72394c984f6392a723c03100a2050403b87110fd64c2c13d8e46a98f111c6da94af1ba60a3c76c54c5839606f40aa54c39e3e09f47254f0d80a201dc38587ad0a3e52ec1af844d1e195306a57821307293906720827d1db1215e3758856a97f11bc2388abe95872b0c529846d159d52f6a5e8147041e3712a5ec0510a3e01dc38587ad06be11346f284451bf652ee27e862b24ed2d7e5af8143041e355a5afcd7b1aea06f40e581550d861b4422384411b0e192c6b7862b089a2d7a462c4ab01a206d2460c0ed063e0c8403b870b0dea230412888c4a9731ebc37c54b7947e0afc52154b580ee52ce386875303f152c618f832104f609ac7204ddfa95e0c7c190800f002600b4022834d041a139c28e853104e2377c722cdd304f639026efce451be2377c6a4850100a207e43a887ad251e0d72722c31f064209c4722943384f63552722c31f064209c40e581bd088e055413d86c30da2192c7268e4b1caa05043158b3c9bb3142c7954d959bb209ec7224d8d9b1a09ec6ca4d1387f2073c36994af07ea1b0c0de8d13069a131ca198cbd07fe2a72689cd1306a152be19094ab8a7601a41064d1387f252ac0e586d1088e1104232932b04260fe436181bd098e52ac368864b072a085468994ada95a52bc78f862d1e2552be319862f1e5552b673a8e790c563a02a55c6d3039e0c841fa836506ce0832a54c08b294f006406054a58ea21d643aa92750e3a209c1d280b9080a1632a51c7590f5251eaa50c14700ed527e1f08592a93b147c1ac549b89064b02a4cc06306ed525e04b8569074d525604980baa9272f641608af2a9230c7c19081010bca09c2a47c56f0b3152361c5948b808a0d42a44c6770b31521e2ed826a9c43024405d4e038ac64c226dace211c0609ec6da548587e60de2a41c62305a9520628f947f80a20d7aa3ec6c30da2194aa3dc04128b151e62978376a8ef174c07a842e9c430c7c190826b0bb636d41478e20a8eb168c2dd545f88de517aa38c30710810c6618c865d10154eee180830718a94ee617e81210c1a094415b829f10824e1e3bd8792a69b1ba465fc1e5270d318e3ce88149533318c54c8cbd080a2a7254cc40d08022a62631ca9f197e100c6684c6180821c141a04c5b8bc64ee262cc65d0d0525f682f828f237925ee05981d903211f0e28c927c8507179c4be8b9328ea31841418c5d150a317c24c8c63091a316c32d86d918ae102c2c4867d10b620d42dd85a317c10a0e62b8283150915c62b885988b6b070424544d981a24eea1e9c70109b10f461e79084873304a40aa428392fa2e4ca3a8c610dc6077425a8443088e179c0598409097a20044238c5f0732124c62d8165269a218c58b828328e218e431b846b0a7a315462c812908c602241b1841b072d0e665c981dd0dc612f440188350ffe20fc3e184b512f6318c25085890cfa0f441e986570d5a159432c83990b6a122c2a0853f02be1d3443187a1266951d62fc94738616318aa38c6010c0a4bf462c534d896a2e4c23c8165094217e463081090dc6218a4bec5e70936127c24a8c5d18c6316c62b86dd0cb625f40ea934c92fb127c631849518b6196c24d8c5d0dba315c2f3897d162e078c9a6ca8508124eb43ff883f0cfa162462f497d893e318c24a8c5b18ae0bdc2f3897d28e601ac32d86dd28e24eb43fe87ff10061fc441f925f0cfa2a149a680a901be03245f0534d80d606840af934d090151ce2048a8492fb0bdc4bc897d25ee05540d09319017e4962a38c1e7150951be4028791097a068c24054078cb61b740ee93ad0616501aa36c04f006a01dc96d8342a8d71bb42fc864ea8131b74a0454698de2193a9b0d3610655519e0b1865d05c55196187930ea8c71bc420c84c6a7ab079c20193d4a8c3183409082a0a8bf04643028458a8bb1dfc3c6545b8f16204aa2cc50d068d4c0e9818686a8af181c1608636a8ab11c423584611669514e160811728a3181c150544f967251369828cc0a89704cc23454498cb64ddaa23d445198a11c459a544588d611b459e522d8c0a18e20b7c16f034103fe238925681f703fc07d81d2a42310ec2504ae588d62b9280ad22d202a0f14908544388661182a20c1170232311a99cc6e303c611c499c543f83c20c1c36f82c3064d344e6898acf07f62ae2689c40907fe344a9d4c6df0cb64ea2a1ec31f02e6074aa1dc17305e550e613d9030a80b0484a025437881a334a9afc1e926bd) (ReplayFast.packedGroup 6 0xd34022802d001e546c7a4850b01265454272855d066a1f643a686f5085e112c1ab9518aa370a3c7c952e5802600b402292e529ab09f41478f3ea5cb13b413782d70af615bc147850b1ea24b9479e4f93808a00b4a6a8f9f0a0e3e4ca8ac75103f13e4e0228f5301de53547cf82891f0e54547c98013002249bc3ec827b1ee2547c1dc847908621704a8d551f89da15ec1378f5b05ae380aa6ac0452a2a3e4c7a980ef002600442b783b908f2547c93787d90862535426b85c11ee20a247c3823b1eb64c2416b826eaa3f004402295151f2615bc1dc84791ea603bc1a6834f005a004c19a875104f60a241428f711f0e3dfc11d951303f23d6c7ce84cb099a024421887e10a720034984951f05ae09a4167855aaa4b173c2e982e2aa471664272856d0ad61904a585515808a3d4ca918f9f05125452a91c045069a00b42839521078e1d44a5292752a0e3e5aa90c50703f1547e298852f1eae016c7c7529f8e3a4a7aa52c0930ac25292a8dc26f05ae0b9ca8d551d8a5e0dd2a8dce031eb554661bb8f46aa2f18ac2395515847e3e1aa89c50103f154462f985890a85543e2bd83b8aa1b13ec798950ba76a07e2a84c3cd0b661632a83d28f29dd541604983c70171023e19a80f3011e1bd2a81c4d10b1930162b085b3180953be049856129dd540613782d705ce380c79e54ff8a3e01441ae54fd8a425072a7dc51f0a8d53e63af86f8a9ef09ec1448f711f0e09bc16b82e725ca3d6aa78d4f106b153d603d80b3021d53ce40394f1a99610b2a77c3c7074953b6151826ca5cb158c0fc92e5261153ae1e78348a897187ca2554e989ba136c1f0837529cf00641db54e586e20de40318396a9c700e40198f38a9c3143402081f8a9bf1d7c3a954dda99e18e2a6dd3750e0e1e4aa6cc1db27b5535607a94d4a9af0c7c0cf869f062953562e98430a9a70f0c2b08590a9a3050403b54cf8f3a2132a64c6e50655531e1f0809f09060ed2a61c3810ab553069328204a97b139c26f855aa953010ca5454bb895210baa58c50f0ab552be18f8321290d52b62b1859106064bcaa48c2bf05922bc2961c58925853796009801b011537366f2828f1b99520e2908544a7e7147c028854500ea10141ae5347a55a163293dc58d24af31944154f318a3e3c4e2d985449e1b18cc2a34f038a0e00cc0fc4eed8a3e151276cc76d0e3a38826dac03d0066352212fcdb50426097a767c035068e4b6c03a4eb38f6a1d22714c7ad0f420d1a3a5c5690e964bca12fc25f1c5214042868eb29c53097c7148db48e571dfc3954ec989ca166275ec119245a49ec0a54e798ade4032726c05100ed38ee27685fe9c5338a46ab8e3b1c8309ec6e64e2f826e520a714c31f064209ac13484e7003608326f2c31f06423af4a438e3a9b2b024405c4d6f8df615126abc0411aab4e6c0fc4d1389ca0832552c0350eb21ea441b92e9079e0f0c5524c658eb607e2552c51f00a21d443ac87530f5a1c4c37d880700ee01d42a281df019616b49a342338af60294119425f954a0d2c12f4c05877e163212fcdb5154a13e428985190a2e0c8426d820d00c20c7c26e801909be006c138804b29860c7c11994af04be361c6c08d631af6354c6aa85630662147c31585c916bf4fcc2a3425fa95e3904a56825e91834ed42a2425f8d861b44325831f0466072c0de8321180a3194621825f1c523934019822702aa37c40a088c084bf0cc418f82330a3e151c40b8b5f1caa3cc4717825f188f158c3a64b5f864200cc93b8137028e09f46ca4aa59b6a52bc0e586d1154a311c2338de51a260d440228d6316be3522689cd1301125312689cdb51bca1b44a5781cb188e119c5528d130d8606f46ab86231ade0e242638ddf9c8e33a407f8b429aaf1b44a5781cb08ce1b0c0de8d57042a0e2432984c724ad355e1078d569adf344c5528c471bca36d4a628d57056a35eca578d630da2072c233862b1b0e377c2228b43089a35ba6efc6d11b6a52bc0e5846708de320c0f08dde9aaf35ec36183210da2194c6ab86331c8937961098db49b1b003c1a84c47954a311c6da4d758ad20e92623c2111ae92a966898db50d860c84368806b188e2a946c68387298a37946f5820f0ca639d409f8b2116120afc5a54e45969631a66348c4a9bcb01ac5528d8d070e5314a5780331c8a52446f281411cf2050436186d11d9e52c42ed864b1db218ac5a54e79a9220c7c190844d1e06521c7864de59bca11346e94e45806652bc5528d8d070e01aca628e451cf252f46f84e79863e0c840a08b2116322c2473c827b1c9939e6190850124ee0b1412886231b2b0b547194d8da95e0c7c1908351001e004c10684e704e2363472281bd00d6072c0aa844d166205047894d8da99237aa552c06b295e072c18f86d3039e1b0c0de83210da20fd42638e7924fa0d440aa800f0022004c10684e509ce14c41db82711b1a365410786531c8e3b245528eec9cf301aca604e478896495c235846f168d36fe27283b698d30af41608c8a954b036c1eb8aa4988f01ac6898db5295e072c0de83210da2119c6418c4718d214c410b820d02b6003c5a1835103c20af42ac8e751bbe33b2634cd130da236d4a5781cb08ce0c846238c8300d653145a18c69057a083c73a4c699a261b446da94af0396119c03594c5168631a40a281470da236d4a5781cb08ce))) (q (q (ReplayFast.packedGroup 6 0x24c1998d7f09f61584a8a86f508521d3205bc0ff1bba0f1401d84ff1afe0d243d186fb016e19dc6798df90d3637fc2a38d1f8c5637ba679c7a5104e13fca6940b7815212b40df81c7095e02dc0d084a0999b15a411c8dba816f37741e2803b01fe13fc1a487a30df61eac38f87a124ea1ea46eb8629096612c49958db901260ccc6bf8d39095a128c2578ccd0e920e9432f84a10a8e15140c186e10b4202dc20287a30df61e8493285470c0620443e583df019e03441024ccd8ac215a46fc823b1b7518a66eb8093015203fc25681bf038e12bc25986290306068417b8ccd1ba213fc01d83c5093e0d246788cdf19e61e843d592750e3e0e9c05b85610aca100c0f39376999b555c07f81cd0d8212b425881bf0d9e12bc2238dff0c9637bc0aa8ccc8c53375c07f81cd0d8212b425881bf0d9e12bc6f786291ba2555c0aa84471bfe192c666c62b1a5a347c2368b648c5303fc04984ad095e13fc01d83c506921e8493a83a70ac237e4314955d1bfd18a604983c5007603fc27f8def06921e8493a83a30f461bec25984b11bae4cac6dc8d7f1a721b0425684a30d9e12bc2f386290c56192c6a685431a5a33341c184011bc518a627e804f005e024c1a487a10f561e8c93292750e2a1bec1038205074e0e8c03a85470a8a181c06885a30aca036c31493a307bd35fe25884b30a42147c6dc932b1bad350625884b30a42147c708932b1d85341e9ff83dc99db1f2c1ee4b67895a12cc20e4705896212cc70c932b1d991bde25884b31c4a4cac76e46c9896212bc2598d1f1a0e0e6c67641398a021c1207fd54d1d6e14346fa81392a9a3adc07f8dad00762d9c36484ad095e110c7838f1701de05041a38d7f0f421f64216846d089a3324769838319e20f2c77a41398d9237d4084954d1d6e03fc6d6803b02720f141a187ab0e3e525209ccb670272110c783413d8f561c7c05d413981fe36b477295471c560244aa68eb700760cbc3648d41094637d478b813d027203bca448f29079e0d143d087ab0dea1c7c048803b0dee02ec05c816b0cc62064063928681ff03fc78b55358086022a74ec4af09664b5a07fcdf501fe067c1448e9c81ff553475b8b670d9204dc256955f1e52552c2fc95351c8e03faaafc4ad095e557634d84a0aab701041a14f2f80b614a41ae40ff826e12b425880fe8dff1c0437f4e4f8dfa1ef4a7740ff81fe33a2682c11903c611b436e933b09751b263648f071c9e37d2364c6c91a0a073425881bf09663c5c0aa844d1da6018c04483729c9f12c4257833d25ba110c7978e4eaab3018c9705557896212cc031837f06e5554e1c4948a9e5f09fc797554b895a12bc2505547895e12cc052857b07751dae33b83148e5b176c13746c98d9219dc68284ad095e12840c1872d2a8e111c2218eb71bea3c1c01f879f01de1daa396c72d1e2d4cce0779333021d1cb625784ad0d9219dc25081832aa65224772954b088e110c75b8df51e0e00fc077810f0e5a55563d39458aa97341436084ad0d9e12ccaa555539e5254d475b954d888e2d9e6fa828f1e5d1b2668284ad09662d9c794954d1dea1b24a9a8eb708823c5c783844d1da655461bd84148d932d9c68286c90d8212b45a695510d4617e47238f16aaa32d34682869f2a8d54d6a9a83c31dc95536256954d2a9e2d1c1fe8b68aa9f0fec2008b48aa9b12b42598b532a932d042038b54aa87033406786f496cf12bcaa48b670d36550aaa4d4891dca341436084ad0d9e12ccaa6869b1e2e192caa495478d8212b43679546aa9b2d641cd8b4caa97192caa1954987362d4c2358b56aa8712b42578b631a0a1b043678f170c96550aaa3cf170c96391aaa2c4b1095e52faaa1c46b16c95506186826e9a0b3414a9fc4ad0966106a9dbc0d1276d54f6158826aaa7754a425e476b8ed6043aa9cc4752a6f1fa43d15535895e12cc96b94891b5a0f3c7945533895a12c42599533157e2a9c1fd8ab0aa6712c425995330806102466e5533895a12c42598d0307fe33a2a98c71b0e1d54be37485a103ca1014a96d353065554ae373840d25d654a69a485bcaa4f1c6c37e545b8cc6516ca094d059dea12b425884b31a0a340c6918405157d341677a84b109663414200840d1561341625884b31a0a100c560551f8dd20c929a9d3530f31546e0f486eb0cb60c1ca389519a74a1a02a80d4b300f5513631184ad096211c4a2654bf867a4b726cecd9d2656364aa44c4af09664f6e2b783b2a73b018c1b95371881602cc0ec86db06124e749ed52e58ce605fc1794f9386120c0c58b4f4d89920d1a7a4c06926e13d1e98e86389e1b0b341584ac389fe3c322efd4bf15850d5e7c9828f06ad109602d820486af3e4c02294d5008a0d5c2128f930a16171c1a6834f005a004c00781f90ea21d5c93787d9105a10bc2258f4d089a3d1c1bb84e70a5e4b947a78f510c5652242f944259f26142c0169515002201141ab80ef01ea3cfc0058f93069a004c007842124de49d43ec828b1e8654647a8950109ce177ca8d83b91e9215841e394ef074e0f54212837508c232b2a8dc5c7069a011400784790856112c1bb8f47089a3d32a8cc0ef008a3e4c145823f1e854b9614595011e850d5e7c98045005a004c2ae84ed06ae03d40778f3f25ca1d44937828b04de3d0c16b82e726123cf2972c50b03f10d5e7c992e50b8e) (ReplayFast.packedGroup 6 0x143c27b4e178a660dd2709c06503a5082610482b09c2310242068cb29c1f0a2413b904e9c1b0c8c96988489c0b381413d8e09851e45ba702d0a504fa412a700ce0104fa09ec8494e01a08e0a3c8ae4df99bf245fc14790509bf309f413d90b49b2752cc03848db98b609ba46cc8d911b613da6bcc1db03ca078451d4d738c46391c67484711685115e23584569a7f282c2368a269a7b169c27b4d3b8d8e0fca69bc0c9081a4f0a662c0cb080a16841ef4cb9814612241dc4b678dda192a364c5a12a5506460b281908d6307740c7419183ba0642318c2bf057a2daa22bc6e324590f66404879d25750166223853d00b204e21aac47f0d621c1a02cc0590422110c1aa81bf039a055438283530a7a0e4c1ec84ff007e0d1c3d186fb0f561c543d087d90f5a12b42588631028235cc22680ef08ae3302318c7ad007e13fc3828d7916ce4fcc778445783c60d4c37b84a30d9e51540a0846d0a8635cc69b8359085e168420086e70b96173c405940286ab06fc0e681550e0a0d4c29e839307b213fc01f83470f561c5439887a100b21b0425684b10d9e12bc2598b35166e2ccc59c844306aa03a407780ed1e023924a2285db29da194a1aac3550662128c08795430dea07740b2839f0c6234fc6bc8f0100e6115c20180ab0e8918c62518453089a34f4943847c87b31c141a981cd096206fc29e8eb11dca0f646b0839302aa050459a844d08863ab21eccdf91dc902de2ed85fe80b3386405b8059198a383202cc53d0272010427f80b70e0a34ec19886f7095a12c425184b3068e1e843d587a70f461eb43ec87310fd61bec70086c91c2e1134217842d197233041af85cb0cbe550c02c8d93021e4c2c318816503ba06d438388110ffa0f6425e46c9896212bc19e92dd08861b22700c4b1095e03bc0768e17297e38126c9c0b70e0a1bdc25684b1096614f4a2685431b2632e46608401082a384a6c9c6c1095a1b3c22693051c2e110c3254d8d80020d1a05bc70506a614f405b953f071d1b26702827f1c4902de05b8e110e0a1b04367853d088e192c70484411c1e1b2205bc70506621bdc29e95471c023a746c980b72912387c27d85631b1a111c2208e251c2e03bc22685c707a70f4c2174d8daa8e3804a448e1f0ac63a746c98091016e00dc70683cf10ca19dc6c64cc58e0a1b0425886cf0a7a111c3258e09198a1104707c44d1c2d3826712862b1c3137e614782851bf2389410a8e849bf30a146fc8e0d042a398a6fcc27b050a0a2436086cf0a7a146410d8e5d1c6a194c6eec5db1b3b1a7c2ff4d518f6a1d62382c53d0e0a04e2407c0332a251c1625884b3050a37e438282891da51c1676b87051aa200cc13d8e432a8a3b1c19a820f1c1e140437b84ad0966176c6ce85450a8e188c4078e1f0b66384ca8987590f52213caa88e0c9b3b1c146a88d7f806634e669c88208e0b3adc258853d02721c1427484af1afe4b7413d8e429aff14f409c8ec7096612c499595571c1a35fc27f803f068e0e0c70987ab0eb61e8438284e51bba4a346ce4ddda4ea13fc19786f71bba38441de82371c0215a404b874d074e108ca994d67851238226a0c043013a0302382d5591d6d1bde29e851d0a42147c37b8d512ab204e4290851f0dee35447078285042a37e237bc5210a3e1bdc721853d04f604e237bc70500d6147c290851d039a1b0425881bf0d9e12cc29e8d411bf2056c3298147050e18cc59e86f70bb6359c99584470725359e0e686cf1c1e0ac4970801b04d9350628f85211dca3b5c77285db0512148428f95451d8e3b940778705028200c426a851d096212cc77a932b25c2359c6a08e090096006c3858d9d0dea09bc04882e71c013bd61078e0e9a83148428f95451d8e03bc38281410062135428e84b109664cac9708d671c12012c00d870b0dea09bc1738e01012e3a746a04ee58a7a04e2382c51f0a421c1276bc28f0ded390e25884b31c853b4e746932b1c113b36044815a9c87390c9958e049d8f12c42598e1726563b1a75bc2111c1d359e970804b00ed354625884b31ace4cac6a84df9896212cc733932b1c0d367625884b31b3936ee019804f29693646932870a9aff12c4259939c9a3f1c543db45c98a2e49f209cc0b71b2204e41208df8827302dc6c884af09663b3409c80ff0a023adc6dd8d7f1bfe1724199874f0df616cc68f85429bbb12bc259809f077536ee2b085631b76377209cc0b71b2203fc09c84471ba104e625784b302723b3696b8ddc8273010428083c302720d222e4c4b1095e171c2e48de9297e370a623c4fb188d3b0e13682f48e6b052c39a83269beb16042a14dad805e49da05bcdad1bf202dc07f8df51d6f54fc6f14e2b809e21826fac5630072140492b9508816f02dc6ddd5471b7536b6a4480b6918323040fc4d8d895a12bc2508183027b04f41a44d398eb6544a679c4ff068d333625884b300a2013c76b932b1c3d18a601c9512874b07a4375832b257a4c9a05bc0ff1bba024c05b86291ba213fc01d83c506921e8493a953f1bc60f5ca7783a5199a37e2314c0ff0d821b3c2238dff1bde192c31584410d9211346f440b79bba03fc0e684ad037e375c31480b71ba2555c6a68cf31bf2145c69c837b1bde05546f180db0782291ca99846d155134e625884b31b1a0dca679c4b309624cac6dc95571a9a013c01784411bd2)) (q (ReplayFast.packedGroup 6 0x81a39ac46f0e692a16b028a5b06062a1262cc58918b12ea617f83011751296618282f914b1461e8c191910786461a9bfc30b26fd06560848194ac0b0bf41848a58ac070ffc68856018bde1b640f282c528e2533c91655ff85124292afec1e103ae296aafdc56b0b3157e65fe830117c157de82b827b224957d60f484beabe705cc18682f0abe3165c27b55ef907e19f2548d5ef152155ce3759572aacb559425e55ef880e2a32af6c2c7163d55b6ab68a93058e290aab6c2c3058a294aaa5c2b717bd50b6a16954b152550b6162942caac74f5caeb510daac6131a882d10522020f0c88654b7881a10246444a8180b655b253eca81296e0b241608a7c95032a4c52982bd150157ae36e8e48abd30c1c1828a64abcf07b426355e597de16245fe4d3d8d9a34f42d44c1b88da306aaf1c47108de305a2efc1370bbd578600a80230181529e00794a6ab8b3e54ae291b8ab1f1b1c366958e95b72b7c15f8adaabbf232c15f88c2aa4300e4a9049b393660af44b94c5585fe3152aeed1c71fba0f3c8cf55db8dd20c9aaecc4711379575e3728326a3bf44f413e91e89fd33fa48ef83c523a5575608b829caa9b5534aeb95d516d1575e238846f1a4557562358b5caba70f1484455d1a4ca53f221dc43b0915317e2c49376974b176c1364b9b9736317c17f8ba4ab9f1b8c3728ca0ab9b0ff45e450e380a2013c87155cb83d207740f18adeab931284ae3c4410915569625495a4ab8b04fc84f55c39dae511aa27cadf06162cbaa23d447289d2e7617c8305060e2e72ae0cb2903ae2e8a39ac1190e6956ce2ed95b298870b146215307a60e14cc1c94c0188d630020cac3052b5e4f5c0ca55bf8a1e515aadec1db060a4f64ad74b9b860a0be45cd55bb860a0c1c5c355b9813602640e942e981fa0ba413455b784a25012adaccd708d6330aad9c5e5089104ce09985e5056556c60fa81f7134e54cc4bc4747907e1d1aa71c16503694dfe32d816526fd255e08b860729c5232e46582c112ad5396a72838eab5f076c1828326ab5b139c27685aa902712ac981866310254dfe0c7937f261956ae0dc8464ab530fec98255a78bfe493aad1c6c70d9a0994ad182b2a9bb0b24a1f85ef29b910d621a8464ab4b181418c55a383820bd2ad0c1f303ee0ab2acfc8530d01204e3f98812a8af14ac2ad52b180664ac44074d3d86c6564a2d4c5a91a791de63cb8779052121164229456ab3b470c8ce83cf1fb51cd60f08109060a1cd2acdc33d067211822f2c1f7067a179427b55998ab2194aacbc66302d611faacac43525f90f4685783d11f69564e21a8460ab23077452d557383d20c14ab9558f89160704234558d8cb60594340937f031d562e3bf829eaa4f549c05d545b894e516a966c1092599562637184beab0f077c08480b32599561609982b2a59b0c2c96655838d7e1b34325545b8636516a991d3230979560602894812aff347c03a414b8212052aabed455084955ee0e082b2aaf3045c74e55778e1a1be2abac6eb2ae74d643fb4845907e2112ab8c6e7097d12de37384b6aadf11c463e550180665402434c8690f2949469288fdf1fa20f0c7ea45c58b8a1d32ab6c52906c10d161e18344aad700cc4078051256155a609982b0a98353043a855678ba21d32ab2d26101bd10962948424aac706e423350c5a05209ec8625561a15a09ec8bb550d81fa5432aafc1db06122102aaec7f30f294a7e01c929f1b293dbe7a8827b1edd555e0b293f7282d5356a6a8f5304f63dc20c9c19303460652aa8c03d03f14b3679492cd03291cee36e873aaa9b34c45b7846d1a4d552e15d8a7caa8f551c16382bb1625551e62982b916dd551659582c7194d550e022808aaa7f33ec2358cea993311ac64c553382fe0bd2a11c04f28454e1e37281e1270d3d1e55b8acd07f62aaa37ec5ef1e8e12fa0b6c16d0df95436174826e8e7b1de439e550983c611c430381170dc612fc40094e38e661dfc4238e9d029609fc31c54d38db217bc31c54b38c0e045c96254a58dc6078c23884bea91b0f0c41b548982123af2a33c65b10151da63b48204a8ab1d8c3da92b4a8a70f1c1ee540d802250329c3d453270e0c9aa26c413098d4cee99d84bea88b197c1d35327a64e4af43fb5423806a508aa14c38500c65472a11c07525b620daa0cd31d097d50564238832a81b006404553ff81f209b2806c3e320194fce0318374a78703f41364843908618e26c9c0331b254ef61df94a48e970ccc3a54ebd88de3af29d7c4a92845219628288649c1b079470653a380725432789c4fb1e254e7627d9508954b14145525397881650a29c2c6e927094e260f293888e770c0439d4e198a56386225dc1dd097534de0f38d36a71700e40fc537589fe4cd2561c52115853cc627d8f30980b13ec60248c5863a2312982c0d127794c0e0b59396a5c307949d7420983ce4e2a097c12f04113c360938f0ca5bb0104a71528d8606519a92bc1db26e93ca60ee93ac9e2f07bc9644851865e2142427c32f109d1fde37587f69e0f3c1c78b899905f6248278bc2fd061223e2783c979136a0c0c47e4f0182e60bd277ac0910ac608aa778c509068d3b9624183b89daf187ca064ed38a5614b436a4ec78a26523275bc51324f93a76303829e9c9312f4a0a83de9c8f1b9c2c493032831390e0f581549c3f019c1b94e198ad6) (q (ReplayFast.packedGroup 6 0x49d4a4e828b18c238b411f8e8e9c5b08fc25584a709523a447458483195e337c1b18ce698c312ac25396b48f3f1044b66879f0a1e5b3c630828f1a9531863d0927509f200d4b638e2d07923182716c4dd0956129cb6296a501b636c4b6183a3012e08dc71656cf89f25b3c01a88372d8e4ba4b6256cf9b060104974479f9afa13e401a84a9094a37cc1a387a70fd61e7c78a56cd88225b342bf821f0a355b36b64850f2d970a3c6fb56c9851e37ca9a0d341068d5b161e583bd2d895b1e1a393412d7d5b1626e96c30a1e36ac771949b1e095b0e6d88ee729363c223e9c7d306815a8e02196a2ad83373c1468e86ad7f171c25384a90855555604f802a9d07171c25384a92a421d443ec842a882310446fe84a709523a0c75f803f07960f241de8db31e663ba42b7949b1e1e03bc21687012aa93a0e6fe8e831d8e5afa741cdfd1d065afe6c48f212d6e5abab5dc7012d615ade25484a5028211d4b5895038fb21f9a741cf2d1bfa540ca458e832d5f11047875503808a104426e85171e660f341df8db31dd2027c960849501813a0e1bf8edb293a532cb5847cf8fd61eca208c4112d763a0a208c7cf08211f5e25584a70ac20e823cfc14108e9104610e8f2d0f3e362425584a5081e10442d996ae8f9f1f3c1078e228f9f1f5c38a8dfd0f3e3624018804f00ee0504790479fad7e5adc3e787ad0faa207c3e888250f3e3afc022949d1db60dfcb448f330b6613ec2a2804506fe5a2479984fb2a05527625584a929395adeb5b96bf84423cb2b5bc4a50956103c3cf8ebf008a37f425485b31e665a241bf8edb0a3e0d643db875b0a0255423cfcdfd09521294b5d8e831e421e7c3d387eb08ea0504b5b56bd847a3a7ab5dc2851bf95ae63f5847498c313e463056b784363622b5ac09307455ace01f834326825ac625384a901de10b2b57cf3301b65ab61208db2ad571eb4a4056a980a20d6ab52c4ab094a5a92b53c21f1e595a96aad87d308215a8e04f80c0ad430904799569f809e01dab4ed26f012a08b40b386f4ad3718cc2a556998ac20e9ab4bc02f00e95a563db875b101d4f8eab893e308b55a4e37384bc8cf719ec281858aacb70344b2d557583d255d2b48c3210c2a1b52a87c0a52a1d5a3e034853b06e95a3630d8466ad17316c13545e1889a55f22eec5e10bba1b52b44c51706a101c60828070ad0f075c0ec8a468fa71f4c3d245d78bae175436a5345a58219c42bd82f29cef03449a24e759cee39d40e9568585920e92307c6110c1e13daaf8c5952be15a0e2d084050b7559e60f29678ad030b449bc567f8c26192ab3ec6132cf70d8c95981c907e95416a82928129dd59e69b080e4acef094c14f567386c60e522a6c54d2ce54aee37392baaceb087c32856738aa61992b38c6e1081a4aec4008803108e20d431a86b30b794aee0f3840d097d4a6616492ba80f74a6489840798c26119a000c07b000201e2b37c5370da94eee769855a98cf4eec633566d83ca591ab35c1e50651319e63f82f918cd596e2d284d92cb60932b34d36101c5599e0938152accb14bc2ad5663880a4d32b30c3070dbe5464a1f565f8aee0ecab2ec5f916cd596e3e5877480b3016407f565983de595e37884c681db03bc076914cac6b145c2cc55fd80620d1aae7c1df2bf910d630b8434ab2b1b84ae75579858255e2ac9c6172b254e4e2d29392aad300d477855238c2e5652a18c61f2ad140362b9900c86230c44a1854f7807253da9f2c4a727c9341e2558d06a7a3143ca91530788164f42910d617260d4806b1a95709c2f0f9c70b5001879a0efc7ea4ffba0023fec1e483cd077e3fc27efcfdf24020f241e68fd0a4033f5c1e791989fbf46ec8d083cb1fbd34fe1df919691c3238469f88e891c34804470846f14054806238846b11b140262b983b29ff73fec1e083cb24013fee7fd83bd201104ce099928aa017402c91083c5240514ae29585aaacab0d8c76b56538b8e41cab28c6e11d79593e0ed9644ac9b0bec635564b964211b46415649a69658b6b168ca2a6971b9c9a585baac8b5914b175647a6ca591641d96269aeb025c6ba564380b64b3ab20c501248158fe28085070a1a4852b1ec04f1b25570617d95c0aa771b9ca9d4b0b857e2c2ab1dc3eb23f158e6842813f23394396028804f21c9585601e8f4495b7585456d563785922d1ab1ac6e72a5158ce63d8c732c23101c63c53538dd24d4c9b355c182c65362619c2c118652e3e7ef83c1236926ce4d98b8e96230784164962e95b7572cae049b385922b6a318c6312c220b2458848cb919626ca358c1650d6158c64b589f313ba264450a8607102558be374832aac5b325c2378b28ac571434630562988ce511aaefc2bf05922c22465d5df0592232ab13c6e90b7512de25b9349a69216e29a7c6e7269d58962388c78ac4707a437584bf257a4d7ab10c8350b6d587e37485b6ac3b050482b561b8dd216dcb0cc83b26c9585e19c833707255856ae581e103b62ba2080c1010891584e32d816508fd2e3e5c782bd15d958463188c50887705e421d49b3936623aaa26c1ef289921a618388692b5d583e28a80b6a7870bcc9e182ee8dfb1b8c37e44578dc611aca0c8456ac1b07040e480a724b1582e74e81a905c54d460f39350a60755749814ced99da1e6a9a8c0b326a15826a6794d2ac0f0c2c54a560580b6) (ReplayFast.packedGroup 6 0xcf40168433140610e42d4848307dd00b619e83b1005a20742c784a9094a0fe41b18c17087a124c24a8d2519d22f449cb8d22868311040168341082212ac254897b197a0df46608d771dfe5b147654cc1895212940168341082225ec65e837d095633043ed96bf1ae23b14028835b0f661fac23a81411bcd330625484a507f20ec40168341103a10444bd8cbd06fa3a3c3f484730952129424985ef1a4925ee25484a506fe0e2c78a8ed11e0a5afc3ed87af0fd24ad42398e1b0c5e085473d45b58d7e0fba21ec4a9094a22b455f8363087a19221d8c97b0b6a12ac25289f313e212a4681802d103a0d042c78433069a0ec41be8cbd9e2a35f478296b71be532560bc802a92f725ec40e4c41881634424bdc4a5095612a44bd8d028b6b12ac25284a91a0600b440e858f0b6a25ee21984488b6b12ac25289f313e212a4681837f008a0ec621995932886118c362861b0382497427b83b1091500b625584a5197a207401684330b6919262d483ef07ea0eac0e4968d09ed16d625484a5198100b625484a5005a33021b7c1c1039234ec245402d903a0fe4747802d0d9a1b1c1f585b508c900b61fc881d12f607241f98487103a0fe44bd81c907e60eb40968e8f06de0ce41a0858f0822192478296bf0e021e9c68483410822129475a89bd0a120d1c016802a8c930fe4747897b08be128c0e586d503920fcc094836d06724a2c2c784a5192a2ce46208cb10ab6334497186492c223354a4782bd2db134262528cb102522ce493e948b092a2ebc54e80b31b4a363c0a08d44992b12944de497b87f23a3c1b68339103a163c25284650d8a185c1f683f3075626f427b43ed83860fb4245481d8956129c25484a507f232544bd8d1b1a122074747c46308c2072436683f492f725ec716c4a9094e3474673840b15792d46b2b86132b5525ee24c83f9192a1abc25584a7034e1aa44bd846525fa06e4b2b849b1c5a323c5e38b511a1a343c6858cdf05920c242c48327a74e0c9a716c97b192a11842538e2c92f732541fc86bd098e06e423181ef2bce184c24c84a712f638b61b196d692f712ac25381ad034e1aa46478bc71566337c5a88d0d1a1e0b24184897b27ae0c9a64ac4a709525b4c7168c950932348264ac4a91c5a129cb698c950952129c24d8abd179e0c2474792cb0f2a495a747c4a7095206b44bd8ce69c5b5b541fc96d32ac612ac1b184a709362f1c64786af034e12646858d0f1c5a162474755638956129c24d9563098e126435e86bf08ce07241fa8c8f178e2acc6858d0f26e2337aab1c49b0956129c0d681a7037206ec0f7846700f21b3424c83f51a1e337c6478d0d16a22f1c55983090592558c4bd56d98b1239f263bc4a7035a1aa463b8ccf195e2eb454d830901665362b6bd6d719955b5625396d52daf32bc2058a9aadab129c66556d3894a129c5638cf1081634aa234c3ef07e21b340e48468ada3070c24556cd944622b420589d8a71f05fc9c7558fab1e0fba335c66b0cde13dab63cabf0816348ab62c0512d7e5b0ea65835aad831424b63567f8eb6548274bc4a7094a332240ec72319911f4e2c48eb8868310441a087d3103a3a5c25484a51d5e3aac31594a708e520761a085b32cfe104431584fd2d4a1fac40e854aacff10441a087d308823aba3e9c4fd0fa5540ea4e87cf2d49529ea8196be86830d0474bc4111d2e5a94a42c28f1bd93a5e3f387d92d7e1104748c28f1bcd3a3e18493aa9c5b12ac25383631a4f10cc66f43419a4e0d0420884fd1bee00fc7168f1a868310441a083cb048213f46d28e2d007e363a1a0c41109fa0d0411f828b1d2d318601d8c610f720d22693ceb92d8210423eac4ab094e025c2b483a88e4712ac25384a9094a346c1b18d088b1f1c8c20896c50b1e349a33dc09f008e03022c7c80f0faa16cc747858f008e13e43a887550ea61f6441386fb0a96151431584d11dc2137404f949b0182067c33d96bf1d213a3e25584a5077e1f5c20787d10f75349e39184112d8a5b34b6284110c561c8c3ea85b30b1e144c26d84ab095212941fc8e8f1a4e334469196731a21349e02384a92cfe0e5469395832cae1bc40dd81ed0c960304a538613013e5212693c4ab0952345cb398d26acff330c66b86f12cfd3a3eb6284110c561c8c3ea85b30a2612ac25483f91d1e32cc6758ce319f6560cb3e4e8f8822137439196c50b1e1f542d984e309c20efcb61823d05163a3ab61d2c1013e011ca4d96c309220302b61c4a9094a3344691837f2d855b36b6687d4ad9f1eb4a4e8ecaad9b16ccb66949d0f5a205c79856cd894e12946bb8ecb06fe33442468ccaad971fac40e47d58a2e5b2a2c7c58f0faa1f64b5f84411b411f5625484a50fce545c6d2458f8a2e13e4b6584ab094a16cc1e6840f0fa21f54412881f0b1a163c26885ef0a855b1639185132d921042b60c23f2d815b0e92e84628e471c8c20896b5851e373ab52c4a9094a545aa9bc56326d53a2e1b183908fa70f243e984ab094a0f242d9840e9c5b12a4252862b0f3f1e7c1a343418952129431583410f3f54dc23947238f3e14f420884dd09f2010428d96c71c5a1c8c1de828b051e363c1218e8f29363a42391d6a509f201041a487ab0eb615fc35781a703661aa42cb880f01ba0a2c391925f107e1e643418329191938b627c80412d8e0f2c1a487a10f5a))))) (q (q (q (ReplayFast.packedGroup 6 0xcd407785030b8e45b40bc915686af012c26e8441088e15741e395531ed23d947b88f6b066a03bc1ab85030b8e0d443b283871ec63db40bcc44d0a3e0f4a025c3cd078e012c0bc92692aa638b42208f689c5b05e42209171078e0f349349161077212348219173076f0e1c20f417981de012c1e683c7088e38b40bc8ee52aa60e1c1bd8f711ed63d947b68f630b8e0edc28f844d07aa3c7c2174ee59ece457c8b5916f1d8e0dfc1dc83b722da455c23c83d50a3e113478f8c9482f3111c0778037079a0f1c0bc915f22d63b948b741799c5a111c07783cd078e455402881790b8e45148b1917707720edc28f847907aa0d74a658c94a28b03bc2269145085e532ca4051559c5a0dec22380ef006e0f1c8aa915d22b23b961dc814108f232543f087310e2a53d2716c447079a3814223804b06a20d5c77283c7051e459c716915c9dcb03bc1e3828f02f301448b3917b07720edc226847907aa5b0c216404b866e0f341e384e30a32144c1a7834b02f200ac025828f22ce45bc8bf8ee507720edca74917508f20f548ae917b01de1134a7941798696144c28c84db078e11040bc93dd851e459a0bcc01b01d20ee41db847902f20f540968377051e45d48bd917f22ba147c22694f09e3f3c7c3ed4ee59dca459a9e4c3cd22d645b4821c141208549ae3988715021e02cc0395269a2be3b948b45177a2d60e1c8bb5145870e0dec8b2915b1dca0edc1dc805122e60f5423c80ef089a5b0c218504389f600dc40787592a021cbc38980b300ee001c0874f1f8f5e0d6278cc27d05160a3c8214ecd9d9a09ec14491449d9b41ec13b90549c4f032c0ed8317095658bca97879b29c6389a74ac1ef024e0b347664e4b8c2a5a02713c799106a1e6c3e587270dd20794b4185a1019613ec1ee80e30ac202ac2c8926b2d311cae08b872b2af137ae0ec80b327611dc62d1840b0ee24bba6d1c2fb26cd2e4e2c8926925e520ae0ee969327ba11fa12bc2bd279108061008dcd088e095a3b5c5912cfe20aa12ccb9d17522e4a100c2011e3208fc12c96d31c950966a5782579bd63c7a100c31f064237ac78f8201290e392a100c2011bd63c7c13b94d71d290806b6a8e270ac61414197825f1b460f3c01d809104ae060c71082010e2d095eb6a8e271b4609dc74a809100760f3c2b18505065e097c3b58201a4de380c77a825904ae1d3410086f48ed70c7c411876b1a895b5611a96d384ee3a526f5c28f1bd55b1e1289124a77f12c49df52c38db64b0ab62c4df0b31039e202964681c303840d280e6aa9f0c6c08b8736aa9355245b48b4707fa2d4aaa4d54f2a91536636f816529b1598e0659662ad1b12f49ee8480acf71aac171535188124d4262cc6db18b14d26206934925d52ace1808ab2ac231b9c9e6560b8c2a194aad5c5a32a531b9c95d840d2a51567e4d0899d0055235646a88d10055563e16282c31695558e59082b9186155562a7855509ed53e60fa8244a9831434280919ea7ef13c42718598a7db13bc2708598a7c3136c1bb53b589ca13742ad53a78c2a0aba9a3d3cb03414af60448158840b53e41024e419c0649bc3a895209b9b39046e64ea787c250a273dc507268e5482716c3e1076d36960f081e5149d35162b185909a53024437a4d11896212cc1be81ec906f4fb441b4d0d889a5202677c4072d2532562e38430991f145ca4745e1a28e17848a6417982f2040a3b4cc8f099613243b4822a991f07e4620875109a249bc1154c778a02203c9da94fa988353040fc4ab38bde197436c825105762accacf4b2783de055a559c77b0f12582a501c1dd281116de33f86ad0b6d192695d92bd2c5d10f606487448873184c23043418bf617d427b41ed8a5e0dc2016c02d088e0fe46208341005a179c35784ab094e06b40d386a909522c9c6808c8f0872343c0f684c72cae1af46868c8f0bce126c221928b178e4bf421e864888730d0401684ab094e1a6c66f843925ae280a0f6c1ed178e2acc18484690166337a593c48d1881280e5938a031d7131061a084ab094a2ad46208ce082fb05f464a4c3780865552593c3cd0792366240eccc10cfd11a69fb868086830d0459383f9082211a4252881c964f12a4252846919d211a425484a52d8d2c3e3488d0888d31234234464986120fb2234c4691c59128e10d839688d30d0425383f908225b5a21ec43d05920afc587443d964e0b0461b43ed8d024e94aeb43b1975e042459c436f958a34a42058cee868300b41fc8c7707620d042ec85d507da11a41b18e9706de11921a0c3b118ee00b425283f90682146428883ed087a4f8465843ed87f234441d88c77094a120c747836310390d061fc83b11a220fb463b84a3094a0d042198e8f06c626f21f6c33d06760ce4ac743418b520d04324866b09ee0eac1f981cf07da1b52688c3b118ee00b425384a507f2110c74783631991342628a8598876331dc25484a5076131de63b848d1c5931de1fc84c72bce06e40dd85bf091a126463b4d0382fe19cc1784cc190be1e7419441958586065265ec6132565280e1e58db092f7533c31b481d9962163e54e840b19a10fb6362845d07d910f601685150a3210e621c8ee7077a3ae221cc3bf07923a9a208c6bf0d7a59ea1a0c4e709d60db4324402d805a123440e402d868200b422443b1ad8e33a2016c3b1103a163c25484a507f2) (ReplayFast.packedGroup 6 0x457e49785a3112e456e0f3840d269511568ad849b11fd113e408844f08aa4a1c23f515b934226bc4979397112d3c6678c8ecca2b31584b2151578ab2585a8aac11706364e04a0d49eb86720cf425484ab11ae43dc4f5514fa29e28a43738a30a29f1b843718a24a2974dcc9e38818a293184cacd514586720cf487bc12908c512ee0b181dd0dc611ac25d88010ffa1ffc423878925964ae40c7827504fe48b2821c2d1279d3fc6203858926953db60f5943c9ed71a5c34786d49ed30c349974f6783ba4c8a7b2c03900823fc22b5c56b0ada1b526abc50d1aad04ce30f81329ec70a1c14091ee9e3f1854a354e3b89ba38ea77ac3c3235938e637895e696272c4c15c8e389dcb04b46fa4ed98d9a1afc32943af81a60eba71ec40d0e7538e615b8b2a96272c4c1618c3a9c5b0f241df91fe9c3f120c250443b8876128205cc0930171385e643846b190538268dc83c923850ebe1d783f29c0b1a6c6844e01825237d630984649b7b101c9a5476f8fe206ac23f472b83ce56222f0c40b28e915ee30f95848a733b647014487846203b633882f480970c04128941328ba501201bd67f1042012c1e780ed1ec200bc01b83cd2296453ca9087590e2614e48a88381043a121a29cc3cf0096453c0768037079a452c1e391490a7a0e4ca4f83e121ee14e415a8223265a02849954539aa421d449378ef51c061d6438992650a0e012c1e780ed1ec200bc71c8e3d224e083c8618521009e50747158249048e15142a38077022e3a7406c85b10c4e1cac3bf82e11019121e8a39127084f051c7264415809e5282076c037079e0f34025914b07060e348a7914722a2147c41e84fb0a8e18cc10d9126814b014419a87ad0dea109ca4040a18a76083c94b820c806f0f3c1e6804b229600dc261841e806f012c1e783c7229203b405080a300320f348a58dcd1c7e074c01b914707c2385c3b7837508be13941d984870daa130420a403780960f3c2f090c30af63d841e3914901da028c0508dcd1c7e074c088914f014a43dc01b8e39079a0d4c6de862b22a6110c8a6844d0a7136f6198804f005e158c27d927729f6051440b926f0f5a5a7477a94ff048e092468345e180960f3c8a780370af63d841e39149079a452c2ee9147041e449c3198c768af700dc02583cf229e0f1c8a483cd229603b405180a11b9a38fc0e985e1029e449c319857b09f6151c41ed67f10411dbe1f08e1e8bc35034076457b8a42147c86185dd228d14e61e7804b229a0cd4027802f012213ec71c8e3d228e1784a409581048e1edc3d680d90a721c2438a800d102e380ca7e8e4d02ce1caca7d40ed80960f3c1e6914b078e452407683b5091a105a076c3cf009603b48228443051e454a076c04b079e1dbc86183cd22960f1c8a483e1228e016c19883d5006e03b487b80910a42453401c95210ea21eb437a8c47084e0d82076c6f90af632e4076476f80960f3c1e39149079a452c2ee914703f600dc1088f612a421d643da851f066213ec1e7804b078e45241e6802f00a253fca4083d52cb6164c1da90f7090602443b7914d084e1c0a01bc3cf0096454401b821321851be62bb8487077117761f0968e806f012c1e783cd22960f1c8a4803707ca106201bc04b079e0f1c8a4803721ee148e2bd950f1972121c076c233046a0bc201bc3cf00960f348a59151208a00dc2919147107a0f5404883c7229203b402d852906621be43d7835c81db0f8c0768483043e03b407483d500b614a46e68e3f1ec2107c25a84c1229e17740a0843f06ba112c68fd6b90f6520f602583cf079a10648a5452380960f3c8a883cd2296373471f83c722920f84a8e801900ce0ed424481d30986148a3b2c0a107ca0ed22e3cd1f1c99148e1e783cd0096105c8a540f1890e597a025c04b0a4620f43b28dbd088e11048279055209a171c078483da0a23b1c79f45238eca012c27d8447088241548278357209903c6226805100720f341e395210ea21d643d687d9011e1c4c1af835b085e393403a852301e2051406b8d0686af113428f83310c56171c1ab800706be1ecc3d687af105a205c3a78df50be51d9602583cd078e1d9441e837b208d20f61e6804b20951d968249047209605e6a7483e106a2003c0088dbf06e9012e1e683c7009600440bc8765107a0d44289915b22da53a48b2483d907a45b41be9156907b0e1c1bd915a8ecb05e43b2883d07120dec7b1904322b120f63b2853d079a05e48ab837f27923d9a3b2c3c7079a012c008817906a214649ee8e0129d238121abc5c70a3e140c226862b085e1f6c3ec86fb107a54420bcc28f0882111c02583cd078e45bc8b38e5322f645d405280ef089a1d9487e8f711d8e554c8bf84f90a3e05e4a908eed0a8e1d442d885ad0c4e49bc3d687d91c060d64409842c82f3147c1e683c7102e49bc3d68ef5256a596c1ac404b888205e41ab804b22e2111c8ba9043050e45cc10e912e8097012c223828f22f5012e0bc804b09ba13941e3828f1c5a0d4400787651c120dd41f0844722cd1d960a080ef066a00dc3b24e2d828203bc19a803706f638243b2c051089a1d94269835f0f6e1cc438a800d021e02ac0394e09888e45723b2c14101de00dc028844d085e49ac3f043d387c20dd21abc3cd088e38220bcc04b09ba15741e6844708820d5c7b3916b22d245bc763948b06fe)) (q (ReplayFast.packedGroup 6 0x1df6148877d2b36180419c833d289645248a284630372232c0888891053e1e0c0e4833b0d9a0fdc0e086c50916238c50a89f30342245c0eb8165118a25123bed59b0c020ce419e944b2292451423188cb0222224414f877f0636072419d86cd07ee0704362848b09321df424d89131216248c253865b0db220342d0891a8f03126c483477dab360ce419e84630c02512c8a4914511960444448829f0f06070419d86c509160724366877d06720cec1fb8029003e009400b88d513ae273c0eb8165118a24d23bed59b0d7a0ce419e84630372131c1fc8601289645248a288cb0222224414f87810ee61df43c587830f961e443bf831b03921b340e086c506720cec1fb833d0916230c47b86d9251a249c4f793e71319249e25393050cb620342d189f691ef27f49828a209187254449b893f07364a52448c339067a45148a4944b118625cc238896b093612644b7889111ee25744bb9397124d0a4619b833d052245244d7896789e613843bdc337067a1de62ff8448852313cc27082910c46367498d473d86760cf499282e713124e3c50042e783b605940c7429185ce0ad427984e12636179c34f85ff0e7a0a444e582f708aa1de45008a2112ce50143bd87930fee557c50a849b1225272e173931b0bce1a7c27984e10bfe1cf414882b505ee11547ec90371422272ca025037aa361d9c42c885f0efe1e74a02955f140a126c4874fd992ee546c3b3896b10be126c3ce955f11ed272e3be877b107e1e4c3fb8767145a126c49181db06451d9e32d86df0d010a4615a82f7265211543bc84530522126c4db876711de11b451649b791be11b450a477986760cf49c7849506291d9e23c951b0cb60a44b30849b11c51cf698d84f309c21a7c2ff85e7056a0bdc014833b067a09b413782d1271e115489582918ece248c4778a2102120594148873d28351d9e3b3865b1226237c08487792abd1d9e36f96610d0222e442f879d2abd114e27984e109de13a446c8a011422196cb3042e789e600a427084ef09d2114c89789b704da0b9c50688d9121e3c7c508904303de229c502845527222822173c4f3005209bc17382d70672272c7ec903720721d9c7e982851f5940e619c833b211a0a148d25037a2060a1481b4569812615a41164fd9866e0ce48ca828520f9272e22689cb066e0cec19e82851f66420c84a87672071272e19b833b067a46bc7ec910723361d9e04983c50ad208b43b3955a936f272c897845309e6138427784e9141a236499489630636243c4db8a05091a07bcb2c89d31402055c1fc84a702ca044449d88a703b203240598744936f4c6c25a869f136d44be22984f309c213bc274819d0936125424f931b0bfe179c89589cb142223645028a012086258c22a82b72a3544ae27980292a81272e19c833d209a0a14894844d225d114e27984e12636179c34f85ff229a11b4229849b092a28548bb8a2c88a711b44e5914708a6413619c833d209a113482344538676050c0848fc708a644aa4e5d31b09e61a7c2f3802906760cf4137938f1396042448991771245272e19e833b09e600a4137938f26361a7c2f382f71396245c50a8a2d03ae563436d8a2493974c6c27984e10d3e17fc014826d0c2a179c378865323fa15644e551fd85ee1154a1f82c30ef14536279802906760cf48a6826d04de3c7c9c78a11140245de32d966108a9453619b914d224e0a14822514d85ee4534487849b092a28144e98a0103c6127c50891771f8e0a147d2517787960f3ca24514d82124104161845488a70f1448343558fe212a4226845306a9451e19b8339067a45342269146a2e7071c36a51718c2a0ab28b6c7b929dd40560b982ec9407067c0604423866e108c14489bb9aae4212211c4231406067c19b8d5723a5108e19b833b084626ec50184e109de127c2cc4a03866e0cf45018448a00b009400b80c09407108c01280170182280a704ce092339280e27084ef066e0cec4dd869b0b3126ee80a900523fa0f1c7fb49b786760cf43a3c4a1271e0c52211c423136e4c6c3a389dd0bce241c17b833b067a1a7c4f484a114064e3c32e89828e8f4c6c4db82f70bce241c4dd84f30052007c2708025066e005c24c848d13d217fc4eb84a70cb6059444f81d90e8e2354084962b21091d1e44f914913a61bc40f7944d208627844e7895d25fe032c18d81210e8d26de4db849b13b926de18989e9061a260c32e845505ee07a44db85e7281126de22a82f7136e0ad499349b789e600a419b833b22da0a1c139917b245e484c137955b05ae0b9c3d089b7224145b62798029066e0cec03d919d04de556c16b82e70f4249bc8d892f32211108e19b84232c56474a8b5c30508a9108e19b833b22d6108cb1591fca2d70cdc19e962b2415108e2798029065a0cdc19c833b067a0a0414490851c1e418c847850d2ab609bc13687a10f524e3ca2582a30f5a275c4e99029084614a4797839d0e9140161e19004a2d300cc283927aa00b0f3c80251658ac20f0c2c649b7a4de4bca4d7c69f089126ae282948c9343168c49a492f8d8a1aec32748ff8a525812326c64d112f1b14351445588aa45944d54455935e225c4978d37112e11544db849f134202cc47f516588aa12644db516383ce038a22ac455134216244d7445588aa26ba8afc1e7284a12f222ac45522be26aa8b0c5a32695) (ReplayFast.packedGroup 6 0xe6c3fe8f650fe2033223ec1d706760cf4245824f065a0cdc2388a1513e628940b2839b07fa16847b280cd2c621fe4178874305ee506a067c343019e1264acd86bd06720cf423181b9098e0fe4366833b03920fdc0e086c50916224418d86010936244c485891b12462224253839b0db6168432d80cb10221f2c9b940cf89320d0c061824f08fa566c35e8339067a118c0dc84c703820cec362848b0222224427480cf144228644559397127d13a619c959b0d9a0cec19e846303920fdc4fb89fd11464e5c49b40cf83ae0fe418d80ce88fb0ce4acd86cd06760cf423181c907ee0704362848b11220c6c3009145229223ac46f88d711ce1b842d08813118e0bc417b936d093223ba067c33706760e6c7b28165094e0cb406687f50ff21f2439b84d901962232066c165103211f435680f528ee341c3f080cd019e003226bc32d066e0cec47188eb11be235c4f586e303ba05941fd839b26d23d943fe87f10e0e11f406680cf01ea1bfca3b44318672566c366833b067a118c0e483f703821b142458891063618048a291490862238c45c88eb11be235c4f586e3093e0fec1cd88ef0cb651bc40885a5117910c619e914909e6138419b843108e2245c24f877888630ce4acd86cd06760cf423181c907ee0704362848b229228a448f8a1d13f21e2c1fd839b0ffa1f1426c894c87e30e6c9b9434388aa0fc44878431141a1b941a18a110612135c500848d07b6281226bc6e509ae0b14aaf44d78cb60c243cd87950e8220fc39e828f0d010d0e1f8890f093228141a189d288630fc448780c308aa10c45088499140a274c37583428863093c27984e109de13a4184843112c64ca446c8109287e4f5c39e44318dbe0c2419d833d04a20adc4c4955f271e1e6c3ca8a010e8220fc32d82e704fe1a02148c30928364f5ca1f40c38efa030c148890f07e3126c502849f142211541d3c30707b50a4606183f10522241c24f89e88523030c14884d707e2229c1d38430914f00a400f8025002e277423688d48863241c0f5849513ba275c98d81a10dba196c2f381730d02260ca07885287e30a4406184d706aa0fc445388b5119611b421888eb147207ac0d08173115e265a218c8a70522030c26b835507e213cc014843104da115418388ef03d6410a465c3a7145922d6237846b11c628b40f581a102e62644457c2fd08a9229e14880c309ae0d54431c49f07e3245c235891f074e115449181e90dda17e417c88fb0cd21a8c2bf891b07e223ca3f9c33906760cf43f944d78936126426b47f3a452113490d44d79246241c1aa83a7860e1152061c0c3074e188c24c8966874f030c1d3829109ae15968b583558fe623dc1e2835489af11ac4ee43a781861df426b8a050dc6274c502818306760cf41a18a1109424e3c4c48303251a19741d34343914e124c500816526a202cc204828910c5030e3be80c30686135e24c89d3142224ec4539397141110c6144904c868745ac061877d052200a400f8025002e1fcc47b8355078a126424689e513d2275c98d85e70686042446a81ef08aa410c4ae82b7206d0d0e19c833d20da113483940c38efa0cec19e80c306862814500938f09262624508865d251a1b7418183a78f12214c98d85e70d010d0e061829106720cf4457834311ee0e9c22682891f590e9e1448fb2868745ac1a143a3a3f611348f9434383ba0ce419e87f301260d5401d83c506861e843d392750fb220b41d396990746132c26b85650862476c1eb93770be647ac4f285f913d110c6226843101de41b21aac33706720cf41aa48af866e0ce419d833d142a4e3c249899113ba28b418187f311ee0f141aad1d1089a4732061c77d0522030c5148a0508aa22d451281db128a0c740b286e906520d5406488ae916b251418482fb145a26442fc86ed0cd227743518a250afe1ba44578451881637aa061c77d0522077422a80c3141a24ec1ed830905f628444c485f90dda19a44e986a3141215fc1f8c5a31b790f6e45382091411030e14883db08aa22d40618305111a08244a440c391960c1419c833b08a2030c9ad83f907e2228a47bc339067a3f942268fe688a31bac18b81dd02ca0ca41aac4a706720cf43cd8793036a0d5422891da91970774064878311960c141048a3491970cdc19e8480916b1bac0ee88b5129a2794059840927bd1e0e18b93e50f05230e0598d36901b0cdc19c8559071d1e0e3cd925687b711e40c1877d09420f6c50289dd08aa05940ed8a2507fa1e0c4a247f386720cec19e91d9089a47721edc337067a0f6c24089e487b711541fd839b03ba059437584bd0ffa1fc43f987c507b51fce19b833d141a12062fc844887b7120423e86ad089a0f6a3c1c39b063a4c142d280d10f8e341c3f9845108f91df619c833b067a512cacd84632292451430086c50d9a04440e081c909160fdc4658891053e1e0c3be88eb143a27e4406891f03ae0594462894c901b452419c833d08c6072419d959b0d9a0fdc4fc81c10d8a122c50e914511d618040888891053e1e0c3e5880503721af43c58a29098e0fe44f2930512991e2e0f1849f13ca28e41fd93ac8efb0a4419c833d289645248a284630372232c0e0877d08e21e2c0d088b88f1745142388339067a118c0e4833b2b361b341fb88d703821b1424588df0c020444448829f0f0607740b288c51179))) (q (q (ReplayFast.packedGroup 6 0x7dc27195a68ed307dc0f98768912300ec710488d83ee07cc0fa82ef05da1b14abd488b831e07d49888d37111315fc0548244910b08a42e64871abc20912431c1f703e615ec27a84e309e213ac98f917111c101e60948078907717e432848138dce16849a193d4901b14f4111425d83e6097216fc2df052e0a6496247f983ca10c23f9c0cb2cf11f86104935b080222823c5d61f1076547a3c0c1f703ea3c023bec1e52c5d1de632e839b26f9161e0fa824505ee161c45889f5135a246406581e50166038c65f87210d4e1b7c3e28a3307ba123c1cd8a168b0f07d412282f70622123c23e88a1116e221c44a85a10b124e0a23ec47d1212248447e8589003f079400f447d8166076423e85a10196598c96189b488fb27ec9b889a286230bdc2c3830f0ef20c4405981d908fa27ec4f694d913451de645088b711524db444345878b0e22844548887112a224c22a930326c9161e18880b303b211f44d189850dd2570223ec5a10196598c07189a727821c82188c909122223f42d080cb07360794676936485230bf4b35427f87fa102c450418f928e063c101892904fe23c4499877d12560be424e8941080e55d213fc18f1256251c18284990ef22502101c1f703ea0c3c990418f840624ac4a7831111e2076c2c3879b0f261d043c4818f127a05fc4948315251a1e0413f847c831f24ac0ed85870f2a20fc3cd87910e821e5c3bf877d061207cc0b2865b0ece4c34148818f08fe252c45d827f0842392c7008925280a24e23c0d32512551df649581f305860b1415b88bb1296392c4924311929e24ac2c1892905fa251c445849b04122502101c94704060c423bdc85f0f3a495a188c94f0bce24ac18383111282126c47881db0b0e1e5441f8767091a24f2188c92b129e0c1c2f381e9062223c42c189290cba161c3ca883f25fd1da616791708b0f24ac18381f703e62104a1f82b5056e22ec98f89248b0707dc0fa830d20290c46495894f2722222a101c69f040509761698559044508ae203935a8407080c4a3888b11e207dc0fa93211252058c49581db0ef61ba4b35879b0e8224ccaf080b31f9209ec0c54203928e24ac445877b0dd259ac3cd872703ee0c44494831310e224cc205869b29f202a49a680e1018a031c01987690b0e160ca8a81f703e607d493792650dea08ac85c90f504ba080a3b4c1f303ea435c3b491128ef724ac0fb81f505ee4c8417c89288ef30824445474383ee09f4820473dacf60a7a23ec1f71d9905fe0bf847c8d0f1b94b3c46858d0e1a94342454d802e17e4362854d16cd15960f484010b4210c2279d133226e18ac89844ef8a4214042a344e9807e4cca270c6df2a320c9226bc307178512ee11a82f4890307740ed81d9151d11f60fb81f50ce60bd222ac1db03b22252229c027002a567c4e8898113ce4ee44ad444f83ba1024059956488631ba4a96442388160ff45244017802e108a1f6c40d27610b4637582d0874f168c1d343db8ff64e6442443d98de256621d3c1fb04990e8e18b816529b50cf630a82b0867755dc03b433983c258ba196d27329f50b461ec95f481cf078c99d40cf85fe12ea061c307058a1fda014c1e725d90096af787fe803f16840734017802e007c05480251386226c69b8930804b0fb44df8017803e00a41968025002e0b440604029819e00a400f80c308da239c05488851a6e22f2061c0cf00520fb400f8025002e238c512846f018628a440683f90182277424f8495119628b441889b6866f0c24a6c40cf819e126c19c833d08c6566c36681c9066e0ce419d838f87ee106a19bc3a306720cdc1c7821f07210e8e8a2914908fa233a014c4550052033c1d184952636179c22943a3893e033e802801e8053007c05483ed140a1bac0148a0d058a0b4448783a32b7a033c50842d189e6138424f877a80530fb450284f300520e9c168826d07b60be418289890622243a168c2d11e3d0e9e50283a714210fb600f849b20090e8e18385ef058a1b9419d833d03b656f41f6815f02ca195c2458a0086ab07040ab432d8112455a067c16509262802066c2d32579007e066801f019e0cb427084ef0b321a841aa8863003e033406784e109de1664350856486871ba42de40c38b46251200fc32d019a030c014801f004a0cdc00b833d13ba11ac23689e511aa1204127932912ba0d0c25081eb04a23da44c1434386760cf49c7825113050cb6066849927da033c1968499019a4fb406789e9113e27844d086db091a275c32d83430952126c48381d902ca4f942274343819224d2067c33706720cf41a180cf07460f1c2188ff486870ce419e83430fe60f14808844d1ffd10c62268fee87470cdc19c833b067a0e8a067c3cf0786033a1a1c33706720cf4906844d23ed0cb618e8934819f0ce419d833d1ffa113480140cd868645248a280cd065a1e04014801f004a005c06788d4865b0cb4218447d937e11c44e34431a28a00a400f8025002e235444881d70672566c366833b067a118c0e483f703821b14245831b229227944eb89cf13d2129c0b286d90cb6278444f89a1019652ca196c499228a00a400f8025002e23548a480cf93ba11c44f240cd86720d0cacd86cd06760cf423181c907ee0704362848b11220c6c08891452292512c061832d066e033c8a7843109ae075c23e8a29143a27e4518840726d2) (ReplayFast.packedGroup 6 0x68c990887310de2226204935a90e725e40b188fc85db10243758cbf01660bb2437c86f02c6221a437c1f703ea068c99088928d6f1adc47e8863935a2674373935111291ade3b481f703e615ec98a86b710c60b346ef46b78ed207dc0f9857b262a08ac43182cd2a990bb60f4818f1232240c2d184072c8d0b9617682e5135224540c788ad14464bbc9698da285cb0bb40c781f505ca225447e89ad0192076437392ef081a1dd49688727105e038c444947485cb063c0fa81e905ca221c48c80c90b464bbc206877525a21c9c41780e31112589a172c18f05f6058c9af879325a21e2417286ad04960324458822b11390bb60fb81f503464c840c7898f1126264c9778775100a4baa14bc79b0645068e14b81a3146622dc4da818f0b461ba415a81e50656114c20589e6852f068c14b82ed03b607940f088871106160c16682d31126223c55988b285db0a5c36f81a3056a07dc0fa832b05da195c356865d05de264c449845308162602176c2970dbe068c15a832b0f26087410d818f063a13d427182ed059a0b4c18385ff0d6e222c43788731165222e0c781f303ea168c51785ef222a092486c486f8f261b7c0c7831d10de28bc439c6070bde3a7c405486f8f261b7c0c7831d08a600b440588b50c0e18344398a0a8d6f1e5441f87930dbe063c437896d12e2168c22985ef0cfe16cc8f842ed852e1b7c0d182b506561e4c10e821b031e0bb435b886f111a168c0c780c9056a0cac3cd831d08a6222c0168405059e06d445f895912be044408c8cbd12c12236472889b12d9222e0c780c90f261e6c18e81f703e6114c0168405081a202c0da860102220acc4b8895912be25a430288a712c121be0c781f703e622c444785a30af622343b488a51126569445946b7852e1b7c0d182b506560bb43cd821d04361adc445888310de1e4c3c4879b0e820a5c0d1821d04360c1c45188930b06506c443488b86561e4c0c7831d1116114c01688b51015222e0c780c906561e6c18e88e5022e06d446284a5095227d45118a07114e270235bc18f063a1adc2d188b111ca032408b81b485db1e4c3c482970346087410d818f03ee07d40af82ed1116168c4c988b110fe239417e889b114625b244dc1f703e615ec3b48a07145e11bcb00488b83ee07d40af82ed035a06ac3ca883f0f264b4414b86df0346087410d818f063a0934125880b0a4e226c445860d0c0a0c1c45582dd1ebe5074a6f889e9157254c3b48994913f1b7c01981f9060e219a445c79325a206ac0c7824b03ee07d40af82ed114a261c503888b08a5226e3c981f703ea057c176878903e615ec44f886f1126226c447489f83ee07cc2bd8793031e0c7436f81ad101607d40af82ed0f1221cc4b6899310fe226e17e88a290e71e4c96881ab031e092c0fb81f502be0bb42298405081a21cc445897f114e2612445c2fd05ba3d7c8a080db0b663f24120914290e707dc0f9857b03ea057c17689bd13e2263c4b4836305fa0b74303913b1ebe31dc8a044538f3220d43cd8727031e07d4b13888925c10a5e0d184e309e207d444a89ad052e22ac2cc8244852f225422a81df11fa23242c182cd05a625e44aa8ab31361068e0c7831d03ee07cc14b888b034622544d689a50192168c36d889b095245c44aa860d0242114c3bd92c508aa079c47e849b13511dee32b865b0cba56c2229c1f703ea057c176897902c605ac47e82e3892a269a0d1c88b060e0a5c0fb81f3249e226c2f391711172068c45d86df031e0c74447887312da258406481e52cd6168c3cd87930f2a06d4968883f023e4bbc42482e30ef6160c4a942e38f12168c32e82e3063208a433f85850b99068e0f981f7113645c492785e711160c1c36f8297003a008c0fa81a302be0ca41768795107e22ec4a9896d0cba19fc2c4845291170a5c0c7831d03ee07cc0fa89b5146622dc507889b01920794254917112ea0adc090962f0f2e1e6c3bf81b52b6e057c1768998852f07dc0f981f50af6222c45c829702be0bb445e897513320be444f48bd83ee07d40f9857b111622e414b815f05da068c0c786df060e0ca43c992d1113622ec447895312da4bbc16e816b224a259416184331c0222fa45dc1f7056e57da45cc1f711720c1c71b82731cb522e625384a512ea28ac50f82b7093605fc7838e5a852f222c0fb81f30af6063c18e81f5117228cc45b89750b461ba40f282b72c5e1e6c3c988b5052e202c17c865705de266245cc88b03ee07cc2bd818f063a0c1c45c81db24ae1e6c3ca883f249e226c2f386130ece0a5c44789650192508408881b4852f063c18e81f703e607d415b9125219243fc14b8247036922e6445830703ee493c44581f703e615ec0c7831d1172221c47a88af0192079415b879b036a449414b90c89173179c36f8583093622e43ca883f0dbe1a043b3865d092a262a45cd35f2cd622b2445c9b5112a26b444d8613117223f42c1849b12f226a4180865d111522e60fb81f30af6255418588b90252232415c95f6917307dc927844308c922d63c992d10f360c7406481e510920a6c0da48af8dbe59ac92b88868ef725d4457877b11e922be4a9876702fe2592455c6db031e02a4983899c910b0b8c44282e4914f104cb3948a3831e07dc0f981f504a243d4860914105c63d7c11481fd101e00ccb4e8750913f0adcb63489b89ea)) (q (ReplayFast.packedGroup 6 0x13644d145879346063c06485871266168c79487fd25a20934027878903ce1b9c4028585094a068c17b831d1c920cc43bd88110b86058c44245879346063c06485a303ce3fc42c38775049a4bbc2c085850dce12943b687cd0e520394071804f10ea16923b6c18f0192168c0f38ff10b0e1dd412692ef0b02161437384a526ae3314199805b0eda169469b476d831e172e06489328b4b1e3c0d182f7031e0c7401785391c42197438b88112d3a22122c3c1e7100a4eb223ec1e70dce4d62188c29101a2068c17b87e081a3063c14885a303460bdc18e80d1062203242c3847d13e221f44d48a2b09561ba4b36934d03ca59ac2c485810f361e4c39387cb25a21fec9ab8cc525de0934493802f009e024c29280bb0b4a06d223ec58706220a4406881a305ee126c23e89028b4b5a7438b458781a2068c2c383131211161e0c7831101920a4406885a303460bdc2d288fd0dd259b49a6966b0f361f2c9ab83c712050c4606882910346221c1888455862622da188c8950db6063c2d183110f3220d4b13858911390c460d182f703ee07cc192943f056a0adc441931f111d03460c782910b460c442c388a1115a224c24c88b70db60342159c46f0c0a0b1ca6940d182c6063c06884ab03460bdc0fb81f308aa2254194879b0f262314968831902220934300829b0566223a2c3c18f01920a442d181a305ee07cc2e586770b0e4d4c374966d269a59ac29e84fb016602bc3cd87930e4e4b443fd92ef049a01ac0278d450a42088c4118829104a1d2e93287130df6081c14985471c5e01da2c3c1a3047a08fc0c18027003a008c00a89a90b0e567a2e5c31103060c540d14525822e04642a5431183060a440d1817f0a4a080c18889e68a4b0a4436d817f05ae060c0c785a303460bdc18e845506221d2c45088a9112a12ac06881650cb64ea4194914b0b0a1e6c3c987910f964b44405933f27264edc29285ca8e970b5c013801d004600543b6959e8b97172c3a5476d831e032436d85a303460bdcb36934d2cd6160405580af0f361e4c3a087270f964b449c687fb25de093402793090eda1c0c1988cc510f1170e0d182f712f205fc10189a7136a059436e85c28ef305fc1018a1e8b87501c1478f6689b313649c993b71cee525c3e087bb0e2a1ebc726846d2569169618981a285230a4451181a305ee4d6c4d64291852227d424c8a33116224640ec818f0b4a12ac43f81a305ee0c7418a89ad02fe1b7c4578a1727121e6c3c987950cb602ac05787410f221f2c968883f10161a04341938d10ce4a549c98e770a4e170c8ac429183460c4c18688b113ea277c4c98a33135a0a443cd879109221de450b49478b4610c24a2c8f102a9019e0338e12928302cc96347f9858a1fe249fc8090f3a4a6249ec0d5005524ee0d7814c9273101cab94937857e575a49ac16503ba5a32499c40d03ce4be2498c513008e0df41a8461788c23b5c30b826c92573acc1ae49298db61624a0b492781ca038c028802f012601dca9880ba8a97515447f45498a9613242a4492580625342491c5332cdd247e162960928e1005e00b95f09237005caaa4341802e0d0248bc017186d19ae00b866a82fb005c0be4915802e4d1a489c0172795183e00b860e921f005c9ca490b802e5832117c017045d241e00b8d3c8b53005c2d448fb802e386247cc017280123de00b92e28ccb005c33248f3802e496a478c01724b123be00b925c8057005c01544f7802e13da342d3a50d091cf63cb87930efe1e2439e48eb9f460a3c7e248e7802e49fc2bc834091c7068c101831311f10a560fb81f3052a2552470c1c522e521de26f887691bf079419542918dbe0a4246cc3090ecd0d0e2d183428143010c501406980d2028246bc3c518c119260f48648919f046cb3b47358dca1cd2465c1e91b490ebe2d383ae82f30dec0bc48c7805a378245ec02d1d5122ee0168e6c917300b477c48a3805a3b7a44fc02d1dd5226e0168efa911b00b4777488b8a0253da434c6df10d121de27395b290e30aec4ab473585921cd20cac1e1032921be36f94dc90c7075c96646b78812561a229c31b275d0bb617c8ba885cb0af49c342df858e542212ec1e50e42497c968879910921a9c1954227811209720d1c1a3093e089a16ec4712d09089e0d18499044d08ae13b901c844f08ac47e822703ee07d40d1932105fe25e214ad31f119108ae11381f703ea068c990822b05f223e2115c305044f114c35b822712aa25b4115895a844f1adc0fb81f503464c84113897903ee07d40d19321132608ac4c0422783ee07cc11382512181089e172818f044e1adc446824705ba0b7c437935f0f3607dc0c781fd111a129418e81b5022e046c14a912510c615fc1208fc9043a086c01c91411ebe14044078d930ea20bb443b86f490c707d443842df83ee07d40d1932111fa21cc43142dd831e091c12484a5063a0b7444582de911b07a40ee88fc91171bac37389ac8d6f114c4b482e5031e07dc0fa81a32642263c11389150d6e058c43e818f063a26a445684811446368c064934d0f3600b43a08727036a062c06e8117023a046c018833a8d6f276405988ac88a71adc45686b7135224544ec81f703ea068c990898f05ca063c0f980b32bc23ef41248a231b46102c22946b78d6e21be0fb81f503464c84437898102c6240a437c1f703ea) (q (ReplayFast.packedGroup 6 0x25c444081a305ee08f44d882d52a3e50ac706879703fe07f43bf8229132a0fb60bf85831436059448e4229812a06a40c781f704a2059c114829f226e3f1c304850b00724b3a0b5c2270012063c03d80c9014a0f540d182f7063a07dc0f9857b0ed20fb45178a0b136212a40f2951f0f36133c0da816302d6247424a8a1a899f07cc0fb857b0ed2282c088811905560b3447443ed8526068c17b818f0ed222ac51789b102fe160c101951f2856286c48e8a370f3605949cb865b0f224f4a113c00903ee07cc15a822722e24c7c47482c31361089e11382b905862552113c00907da133c113899b056e2562267c8c9056e22fa1f6c971056e26c2068c40d01a2089c513439d905626a214ac6130c9d002600482b5058a0aec16382948013063c03d80c904fe02940d1839d0436087411f823d07da13c42d186e10012135427a923d099e505427544f58dc2063c2d181f703e607d42a0853f09ea189c8909017247e45ec876825b809e096a26acf9f0b4a3e72267d01901b616f2004c18f0b4603240d182f710ea38342dd80092032036c3fc400989aa133c00484f28b771a1c7cf85b31f3913ae370818f0b46032427586370a8214fc27a8f9f0b4b16cc0c780c90d0e3e5c4cd8413126626a227ac4f50b23013c27944f5831e0c740fb81f303ea42f486390f1049a388c2b1880f0ee61d44ab386b884b700bc048856304b653f41298255259d096e3b1875f0e06096c3a744f3901e00cc3a887590e961d4a275c1f703e607d4313912324823e748bf84eb21dd13c60d182f710fe26b4372966b0f2e211c27889c1034607dc0fa84f3140e11bc23588e51446513424c86bb09360c5497b82f489e726b40d182f7114e0d8c511839507f24d6a278c1f703e607d48908f9b247e45ec876863909d7141c2b1804f0b990fb60d1839d047a08fc10e83ec89c70cc449543ed8be217bc0fb81f504fa138c27583ed21f618ac87c44eb9f9a18ac7e544e3a2fa18ac8bc439d873a17c42f7827f028a068c0fb823f047a136613e91351f8e0fb601b95372a410e7613f814500f602941ea81a303ee07cc89b90d1047e08f48e58fe10ac654843a8875524de499493a88271c0653bc12891b711fe46ac1f091bd01b64e747bf821f239105160fb81f521e609f4887407b83ee07cc1ce8145116601ec447857b055a4c7c4528601110611bc16383ed09b101ee03d88a91162051445986e1031e168c0d182f70576181ca2d889303460bdc1018895116e17bc23fc65b09c101ee0a288b3073a05fc03d889287db068c189889510de22da03dc27f03ee07cc23f888307da0b1c447857b114a11bc03d447f84fe07dc0f98137263e223c15d8251226e42fc27985f1043e58f47ae4145873a09fc3b4888f028a05fc44983ed0ca2087c0ac43ed84a209fc0fb8883057244dc1478742828b0e7445483ed094e1da4447827f03460bdc0c7831d03ee07d449786510f02087c4498251282605ac3c6878f0efe056444182b9022e57547ae90f32262091c0a281b487db0e741f6821f08fe056426cc88704fe220c084874320d111fe3b4888f056e22521f6c39d04fe19421cec8b103460bdc15a88952a3e1e6c3ca8741107e0e74459876905a6223c44183ed112605fc18688a9110e11560b2941a87db220c08b87930f12068c17b825128261cf44548163092a221a1cec8950dd2063c2d181a305ee0e74166888f0c0e0fb445b830f1126516c24988a887db068c55985ef112605fc18688a911b2221a1cec623112a068c0fb81f311060b542bd88a50c0a11bc39a886f08aa221a13fc1a309c613d413f8d9c85231b9c2de427f8522068c13f82f7031e1a7c1ce88ad144628ac4ec85a30b1259b44d4439d83460bdc9ad8895135a079c0c78027003a008c00a85a32b3e3fc44da4311a25a09ec82f4291834608fc05286f1052251342ac84130622086c22383968523029400e802309e213ac14881ef05a6123422183b91c0205640ab8377043e072476c83f68523068c11f827f05220c462f381a305ee009c00e802309e2005434f849b091a111caf083b9062222744ef890311aa279c4ea81d902121b6cac6431183ee49441398285208a41241e28fa48523068c0c78027003a008c00a82b50d3e126c14889ad112a26d4acf939711f90a460d182f7031e35e4191879b13720c444a088b1052222da188c18f12322484148c5a30b12591213fc2910bf20a441fc80a5034607dc01184f103ea09fc378849b062a131c0bf81b703760ee469d82f48523068c27a84e31b3909feb66827f1162101c44e427f881a10244ef40d1913210344de40a584fe034405289f507fe277a13fc8b101a3029413f889d080a2732052c1a305ee0a440688311073a1f84052439d83ce1b9c3e29402814b0a441f68311134603440f3818f0b464d5c66284d92b524d2c0c785a5073a0e7c19980c925d624cc69b86c90ffa00bc02884fb0a3e1fc42c892a91046197cb4e80a508fd16960f386e725de4f343ba44d986220a441f689a326ae03440c786e70b4616943ba883925de51d42de84fb09b20f1c69b45a583ce5842188c3111129161e219846289b3525c93a926c87db0a4406881a305ee0fb43f0889487db0a4406886e7031e168c0d182f70192079c7f883110b0e16ec9a783ed289220e441787270f964b44072802f031e) (ReplayFast.packedGroup 6 0x3fc02c85c3047e14042e683231a8e369c0a095fd09d34b6c27843238a0217c41918d851e3a33340a08ecf09d202cca3645f1879e58aa2e6cd611b363ac475d81412a424a6c27845c389ea016414d84431aae111c6cd8ead1d62170c26d85152ab23aec75295211aa20fb22e1cd570b4a111c71f81b109ea03fc28086f701a200f434f80b70c4612bea858546853712bc25681b10d3e067c25040d183621a7c0e385a5027203446e141b18362173414d84471aae3a220d8c5c30c1a0a6c2f88447096606c4a1481d1007a0a247498e8d1d120fb42868e288c1b071c2f882171acd17c614d8447096606c4a1481c703a237bc6eb8de91ba2010428683470f421eb41f685e1842e36e20d8c1b11aba0a246a641b189ea06c474c85cd851204e20d8c4f501fe0a6c0d884470272249438a87ab109e0a2474445c39d320a246f7429b85363a841448dfe85370a2c14d44f5843a071a278c0332d3d0a6e1478dca83a310842218202838f13c40e38e85051e37220e3c4f10b4a38d40e686cf095e12cc2ed81c700b207ec158826d004213d434f81d109ba146428a83bb1cc639fc73483c32c55074636086cf0ca602da0e3c4f10b4a38d428881c7016e1a7c27a41c789e212bc25885a51c6a52fc7388dc9038e07440e681bf1cea1b3c259844728d6398c01f829b2852399ca2c87a10f5a0fb410c8e068537143425684af053613a40c184a08b4b09ec2d245bb949e292c2358a528b4b13c46e4821d0271164651f82b7148513c6278859082b708640ad44f189e201642888443056a073425881bf096613d40ab869f0b4a4cac10c82851bde37a46eb8d4d04e611340a38dc3016e156459a45a5850a36e2278c2b5039a1b3c0fd82b10b22110c1428273027237bc6f48dc30bb609b4223801b1ba213c428680411bae38a41f64591850a0a1c6ff45838582393227ac4f51b920a046e544f5850a0a2472e44f1896212cc275c52f06f1136622683ed299651da25dc4bb06290b8e66a82e3167d133e10b80fe88fb14042c843ed889a4ad21ced67f0f6d089e06d8836840712bc2588203297e089c6f44323896212bc72894bf1e150c663ad94e085c711b4663429b8282050c6ad427f809e249212dc1e908d6181448f4229ab1e322c1638b2081cf04640734227851e3c42101c2031bfe09f46e14203851e09ec72c41ff839a12b40df84b302820554aa441b1809e0144382416b80a205aa0d6cf9315ba0bf456f41a9858a17bc0cac58910d1063e36f817f816606520b5c44d028203bc23a87e70f5a1f64a6641458c2e04b423140d18a22191c05b40a5881a11f203dc1f703e60b3498f401d9fc209f47e3400980f60074068891903b205ac4b68227001209fc05283d503460bdc0fb89ad047e08f4191879b0f261e443c4818f028a05fc128928d226e142c26c417f932605fc1018a1714660cdc94a80b30f7d063e0fb821b043a53546fc8d7f0a9103460b5801d12da089c03d81a305ee26b418681e50646264c3c987892826125450b4027851e410200ec0d10346063c2d1807b05ee009c00e8023002a06a4acf840b035a0c4c4da883105c506b616b818f0192068c17b887311fa0764059873e835303440d1818f02d6089c03d82f72a3e1e4c3cc8789106a06a40d881ff12ea06b44ad41ff8346034403d822702d60bdca8f87930f1206a40d88799106a068c17b941305ae0c5424a818f143e06b44ea41b183460bdc18988f52826124c48841a9844e068c17b951f0f261e2403d82d702d6060c114831512b6068c17b941309262752068c1a300f6034418788e312f208a44c040d1831e168c0d4816b044e01ec064827f03460bdc18e81f703ea03444da897513320794374951f0b061de43cd87931242129c0b288b5036a202c08b865711da0bd4169967525e103460c7822700f6068c17b80d112f2547c3cc8835130206b636d85890bc103460d4816b044e01ec05283d503ee07d40bf8583036203440af82f50cae1b1c0d689a702ca23f20d6c1ad0db6063c2d181a305ee0c74a8f8793101618340ff8911045227520ffc6db031e168c0d182f702ca243412d883103fd096e1fc967d120107fe0c7942b0b4603240d182f7271259b4b3c802f0a7106c60d182f7031e25544b288f52a3e50ac114879b0f7e1e4494a40d1831e160c0bf86db0b4606a4113800900f6032413f81a305ee0c740d8877b134e23f425381d927fa45544d288c90c260b4c7009469084203441ce41b1831e168c0d182f72a3e06c435a88b48363068c17b951f0f2e1dfc0c785a31c1a07fc3c9879b28561b6c064829b0362129c016829f122221ec9c4966d26a659e42c2825a8537079436d818f0b46032418e81b51016045c090865b13fe2374488861305a64e44a348a12835305ac113800900f6068c17b818f063a28bc4b885a303520a6c4ca817f1436129c4d882030dd2547c51b8793116a519a14dc1a902d600244b88a2f044e01ec128818f0b46068c17b89b10dd2547c70687930e7a06c414d8319146e0c4c48e89e304531ba40d182f7031e102c05993888353063c0048a2f0b4605ac4b8822700f609fc05281a305ee06a40d6815f045226c4374951f0f2e1e4c3bf84cf14160fb44ca8251053e18049fa89c489ab1c5c71044cf831e0c740fb81f50c1a202cadb865705ea2652114c18f0b46)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x247e376891e930f0fcca724985977e2edc2008bbc930754bc5db4981977e33f41848c8892ff13b4b62497d948e2ab42378aa692f325e4144827720a125e68a0827b20ed25de0dc81a0827313ec09c40e788da039a409c40110250e8e0ed83a2922b068c48a491d8a0e351243bc4ed10ed18e62f1891c8b4f169c31c4975880a4d5a4b9c3890e0925c60438081001200aa101c1fb0405222e147888a92df075c8aa496d880a389a1d1c4a707450d5e27e8356845f07dc117496ba3723f6c1e091b0877b0a24145906884cf099c1e48ef484cf46d41de91ba82ef05dc133496983d64c643bd4967a04609ec86149659c2e322a46ac8d512f9258e65b8cb517562cc465788a783ae229a157c2af2b4223ca4b0cb1f02122e7a4afcd572331121625084850891243ead0890e92bb0b0c59e486790ce0adc621495b858a0aec61848cd938a576446647e19aae4672318c6310fc1256615b82c3160d255e8c891890792460a133c1a304ce0bca4aac0fd038d254e64585ef191905ee010817b1d8525464a8830505fe31724a8cba305f22e62491c9231765253e0ed8326929b078418383278dbe0c9a4a5ce0f20ea09ec89f4949984e2f6c6128ab317c924fe36c85ef0c6d099e118826705e10bb61769472926b23bc232492baade2c7a493c1e31641248e5ca8bb515662e2a012c6dd004a12f247ec8fd1661225644a81cc9243183cb2e491f8c1e22bc34481cc923b0bac13540a381460ed248cc6e50649244614790768407097c10140a78382029c479490d85e605dc36782ee92130f048f048bf872a570a096c12d117d03ee07d844892031434a1148fd88da32b247bc8f102ad23d68008b8e91db14641a848e999624d6c63948e78a5a1882472c1ad15dd238e59496251945237659f8b1f15c20cdc59b48db9c8a1874aef8b208c3b187463448d5850a0a1c85248c988be0732462c1bd0396054a45fc43708c5220e57e95e3184918ee370863a8d1b2dbc37186d91a6519b6288868d09e90bd617a866d110522de28884b30bfd22d636686bf0c9d22ce3368671123522c633682f4915f183c32548ad8da2072cb1482008ce719cca9948ab8c220832454c00d06f1229e084937e914b404c3169016914305047be489d8bbe073243ac87520cd051695b8144911f223c65248998ada19b427b4895a77e186c27b444f8356113a3bcc7791945224e30382bb0df9223e597846d1939208e4118ca8910f364403b47e198721f84651488583c6290a441c67109ed197e7ed862b1fb9187632f861c9103574c84d487f9f563ee41e18fae8c3b0b0461846198bae0dd22efc61d0c3213da2ddc5df0b7521f63038b0c90f74b5443d45778aee073243dc4091e8d21e6223865090eb09ec89a48738c7e19140e6486f839a0bd41cf8620806300c463c4867985e0aec63e47e185822ca209fc7e1028e04fa415c82b10ce47c431791ec90cf18b431991ee906f07ac0d0483197be0af4580482ba326463c315918c9053164c7fd4823987e0b0459747e19e86050c7c1413f827e41d23e7cf732c3a4632154c1fb04be0e7c154856b09ed1efe37686a28f77066c0cb81c68f1b464c14790568e0b145ca45426784ce13da0a8c70523d1053e0a8814f038d1e0648981c688d3059432d846882571cb4135812b0ed90eee33583ba8ef723c49514779857630e23bac0a7005515f6118857c826b03e409a477399260af4626476d867a0ac4296855a8ed34ef4a90474b888241823a1c5070a1642da39fc8ef08c502e601c80b88e7b1f3c23947318fd611ca38ac6d10d86193a0dfc341037d1c1614790708def0a3c8f746d5a46e0a3c84f46cf873e09b21ddc57707751b262b18b9286230c44360c28504e6412a35ac27b050a44c2337c6fb0a91197e15e82c91895195e1908127038d191e49f94a482b70b4c37881ef0c2a049c725815b0ca519067c380db23d118e61d5866f2da20fda313c3e1265505d60e1817524aa169c1fa4227806a0f2c11346178a124cd2306c2d302b11786309865280cf0e0c233400d801a019a2ebc00d1245173e00688e68b9b0034b45456b801a15aa2e1c00d1ed916960068f6a8a6b003446d44f5801a4eea267c00d2b7112ce00685d689630034b4844ad801a3b4a217c00d27a10e7e0068c5a81f7003407d429b801a4b62101c00d0a6907fe006864083a7003447b41d1801a49fa0e6c00d0da9071e00681d2837f183c32741b1801a019c1ba41398b664a9207fc47119350346294874c80e708741ca40598ea61bec776403198ea11b458f400d801a074402c803100e63444224407380b2375c1478edc80630a6c068800d037e06c40e880590d8212b425886cf0c9604e4a23828f08923b741bd81ff00e5003602c8203053606c4006803101fd034602c80d081ff016407f8d0d01a3362c1478d4c806300340d883ed0536071c018828f0bc101ce0688de2806301640e38d8b1c4a3434267400d8f661fac38087b70e2a1cc40d8844d066206fc14d8059095a12c425981cd1bfe362c07781410062043c028800d085e10b45ad8b4f00e64c2c1cf85cf08061b8c49a41cd851e142c6a6803318ca1eda0dfc1cd037e0a6c0aa44e98c5613ba191c03309d251620d8c1b11bdd0a6e10d81c681a3016406841b180b20a3c79140d1851e3bf202cc44709ea0a6c2d281b101a2) (ReplayFast.packedGroup 6 0xfa41c943678a0213ca0b9c67512c9029e24d89d6802f05cc0538017090a1bc424d8367142e0c7c12c448586ce005c4d243a598f633641848bb086db0d4c662436782e60a2c14483019aae422a0b9c21d014e0c0437881730c7e163c4d84301843a005c4bf941f02e7086c11f820f1aae05cc869804f1f01029e2c780a70602191450b4301814e0b3c11f8a1485db0c0417c888e84b309645ce82ec82e728ac6ab91d521a63e0429084f2814f005c10e8367014e086c11f8241041e05cc16a897f283e0ad41b683a502a10db619082930de625fca0f899911c6511c30f928b0af615ac2f2924502a213e4525830706d905ce00b897f283e0d9c0538239047e09042bf82cd090a20dc0f581c3038a05cc4f18f18890b0ad425092e502a2292cb19942f124617bc4344367814e107a0f8c9cb156a0ff47a340a7843628fc00b897f043a086c11c823f0482507c20d81a307260fa41f0836706c6165c16a83210092112405381f1092a52fc78c41f183e212122cbc1a300924bdc224883724221dd2069c0d31279005e10e823f034616542cb8921002d27665d082ff18ad005e34d8016917f355c901487785f22e5200bc499002d177e9268cb28b4b25445cd840d14b22a321b6c1f91aae1d448ea90d32ba23e02099cadb1639005e10e820f002e16542cb821b047e08e412082b5147e124c24f8a150d2e1a3c0d1857f0642177c786889d02662a642d293db117e402c4ec413395b6068c2d481332b460e9458e91e48267511cae1836d0265005e2ca821b047e068c00b821d093221dc26749b98b52106243bca25083d005e24c821b047e068c10e841f144a005c43b89b88ceb215c33a8aee9373355c4dc8a32964b31cc1828baa9373355c4dc4b1d97362544168934f0b462f8417f8b76961b4e145ff4aef99ea302c9c28bbc95bb242c0aa4aab9af2591252dc40d10ad292e5148cb68b4b1a3c2d285d70b5528fe10e83969473077cb284a378a5a169251acd571fc5163e6ab8dcc89c30bf427043a593b258cc1d2858e8eeb0d9c1f483e10ee928ce89c827d23ad28c62f1943a945f355c8e74a2d8b462fba515c50d0a16140490b4a299546102c66c49d393a60c1c17c8c70944f1af45134a25872e28941c94a278d8a1b3444a4a2586ca106a511c26d0246055221ec31d0879288605980e0943f3ea41e2906e943b287413595ad0b992876179890d038656b44f74485a422121401580d3038d286e8e990d3239a44e426c91d09433388405d80932221285e31f89b0942b112495b8f18939b1b1436686d1112905464e6815094270f141e792308ceb321cb268bbc8cd72fec1638af2891719ac24541818cea006400d8180942318bc3199018941f1b8ca0c86358dc618d2332c6650d4506c600681c70362034c01547798ef20adc1628c50941b177c9bc495b92b6322a505c37106e61394a73495989224b5a1f7c959163e0ae461740d587e60fbc06a8376940f31fc59f82bd1889207636f881c90db079c436495d940e0b144ae4a099eea0f0c7bb49b3abd2581c52d42c193662e2456f82c1174d281eaf68c7c940b07240534a01940a28045944a05858e0b0c6514a03990e58dc67b4a01858a2daa4ffc1d9149d17f66458c8708e22c82267c5f70bfa13da060c4cf018127f67bf828f1e8127ee7ef92d704cd27e6893827d2345099e13391a11a7e4662472d62b23390beeb159182835b06b44728b2f05f62c724d6d1b30c5646da22ec43308ba26b24fbc3c7235927d67bc814120bd27ce5a489f1948e10145a049ef92aa09b24f2cd572305173e7b189e483eb07d42e749ed8b661522256c4ad09ed18860e685d70c4127ae2ef82ac8af313fc28291c68aeb15d42bc81d08303060400647318f4e18ac39846678cce331232fc65f1fc127a69d689330ffa06ac3f8933e8e231c443f5847693cf168c9a749e5a54246324f1c95504dd24ae13692b71dc9238e49588e287df16a41f749e1ac5e0cacaca8d3093af275c63f830b173d277e13d913893bb47d479790dc93b332c41d28c7293af0c1c1828bb48ceb19d41bb49d58ce608d4681494f8612253a4e9cc5d060232922a5c44d0a95274689e827b20e1273e6368c8905fa33f24e6c28b2bfd272e2059602938f321c63582fd19f1100e546840519011006201840115a2101468a44018802103455d49c599062c842378c8a938704641d149c18f5a3cba484c9091fd526fe7d483c120dd26f66728cdd08de2d024dcc28b04ee454a48fc595123d135e26b8c8d06162e8226bc30509ad19d633a85d692ef2c942358b2c833b07044bb4199833a06640e349b78da21b0c3254997932e377a26dc4db2661100e56a8d33080634624aac0f912a926d6378960a90ff4944142887e934326841a04881a0ca09ec899487f90fe22041e383cf20fd12be28084ae936315ac4d149ad8ae60eca4d4cb4919d611bc67d49a79c0a1a6c71d49a38bf234222bbd5ad096515ce2b98576931b268c4c649a59c7634224d1d2d51556100c67144ef9a7213ba47ec8fd196126862bc857510e526765238b49081a2d1a4cdc3210c2a15aa4ccc4db1d91265e2dd840b2a99263e020898e932b1ab49d5499387c236fc9f9499187060e3a44ec3211139247e2cb891e931f00e401e8faa931b2aa4670840519e9262e36286bb0c952626a878d030465)) (q (ReplayFast.packedGroup 6 0x5c22380ce810f531416a40818102269c27c40818102111c3c2408189f2269c0ea8087010208442ac947d00123b6448f930109f214541208239133234244bf948f034205dc93c817d09361a5431f825906f2110c6ab8a1a82fb3b640be41a1940a0cf20bec515291e2664004844302fa12840d0819d132237d44c341d58ab23b641118393295626d429d932d28fa002448f84f9048208e4066839708360e4c1b183f90a2a523c2bf800908864914024817d0942060c3c6891503aa0a0c176828109e50bb651a8a190e3e1c743d587592ab6544c8ea428390de22644f289d305da215c141489985020a1450f906a90df26ec1448fe88f0b156432847738f0a1dca30dc383132504e61e6813881a7186c06946958de21782336c31f10dd04ae2ed812a85531a5433641f783ee0aa23c1c1db0f0520c62a884f689470874251478d913250ea3c2c2c9186519d64188bfa897f572c25f445fa98a19d20e3c45f038d1bdea5b8a908d1f050c0a38f4a8ceb4bdc1c98399115103f6136826b01fa4c3a320c06b0bcb07ec111456b859a599a27cc0cf077b108c1de878c80ff021403f802a89171af44e6445183ce564221dc0b325c1108e1428281050e41ea1f5c0b316ed05de136817704d50dbe4d691b0864f29f405982c082e7084ca18413392aa09a2069c36908c1033e067849b002e034c28b83510026033c11f81730de204cc2cc897f133609b478c4133802e145c0048595026505ce00b80d30a2e522c067823f093225fc0b981ef02aa049c5118f1882e7005c28b823f019e034c1a88013093225fc4cc85992bf6323c10e800f0472090416a820f064e0fe40b9857b1dae09bc1ba93f9276505ce4eb83f90012035478c826f25ca1bdc0b98962864f0b5400b8517047e033c069835100261264647800f04720c9c4bf89990b3257ec1bb81511e32106413783f703864eca1a6cb7115d60c24595417388763fb41e091e281a7090411c80d30012005c1f58c8f069a242c067821b10f5034e1f5897f002e145c2cc95fb019e08e411f80d30de2266c0b9826b1e31034e00b82d501a60c9e220928a81a708e416a82410012005c1f58c8f056a08fc067820f069a086c4cc821d0a2e16642b6897f0afe123424584f908460544193817701a626a448489bd087611442b5432782a20dbc2f2897d138a11446bc83270bde31ba2f2c151121226fc2f2828f08a117962b58c6f14a62534549456b8c56140486c8e2b1f0d0dbe1b7856b08a217945a6846f19fd1796484840b0c5634d22b5ca65152a295439a8ad6884725fc2cc800904b226cc26b927904c6034c211815089f31bdc00482591366135c93c826301a6108c144909e89170c8428b8675054e3c6221dc9bd0c562422211c40b07fe34645e583091921100e2018c8887e7108c4f843eb8932033a1cfc5a10b462be2067c0cf0bbe033c20f838f847e0542099c21d1241033e11f8241002e145c0678c8f026657ec1c781a107e607c40a8438f802e033c1a68133047208fc28b85990ada25fc6478a3308761284972825904de477a099c133002e033c647823f0482145c1c3837b083657ec4c5839f07ed05ce2b6831f24f205cc4864133819e005c647823f0482145cb1a95fb0ada0e7c1c783f303e204ca1cfc1c303425722099c0cf002e58d42b6897f0a2e57ec647823f048204cc0d0838f02a104ce37981331e3105ce19082a70ad504ce25081332b8e0a9c4704133887609b2067c21d0b2a002400b85170d2e22bc3478697002e087410d8595047208fc12080090a2e15fc15a8173072a0544a1781f11e320d8c1b285e509ee04cca6282cd25ee0e7c987883707d613e424586f7019e1e14228862b122111463208fec819f50bc23580cf1362103455340cf880e10240674133841e002415a82d5113a568c4cb86f7093e04ca0b9c68f0d2e005c10d8595047208fc12080090a2e15fc15a83f908360dec51694c5059a4bdc987883714b21b342cd83e328160d342498add03aa254437b817314fe298c3c289e119462e8c650959508a12786b2289e117aa25043cd4a7f90ae4d2c64c8ca694b3173478c4a2d88360fe41078009056a0b54516889d0b52568c24f8a5902661bde37b907494c72e04611964f17ed296656d954d1106168c55596488c7f104c31f83f2947f3cd41478f3a9467002421d80d303e10e3e1c7841e92a32e6c9a5895081a7034c2d483f2937b26f420583ff1a2d26f656983fd157126a64be89a9138a007c4de4a2d86f63b5a515c2d52516511a1c7c37b071d289601c8c6482bb49bc932815d222e109485d4a17854e0bac0e64a1581a60fd24e8c31f04d105f60be848a939f421c13d9150939706ec263488f81b64a7a441c8831396223c58049cb9106578c60d43eb87d616aa4e3c6890d2213d24d8d53f19e926364e8828904ee412a4a2c79d0ef924f6356934a924748f487694fd1f35177e2ef924b0816101c54e48e398d62acc67c40cf94c62b2456080cf1511223e235847115f51e1653a8ac714fe2afc5668a87159e198c37085a30f0921ee0f7815490d31bc44574675898215ac2cc463f8376595a117c049045d02f605e80bf0055169605e80bf03d625122cbcf49251652aa0f8c98d10f607c2099c13309f325445cd84070b4913ce4e789c72696215c51641a1838606ec0d04485872e) (ReplayFast.packedGroup 6 0x1bec3e883590a8611ac207499380a200cc4c981f910c231dc02c81df0ea21b8475e96aa938f051c4c9443d8a0216cc1e692711cf50f2e108902e840f59fc3e0416fa05e0f2c1fc816f138e3eec6ab908b06f605e42e4909d216e0ccc2b08fbb0a42013c01995130ea2499410387590e2614046208dfd00ea36ec08b843d046e5a7481f49c7a05e05bc01995130ea249d41e589c7216e160c2f8908a8b070dec0bc9507213905be290804f0066544c3a89265040e1d6438987ad00d6424c0b78c7700b20d7cab585831471271e8178501138e42c21e5d0a5205e013c50983cb1f75284e852902f0a42090485b8a0d9afe3c4a4fbc273008d27be1f08e7893b3087483449d7819e41a4211c23f0845271e01981f90eb21c4c20a80cf20d1240606d886091eb0144a5c948091930f1c84b475d8a1e56fc2ad8a3713310176a9a94a900ba017c3dd44d9a31a4494864918b09b24612330c75d29f90986330826127dd082e27b820b1419230628a89c682df3d4c4ff909280ff07ac004883702de01fc97b47e583d60b4c0ab876b83d600241868f69263202fc47845a583d600242d28f68838f071c0e647198072365238bc03909dd148e47a91bb13ee3f5a23ec6e9062e0afc3038c630ef911663248a5e884b276418282f9172d0896054822504890f9e5138460860706ec0e481568303141c6dd406980d23d22075c52108f9011e3b590c7008e45bc075917f03023dc402783031f9e0f2e06d92b08607011c8b780eb22fe1dac863852103023dc4120880f23021d4c37d8f128303060401e90548493018c1bf808a830303ac8bf876b218e148428088c1008e45bc075917f0b66460410d823f249d02e61e580db120101c6199803d012602e438b87190dea1c3403840eba0aa08741429136808f0c0c8c0804722a60104283939b0fc9011e124915d02f2459c3f2875124de03ac7e78047046e43f497982d7012e0c0c8c0856106f649f493a8e55083e10641ea83e7075211e424d8499098613043b080c111920602124c7e50ea21eb412440eb860646043f2875124ea1eb40758f710712541c8b3817922ba09263b590c7088245ec1f6917481d7116418191810fca1d4493a950722ce03ac29190fc81d7394c3f2875124ea116401c87590e3a0c0c8c085072a0e459c0bc915d20aa49943b590c7084a0cc4027803724de0fe47018e21253e34a4123824913de058c0ec80eb1a0d0c0e3f2875113ae1dac86389731ee2013c019823921fa09047e7845908320f5482a89ef22ba05e48b38333060634a24f7c76b1382431a22cce571ca60dec1c3915d22fe116402c49d7a2a6275c00b913693af1dac86389d722fe087c7b880410fca1d64389841522f5275e3f287530df61d643d4876b218e213c7b8821b226e2b0c8bd47e58fca3f3ca909181047e3c623f2c7e522fe499ca7091528fcb1404aa890548ed71dac1088f708ed727bc109917f1cae394c509845922ba083c0348f49226e02044eb918088b3203c3a887ad00661404198851f00a255ac63b89ff29fe520406c80d70dc21684302846f0232023c41c88112d06157c01b874d0cb21daa047c7e5036a023c22c4a13841e284a4f7c21322fe083c89b82111ee2203c3a986fb13dd284e7e7823d249d01662808059101d281628080592aa127fe28089f180a2264a4ebc06926560f544f880db13ae45ba4f8c21322fe203c3ac871322f6051c00049ef842645fc280969b22f5278638e92aa93af3d24313837b22ce454c8b689aa860703bc220917481770244931871b104e380c05d83031a89274e27d8545273e4a924e8c5630ac24472335c66b058a0b0c580466583461bb42a785550cc9273607191631139272e37b8c8693672c5473548978d7a225a256c6930d1612cc256447b8dca18da208c4a9094e339a170c5a1139905b64d98410829b0e6c4ba40f3900606bc9aa409585921b84302846f0b4603240ef831d023212a4588942b0f2e1e6c3c987330fc606d4405814d28be025423d80f305c201b4037816c8823104c1b1841113960fd24e6c0cb03be0ff41648b11137759143cd87270f96514c07149b388260d8c35f86cd221926c61c0951c935b0f542c991089353568415685db09ed08b62b1822c827b00ec09e49a7ac320d0a493c927190e07845a3492783d2249a4cdd26101c10f4e297838107a5264e01994b4932332cc54b8405195506360ec80b30319261e3ec842c92fb2b841848b1e92ab144c1a84951a1420a3c91c4533a7c20d4221fc5332c7503ee22480fb092a1eec477843e8d571aac31b476b8a0e1daa4a6c9d7262621da490c5d706ed21de490830510ed1a6634c86f28c774c7431d47bf8cd21efa488c955122124d6ae68bd4924331545cf4915856e0b14629491193de56b436744898912028a485ca13078e47fa484c54d0f7d238626f83509197215c63f48af9f3a0a3c7a7478d91961e3244ec8cb113a077c54748a983ae27fa44ec8cb0f1a2ca243ec60510f910f60ef843c913342cc1e78fb6910b40b41e78fa090df008421b8934828b3b5c0a2478d83ce2212367c9d10d9d18fe6bc8ade8b8f2c2c59144f38b8e53fa040c23f0101113e227935085db2aa42358aa682070c1c613402b8056110c081428383ca4d8406e41d595d22b9457641a1a0ee40cc7a18fa90a02223a040c08102fb))) (q (q (ReplayFast.packedGroup 6 0x1b2c0e284bb07790cce0e7815328fa073c03a858f039606f43688441093611941008157288d073e31f81ce846700cc27741cf839e08cc10d8d868467054c795880f0eb21c4c12f804f0182249410041cf839e054c1478df0839f086c119803304be013c29081cf02a60c8410089b70c56151c40f82d50e264a12119c28f1a91073e0a985011bb1054e10e858f02a63714223828f1d01054e10f81cb037a054c2c786c306421b44223864f1629060619980931c9d021e3b985c716ad01d62c781cb037a01d41c58155126a08746e2828f04f63a04a578e3280eb06042c786d3039e1b0c19086d100ea0dfc1fa8089043626fc32989b280eb097c0fd82231b6a097c190807509de188c043407580ea08f46f882891d3501d6040818100ea367c119825f1b5e0d9c6d4852114190d9e03a823300d608746cb88c5126901d6119825f009e00bc04085e5043a0d9c06d80750e1a1d4c40d95211e49206e12f804f25610d9e11981810bca087412f804f1de614841b345e584660604040825f009e268c2c786d3039e17941be83f5040207c477b8e6b0a0e271a2f2c23300d61792119c181046635b46cf81810b1e0e2c779820104be086c73586330e2d08ce2c7825f063e27041be837f1af6350c29080811b020f3427d85b30a8a274c40d8d53104e08cc6028d689383073c369818107ea26fe0f889a392b2060604081808c7f111c2c741818b1e0dec1c383890402097c31f8f251af606046f8463f9b6a097c2909513095e1d443ac87ad0e2618fc23792b51ac609fc6e9463f9b6a097c29084af0c5614046dd8d491b0e52bca1945838b06573c31f49598d8606f42634205818e08122f2c5e504bd24d61908b150ab20fba1dac6e92b5d0b6624883b481f7066c04f848329361d9427680fa812f0b6404b822c915b1484102471583b65322355d22724760f1c807460f937e41c2068c33101a109362d1824c8b2b1a94355450f8b2a068c45687150eba068c2ca850f043a183ca3547158e0a1b440e5849908821194a628201288e033c38a48ad8e0a268c2678935043a14bc4628499115924d64d188c08f871f0c1e183c712263fe448bcfb7051e111c80c49138f860f0c4869087051208f48ea490d921a111c0608447051208f48f8490d851e0a2c11e907692173b94945826c8f8742643e190070afe244c48547c38f86355c8ff47c3a132245c91187c31f22554c28c890c8f87245c91189350f86243249ac50706f648ac90c814113e1245e84c83bf1c5a244e223890d851e48ca455c50522c9105601a841490df004c4374175870605d2124c045049122a619f898e913b22743c6c4b50f1920c60ee88a888a307a422840d58b5203523efc40d13d104ae288812a8e870c7c4864739878e50d2388c6f10ca626d445546b983564d421eec31b0db2181c35c439b819605941cd818d0e721f143f883dd0d5a2062079c0f326710fee49a840707f62f2a2abc5571061172637086db19b5160e0eb81d903b6290a29bc0810a6e160c24c85de8b0731cc659849f175615fc5864537893e2c921bac46508c614dc1ba429181ca4afc14845538bf6154c32841818282060226ecb39148a103459d44cb89961ba436f8cfc8997322436d8c8c889b58ac8cc43d7851e485a1e5c4990bfd0c061e4962a82eb0f849f940c181820c020b7c03303f238ac3a8840513810306060821f1ea642c44eb874302de41a40a382131b7640ba0b7c21d018102d610e81588003000409b80c1043e3d4c0ac821713ae40bc3a18dba800305bc060821f1ea63adc7dd81750a260d4400780b500a2013c849902f0a5e0ddc10b855b089641a431190b1028e1c4400040b58182087c7a98eb71f7605d492280750e161c3c386926f0e361d4ca9090b72716132c1e5903f01224c2405a82ff14250f2e11d84f882eb036c20f90a482df42c44eb90b701823adc7dd95210ea21eb428983510022003c10f8f5302ea42740b780c1043e3d4c1e690a507a61104246909321560ed4028844d07aa0d6a0bac9d7216e030475b8fbb043e3d4c1e3816f9662051c4ec40c19bf605bc7a983cb1f7605d402e8dfb02de3d4c1e58fbb02ea0f5c20f84190182424c2e490b7093242c426e8543089a11048554543998632b42c48cc689bb110487b40c180120114031853304920fa409481ef0fbe244c06043d7a14a0f2c7dd81750b9242dc1eb909d077e42d42d98cb287af0f2c7dd817502de3d4c93e84dd25821254b51417587963eec85a816f1ea614046fd837f0712424c85290b10012020485b85b307ae427433d8175046e40fc2a1819b0536245c24d90b12126110409690ab089a2b042048d228a8714041eb909d0b664a94412854307aa25640f843d78b660f5c1df8c050a8620921e5c3cb214a05bc7a990b5084642dc1e685b3196642d41e590a502de3d4c21190b706fe4e8c84944238a2e0204a4543cb82de3d4c4b98389216e54843a887ad24ea160c849841907aa3cbc1e5416fa16a286c85b842302dd287e11f83bc82df05bc8344a1ba16a287c7dd816f20d201ac51390932162286c0ac86510c66051c2d98b3d06f64292513c4fb005e42c4319814724ed287e85a816f047a0ef20b7c20f02dd286e858806b216a41a40ac86510c66051c5b74a19813e002402196a300ba23c43dd4a13847e41ea2a1c51f0f5e) (ReplayFast.packedGroup 6 0x5272005c0010a0612ac254873d071a0e040058d5f1d4601441ad8a250f6d002e39e83810002140c25384a50fae0f3c46b800b0fda3b02005c03b00161e843d680010a06235c1e787d70e7a0e3425584a906b60d641d0800509a235ac09e8865030619dc41e84131c3d1cf60008503094e129439e8eb50fae0f3c46b8ee30fdb120c41e841319e11cf6000873d00761f7400586292d9e1e8239ec001095212943f68d5f07063a8c39e8eae8fdb000440784a9094a1d643f695171d5d21a61d08d82907b12ac25384a91a4e33723eec7d70002142446b80170956129c1c0883d1e4e1f74771483d8002142446b803b002e12ac25386291e363b843eec3cf07c2120c66f47d7800200ecb6080171e12002c3d087ad0fae3b141c08f050c523bfa3ebd49d07423c141c68d708fab0d6c0288d7c8e7b18ac39e949c8c5312a425286288e63122ca2146ffa53a5272314c7311de1005e000823f05160a3c00b416b8de20a52000c0011e6605acb56423b882e03c426085e482d705ac6ab8ebe82d708ec0b58ee887535ac407786fe82d7226c0bc8edb018218a46c484a508823c3c0b58f208477000479983a91d7e03042208f0f2d620a243ee8e9f0f7a08ec3ea46298fae36cc44d80011e6618a4774897307523afa314c83d00023ccc44d89731d7e3a9c4f78f2d1b66528c314483dad4e3b6c0008f33113625cc75f881fa93a1eb43d0947a8fab1f5471847d780025a821d4c50d11ad002e28294ea8003002c75f94a300010e8625584a92d5102861e187d680033c0c000400b800200cc28380a11b66545444d92671e5a12ac25384a90f5a49d43ec94ff1db605e477485610752002c21696ae8143000425584a901423b6c02895210ea21eb41ad40a1913612ac0bc80a11dd100066c480011b660e842f88ebe874300046d980390a0e226c7638f2d07423ba40bc8edb0f82084471147c18a3e12ac254805b03f235441b043a1800236cc103c4ab0143081ca77400181423afc44d838900020a24b5e40a186323ba404f80a11d3e0a2406043198956129c2b083c307420c643e0481b891a3212138c74f0b461ebc37d947f0a8e48949c940bf817e09c2042c0850ef50e2e0f2966880fb0024041807d07151eee872807680cf04a403392c888bf51341c0838308bd1e0612692d307691dcea7f80512afd1c56372897b0e291d76283936b03f11c3658a8027804e0304369c27b008d009e13e80268da304240d040fb94be2edc2028bbe80eb01d407d414f80ea053a0e3c075038d1b3603a8a188d9701d4460405d80ea0172361c0750eb912b603a84ac87cf01d41f346bf80ea2482348c07512211a3e03a89a0826701d4099467f80ea285a330c075123d194e03a87ba836301d40d8462180ea188222ec07508b918fe03a89e283eb01d40fa457580ea15d20ccc075033115ce03a85728aef01d42bb461980ea2252154c0750551183e03a88b68bcb01d430c45d780ea21ca006c0750019173603a85d68b8f01d42e6453580ea14d227ac07509e912ce03a84b2885f01d4217429b80ea0a6a0ffc07503fd074e03a81d283a301d40e841cd80ea07322cbc273050a41422cac2870181163e28381f9255a247212bc1e104ad14ce0f285a1019626ec3be452b8d1e57120f1c1e303ae2ef226fccf711c6312223bc2c92bad10f60ec81db1519109e15b8b08882b0b0cab1438b80ea07ac3c0436783de23e2199c8d5290e0c42190c3930882118218fcd2909a90bce0b28c8485630d0443442af8026098c157420387c2282a0f9c51503e6176cb0784f70d121a441014271801225a2119c0750d3614441198e0484bf17d448d4233810257ec4cc856d03a252c20d0c1a120ee084c0d090771aae41ac119926720e2005c83c85072042087c7a18033009e24c483682372066158c0fc886102df05bc3a891690f5a0ffc7974233834241dc7d4825f002e41e4a9087590e3a005c83c823320e24aac0028507120108ce6ab906b034241dc1c3875124ea005c83c823320da05e4a83906e8467355c83581a120ee1d6438987510f5a00e4220907520e6109c1f69057042e4082100c83d087906860d08f431aae41ac2239075018218ac1199021041e08020d0cd5720d60684aa985190182086c100c28720ad068600b907920e216cc6ab906b008a41d40d0806306fe09242998351026e112c28c80c10c561524b658476834341c400b907920da3cc428f8331002e41e46ab906b102e06848198c47088e1104b2980c08343005c83c93a3046e3ea2067d4811c9a11bca7d4017802e41dc1008f43101e1d643d482390482020413880cf20e2068430785df0932323a067d0771e86203c3a887ad08320f54a7f906d088e11040678597044509c6427906a8403005c83b850104823ea401c821b010208440fc905720421d4c37d870520d62b0c83a4017843e080483582411152143400b90571e8607e43ac87130426408420a907484bf087c7a14201888e0304143821d20ad073e2878c8e8397072c1858305187d072e5c48307172107162ca867e837b1484330415384b20bdc03a86c702a60bcc0e081b705de1afc366821d04260ac450e4153846214aa03ac153039e097c0fd8223039e054c03a858f03960c7c36181bd06421b443298441088e11941008157288e256424c95531bca137c1388333039e)) (q (ReplayFast.packedGroup 6 0x1e9c7a6835882eb03c409e800107ce110c0168de71dfe00d400b8d711e0a0e3422440f180020f9c1d481a70986110c260802d067e085c25583e1091203c400685cd0bca05d422f80810476379c77f8d711e1205041e78b4084770f9c0d383a907c203c426084c3091200342f28081005a085c11d8ded1e360f3cb59423b87ce069c1d483e101e213042618489001a1794040802d042e0eac6fb83cf091a08ea1d5c3e7034e0ea41f080f10982130c244800d0bca17340408175005a085cb5996b7079e360a09ec0010886085c016803b1baa3b2c1d58ec5027a3b421d5c02d1baa0f9c0d382170892104c1c680811aca3b54b5b83cf107a3b121d4c1a7091a085c016823b078a0f3c77381a70102126c284423b834e0f9c10b84ab094e337c24d84130a11069e0d3848f0476085a0d3c001034e140c22184a9094a33a42558ce106c6512c24995930872161c9ff89d509bd069e10b83a9016600b41e7848f07ce000425484a50012069c55f841f01020d8c2198df71daa0eac00b8f270a221cc21d4c48f094a298410b802d094a123c5de83cf09562f242548bd107ce00ec19780ad083e10cc0408363090637dc7848ed50752005c0288f27071a360a0d3c4ab094a069a247c48f0102125a247c48f092f125474b448f805a085c25384a5092a33c439183cf1bee3b5424f8723094a129c2548d1b0002179c35786a91a5e110c945843921ee19f400b8c4f1a5a21145b14433805a085c1e283cf01023b9a1f3c8c700020f9c221889e87cf085c01680012d621c043d388511172145434d955b078a523c451423b894e12946788bd301662b1a0d9c3e100c608ea016c0750892020475c821700ea11241f3802d036610cc25384a5092a127c69785891a5510ce25384a5092a33c20d9c21700ea11241f3802d0956129c0b6849d01023ae42488d0b19be1624687402d9b9e12ac253802d02da06cc2468cde836712ac25381b3178e2f2c0408eb90b12123c5e641b3800212ac0c480b31d0e2adc34f80810fa62aea016c4ab094a00b40d3cbc919c202cc55a402d8002179c01686af094e069c0d986a9094a0d8c7518497155233c45de81891d0e1a7c67c84330d02104494444978002129424b8bd501023ae42c48bd70d3e0a247434497800212940c480b31d0e2b3434f80810fa62b421f3c44907ce085c25484a5092e169c5e88ce901662afa2d3c4ab0952104c5e28cdd01662ac224bc44900ea0f9c25584a70952125c20984911a01125e25384a9094a346c24b8ce91a4a02043e98d228893112410b85030a13129c2468bad195e02cc54d45038892085c2528baf196202cc54e4449894e129424d849519910b6620982d888230e8401a87b32d763bfa1f3c07511790d3e10d88ba868b111444f4319a93a0e846be4217842e363a07ac5d301ea52ea10bc0751b3200fc00084431b425ac438087a719e636ac1198db10a0a0d1a09ec4ff26825ac203ac4470001005e37f9374801715b40e8400180160d1400b8441000100d625484a50282347c1d04001802e04f493380012d920004a4280012d4a1f9c3ec873c802f0004b5a834f027a000403a80171aee00d46f683e72d82185c77f87a109061eb496b83a107c23b2a103c035007e352a00bc075069e005c1038d6b1a96000401f86291afa04f425484a50c2e5b043d087a71ae21eb43f5848308e64b5c31783e11ab235941c082171a9d081e09e8001006a55a410387a12d821eb41d08dd51bb6531c6f340178002005c18c8035040e02846fb4319802e0c646c143e7802e3c6c6f68ee1007e02821d6d6a30d9a126c1f2841680eb005c03a8f1b027a0d3c0048043000237b401f96c101423bfc1d68ee080eb0f9c00b8df700ea0c646ed4075827a0d3c00480432d4601d422443e7800204f41a780090086005c25484a5007e185cb6086290f4e1fac23a813700ba0e347938f0501423b8c1d6c0752d450d3e005834580020a3c6c7420789521294ab481412a71028605087b90689002e005813d80020a3c463400b801604f410383cf069e123420f434f894e32ba103c2070882140a103c20700020d3c1478dda869f140c09e800b000212a425281790faa10442468417075a0d3c67484a9094a124c284434f882e169c21c90f7051e37b446683e7069e1cfa208c4a709521f5c2088d1d157a16240598d21093e2f3a3ebc1790fae129c0bc8e9721ee2d14526849b01662b9a3ebce831d8a0e046f38eff1c2a05040a18d71042a39ba3eac7b30e021cf6b5f8e908a1334942c48d228a075ad40004207840e04f21c0c4ab09522a0209ec017027a3c6a1b8c4ab09521294028835b0f661fac23a81411bed04f600b813d1b06005c0008287043639f209ec017027a3ae400b837108823c221b8c0172d6e37da09ec00b002e0004284803b1e3618a446b8f271dce0dc476a813d2d823c221b8c017000218a479384a9094a3bc43d087a70f5a1fac1d084731b0618bc110c2211cf904f625584a70a5e0f841b884331975002e00b800b027a3ae401d87dd1daa3c6c00b80010c523bc479387a1071a1eb4434413d802e00041bd83871daa3c9ca818f1a80170004005837b070e0e2409e8441095612a41c087b30a061f54768450389521294315949d08e6529c76243818952129438087eb2d7e11cc3158f04827b3b2c78a8d772d2a) (q (ReplayFast.packedGroup 6 0x12f41fc81a7120e59f211dcbbf021608ec2068a5e84772e8411d815515c6042c16182d0848722cc980423b821612d40aa8ae303c62efc5e0846d17722eac76b928b27e2595478f835308422eec5db81a71786196c2d093ad2bd61dbc3fe4155978203345d5414994be2efc3748bb701f61fca085cbbf17822ef45d086e904862b8c4828a5f17560c6415a82cf06722e343cb879b0f32045c3bf87cb106a042ca02829f053a2ee4293860902da2edc07d952f12ea3314b4187f30ac255f427d827082172ef424c8bc1177a0c641678b8d04aa090c5718bbf17420ad419c879b0f961e5c3f18733022e297c5d589051786135c0a485850b02042c1418257053201b40aa8cc508b62edc0b68bb882ab14a45af952f09c505261218ae3174207840aa410b97822ef418c8bbf09ae2f0c1678b8d04a22e5c127824315c62e8415a83390f3220d43cd87cb0f2e1ccc08b879314be2eac2ac81e1062e240c2c2858102160524035806f054608ec2098395072e0d941a582b08477297c11d8bbe85072f041218ae317420ce43cb877f022e2eac482946105422ee4305816d16be260a085c25504a62f045de824315c62e8419c87970efe045c482814102160a0ca3082a108e6182c3f4874e850724145bd86e9019250ac0fe831f05050c665e08bbf14be2eac2ac824315c62e840f083170de2240c1ec87850bc226d43088bb928822e3415e83390f2e1e4c3bf9405049e0d04adb8b970547121c0af806101922dea121c2a3038b5964066841882ab12349d48bba80f31b6c03c8847038a18dc42d86b32c4101e636d883310b216da033cba100f2019c5e0407997420b143728a5f03ca0cac3cd880500f22ef49758bbe80f30b1403c8f1700d6297c1218155176d01e603c815582da2eaa03cca5f056a07bc0948bb7048601ac0aa406794be2efc309807906a60c640f7965907f22dec15185a301922edc20c806707bd0c665de831910121e7452f86e92cd6109417b89050e4a2dea18cca5f25d62ef2033c0670f9a0ad44a242a38de251345d5424383ca032c12187f324861a1c353872117821f149e2807884870f5407d423b976e1ba4a97968312ea3314b3184fb292a4e84a7d4125836e0d52091c125024602f2110c99b0e55085e36286130d7d080e1fa81c908cd06c606587828263080c1e983e1001e006c09884170912130c0d8421582862282103c0332c2906d61428594834f0fec4c2417595da0b1456f413da4c24aea07fd62d12ee11b407f400180020f72078c00108f9023e000808e814300044b7408b8002553a03ac0010e89018e00081b480c30004383403f80021cda01ac001102900b60008810802f0004405400786ea0dca001c2cf0d9d00066ab800300023abc28c8003000e00b4765888d002e3aba001c035000601d401f82851ab100fe03a803f006a08746be403f8006018401f8cf30f561d6c27f9550806b03c40168063013e186c0018061006a050c1a7406381e2018c01680430006018401f813d1146028401a88b9026e0204045413d805a03c403080f5026e00d2078c00700ea35940018061006a050c10d8e6480eb000c03081410069018603a80f11abe000c10d806081e301d400080032d6e110c7554003800e00b40008003118e373c6ea8519002f0dec93e40038006110c0004003800e00b425384a9094a231c6f38dd501e203d409b801708ea000c4c387e681e3379c1038d4b01e237cc00b8147043a371a078cd4b040e379c00b80f1028e371a07ac38300c654d2078c001094e12a442787a124ca1f6421680f501d237045d28293054604f201dc5110a5e530a01ac4a9094a54e4a3d40178952129423a84a709521f9c3f587d90f4e00ec2154007802e03c4103800706321eb43d0834709fe3c546f980351af9005e00380171be6207c078401781e2005c003947b0f421eb41c082111c3503c60788eaf042e03c46e780f11d5e001c75a949d0f661fac0ba8e0b0a0200f43e04175895212946e784750286085473040078002069c00385d902ea22e410cc0810017002c34e8219034623ea005d3f71332002a10cc6cb0d1207420bac001000e176401681750432090c0d188fb001613942968999161e1a240e6400b91f61444a58800b09ed08660d38f1b0952129411d8d83043238741c087b30fd637dc23a8143044108ee0d383711e3505d60d3838d01023c6c1b88d82800f069c0038174834f087c07881a71d5e085e6af80351b9d069e28280070002081c1a387a10f5a0e842218d7082eb00b41208f0881e303c4000851924fa00b2078c001000e03c41c4834481e3000400384451bce3bfc01a8d70800f0004210800701e214644468ded2aa610446bb40f1800e03c47574061850a3982003c0f1005a12a425280070fb61ebc3f4838100ea22f46e78e0b006a357c23a949d0086018409b8eb5071a022a003c0f10956129c25496b101ea10b4215800701d2134c2e083610f6e1ecc38487eb005a000425484a508e6373c4638dc10a32499c6f995530c66352c6e38ba529da0a4c09ed4fd1b6d03c625584a7095203c4216842b000608ea078c4ab09521f6c38087af0f4e0d641ad84c91b1900ee2668346805b05d4078813d042e00b401d84ab094e12a40d3842d085608ee00384cd1c520d6a0d3c02d01e204f410b803b095612a43ed87010f5e) (ReplayFast.packedGroup 6 0x46e40198201101e3f6c3ac87a925d249f48ce42918582470c14890cd101e1d643d48655233a2a944d591a70bba46c2160c155047e0a248c642918a7a1902128c6030cb217a436c80171085085612091c2838f141c8d0417b8fc205540a080ed9aae3dd2069c5591369028e24c816d010212d4225817b06d60da422380a30c46126c2fd85f50c26595c004844309ee11944d8890b03821a5434780ed2c7e0c5412c894b034200f43cf89de8147110c051817b01a60e0c945839902ed028e069817b091a05b410a965f014640243b284c1038d08560bd80d30706111c040825105220bac16081410286282410a42eb850a1f82160c4b5089611d43f7875b02f6111c069803d01020dac0b689b12c7e07e2148c17b01a60e0c1cc829105a90ac65908b49148e598c5a0425182f6034c1c1839904a10a46221928a81a7002424c849b098e1af435d844308ca21bc94581c10522034c12c8ba505e1034e22384a301a50a4626386bd08864bf494582f705aa034e22184c70d7a4bf4945849b088e1264246816d0102034c4fd95470582021a0bdc44308c21b14223849b08720ac40948ed72b261264246816d052238ec1d982eb162a020416a92511a824abc0bd8259062a2792175c49b056204a406942c194fa0b04193966310464e5c07d42b18886118a151c1ef07310a4622184472b2610e499e839284a3126c069c0d3056a08a42ac869481a7110c069928b0932135c03385e7091a06fc128810902ee17ec2fa8df51216002427b81c1090d094626b8067062a1b420dfcb21169a11fc5a24177962a0b540aa401583d60e62008c011076e1bc41c38513043a0d4400a854f037e13b40bb83870a260d4400a89b882ef05dc00883b70de20e1c2898351043a522c0ac892f0962004c36783ef004d05de1c385130022153c1db849b02ee0d4400a92670bf207d40e888b3062a09120bcd35b15fa269c5b44011870e107c28994bd079608741c385130ab614c41a88011083e00541b3852d28ae4ed4009817913d61c320bcc3bd083e13041484177843a05dc1c38155001616520bbc38704a205e4289838704720d4400a82a311f6002cb1a842f13324ed42b6823f083e09f424d94690de218543a1817704b20a148924179870e002c158842f050a05e2158c38704a10a8e1c381d712fd001e1f4800685430f3448b429d99562cc40338caf18e62a5c6568cb70196270a14cc269146209b2148c1cd05d614d2113c289044d0a2e14389f685070224978427193e60fcc5aa83ff14a1095e720923a84ab079c148423b9f6242041e790a283ef05e40f1c28f02a9069e0aa8447051e05e60aa8179070e0e241bd91c91efe47148d58051124a1c2c3d68d0d03ed05e60aa81a72396078c7bf8441237e05e47f08289047a464a0bcd553252254843a887ad24ea08eca83817884770fb410890d083c747140358155028205640f141f7888246fa0f1cb31034e472c59d8589167e075e24c841e834f069c0aa87051efe056432891c502820a2459e823f1055069e0aa8441238a46fc0d38a1f2395069e07783351d8e3dfc0a092671fc200f4283821321a2013c781963d0ea21d6437a872f0156043a0bcd1b702f246aa0aacd5720b20554833823f034e111c060415584aa355c82c815503ae3e9a0aad06509f607dc82f8d5720b208ec7a0880f02aa1d44223927503c6030212ac1f720be355c82c9267070e111c7d382130e960304831901f0a164e2c3a887ad24ea287c833950720ba05e41f6905a83670e0c0d9400b801617dc4bf4251847e143a0aac1f720be0e1c1bd906520b6418c0aa8992844f0a2c06041f783ee3e9c113905903af111c0eb80c083ef07dc7a0825520ce0f34128906509f616cca908e7b0ea613446b7425183ee087c7a041f783ee042c83341f7844e41640fb906501b6084c80f804f2d2e1c3c38d8251191e08fc040850e84a3036c82e83c10e3209420fbc0db0402419c0fb8081153d07de035853d0446089c82c820120ce145c06d802f04ae0f041fe905d0ee615bca47905b047e32e424f8697010214eca55843f20ae07dc4a642578a020804833888f04a1089e180906704aa3d0411c824120623e9c048850d044d0956040821f20ca1c1482c84ff048222a46aa4251847240c211dd0652aa6146406080390712544c3a8927503c7541c82e906303c614f42f386510c5605e465a844107123d0482d862b09fa052c83041e3878e0f3c1e6905d20b2417c220817920c20d5c82d41d7847a069e2f383bc82ab18ac63b414b865a34320a4c1b513f9042e06d8507271621843ac800513c103ee33a94912925024e0eb82c70295019e04980671772042c5d080fb177a11ac22c8bbe81f7024c5d0810b0dca297c0f2832b0f2a20fc24c8bc309ae17bc24687671775024e5d082c50215019e5d5810b14be024c5de8ba100ce2b8c16484710c922efa049cba100ce35e408586e515c60b241958799106a1e6c3e58a5f02da2edc065844b120a2efc07d81490b425a0c9b9952f198a0e2c2b0853f0a820d4ca4080931dae1ec43d78b8d0f7a1d3ca2280f08217042c0aa82b5177e297c2068857174105565df810b02aa2b8c11d8b8d17420af419c879b100a069c95d8a5e834f2e840aa8ae3177e042c11d8b8d057a0ce43cd8805175612d40f186e71782240c2368bb90aa6))))) (q (q (q (ReplayFast.packedGroup 6 0x1ba418293670f3620140ae8499168e267407884be82bb057459840f181e22bda0aec5f902ba2c644688537061e24220aec49f0bf214dc468890909262d1459082f700ce12645a381dd169208249b387930f120574a098b0882bb057424f806682bb0be49af879b0e823c7c15a87910c2a2d24468965d0a9a124c29e81ff168a15942cd866303222064358961b021a5412078c5a316422d2c078829302ba1fe2078c5a301922c840f2831716961b9446988db16121df4a159679071603c43cd87930122159c01792d1109207f403b833b0e16046cb4e806282bb168c06486e50c6614fc3be967907161e4c01792d11092013c443941c829f05040aa413580120fe402c80450bbe07c41bf8089026a00b44ce942f05921bdc50141359bbe0d2c09a40f5a35218ac8d5409d8b6a579a02cc4470f0a21e40088ec712aa003c0ac80590932126cb2b8441088e123403381bb16a222d4a3c83f5132202e45908b4d148e1b545a28b4303622d0202cc8790022016432185df11a9016622388791d8e056432782950c2a23f414d80588137085c325409985da2ab204bc23f088e13e202dd6a3043e090402d8097255e027410d963f2366471c8cf910b1226538403387510eaa49bc413823d295a463a04bcec71219016e1978501255e027404c809b00b602240a781552aa21d449378d57232e4404979823d05ae21dc8c1405b84220cbc1a292af281a02041a480f5013a086c11e8583069e461c8828d570a02465c8d090cb232a148402d83550ea249bc3d6926502ba025c979835f11fe091c16d845286ab55440aa434f8a02019cb1582fb232e44048d0842505ae0c2c36443498436099c2264345a55e026c04e832f04360fe411e824104ce58ac17d91a1084a16cca3289808683078c8e5432f847a05ba193c0c92b564aec29e83270ff90cb606481e50dd259ac4d387930a7a0c9e96883a7044509362d187210e4e4b4441c824d0b7a07ec4064319aa8a0b0c1628b6e860307940ef8b2a85d7245417542f185e20b14aa542f197b20aec5fd42eb98760aec65342d981162022160c559072d0a6eab18415084d0a4657682c3174d09e630a855503a50946040841e842b07940cf41ed8c2a243a0e7c5f50b5207420cfc6df19821d9a0cdc1632821065ea5e933c82df086c22383bc826b3a3c4838437142904c6193861c823326f467d40d98cde209206bc1a1050a57da05cd5c50a5627d2047c12727fd0216a1b8cd680eb11442408ba280e31a8434d83bc805b01c403a8655233a00b48dc8059238202148e185b3011d02160408537047e31cc65b8307231900b632a919d00ea01c4016850d08260f5402083490f421eb493a80b9236235d48848239046e470ca838fda805b01d432a919d008201c40168f7b083202041c68383238615e48e091a7011e02141a4851f0b5a15843d588650e3e035c8848237046a3f6c8c6830b2929035e8ce804106921e8c37d87a10ac221941978e7301ae311a042c07100ea19548ce808f0a0a01041a487a5104e1e8c37d87a10f5a0cbc25a802d1ef639cc8d88085017210642c9838d070644248e091a70ac6351428f85ad0e9a035e1288546817300b47bd83d507c2469c79792a6811f141402083490f4a209c25a8cb3254a22ac88491b10b26104c042c505237201648e0955b0b661e8c3d287d1104e103c95289ac80eb01c40168f7b252201d48ce9553291646e424d808123860f341df8fdb0cf646c203ac071252201d48e182411fb60f148d88499291d01d619f802d1ef615fc1e18e092b3a46c404f96a305b20eb2038c009005a3dec94880712aa6107c20d919d0102470c03a959d0786010c8d883e5013e5a8c0cf81970336194c0428155231a0a6c47788f3026a09e48984075805a3dec03892912aa62392038d1b900b2177c8e08081238613ec2d98071233a3824aad87a30f4a1bec41392710b1901c60168f7b06fe469c02c8081238647048dc85b3140a055202cd293005b016401691c100e23adc02c8215233a01d48dc83c911c901d601691c100b201c494882412386467447283c300ea107c8d8855b28ae130404f86f90a5a0732038c0710fc101d602c802d23820f0c8d8809f201a1be40aa81d1250501c603891c300b208dc8848563005a47042838033070e0df410991b9234e438c0fc886102de4332038c24100b3023c040808f047e00b48e08fdb0426433402c91b900e202e40e7919c80b300b48e0808f04264334008919d29c21d443ac926f0f5a1c7402c91a7251e3cba02cc011233a08fc8c681a3047244247ed929100b2224403a8183236215a416b8424811f3f6c01691c12386023c008810b2371023eace88e480eb14bc2ad800907c20f4c21f841d03da00640b583bb03a101c67ed91b901b6013c8d8896b00e2055202cc52f233a3f6c1e28131236100b673982c123860a4417580590b6216b43f0837b234e01d47ed802f0a3e014419884fb101e55ac63b89ff0ea2035c06c87ad2902181408c808f109600b4916855f0b8901d614882eb0fc20dec8d3805106620b041fc91c31ce602a411b91090066203cab589ff0ac61d440ef87ad2d3a53fca4080cb023201d202cc7e105d60a441bd8059234d0bae16091c3237214f40358291072e08044078fdb0eaa209c60291b10cf6111c0cf85ce85230b048e192910522) (ReplayFast.packedGroup 6 0x20a4226400b8336087c09880d5032e0084011851101aa52f410993b5001602d410e812b09ea19a413783b2825702d400580d50552144410993b50046087458a89eb24a604aa005c21f0336002c098c4470721002e005849b0932066c05a821f01aa14442f3853d0ab614b40e58ae1163e2cf409881db0786510c3028b3482632b8459d8b37163e2cfc0ed81310b9225f4ac6413191ba2cdc58f8b3f0312067a005c19b043a087c22383910016177c098419b81aa02d410e85110a5e0df42ad823303360d8c0dc802d036e377c10e80d506fa08cc0dc81b7043e03b405a802d029e06fa0dcc0d50a2214bc0cd80b5043a008c1d7821309ee176c1d941b784ce027c7ef419b81aa0064275807f04660df410f8353016a087429e808701da04c40168155028209c2098d199237617c4b158fd7013e099a043c08706c229f4aa385a10196331442a87cd0f8a18c4394882f075616f436b86e92bce2cb42c1813101c503562ac821f0336072c05a81cf07de190c31e857309da00240db83f90a9e084c2ac821d0a2201fc3b680d50372518c54c41d184e6413a0e7c00904bd072e10e83ca836f066c10f85f90012156410e85110172106420f81cf093622cc18a8259027d066e0cd84b50ab202d426e819b0012072c0db81f50426156410e81d102560c420e8c1e7016a144429e81d083eb156405a8a4483a73e5487492350b0a58f20e8c8b3039e0e7a0e5c0b50ab22cea0dbc559033612d420f419b816a15640cd8b390a9e084c2ac8233016a087428881cb1c72595c00481b703721a7c3b6823d046a0c5445982f525f6074495b8447121616a48fc848d1ff60a720e5c49b0396156420c41cb80120874288869f039e090c18a419b879e08740fa824b042615641ee857507b2066cb2b81b72766521c924419b87ba144431e85590a9e0f6c27681d30936084c1ec83d303ea092c05a853d0336079415b81cb134e2bc20e9c1a31372074a0cdc55904260f741ec80b5160a190c31e857307b60f4c0fa824b046614f4597849b0db62b7ca2783df0f1e20e41d185bd0336166c16d8b1687bf126c56f8941003d0f760d1825e87b707d410e854f042618f405a851107b626a42c843db83ea084c2ac80b50b220f662ba821d0a221db48b881c1276604aa1e9c1f50a9e084c2ac80b50c7a08742888b130eda45c44d481c1025615d49d9424b8426156405a821d0a220fe4b2b81b90eda0fba0fac559016a07d459d8a450816007a0fac21d0a9e08cc31e80b507a62cac5288aff019251ac5b886df0716092c054859b03ea0912125c0c911be0e2c125879287a7156405a853d163e291457a81e5128d0f3e2ac80b5167109562d180c9081a09521cfc39f2a750f2e076814f005902d610f80b48793181c1e143c58dc618dc98e84bc852f250414b43c388f6533ca6443c18c0a1c521ddca5515a211c456b43b796a60eac5b543b393d62c521d5c5a107550eb67a2827b1ec10eae37085bc81db111c07643a980721da20e3c50d038d0e9e27e85ed16bd0e8e35286ad0b790e8627890ee80e7086c03942d197da0b44601439b86161b421bec51306fa59921c6c6ed0cca193204ac73501290e06202924286eb16bc33c8034810b0214550437381021b0a1b8c0811fbd0dae031878e849b093497043698f360cb439393fa84974b44112824a86cb31f41848bb286c329f4aa38405010d0d7e290851f21cd0d6e10d91cb050a0302143c5072c8104fe09f87ce82e71974270407f843a05ca038c0710d45011e185807e804f009c143804682e3495caae9294824721249f5824a80ff1b7435c94268097012c24d808918f1012e9bd804b0ed6170a025c49b009607ac2b58c3919463174559849f1949012e169804b03d6002409181568097127c24d835b06be126c03f835b194a125464f82f702e20ad424d8ab30096504c6518c970f1e38043c884212b2d0d7e1668c3886b701fc17b849b03d6127c24a8ca5193e321c0ab812718720d6c3f28c5d28261e244298c5919410d6e61c8ca519462acc0b8c30d18b901fe24d883702e201fc63c4359aabe0c249ec43578836595420f434fa3aa434c0758f8085d700b4a16877905e256ac175434989da239c2b9434585a61e12176c2a9032d066e17f819a85b719c42be42c986161152105c3fd0a65081e1ff839a80f701ec10540418082081a157c021055d0ac60f08476853715dc27b4275866223d2123c1e70fbd082e166820a84830a2c4fc42178a2212b20ffd5b519a1011e060804704ea009a0fec1b9039218fa00ec28b003906c64ca9646830305949a8411f84e650e2078c5a307b5007e0c080f1169a2c8408f82fd16322bdc17b801f124e2d1c5a488d32d261c945234181803e267208fcb21003e2d1c5a48209148d007e00f82b51662047c2ac89b50535047e114801f803e03c45a6849b00ce2c8492b879b0f221d041848b312d0e291c1ea816d16864e340d8848d168a0cdc0b2936f023e02bc0638180823f495c3cd8791066e05949b783a3015e047c0c041b18936019c0788b4d16420c24b4393a90361007e0788b4d0936019c59092570f361f2c18481bf148e188c5a486db168209c415887f3003e54bc66280af0b0a49da0dfcb4b0936019c0788b4d16420c2424685ef037d06c62468b4482bb126c03340f1948e127c0338b491642)) (q (ReplayFast.packedGroup 6 0xcf45d24117822e182400b85d1053d072e52e840d176102e60d081cf088e47b405c918f034247540e58f8502820c8c10790d4839702e40e541cf851e47c20e5c21b231d069663e81a519a5020e04181ef11ed071e972943b0941070e28c8ddc8383355c7d881c1051e403a0e0c4471fe501c63778070837f07940648369065106de0358158834b0d949ad41a383b207945cf419b8936177a06bc0d70502021a0cbc50b050d05ee1698159043e21e208ac113022a1c0a0bcc93d004905de27385312a7905d618a8259034105ce579810916ed057e18787be82a70c1c9ad413187de2792095d6190b7103fe00f810900cd03b64da8615001651a206ac589036102de289855a816b02d48cc8285210102d605b9209041e002c90290db01d602d205bc28f210102d610d8f888057280418c802b0cd6230cab640878512055201dc28504e6414a015c175058e0a42005c08700560354005803b070e087404080b5042650c458a81c7043e03b40a2813102ee05046ab8dbb12cd00ae09880d5016a00acaa680ff02be160c00583f90a7a02dc16184310b46220a05bd54d01fe0fe40ea8305025500ae28880d50426087424c802b0bfe38ec26d85d5135100ae00584c108861264043841302be035428880b7005602d400580d50076084c10e8b150c1e054c26c415f893604c40438081005602d4005821f01aa0fe410e853d1bbe03fcaa686e90b76220c3b882250dd203241264131843a00b401580fb850202e614281a0810f03542889457276a00ac0d18217032d00ae04380d5043a084c05c9431016a03ec0169547005618c400583f90a7a236c17b96230d3e12dc2c4882281f7087406a8213017250c401580b50bce14f444e80fb11b604c42fe8cf707923122098c0b501aa002c01580fb05ee0fe49ad85fc81f700ac05a889d043a035410980b9286203ec58a802b01aa02d410e8213017250c4005821f07f2179c29e80ed02aa05045948b2d160a181c1e240fb801600ac10e80d5042602e4a188387016a087c1fc853d01f6551c44e82f702f605e207dc00b005602d444e821d01aa084c05c943105ee0fe42f3853d0dd24d944d387970f32211c41a85b90b7a162435980fb0c6e1a7c61640b980560bdc00583f901aa02d429e80b901fe553444e812b934e220a05cc0d50172002c01582f7016a0fe444e812b2c462802095c02b016a035450080d50a22377400583f9042608742f3853d0256329c90085a317f504ae50786010c0a181c1568c34817300ac17b800b07f2035405a821d0a7a00b407f954d2a3e1e6441a83431105021e06a82ec8057111c00480d50056176434f933c8057035400589af1c7613040cb800b0a22104c2a8829a80470024267400b843e02d410e8023005a03b4005814f003d002e004821f0a22002c34580d50d2613d4011821d088e0e440168233016a179c29e826706e210fc0e686010932124c4af889d25ae50bc0db83c301fd008e22380b50016127c288868b01aa1a4c27a821f043a0e441a98023045200acab683190816126450080ff0172082418281d4805702d406a82292ada0c6420588be8047002410f80d5042602d410e853d286206dc043400b843e00240af80d50016144401580231bba17fc11a8315086a0704458402b843a03b4016814f004608d400580d50a22377405a85e700562dbc5768b73165a0ed43ca883f11b22d943398173163500ae011821d005a002c06a85111bba0bdc10980b50bce14f401586e1025618dc426879d12322cbc03c8589138904ae30082ad10f900ae5758b5d07822caa005c0d5032e087c2238023047a00241c88081004603542888ddd001600ac02480090936008c00580d5016a08740cc849511de23cc09588db1ff60ee43798348825700b47ef8dde8057070c0e48065009200aa011c447043e084c06a80b5043a144401181a3026205ea011c12b0936111c05a819b00462db45278233016a007c20585891aae481a011c1a3088e008c0db819b042608cc095849b01aa02d40d285bb14aa074c0dcc407003d06960d18447036e04ac06a80b50a7a06945b9819f003d06de06a8511036e0e449da94570916080a0dbc52f06c6156a0d2c5e72ce211ac24d8b611ae6067e2c493488337111c011812b0936035405a85e70a7a2dbc5b48b7114a2066caa68b5d0c0a18d4425880510d9066e05a8e8b1675008e095849b088e008c05480d5016a087429e821f0466066caa4819f07220d4c0d28b6916aa294434680cb22bd06960d28b53149e199c1db41a5836e29242d08855034a54ea0dbc81316b206b48dd828123cd06b62c4801e833f02d429e8b3b16662ce44098a44833704ac10f849b043a07c405c412b8256068c0afc0d5016a08742888213026302dc71d83b282570354223812b043e0e440cb412b843a0354288852f0ab60e140768081005a111c01180a9016a04ac4ab8267046e05544af8141035a0d3497293450816160c0af8a4314760d6452a412b804608dc06a8447043a0bec21292f52679008e22382330046087c05a821d003e0f2c05a80d50451008e12280231ff61234a8740238046068c06a80b5043a144429e812b0ab602041098245016e38ec4f58989162a0bac2918dde8257035426d402381aa136c10f80d5016a0874288853d0ab602041c8836300fe09141a981f1010e) (q (ReplayFast.packedGroup 6 0x19c378944d003e2fbc54680c901a630c4017c4d701421234179400198e60004039928b08423b5c1a9816d1902059c0338a8d091a12646428c8d2c261fd43e48cc519110006039849b191201cc000812308050006000849900e50006033800102f6019c642816500e61bc45468bef019230c426b80a1003e0b4c7008443052900060398c8b103630c430384cb191a2fbc2d1831b00e6196c000803524be00bc09e8c72805f2a34065831b133e10f40b2838101c600fc045802f0156047408d417b891a01ca0b3c49b00e504f60b68c80824705b463940bb820e062a039cbef139632245468c8703ce267c18e80c90176007c091813d0e5201cc072813b007d04f66438a8d191220249754073990e02ec00f8a8d133e32244e5812318e6592c2fe86130b46032437381e70eee1ca49778849139a0394048804f005e1564b2e8c8d00e61ff44178f2928ea14e40b3952680e7321c05d801f151a267c64489cb024631ccb2580730f8a331464083630431048e2d180c9063a079cab8802913ce56ac03a87fd101201b403792d125de21242b18091027a5a7409184d4827b022c03094fd022a1d8a091c0c9024502ee09b8c890b462a340648c870dce272c0f3899f027a12f48af952b0176456a09ecc89151a172c643407386a605ec123813d083601ca123ca8d133e321c64489cb02f604dc123835304a2095429e8c7301120054126425186a601ac0ac801518e60874126c28712c9091e06481e72ae200a44f395ab00ea1ff402884fb0a3e4b443c4807725dd05ee1a98c890b462a34064831d190e272c0f3899f003e05ec10c95710052279c03a87fd00da01bc96892ef109214e418f852502ce018210ccc89151a321c2fe964b0c2610e46399443084232142ac965d191a091c035832082f7007c1a98a8d0192321c64486e71396079c4cf817b0bfa592c3098ed7288630c4642936902ca0b620bdc5a301920c740f395710052279c03a87fd00de02ac96892ef1092158c29280610247058c0b08122827b0f5454680c9190e322409b813d005256ac03a802f09e504f60398137139632246438a8d02f6188c2d180c90dce24cc8af952b027a456a0bdc13700ce2a34064831d190e322437389cb03ce267c4b2812906ae161c6188c8526d20594499915f0ffa018401780510156046e08d833a80e732245f789cb190e2a3410c817b18e63204126835300e64af2126c5a301921b9c0f38e48843332245f785a3151a032409b81e7133e55c401489e72b5601d405dc7fd09f64b443c492ef1092148402780778ac60244017807706761c2c387926f0e9a02ec130822c82f70864639817b04e225920bdc17b058108660448c72842717e43c241f3aa5255c4359863a839307242fc817d112e19945b341c98bf2003c1c641c7a15e163c81d418d8586215a09ec4fb1b59034e16780d2800f0724003413183ca0632080c35b1f3d03e6105896c80cb101c62f400780ca001a053c49b0cf5025e2a7826e810727443ae4075881a04f48b14071890211440418074801f05f40078a1e80333fdc907871721b9003e34d89a5038e126c28a85990ada01c42b8823f05de09640be897f04321a54040948f133257ec04b800f0522526438280a707de071418183f6801f0834007801906a2099c098409782fa071c4bf89a5043226d2038c1c7049a025c1368ba50bc605f44bf823f00e1025e04b8213038e025c00d824d02fa1c4404080132d12006c68981f30201025e04b808102fa03e41288291020109460be81c7164e3792126c1c702fa09344da82510bb61264a0f425182fa287a053c0a713c909360be80ed06e500a620680292575071e12881c68473197c50888a4838f02042ef838f0d362694223800b02fa3b64040824d260208fc20f85df0472071c6338a2e8523002c111428782f60e4a13cc31d019200fa138c12926f616fa0ddca8315ae0bdc54a81bb14aa0ac43cb8271050e0eea138c1e10dca21c20ddcaa3152a0a1c5688ad70dca09e4404827108d62b140948291037607ac532829b0b7e0fe49b4429b95a210049b4429195ae0a1c568827108d62b14044839884e32a541438ad1150609c417b9326850f2a54541827915ae09c45518ad505ee126c53281db126e1e5c3bf87cd155e0a1c74e9405035e2b140b6848d15762b2c1fe83f0850f0bdc24d8a6503b624dc3cd874109362994143848d15950a1e13d82e684f32a0c1388ad705ee1e7454a95d70fee076c568849b14c909c656b82bf1529020e0f28a6080130024041426f801209e205ec0090179099e004836684bf00242ab424d80121982125c0090ee9090e0048618846700243bd4225801223c210bc00909ed080e2d982a083ff1a14a8f41f5851e3f820eec28f234507668d985b32369075611e8fde82d757945fc415182a205aa01dc03b10e9074e6ab8f81088e3e1c14781a08347472c13e913481e703cca52418d83ce068c24d8c7882a3002c34a40fd98f607546688a9f01fa33646598307111103f60ea841f153e074c665849f1762059465981d519a202cc70881c1047a08dc0c681510bf217dc22181ff131a4a2c07e418d83ba479425c87ff25960a240c641d583a6332c24d8bb1093232cc66c8c7b02e3076c19b817106120f1c9d441d3891a31ec0e98493092a0e920e9ca9f19a238449ad41cf9bba) (ReplayFast.packedGroup 6 0xc65818ad926e2007a008c011043a4af40088031047a002c10e8387043e23540a480a5012e00ac06d81b503ea0552018c21d00160ef2008c00b043a03f410f8159006202dc04b8b1f0dd200ac09883bd05ee0ca43cb877f004e093c03f80ed09ba0042076c15101da2cd458383ef280902de10f8148806301fc10f821d02b200c40164097828e053a03fc21f043a0ef411e8235047e009ca5e80b700fe038c186830f012d02960da802c812f05241de82f702b203f4030895d0b1200b40aa814112c200ac59e8af5065a17bc04b40118022235204bc507221e223c7f0407f8a5a07f40bb40318ab2087400588b50a7a03f41f7807f012e03b4030889d00620c1c9b282c30056029459c403181fa2a2c5f68c79006256aa086c19703f10406080828f1ea1041e0da81f681bb1b6c205858901b904161f58a6a81ef00341bc404d8676013402893e281eb044c13a40f18516068a077c5df11d1038e0da834081bb250441c885d26c500ae52180dd01e2007c5288a4f080e03bc42b80e3005503be528801f01e2293c20380dd147620c48b08a3c81c703bc52a80dd147603c4418801f14a2293c67787ff25961ff43f8800f01c629340e485f902be0bdc5208739032103c624c8a5501df007c0718a4d01ba28ec0b88a4281cb13749ad40e394a2038c24681b9149d038e528849314aa28f406e8a3b14860c240d6938481bb125406e80e3035a2942071c49b149e29440dc8a4d0cb6126c5278a43113a0c1c9bb40dd893e295206cd44d0389032e0e482f70411031e09492a28043004c0108de5044a055a05ac30b2aad029e0da809c814301ac029833f03aa462204ec06b0123355c0294039807215e499a815480c70f5c8434061805233540308b3f18fe018c048815b056e3112048cc7f00c60b1466d4063949631fc55180fd0efa1e6c3938091005233540308b3f09362ed465b81b7144100d601a8062812b02cc510838b018a031c019833a8123301c63f8aa301fa0ad43be879b0e4e00a466a849b176a32dc514843a80ef1e4c3c4879b0e4e1fec97080772709018603082c318fd0186048802919aa12346678aa301fa31fc3be87930f361c9c18b81df180e032404e813b00c2059404a409d9546292c3fd409589362ed2048c091154603f463f86e914960272048cc7f01fa301c2d18aa30efa1e4c96888490f2e1dfca1586e9063a077c4e48a4b0862591427d85210ac6024431181bd022e2d7a048c0fd1546301ca1581df0b46292cb2285630efa1e4c96888490862148427d80c90f361c9c071809103f61e543cb86e900da01bc0148cd51392336c4388095188a53f466387630ebe12342bd8703022a1d3c667824f020a05a421480f6805331fc0538b3f154603f405082b5140e00a40358147064e301a014c0a701fa2a8c20684b5016a0b8c01480c9180d02d655180fd286207ec0788c06814f2a8c053806b01fa172c60340a7954603f42068159056a232a050c0fd15461034465409f8c0e10343958075100206bcac5409d83c20cac3cb8733127659e2043c3932442188203cc49b0629018e06380e480b33ed446490ae80972bcc0258b7680af467c8e385f11fb901561f0862725161174260841a80a700e410f803e8073011401c807902a900e6022803f2982003c8d080550306016c7e88155031206140c3919f01de0cd48c182352202158c01c8e5f04224e2c8658e410ea214843a68d292a4a014c02b836a80ab011402a8fd1047a021c8c14055808a00fc02a800f234259fc3db802d00c60e0c8ca808b0886466c1f68058811707740aa4079a336110c0ee406382aa00e400791a10512460c11a910108320f5403c839d00c501e605491a1232e4944a7792811c41018e20c83d50366465479780598422432a02ac045007e015405a919f01fa16cc00791a080ab084405a919f010246842d994c12196520c0318820808b00fc0228079034e00b404580550c46016404e96a3013e08cc124819b014e25c40968996813b00b4022821f013a23b411c83cd026a126c24c802f00ce132c18b81db29921e7407e8201196e47243128374813b02241bf802d043e111c11c80f5079a5484100801f0ea2084423787ad256a433a02cc21f00b2111c11c80cb06dd016610f8059026a126c02d4059877e111c1b74055807e01e40d380a1043e108c02a81d92366080407e8fd5043e108c0ec887906fe016c08c809d285d015601f807901b2016401f821f01fa0dfc044887915a633ec65383ff060230a415089ed0402205c7e987ad1e5e201c12e805501b9016610f85b304063f741089521219e1d443d6821f00b22ab42028f2f196a0dfc8d440d9807e087c05384470ca250ba050c21f0142032c1978fdc8197141c1d440a18b660364602408b83c6111c8de4079888e00fc21181e30201018e3ad8354807f355c7ba844713f900d6026804f28a100be0398499000301cc0ae8c73087a060c644802f1916323436c800119061814039899f151a135c4a980351d2a30c44ad831b0242123464281650cb64dfc23480170d06041c08680ab00f2216442e885f0a7e1dfc0318279040a514200bc6d90cb61a0442c8853108e005c2d68636806b10f400f8229291100be039849b151a01cc6398035038a007c5f780c901a6019c6188073093200ba01ac073093201cc63984131c72)))) (q (q (ReplayFast.packedGroup 6 0x1fc03e8a7500f62e0416183390f361c9c3cb877f03c2302c205806d016202b4037808917b600d404a4089805200c409b802b181629d403f82c304160274609406f80520c1c044406d805200c409b802b14ea01fc161820b1826102c03d8b8106721e6c393879701c22734037806d018a027404a849f020502760148031026e00ac03f807d180601ec5c082c306721e5c4239655182e0acc0444095805200c409b802b128601f4423877f05862f6c24f8607119e0b9461388ad127d01ee0148031058601fc19c879b0e4e1d0409b802b03c20c14084807b14ea302c20580b3266e273203dc02900fe126403d809514f101ee24c8031060a0b0c03f83390f361f2c39381e10e6a01ec53d8c1d180e05b460a84052cc603e466292432a5e02ac05780f480f700c403f81a9114e02ea018c03100f6027424c95bb14ae036c033409d806201ec24c95bb013a030c608849914f601fc37482c501ce0c92061c07f0dd200c403d84992b76027416283250f2a20fc0d485ef11b202ee2468c08813b1264014807f14f22e1404acc2d26e2303a03dc02900f601f661280c7016d01ee014807f058a01ec52d807c80f700c4162807100fe29d44a18b8118161df43cd87270dd2102c04a81610efa1e6c3938741060a1ba420580b301760252018c0290062126c03d8089893e02dc613407b83d6126c0148677002a300c044856b0b4a2522018c0290056126c57e402b812602da014c031001e00ac03f8a6d00f62de49c880290bf2057c43b820880f700ac018849f00ca1f9457a807f14da10340c64031806200ac5ff4031806200ac5364031806201fc2c481e508160c1c0d840318056018424c8c028057030c0e4802b00f600c46138c11093656ec06a4031813a01ec03f802b03ca030c0e4830726ca1e6c3ca8741107e0334065849b01aa00c403382c9181103366058929183d027624a802b01860724add80d500f61234605407b80fe00ac2068857005601fc20680c30392019415a82c30f0a154c2fa809d00f6054c581407b85064fa403d409d85860adc0668af08057030c0e480d314ea07a453d807f019a00aca1f879b100a0272069c0c3039229ec06985e7068a00ac24d839b14ad034e0698a67056e030c0e48a7b01b2126c52b40d980fe065453740cb8de20362061c2f7019603b417b80c30196019403f8a7b14de0c342038a572aea391c15a85e70f0903b6104807e81970bdc061807f019630445378c0b0936123460486e92cd61e6c3a08067042a0b9c2f3834501fd032e17b80c30c46032c378849b01a6035453d8a5714ce03b42468a7281db01fc2c4865b26da253c53882bd289a00aa06ac07f03ca102c06a807f0dd259ac073c79b0816250206dc07f0816079406ac0d5170d032e17b807f184e29d44a1858903ca102c09596470d5a16742cf83a71039030e2ac807f0dd212642fc883b068a127c15a889d2bb61e6c40280c315fa29d4605817f1701030e975809d99de29ba03fca7700fe30ac24c8c230dd6027424f81c909262e0c17b8c210302303204ec07f1856027424f8b82813b30a403f8c2b0932308c53b80cb00fe30ac24c8c230dd60b14ad7879b100a29dc0f284bc80ff036c5c1849b18460c1c33b806501b62e0c186801500fe2bfc0618bdd059e0b0c04e813e818701fc57f8a7703ca0af4420879b100a030c9d640db80fe2bfc53b818f181901fe03f8bdd0cee036c05b8c23024e0b3459340db819a03f203fc0fd019a30a415f8677016e308c24d8b832abe1e5441f85ef11b212346104065814a01945fe82f900ca2ff4615820914f50196052807f00ca29dc5c1873b019710246064065814a019406d8e3d16ed019622880a50cba2a14032407f814a19740658a7714d601fc17e806580ca29ba065c0b7096a079c0738bf9181a10249d688090f3a032ca1f8afe81cf079c052865d096a036c03995f900c9036e17e8208819707ac16980cd2086107c19940b7816e036a052c0cb17d2029405b80ed17c902965f380cb17d229a424c8be5081a02945f040cb81ce032c5f540e781ce03b624c8beb01da126c5ba40ed94d22f9c5f0937117c5032e5f08be714d212640658be481cf2f9c5348be5081a054c5f040db802a30b2063c0c7093e2e12063cbfb060a2fec03e82091851024e33580db018e01f407686e315e611c4a5282df10021ff45ec87330f8a127c5bb81730126039c0888bf317da187c5fc92b317e20db476b40ed97f6036e063866b10ad031e03e80c38812103460640b7802a2ff403e8c2b081a0296162885680fb29e453b8a6b058a01f452b893914dd01f600a849f14f5005600a807f00fa29ba03fc1e914d501f600a8a7914ee33bc404879d018629aa00ac01518522fec1838208802b005403e8aff05ba2fe203ec01503ce12d4206807d125a2bcc23894a510021ff442387c50cd6224c15980f303e61bf41688bd917e6150429f86b30c064d3c2c087490f6a51fc662965517e101f6206801503ce191c00f8589033e215c3168178802b01fc0f380b7081a00540528303257620243ce807d018e0bc4a6440c780fa02944498bd880fb07ac093807d2ccd005605b840d03ce0ad42f7845714b62fb45f98089002902de5fc80fd04b6022400a8c18814b4af40638c0080ff01fc33b8b77170656ec104407f808e30340239391005d) (ReplayFast.packedGroup 6 0x98c12580350b5600c201ac6f3098a028c07b402f87261a7c3968315187a006c1bc8485033100866ab8009008200ac11f8029043a58fc0fc87590e5e1a7c00c82350bb60bdc0108ba5290e4ffc16a80e905ae390c09b887b00e200d4000810f01fa01842d180ef1fe2037454e402180561a7c004823f0052087410780191c7600bc6ee803100c203f43639247008258fc0fc87510f5a136c11a82b50bce0bdc2d583d5006e0b5c1868021006900de34f872d062a30f400d849b288e1afc4ee4031854e19fc0e68315092a1d82017c0290012491c015823f0d3e006411a82b50bce0bdc379849b062a0b5c01a80fd00c200864b081ff0b1203fa00cc029041e00ac11a821d0bb608fc0048623059e19145d29487256e18e4495801b05ae175c91086bf1aae08f400480412c7e07e43a8926f005e00640108e03222e44647ac814b223500a611e802b047e00240188d570052007e004829100160e4c29d932d072e056400f887f00aa0832018c02b047e08d40048041001658fc0fc87590f52056434f82f7006e03f4030803112ba355c24d848d234216244b1403780120104005963f03f21d643d4875124de056401889b5290e0fbc16b8d57220246847018fd0806300240ac803128f600a2018cb1f01ca2ce2017c0091ff23ce40758fbe805300a401f8f8b02863d12015cd57005600bc10e806301d6083c870828f204500be0048f45051e3e32015cd57036a022a014d2df2c71009614786d28043422490a90df007a13ba004c21b00d6024407d8009047a00840128389002201ac048828504e6020405381c3005100960128020805300ec0178fa504021b02012c01110f1008611e898f001202040358091036a002cb1f81f90eb21ea4142821100420d1c8438633210900864c7963f03f21d4c37d80212c5600ac1e840219f56421c38b90228013086c004806b008a111c0da4009804a002411e821b01f602fc02d40098436263c012800f024a0c0c10f963f03f21d443ac926f0f5200a401881ef0042195c01c8ba501ae00ec11a80370936126418a82d7001202341164037823e00dc7e1403980d606d401c4029808e0094007802901f6084411a8043263e219a021c02901f606d414285db011e1a7c951817505ae010a023c025043e049441d86511db24c04023803103de126c37889b5004212cc13684bb01ad011e1088025005203ec11a821f1c960a141398651001e58ac01a904505ae521a018c00f0096177c20f828505120282012c06b043637941088025008a550c02f816f036a14640e782ab07dd009610d821f008e00c402e800f2c7e01ac4c781f90eb21ea44ae80248063011c108940d1bca086c10f8031001e58fc035898f03f21d643d4804d004b0094029404d801e0a1402589b507dd012e2ef841f0475011e10d802912ba086c0148281050a068411e8211008e45c41f7402980d600a2023cde5043e086c328872d05ae003c1408285034208d4021d62b006b3eac8448e41206900c60218237047a52a40f6829901ad00be2cb8880805722645618884805358ac029402599e65772011c1a104f6430200ac0c90dd2269cb35863309f614fca1587812cf2013c03b40018052000400a8af2800300a40128bfb14d62fe4017840b000212640b5802300562ddc5f68081091a2fd41038bf102da104c5f9846f246900ae24d8000804b00a45358bf9005e000424c816b17fa1b6c01580cb15e6077c01880250f8e00040158029005e2fe45358e390922104c5fa814d17e100969658024806312345bb8105016a2fd2015c02917d90096014802f000212640118bfd14d60094059830b0325009624d8b76804700540148001093605ca00ac02914d6000425a813700962fe424c8bfd005e0c2c06e4001805200ac00a82f714d62fe43738001016e0c4c1878b77006a0292000c02900460b4c0008bfd04262fb2000c023005600a45358bf90dce005417b867700ca0c345bb860d00d6113c00040238052008c5fe802b14d60054032830d16ee2bcc35b8000804700ac0148a6b17f21b9c00a82f7093e0c3c5bb80a502c64d4403940158056008c018802914d62fe420681e7015219dc0328015004a2bcc3f28b7706163ca49ae88030356497c06f806b0c1900960148a6b17f210340f380a90cee019400a886316ee009430a82cf025e0abc05e40318056008c33b8065002a003c0188615059e04bc023819d067a4e9c1088245077a111c11740478cee00a45358b77008e0002018c02b004600c43c6802915e600960268bf5005229ac5fc840d275a1ffc96582c916ee1ff43e2865b002a2f645f682b90ab219dc032816b005e4c44012814d051a179c5f88d0513162fccaf983632b2624aa026c02914d612545bb86b7005d00c60158023002a00a41698030804700ac0148023014a29ac5fc8bfd0dce127c5bb82ff006b058c9a8802e804700a45fe80290046127c082802e804700ac014802317b2072404982cd005200c695e8bec804700ac0e48093026e00a40638bf914d610340f3892d001e0a4c30382bb17da008c5f9846b013e01d41108253018a00cc02640238cd2548c98b93c30462097c10b80230696146a015cbf7005300a401882c300fe0ce43cb884700f600ac24c803514ae2e145c382b316f22dfc0b68b7d05c2019a01ac49b005700a401881370056)) (q (ReplayFast.packedGroup 6 0x8740028007000600544bc4005847a0014107821d02fa000c004800d0022005c2f88012802f000c00483ac801b003400492dd02fa58fc00181f90eb21c4c00b804f01d624944e788992c55005e00492dd03f21d643d4800312ce58acafe8884802b03ac0018015051208aa00ac0030045004e79a827b1e6d004600180091edd0036001956101d64312002c4470009001e001800903a60a2413b8f3e800b08741078003004a0024a6a8df9018209f4075901c800700642238003077a000c00c80110009000e11e8019088e000c00c8011005600161078009044e06840e980b9051e03ac86c4003846a00ac1078019002205f40cb8009248a04343a887590ea61eb493287130df6000c1498005000e00ec491801b10d600c4006837b00263e3c7ab854b1f31004e07580cf21cd003600490eb01d63e5a003c17d003200440049245021a1d44932828f000e40ac01a88ff06f64242003c28f02fa00640088009248a04343a986fb0ea249940218037000e21ac16b800c800f05f40088009248a04343a986fb00860a3c3a881970052005400b837b0bd618ac2b1902901a2423a002c02b00060b3c149817d003200440049245021a1d449328005046a083c003803b10d6248c0108a2a800f00ac00182a5052605f400c80110012491408687530df61d449328235041e0a3c003886b05ae00f40218037001b390480d80eb1e79001e147829302fa00440049245021a1d443d6800d05ae00a40178007002500be2f781d700c1001e0148007083e12640cc831480530a3c3ac871d02fa00440048029115e3edc81e90b325ce4282014c28f0ea61bec3aa88270ea249940be8009002e010c01b8139204e03ac7a54021893201e2001c02b02fa00640088009248a04343a986fb0eb21c4c002820f256e0b543118003002a006c01784ef0a920dec87885b321d5006e0608009247a22bc13f90ee802b00440049245021a1d4c37d87510f5a0a3c009837b006a010c27789ed204d004e01c90ad215240ac1f69090800700ac0be800505aa006400886230012491408682350002083c17b82b500260b5c186800d0182005400186f1083e00a426e83b10212072a001d5830006006c04d40158182160c004924501fa258401785a30f1622bc80c810b086100363a986fb02fa0a3c024803c800b005401582cd05d204dc11a820f02fa00640088009248a4dec08687510eb249bc3898021093207bc15180471446003416b84e706ee0dec02580c1008a00a40268e41045a28fc80b80051249013647582012245012e0be8009248a04343a986fb051e00d4024c017008639047d084e91f69010e147902d09d242ba01ac00900690086015817d003200440049245021a1d64389937b002a0b3431c82e9256e0b4c09b8235041e1a642e6802106f60d2c021804500920b5c187830d00521d1c0f8843f04e219b2024c019002204343aa8827032e011c2e38677087e2744041858b04061aaa022c009020213c487840438c721a642e6817d003200440049245021a1d443ec926f05d24adc147804305ae0c3c186803d0e8e128400b843f08f21b3c336824301d2157464a93091f65010e004937b026e0064008826b008e171c2e08677087e012a010c00926f608d4015817d0032107c022804705ae0c3401085df0053070412b911e804301842f780850349005e80d80eb0051005611a82f7002a126424d831505ae002401582cd03de0b4c09b820f02fa0ad49bd8145003200440048017072a104c2608690802f12340088009248a04343ac87130932000418e802100c203f402185890a8632bc65a8605002d00860088009248a1264147803d00c217bc01c4015801200640088049072a0fe4015817d041e491408687590e2604dc02187530df61cbc3a887d90f5a4dec0a282cd0c720ba495b82d3046a065c15a841b0d320f54026804705ae0c34038874709420f8c23c86cf0cda03a428e80510182043c0108015074222ba00ac00105ee00bc2a280150b1206ec46182971949005600089650132005410489da8043008490f4051801249141478c95007a429c3158038809b00249228019002204343ac871300861d4495b81970cee0c3c13585c70b820f8c025808313a21f0c1af874d06620cd490e404b801249140868757105a1d643898197051e17cc025862b115e13c4815404b80b2071a024c02b02fa00640088009248a04343ac8713059a04dc10782f7008a018407e80430b1203ba023c31503d604ca022c30f002709a4135801311c1010e00487bb020100d64578fb72166042c4a840318062080401a403b8526006400882d704c6099401d403d9f6e40f472090b2806f002401b8a3e807700ec80c92411c82448a01dc0c1001200c401a8e41111653f485e403989de12bc28f9024806f53f47d04035801228fca7e8fc08063002408094fd21e100be1af84ae80570ef400c823f0022038c0da810702aa23541478fe104024722014c0091eb60a3c79e40219e5e0d740288f548033008410e820f003200246ab80290512408c84380eb1e8900a6004834e8043006407d81550512279200cc23d005600a410e800900420e5c1c9869f0032176c0178ba50c724ffc16a801b10f61bcc0438363083500be004802b0052087411a8021041e0e5c1c980490d3e006471d84db1bba176ca8682a5005e) (q (ReplayFast.packedGroup 3 0x14003800f000200240e98281007d000600b800104ee09cc4f240018066002429e8223101e1d443d687590e2614043a986fb019e1d5c3c387a90002000c00982810c66051cb4d9139228644eca8085b125d206fca5582930595004e0018d57224d0036001801d01e217c41204007800a0054004853d0446004402095130ea61bec3ac87130ea21eb40098003004e140411e823f000e025c067800d003e01a200ac0130006002400a803e803302e414082772265005e001802d050209cc89f4015850a3cfa008c0050021004e139827b02a900460018447004d00360019047050a44a2003c0030d6a07440164005841e) (ReplayFast.packedGroup 1 0x140018001000e493c0058018800f0014000800f0022000c11e800d0016015c13991511f9a17c48be40018022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33462 : (runProg 6 (evenMask 217) (s33462,get4 s33462 0) p33462).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4075 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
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
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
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
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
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
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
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
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6117 := (m.poolC false [9, 24] [30] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h26 h36 h74 h82 h84 h86 h88 h102 h106 h108 h110
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u90 := (R u26 Z1288 26)
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s33462 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3760,Z7009,(R u1 Z3 1)⟩,⟨Z936,Z4676,Z7746,Z936⟩,⟨Z2038,(R (R Z5467 u36 36) u87 87),Z2038,Z2038⟩,⟨Z3018,Z6236,Z3018,Z3018⟩⟩,⟨⟨(R u84 Z177 84),Z3967,(R Z7130 u74 74),(R u84 Z177 84)⟩,⟨(R u26 (R u18 Z1299 18) 26),(R Z4836 u72 72),(R u26 (R u18 Z1299 18) 26),(R u26 (R u18 Z1299 18) 26)⟩,⟨(R Z2319 u46 46),(R (R Z5717 u96 96) u102 102),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R Z3200 u46 46),Z6490,(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4150 u36 36),Z7424,(R u65 Z452 65)⟩,⟨(R u26 Z1507 26),(R Z4964 u87 87),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 (R u18 Z2545 18) 49),Z5823,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3324,(R Z6656 u108 108),Z3324,Z3324⟩⟩,⟨⟨Z669,(R Z4478 u102 102),Z7632,Z669⟩,⟨Z1850,(R Z5098 u87 87),Z1850,Z1850⟩,⟨Z2755,Z6022,Z2755,Z2755⟩,⟨Z3577,Z6829,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3800,(R Z7057 u74 74),(R u65 Z28 65)⟩,⟨(R u84 Z1016 84),Z4708,(R Z7798 u108 108),(R u84 Z1016 84)⟩,⟨Z2083,(R (R Z5500 u87 87) u120 120),Z2083,Z2083⟩,⟨Z3068,Z6290,Z3068,Z3068⟩⟩,⟨⟨(R u65 Z233 65),(R Z4018 u72 72),(R Z7155 u74 74),(R u65 Z233 65)⟩,⟨Z1366,(R (R Z4866 u36 36) u72 72),Z1366,Z1366⟩,⟨(R u110 (R Z2398 u102 102) 110),(R (R Z5747 u96 96) u120 120),(R u110 (R Z2398 u102 102) 110),(R u110 (R Z2398 u102 102) 110)⟩,⟨(R u110 Z3223 110),Z6532,(R u110 Z3223 110),(R u110 Z3223 110)⟩⟩,⟨⟨(R u15 Z531 15),Z4186,(R Z7482 u108 108),(R u15 Z531 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5003 u96 96) u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2598 49),Z5856,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3392,(R Z6687 u108 108),Z3392,Z3392⟩⟩,⟨⟨(R Z718 u74 74),(R (R Z4520 u96 96) u102 102),Z7650,(R Z718 u74 74)⟩,⟨Z1892,(R (R Z5139 u96 96) u102 102),Z1892,Z1892⟩,⟨(R u63 Z2814 63),Z6079,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3632,(R Z6885 u74 74),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3854,(R Z7095 u74 74),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z4739 u72 72),Z7852,(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u110 (R u106 Z2167 106) 110),(R Z5613 u36 36),(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,⟨Z3106,Z6414,Z3106,Z3106⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4071,Z7321,(R (R Z295 u72 72) u102 102)⟩,⟨Z1404,(R (R Z4891 u72 72) u120 120),Z1404,Z1404⟩,⟨(R u110 Z2494 110),(R Z5775 u36 36),(R u110 Z2494 110),(R u110 Z2494 110)⟩,⟨(R u127 Z3251 127),Z6571,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z580,(R Z4354 u87 87),Z7585,Z580⟩,⟨(R (R Z1733 u36 36) u42 42),(R Z5021 u102 102),(R (R Z1733 u36 36) u42 42),(R (R Z1733 u36 36) u42 42)⟩,⟨Z2658,Z5942,Z2658,Z2658⟩,⟨Z3456,(R Z6736 u74 74),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4578 u36 36) u120 120),(R Z7679 u108 108),(R u79 Z747 79)⟩,⟨Z1928,(R Z5163 u102 102),Z1928,Z1928⟩,⟨Z2912,(R Z6119 u74 74),Z2912,Z2912⟩,⟨Z3670,Z6931,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3880,(R Z7112 u74 74),(R u65 Z117 65)⟩,⟨Z1254,(R Z4764 u72 72),Z1254,Z1254⟩,⟨(R Z2236 u108 108),(R Z5661 u96 96),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3137 63),Z6455,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R Z376 u24 24),Z4106,Z7361,(R Z376 u24 24)⟩,⟨Z1467,(R Z4911 u36 36),Z1467,Z1467⟩,⟨(R u113 Z2528 113),(R Z5792 u102 102),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3269 63),(R Z6611 u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z619 15),Z4446,Z7606,(R u15 Z619 15)⟩,⟨Z1791,Z5046,Z1791,Z1791⟩,⟨(R u49 Z2706 49),Z5992,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3501,Z6808,Z3501,Z3501⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z4612 u102 102) u120 120),Z7709,(R u15 Z764 15)⟩,⟨Z2004,(R (R Z5443 u87 87) u96 96),Z2004,Z2004⟩,⟨(R u113 Z2955 113),(R Z6143 u74 74),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3706,Z6981,Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3764,Z7014,(R u1 Z11 1)⟩,⟨(R u84 Z951 84),(R Z4684 u120 120),Z7753,(R u84 Z951 84)⟩,⟨Z2045,(R (R Z5476 u87 87) u102 102),Z2045,Z2045⟩,⟨(R u63 Z3031 63),Z6252,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u84 Z187 84),(R Z3980 u72 72),(R Z7135 u74 74),(R u84 Z187 84)⟩,⟨(R u26 (R u18 Z1305 18) 26),(R (R Z4846 u72 72) u120 120),(R u26 (R u18 Z1305 18) 26),(R u26 (R u18 Z1305 18) 26)⟩,⟨(R u110 Z2330 110),(R (R (R Z5722 u96 96) u102 102) u120 120),(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3208,Z6496,Z3208,Z3208⟩⟩,⟨⟨(R u26 Z471 26),Z4158,(R Z7429 u108 108),(R u26 Z471 26)⟩,⟨Z1516,(R Z4982 u102 102),Z1516,Z1516⟩,⟨(R u49 Z2549 49),Z5828,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3328,Z6667,Z3328,Z3328⟩⟩,⟨⟨Z688,Z4492,Z7636,Z688⟩,⟨Z1857,(R Z5116 u96 96),Z1857,Z1857⟩,⟨Z2767,Z6027,Z2767,Z2767⟩,⟨Z3589,Z6841,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3816,(R (R Z7063 u74 74) u108 108),(R u65 Z32 65)⟩,⟨Z1038,Z4716,Z7806,Z1038⟩,⟨Z2102,(R (R Z5506 u87 87) u120 120),Z2102,Z2102⟩,⟨Z3082,Z6338,Z3082,Z3082⟩⟩,⟨⟨Z247,(R Z4030 u72 72),(R Z7160 u74 74),Z247⟩,⟨Z1382,(R (R Z4872 u72 72) u102 102),Z1382,Z1382⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5752 u96 96),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3235 63),Z6543,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4322 u87 87),Z7569,(R u79 Z545 79)⟩,⟨(R Z1630 u24 24),(R Z5008 u96 96),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2610 49),(R Z5861 u120 120),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3399,Z6704,Z3399,Z3399⟩⟩,⟨⟨(R u15 Z731 15),(R Z4538 u96 96),Z7657,(R u15 Z731 15)⟩,⟨Z1897,(R Z5147 u96 96),Z1897,Z1897⟩,⟨(R u127 Z2849 127),Z6090,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3639,(R Z6890 u74 74),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z3861,(R Z7099 u74 74),(R (R Z87 u74 74) u82 82)⟩,⟨Z1142,(R Z4743 u72 72),Z1142,Z1142⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u108 108),(R Z5621 u102 102),(R (R u106 (R Z2186 u74 74) 106) u108 108),(R (R u106 (R Z2186 u74 74) 106) u108 108)⟩,⟨Z3115,Z6428,Z3115,Z3115⟩⟩,⟨⟨(R u15 Z308 15),(R Z4078 u96 96),Z7332,(R u15 Z308 15)⟩,⟨Z1413,(R (R Z4895 u72 72) u120 120),Z1413,Z1413⟩,⟨(R u49 Z2509 49),(R Z5779 u36 36),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3255 127),(R Z6582 u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z586,(R (R Z4360 u87 87) u120 120),Z7589,Z586⟩,⟨(R Z1737 u42 42),(R (R Z5026 u102 102) u120 120),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R (R Z2672 u20 20) u36 36),(R Z5958 u74 74),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3463,(R Z6740 u74 74),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z751 79),(R Z4587 u36 36),Z7686,(R u79 Z751 79)⟩,⟨Z1936,Z5168,Z1936,Z1936⟩,⟨(R u49 Z2921 49),(R Z6124 u74 74),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3684,Z6960,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3884,(R Z7117 u74 74),(R u65 Z130 65)⟩,⟨(R Z1282 u90 90),(R (R Z4801 u72 72) u87 87),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2241,(R Z5674 u102 102),Z2241,Z2241⟩,⟨(R u127 Z3154 127),Z6464,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z406,Z4114,(R Z7378 u108 108),Z406⟩,⟨Z1479,Z4917,Z1479,Z1479⟩,⟨(R u113 Z2532 113),(R Z5803 u102 102),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3273 63),Z6627,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z631 15),Z4454,Z7612,(R u15 Z631 15)⟩,⟨Z1799,(R Z5051 u120 120),Z1799,Z1799⟩,⟨(R u49 Z2719 49),Z5998,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3519,Z6812,Z3519,Z3519⟩⟩,⟨⟨(R u15 Z768 15),(R Z4620 u102 102),Z7717,(R u15 Z768 15)⟩,⟨Z2010,(R Z5452 u87 87),Z2010,Z2010⟩,⟨Z2966,(R Z6148 u74 74),Z2966,Z2966⟩,⟨Z3726,(R Z6987 u108 108),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3771,Z7025,(R u65 Z20 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),Z4692,(R Z7761 u108 108),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R Z2052 u36 36),(R (R Z5480 u87 87) u102 102),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u127 Z3049 127),Z6264,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4000 u72 72),(R Z7142 u74 74),(R u1 Z200 1)⟩,⟨(R u26 Z1311 26),(R (R (R Z4856 u72 72) u96 96) u120 120),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u110 Z2378 110),(R (R Z5729 u96 96) u120 120),(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨Z3214,Z6511,Z3214,Z3214⟩⟩,⟨⟨Z512,Z4170,Z7436,Z512⟩,⟨Z1536,Z4987,Z1536,Z1536⟩,⟨(R u113 Z2569 113),(R Z5832 u120 120),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3355,Z6672,Z3355,Z3355⟩⟩,⟨⟨(R Z695 u46 46),Z4500,Z7641,(R Z695 u46 46)⟩,⟨(R Z1866 u108 108),Z5126,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2778 u22 22),(R Z6032 u74 74),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3613,Z6860,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3827,(R Z7070 u74 74),(R u1 Z37 1)⟩,⟨(R u86 Z1058 86),(R Z4724 u120 120),Z7815,(R u86 Z1058 86)⟩,⟨(R Z2108 u42 42),(R (R Z5599 u96 96) u102 102),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3088,Z6347,Z3088,Z3088⟩⟩,⟨⟨Z260,(R (R Z4038 u72 72) u120 120),(R (R Z7166 u74 74) u108 108),Z260⟩,⟨Z1392,(R Z4877 u72 72),Z1392,Z1392⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z5757 u36 36) u102 102),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3240 63),(R Z6552 u108 108),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4332 u36 36) u87 87),(R Z7573 u108 108),(R u79 Z556 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5012 u36 36) u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2624 113),(R Z5869 u120 120),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3420,Z6710,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z737 15),(R Z4546 u96 96),(R Z7662 u108 108),(R u15 Z737 15)⟩,⟨Z1917,(R (R Z5154 u36 36) u120 120),Z1917,Z1917⟩,⟨Z2870,Z6095,Z2870,Z2870⟩,⟨Z3645,(R Z6894 u74 74),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3868,(R Z7104 u74 74),(R u1 Z92 1)⟩,⟨(R u26 Z1236 26),(R (R Z4748 u72 72) u120 120),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2193,Z5648,Z2193,Z2193⟩,⟨(R Z3121 u108 108),Z6444,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4086 u102 102),Z7342,(R u15 Z320 15)⟩,⟨Z1430,(R Z4900 u72 72),Z1430,Z1430⟩,⟨(R u49 Z2514 49),(R (R Z5783 u36 36) u120 120),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3259 127),Z6591,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z608,(R Z4368 u87 87),Z7594,Z608⟩,⟨(R Z1761 u102 102),Z5031,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u84 Z2683 84),Z5968,(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3488,(R Z6746 u74 74),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z755 79),(R Z4598 u102 102),Z7691,(R u79 Z755 79)⟩,⟨(R Z1948 u46 46),Z5179,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u49 Z2930 49),(R Z6132 u74 74),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3690,Z6972,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z3915 u87 87),(R Z7121 u74 74),(R Z162 u20 20)⟩,⟨Z1287,(R (R Z4805 u72 72) u87 87),Z1287,Z1287⟩,⟨Z2261,Z5704,Z2261,Z2261⟩,⟨(R u127 Z3165 127),Z6472,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4130 u87 87),Z7397,(R u1 Z421 1)⟩,⟨Z1496,(R Z4953 u87 87),Z1496,Z1496⟩,⟨(R u113 Z2536 113),(R Z5807 u102 102),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3296 127),(R Z6636 u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4462,(R Z7618 u108 108),(R u79 Z646 79)⟩,⟨Z1812,(R Z5055 u120 120),Z1812,Z1812⟩,⟨(R u113 Z2733 113),Z6007,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3536,Z6817,Z3536,Z3536⟩⟩,⟨⟨(R (R Z810 u72 72) u96 96),Z4634,Z7731,(R (R Z810 u72 72) u96 96)⟩,⟨Z2025,(R (R Z5456 u87 87) u96 96),Z2025,Z2025⟩,⟨(R u26 Z2980 26),(R Z6158 u74 74),(R u26 Z2980 26),(R u26 Z2980 26)⟩,⟨Z3733,Z6993,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3794,Z7035,(R u65 Z24 65)⟩,⟨(R u84 Z1006 84),(R Z4700 u120 120),Z7773,(R u84 Z1006 84)⟩,⟨(R (R (R Z2079 u72 72) u102 102) u120 120),(R (R Z5496 u87 87) u120 120),(R (R (R Z2079 u72 72) u102 102) u120 120),(R (R (R Z2079 u72 72) u102 102) u120 120)⟩,⟨(R u127 Z3057 127),(R Z6276 u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4010 u36 36) u72 72),(R Z7149 u74 74),(R u65 Z221 65)⟩,⟨Z1356,(R (R Z4860 u36 36) u72 72),Z1356,Z1356⟩,⟨(R u110 (R u106 Z2386 106) 110),(R (R Z5740 u96 96) u120 120),(R u110 (R u106 Z2386 106) 110),(R u110 (R u106 Z2386 106) 110)⟩,⟨(R u110 Z3219 110),(R Z6516 u108 108),(R u110 Z3219 110),(R u110 Z3219 110)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4178 u120 120),Z7447,(R u15 Z519 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z4993 u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2575 113),(R Z5836 u120 120),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3373,(R Z6682 u108 108),Z3373,Z3373⟩⟩,⟨⟨(R u110 Z707 110),Z4510,Z7645,(R u110 Z707 110)⟩,⟨Z1871,Z5134,Z1871,Z1871⟩,⟨(R (R Z2800 u102 102) u120 120),Z6063,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,⟨Z3617,Z6873,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3831,(R Z7076 u74 74),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u88 (R u86 Z1106 86) 88),Z4732,Z7831,(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u106 Z2115 106),(R Z5604 u96 96),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3094,Z6409,Z3094,Z3094⟩⟩,⟨⟨(R Z270 u22 22),Z4052,Z7296,(R Z270 u22 22)⟩,⟨(R u26 Z1397 26),(R Z4881 u72 72),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R Z2476 u46 46),(R Z5762 u36 36),(R Z2476 u46 46),(R Z2476 u46 46)⟩,⟨(R u63 Z3247 63),Z6563,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z569,(R Z4346 u87 87),Z7578,Z569⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5017 u36 36),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2635 113),(R Z5882 u74 74),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3451,Z6721,Z3451,Z3451⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4554 u36 36) u102 102),(R Z7668 u108 108),(R u79 Z743 79)⟩,⟨(R Z1922 u102 102),(R Z5159 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2882 u24 24),(R Z6108 u74 74),(R Z2882 u24 24),(R Z2882 u24 24)⟩,⟨Z3661,(R Z6899 u74 74),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3876,(R Z7108 u74 74),(R u1 Z103 1)⟩,⟨(R u26 Z1242 26),(R Z4756 u72 72),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2212,(R Z5657 u96 96),Z2212,Z2212⟩,⟨(R u63 Z3125 63),Z6448,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z364,Z4098,Z7352,Z364⟩,⟨Z1452,(R Z4906 u87 87),Z1452,Z1452⟩,⟨(R u49 (R Z2524 u17 17) 49),(R (R Z5787 u36 36) u120 120),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u63 Z3265 63),Z6598,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R Z4430 u36 36),(R Z7600 u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R Z1786 u36 36),Z5035,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u84 Z2693 84),Z5983,(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3495,Z6783,Z3495,Z3495⟩⟩,⟨⟨(R u15 Z760 15),(R Z4606 u102 102),Z7697,(R u15 Z760 15)⟩,⟨Z1983,(R (R Z5432 u87 87) u96 96),Z1983,Z1983⟩,⟨(R u113 Z2946 113),(R Z6138 u74 74),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3697,Z6976,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3943,(R Z7126 u74 74),(R (R Z166 u20 20) u36 36)⟩,⟨(R u26 Z1294 26),(R (R Z4811 u72 72) u87 87),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2295,(R (R Z5713 u36 36) u96 96),Z2295,Z2295⟩,⟨Z3182,Z6482,Z3182,Z3182⟩⟩,⟨⟨(R u65 Z446 65),Z4142,(R Z7418 u108 108),(R u65 Z446 65)⟩,⟨(R u26 Z1501 26),(R Z4958 u87 87),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨Z2541,(R Z5813 u102 102),Z2541,Z2541⟩,⟨Z3319,Z6647,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z657 79),(R Z4470 u96 96),(R Z7625 u108 108),(R u79 Z657 79)⟩,⟨Z1817,(R (R Z5092 u36 36) u87 87),Z1817,Z1817⟩,⟨(R u113 Z2744 113),(R Z6012 u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3566,Z6822,Z3566,Z3566⟩⟩,⟨⟨(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),Z4644,Z7741,(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22)⟩,⟨Z2030,(R (R (R Z5461 u87 87) u96 96) u120 120),Z2030,Z2030⟩,⟨(R u106 Z3003 106),(R Z6164 u74 74),(R u106 Z3003 106),(R u106 Z3003 106)⟩,⟨Z3741,Z6998,Z3741,Z3741⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3761,Z7010,(R u1 Z5 1)⟩,⟨(R (R Z938 u17 17) u20 20),Z4678,(R Z7749 u108 108),(R (R Z938 u17 17) u20 20)⟩,⟨Z2039,(R (R Z5469 u36 36) u87 87),Z2039,Z2039⟩,⟨(R u63 Z3019 63),Z6242,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u84 Z181 84),(R Z3974 u72 72),(R Z7131 u74 74),(R u84 Z181 84)⟩,⟨(R u26 Z1300 26),(R Z4837 u72 72),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R u110 Z2326 110),(R (R Z5719 u96 96) u102 102),(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨(R Z3201 u46 46),Z6491,(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R Z455 u74 74),(R Z4154 u102 102),Z7425,(R Z455 u74 74)⟩,⟨Z1510,(R Z4965 u87 87),Z1510,Z1510⟩,⟨(R u49 Z2546 49),Z5824,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3325,Z6662,Z3325,Z3325⟩⟩,⟨⟨Z671,(R Z4480 u102 102),Z7633,Z671⟩,⟨Z1851,(R (R Z5099 u87 87) u120 120),Z1851,Z1851⟩,⟨Z2756,Z6023,Z2756,Z2756⟩,⟨Z3578,(R Z6834 u108 108),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3810,(R Z7058 u74 74),(R u65 Z29 65)⟩,⟨(R u84 (R Z1020 u82 82) 84),(R Z4710 u120 120),Z7800,(R u84 (R Z1020 u82 82) 84)⟩,⟨Z2095,(R (R Z5503 u87 87) u120 120),Z2095,Z2095⟩,⟨Z3071,Z6291,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z238 65),(R Z4020 u72 72),(R Z7156 u74 74),(R u65 Z238 65)⟩,⟨Z1369,(R (R Z4867 u36 36) u72 72),Z1369,Z1369⟩,⟨Z2401,(R Z5748 u96 96),Z2401,Z2401⟩,⟨Z3225,Z6535,Z3225,Z3225⟩⟩,⟨⟨(R u79 Z539 79),Z4188,Z7487,(R u79 Z539 79)⟩,⟨(R Z1627 u24 24),(R Z5004 u96 96),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2606 49),(R Z5857 u120 120),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3393,(R Z6688 u108 108),Z3393,Z3393⟩⟩,⟨⟨(R u15 Z726 15),(R Z4522 u96 96),Z7651,(R u15 Z726 15)⟩,⟨Z1893,(R Z5144 u96 96),Z1893,Z1893⟩,⟨(R u63 Z2815 63),(R Z6082 u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3633,(R Z6886 u74 74),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3858,(R Z7096 u74 74),(R u65 Z62 65)⟩,⟨(R u86 Z1122 86),(R (R Z4740 u72 72) u96 96),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u110 (R u106 Z2168 106) 110),(R Z5615 u36 36),(R u110 (R u106 Z2168 106) 110),(R u110 (R u106 Z2168 106) 110)⟩,⟨Z3108,Z6416,Z3108,Z3108⟩⟩,⟨⟨Z300,Z4072,Z7322,Z300⟩,⟨(R u26 Z1406 26),(R Z4892 u72 72),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u110 Z2495 110),(R (R Z5776 u36 36) u120 120),(R u110 Z2495 110),(R u110 Z2495 110)⟩,⟨(R u127 Z3252 127),Z6572,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z581,(R Z4355 u87 87),Z7586,Z581⟩,⟨(R (R Z1734 u36 36) u42 42),(R Z5023 u102 102),(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨(R Z2668 u36 36),Z5954,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3458,(R Z6737 u74 74),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4580 u36 36) u120 120),(R Z7680 u108 108),(R u79 Z748 79)⟩,⟨Z1930,(R Z5164 u102 102),Z1930,Z1930⟩,⟨(R u49 Z2914 49),(R Z6120 u74 74),(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3672,Z6933,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3881,(R (R Z7113 u74 74) u108 108),(R u65 Z118 65)⟩,⟨Z1273,(R (R Z4765 u72 72) u120 120),Z1273,Z1273⟩,⟨(R Z2237 u108 108),(R Z5662 u96 96),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3140 63),Z6456,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z377 u24 24),Z4108,(R Z7365 u108 108),(R Z377 u24 24)⟩,⟨Z1470,(R Z4912 u102 102),Z1470,Z1470⟩,⟨(R u113 Z2529 113),(R (R Z5793 u102 102) u120 120),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3270 63),Z6619,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4448,(R Z7607 u108 108),(R u15 Z621 15)⟩,⟨Z1796,Z5047,Z1796,Z1796⟩,⟨(R u49 Z2707 49),Z5994,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3505,Z6809,Z3505,Z3505⟩⟩,⟨⟨(R u15 Z765 15),(R Z4614 u102 102),Z7711,(R u15 Z765 15)⟩,⟨Z2006,(R (R Z5445 u87 87) u102 102),Z2006,Z2006⟩,⟨(R u113 Z2956 113),(R Z6144 u74 74),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3719,Z6982,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3765,(R Z7017 u108 108),(R u1 Z12 1)⟩,⟨(R u84 Z952 84),Z4686,(R Z7754 u108 108),(R u84 Z952 84)⟩,⟨Z2046,(R (R Z5477 u87 87) u102 102),Z2046,Z2046⟩,⟨(R u63 Z3036 63),Z6255,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R Z189 u72 72),(R (R Z3990 u72 72) u87 87),(R Z7136 u74 74),(R Z189 u72 72)⟩,⟨(R u26 (R u18 Z1306 18) 26),(R (R (R Z4849 u36 36) u72 72) u96 96),(R u26 (R u18 Z1306 18) 26),(R u26 (R u18 Z1306 18) 26)⟩,⟨Z2347,(R (R Z5723 u96 96) u102 102),Z2347,Z2347⟩,⟨(R u110 Z3209 110),Z6499,(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩,⟨⟨(R u26 Z473 26),Z4160,Z7431,(R u26 Z473 26)⟩,⟨(R u26 Z1519 26),Z4983,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 (R u18 Z2550 18) 49),(R Z5829 u120 120),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3351,Z6668,Z3351,Z3351⟩⟩,⟨⟨Z692,Z4494,Z7637,Z692⟩,⟨Z1860,(R Z5117 u36 36),Z1860,Z1860⟩,⟨(R Z2775 u22 22),Z6028,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3591,(R Z6843 u108 108),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3817,(R Z7065 u74 74),(R u65 Z34 65)⟩,⟨(R (R Z1046 u17 17) u22 22),Z4718,(R Z7809 u108 108),(R (R Z1046 u17 17) u22 22)⟩,⟨(R Z2104 u42 42),(R (R Z5507 u87 87) u120 120),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3085,Z6340,Z3085,Z3085⟩⟩,⟨⟨Z249,(R Z4032 u72 72),(R Z7162 u74 74),Z249⟩,⟨Z1388,(R (R (R Z4873 u72 72) u102 102) u120 120),Z1388,Z1388⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5753 u36 36) u102 102),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3237 63),Z6547,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4326 u87 87) u96 96),Z7570,(R u79 Z550 79)⟩,⟨(R Z1631 u24 24),(R (R Z5009 u96 96) u120 120),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2621 113),(R Z5863 u120 120),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3403,Z6706,Z3403,Z3403⟩⟩,⟨⟨(R u15 Z732 15),(R Z4540 u96 96),Z7659,(R u15 Z732 15)⟩,⟨Z1911,(R (R Z5148 u36 36) u102 102),Z1911,Z1911⟩,⟨(R (R Z2855 u87 87) u120 120),Z6091,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,⟨Z3641,(R Z6891 u74 74),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z88,Z3863,(R Z7100 u74 74),Z88⟩,⟨(R Z1153 u24 24),(R Z4745 u72 72),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2189,(R Z5623 u102 102),Z2189,Z2189⟩,⟨(R Z3118 u108 108),(R Z6430 u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4080 u96 96),Z7333,(R u15 Z309 15)⟩,⟨(R Z1419 u20 20),(R Z4897 u72 72),(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨(R u49 Z2510 49),(R (R Z5780 u36 36) u120 120),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3256 127),(R Z6583 u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z588,(R Z4362 u87 87),Z7590,Z588⟩,⟨(R u106 Z1752 106),(R Z5027 u102 102),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R (R Z2673 u20 20) u36 36),(R Z5959 u74 74),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3464,(R Z6741 u74 74),Z3464,Z3464⟩⟩,⟨⟨(R u79 Z752 79),(R Z4588 u36 36),Z7687,(R u79 Z752 79)⟩,⟨Z1937,(R Z5169 u120 120),Z1937,Z1937⟩,⟨(R u49 Z2926 49),(R Z6128 u74 74),(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3686,(R Z6966 u108 108),Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z141,Z3885,(R Z7118 u74 74),Z141⟩,⟨(R Z1283 u90 90),(R (R (R Z4802 u72 72) u87 87) u96 96),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2248,(R Z5676 u102 102),Z2248,Z2248⟩,⟨(R u127 Z3162 127),Z6466,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4116,Z7382,(R u1 Z408 1)⟩,⟨Z1480,(R Z4918 u120 120),Z1480,Z1480⟩,⟨(R u113 Z2533 113),(R (R Z5804 u102 102) u120 120),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3274 63),Z6631,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4456,(R Z7613 u108 108),(R u15 Z634 15)⟩,⟨Z1800,Z5052,Z1800,Z1800⟩,⟨(R u113 Z2727 113),Z5999,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3521,(R Z6813 u108 108),Z3521,Z3521⟩⟩,⟨⟨(R u79 Z785 79),Z4628,Z7722,(R u79 Z785 79)⟩,⟨Z2015,(R Z5453 u87 87),Z2015,Z2015⟩,⟨(R u26 Z2969 26),(R (R Z6150 u74 74) u108 108),(R u26 Z2969 26),(R u26 Z2969 26)⟩,⟨Z3729,Z6989,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3773,(R Z7028 u108 108),(R u65 Z21 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),Z4694,(R Z7762 u108 108),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z2061,(R Z5484 u87 87),Z2061,Z2061⟩,⟨(R u127 Z3050 127),Z6268,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4002 u72 72),(R Z7144 u74 74),(R u1 Z201 1)⟩,⟨Z1341,(R (R Z4857 u72 72) u96 96),Z1341,Z1341⟩,⟨(R u110 (R u106 Z2380 106) 110),(R Z5730 u96 96),(R u110 (R u106 Z2380 106) 110),(R u110 (R u106 Z2380 106) 110)⟩,⟨(R u110 Z3215 110),Z6512,(R u110 Z3215 110),(R u110 Z3215 110)⟩⟩,⟨⟨(R u15 Z513 15),Z4172,Z7442,(R u15 Z513 15)⟩,⟨(R u86 Z1546 86),(R Z4988 u120 120),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2570 113),Z5833,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3357,(R Z6678 u108 108),Z3357,Z3357⟩⟩,⟨⟨(R Z696 u46 46),(R Z4502 u120 120),Z7642,(R Z696 u46 46)⟩,⟨(R Z1868 u108 108),(R Z5127 u96 96),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2779 u22 22),Z6040,(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3614,Z6862,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3828,(R Z7071 u74 74),(R u18 (R u1 Z38 1) 18)⟩,⟨(R Z1075 u87 87),(R Z4726 u120 120),Z7816,(R Z1075 u87 87)⟩,⟨(R u106 Z2110 106),(R Z5600 u96 96),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3091,Z6402,Z3091,Z3091⟩⟩,⟨⟨Z262,(R Z4042 u72 72),(R Z7170 u74 74),Z262⟩,⟨Z1393,(R Z4878 u72 72),Z1393,Z1393⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R (R Z5758 u36 36) u102 102) u120 120),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3241 63),Z6558,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4334 u87 87) u102 102),Z7575,(R u79 Z557 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5013 u36 36),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2632 113),(R Z5870 u120 120),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3434,Z6711,Z3434,Z3434⟩⟩,⟨⟨(R u15 Z739 15),(R Z4548 u96 96),Z7664,(R u15 Z739 15)⟩,⟨(R Z1918 u102 102),(R Z5155 u36 36),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2871,Z6099,Z2871,Z2871⟩,⟨Z3647,(R Z6895 u74 74),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3873,(R Z7105 u74 74),(R u1 Z100 1)⟩,⟨(R u26 Z1238 26),(R Z4749 u72 72),(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨Z2198,(R Z5650 u120 120),Z2198,Z2198⟩,⟨(R Z3122 u108 108),Z6445,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4087 u102 102),Z7343,(R u79 Z341 79)⟩,⟨(R u84 Z1440 84),(R (R Z4901 u72 72) u120 120),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u49 Z2515 49),(R Z5784 u36 36),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3261 127),Z6592,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z612 u74 74),Z4422,Z7596,(R Z612 u74 74)⟩,⟨Z1765,Z5032,Z1765,Z1765⟩,⟨Z2687,Z5970,Z2687,Z2687⟩,⟨Z3489,(R Z6747 u74 74),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z757 79),(R Z4600 u102 102),(R Z7692 u108 108),(R u79 Z757 79)⟩,⟨(R Z1950 u46 46),Z5183,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u49 Z2932 49),(R Z6134 u74 74),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3691,Z6973,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3923,(R Z7122 u74 74),(R Z163 u36 36)⟩,⟨(R u26 (R u18 Z1290 18) 26),(R (R Z4808 u72 72) u87 87),(R u26 (R u18 Z1290 18) 26),(R u26 (R u18 Z1290 18) 26)⟩,⟨(R (R Z2263 u36 36) u42 42),(R (R (R Z5708 u36 36) u96 96) u102 102),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨(R u127 Z3166 127),(R Z6473 u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4132 u87 87),Z7411,(R u1 Z424 1)⟩,⟨Z1497,(R (R Z4955 u87 87) u96 96),Z1497,Z1497⟩,⟨(R u113 Z2537 113),(R Z5810 u102 102),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R (R Z3316 u96 96) u120 120),Z6642,(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨(R u79 Z647 79),Z4464,Z7620,(R u79 Z647 79)⟩,⟨Z1813,Z5056,Z1813,Z1813⟩,⟨(R u113 Z2738 113),Z6008,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3540,Z6818,Z3540,Z3540⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4636,Z7733,(R u113 (R u65 Z853 65) 113)⟩,⟨Z2027,(R (R Z5458 u87 87) u96 96),Z2027,Z2027⟩,⟨(R Z2986 u42 42),(R Z6159 u74 74),(R Z2986 u42 42),(R Z2986 u42 42)⟩,⟨Z3735,Z6994,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3795,(R Z7053 u74 74),(R u65 Z25 65)⟩,⟨(R u88 (R u84 Z1013 84) 88),Z4702,Z7774,(R u88 (R u84 Z1013 84) 88)⟩,⟨(R (R (R Z2080 u72 72) u102 102) u120 120),(R Z5497 u87 87),(R (R (R Z2080 u72 72) u102 102) u120 120),(R (R (R Z2080 u72 72) u102 102) u120 120)⟩,⟨(R u127 Z3061 127),Z6283,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4012 u36 36) u72 72),(R Z7150 u74 74),(R u65 Z225 65)⟩,⟨Z1361,(R (R Z4863 u36 36) u72 72),Z1361,Z1361⟩,⟨(R u110 (R u106 Z2387 106) 110),(R Z5741 u96 96),(R u110 (R u106 Z2387 106) 110),(R u110 (R u106 Z2387 106) 110)⟩,⟨(R u110 Z3220 110),Z6522,(R u110 Z3220 110),(R u110 Z3220 110)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4180 u120 120),Z7450,(R u15 Z524 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5000,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2593 u82 82),Z5853,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3375,(R Z6683 u108 108),Z3375,Z3375⟩⟩,⟨⟨(R u110 Z712 110),(R (R Z4514 u36 36) u96 96),Z7646,(R u110 Z712 110)⟩,⟨Z1873,(R Z5135 u120 120),Z1873,Z1873⟩,⟨Z2806,Z6064,Z2806,Z2806⟩,⟨Z3618,(R Z6877 u108 108),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3832,(R (R Z7077 u74 74) u108 108),(R u1 Z42 1)⟩,⟨(R u86 Z1111 86),(R Z4733 u72 72),Z7832,(R u86 Z1111 86)⟩,⟨(R u106 Z2116 106),(R (R Z5605 u96 96) u120 120),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3096,Z6410,Z3096,Z3096⟩⟩,⟨⟨(R Z272 u22 22),(R Z4062 u87 87),Z7297,(R Z272 u22 22)⟩,⟨(R u26 Z1398 26),(R Z4882 u72 72),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R Z2477 u46 46),(R Z5763 u36 36),(R Z2477 u46 46),(R Z2477 u46 46)⟩,⟨(R u127 Z3248 127),Z6564,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z574,(R Z4348 u87 87),Z7579,Z574⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5018 u36 36) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2636 113),Z5890,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3452,Z6730,Z3452,Z3452⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4556 u36 36) u102 102),Z7671,(R u79 Z744 79)⟩,⟨Z1923,(R Z5160 u102 102),Z1923,Z1923⟩,⟨(R Z2883 u24 24),(R Z6112 u74 74),(R Z2883 u24 24),(R Z2883 u24 24)⟩,⟨Z3663,(R Z6900 u74 74),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3877,(R Z7109 u74 74),(R u1 Z104 1)⟩,⟨(R u26 Z1245 26),(R (R Z4757 u72 72) u96 96),(R u26 Z1245 26),(R u26 Z1245 26)⟩,⟨Z2214,(R Z5658 u96 96),Z2214,Z2214⟩,⟨(R u63 Z3127 63),Z6451,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z366,Z4100,Z7355,Z366⟩,⟨Z1455,Z4908,Z1455,Z1455⟩,⟨(R u113 Z2525 113),(R Z5788 u36 36),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3266 63),Z6599,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z616 u108 108),(R Z4434 u102 102),Z7602,(R Z616 u108 108)⟩,⟨(R Z1787 u36 36),Z5043,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2694 u120 120),Z5984,(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3496,Z6792,Z3496,Z3496⟩⟩,⟨⟨(R u15 Z761 15),(R Z4607 u102 102),Z7699,(R u15 Z761 15)⟩,⟨Z1998,(R Z5439 u87 87),Z1998,Z1998⟩,⟨(R u113 Z2947 113),(R Z6139 u74 74),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3699,(R Z6977 u108 108),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3955,(R Z7127 u74 74),(R (R Z167 u20 20) u36 36)⟩,⟨(R u26 (R u18 Z1296 18) 26),(R (R Z4812 u72 72) u87 87),(R u26 (R u18 Z1296 18) 26),(R u26 (R u18 Z1296 18) 26)⟩,⟨Z2314,(R (R (R Z5714 u36 36) u96 96) u120 120),Z2314,Z2314⟩,⟨Z3195,Z6483,Z3195,Z3195⟩⟩,⟨⟨(R u65 Z447 65),Z4144,Z7420,(R u65 Z447 65)⟩,⟨Z1503,(R Z4960 u87 87),Z1503,Z1503⟩,⟨(R u49 Z2542 49),(R (R Z5814 u102 102) u120 120),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3320,Z6651,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z658 79),(R Z4471 u96 96),(R Z7626 u108 108),(R u79 Z658 79)⟩,⟨Z1845,(R (R Z5093 u87 87) u102 102),Z1845,Z1845⟩,⟨(R u113 Z2745 113),Z6018,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3572,(R Z6824 u108 108),Z3572,Z3572⟩⟩,⟨⟨Z917,Z4646,Z7742,Z917⟩,⟨Z2032,(R (R Z5462 u87 87) u96 96),Z2032,Z2032⟩,⟨(R u106 Z3005 106),(R Z6166 u74 74),(R u106 Z3005 106),(R u106 Z3005 106)⟩,⟨Z3756,Z6999,Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3762,(R Z7011 u108 108),(R u1 Z8 1)⟩,⟨(R (R Z940 u17 17) u20 20),Z4680,Z7751,(R (R Z940 u17 17) u20 20)⟩,⟨Z2040,(R (R Z5471 u36 36) u87 87),Z2040,Z2040⟩,⟨(R u63 Z3024 63),Z6244,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z182,(R Z3976 u72 72),(R (R Z7132 u74 74) u108 108),Z182⟩,⟨(R u26 (R u18 Z1302 18) 26),(R (R Z4838 u72 72) u96 96),(R u26 (R u18 Z1302 18) 26),(R u26 (R u18 Z1302 18) 26)⟩,⟨(R u110 Z2328 110),(R (R Z5720 u96 96) u102 102),(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨(R Z3202 u46 46),Z6492,(R Z3202 u46 46),(R Z3202 u46 46)⟩⟩,⟨⟨(R u26 Z462 26),(R Z4155 u102 102),Z7426,(R u26 Z462 26)⟩,⟨(R u26 Z1512 26),(R Z4980 u96 96),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u49 Z2547 49),(R Z5825 u120 120),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3326,Z6663,Z3326,Z3326⟩⟩,⟨⟨Z676,Z4482,Z7634,Z676⟩,⟨Z1854,(R Z5100 u87 87),Z1854,Z1854⟩,⟨Z2764,Z6024,Z2764,Z2764⟩,⟨Z3579,Z6836,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3811,(R Z7059 u74 74),(R u65 Z30 65)⟩,⟨Z1023,(R Z4712 u120 120),Z7801,Z1023⟩,⟨Z2096,(R Z5504 u87 87),Z2096,Z2096⟩,⟨Z3074,Z6292,Z3074,Z3074⟩⟩,⟨⟨(R u65 Z239 65),(R Z4026 u72 72),(R Z7157 u74 74),(R u65 Z239 65)⟩,⟨Z1370,(R (R Z4868 u72 72) u102 102),Z1370,Z1370⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5749 u96 96),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3232 63),Z6536,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4318 u87 87),Z7567,(R u79 Z543 79)⟩,⟨(R Z1628 u24 24),(R Z5006 u96 96),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2608 49),Z5859,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3395,Z6702,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z728 15),(R Z4530 u96 96),Z7652,(R u15 Z728 15)⟩,⟨Z1894,(R (R Z5145 u96 96) u120 120),Z1894,Z1894⟩,⟨(R u63 Z2826 63),(R Z6083 u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3635,(R Z6888 u74 74),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3859,(R Z7097 u74 74),(R u65 Z65 65)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R (R Z4741 u36 36) u72 72),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨(R u106 Z2170 106),(R Z5616 u36 36),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3110,Z6418,Z3110,Z3110⟩⟩,⟨⟨(R u15 Z302 15),Z4075,(R Z7327 u108 108),(R u15 Z302 15)⟩,⟨(R u26 Z1407 26),(R Z4893 u72 72),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2500,(R Z5777 u36 36),Z2500,Z2500⟩,⟨(R u127 Z3253 127),Z6579,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z583,(R Z4356 u87 87),Z7587,Z583⟩,⟨(R Z1735 u36 36),(R Z5024 u102 102),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R Z2670 u20 20) u36 36),Z5955,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3460,(R Z6738 u74 74),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z749 79),(R Z4582 u36 36),(R Z7681 u108 108),(R u79 Z749 79)⟩,⟨Z1931,Z5166,Z1931,Z1931⟩,⟨(R u49 Z2917 49),(R Z6122 u74 74),(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3680,Z6945,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3882,(R Z7115 u74 74),(R u65 Z127 65)⟩,⟨Z1274,(R Z4767 u72 72),Z1274,Z1274⟩,⟨(R Z2238 u108 108),(R Z5670 u36 36),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3151 127),Z6459,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z378 u24 24),(R Z4110 u120 120),Z7368,(R Z378 u24 24)⟩,⟨Z1471,Z4915,Z1471,Z1471⟩,⟨(R u113 Z2530 113),(R Z5794 u102 102),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3271 63),Z6620,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4450,Z7609,(R u15 Z622 15)⟩,⟨Z1797,Z5049,Z1797,Z1797⟩,⟨(R u49 Z2717 49),Z5995,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3506,Z6810,Z3506,Z3506⟩⟩,⟨⟨(R u15 Z766 15),(R Z4616 u102 102),(R Z7713 u108 108),(R u15 Z766 15)⟩,⟨Z2007,(R Z5450 u87 87),Z2007,Z2007⟩,⟨(R u113 Z2958 113),(R Z6146 u74 74),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3722,Z6983,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3767,Z7020,(R (R u1 Z18 1) u17 17)⟩,⟨(R Z969 u87 87),Z4688,Z7757,(R Z969 u87 87)⟩,⟨Z2050,(R (R (R Z5478 u87 87) u102 102) u120 120),Z2050,Z2050⟩,⟨(R u63 Z3037 63),Z6256,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z194,(R (R Z3992 u72 72) u87 87),(R Z7137 u74 74),Z194⟩,⟨(R u26 Z1307 26),(R (R (R Z4850 u72 72) u96 96) u102 102),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R u110 (R u106 Z2375 106) 110),(R (R Z5724 u96 96) u102 102),(R u110 (R u106 Z2375 106) 110),(R u110 (R u106 Z2375 106) 110)⟩,⟨Z3210,Z6500,Z3210,Z3210⟩⟩,⟨⟨(R u26 Z476 26),Z4166,Z7432,(R u26 Z476 26)⟩,⟨(R u86 Z1534 86),Z4985,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 (R u18 Z2551 18) 49),Z5830,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3352,Z6670,Z3352,Z3352⟩⟩,⟨⟨(R Z693 u46 46),Z4496,(R Z7638 u108 108),(R Z693 u46 46)⟩,⟨Z1863,(R Z5118 u102 102),Z1863,Z1863⟩,⟨(R Z2776 u22 22),(R Z6030 u74 74),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3593,Z6847,Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z35,Z3823,(R Z7066 u74 74),Z35⟩,⟨(R (R Z1048 u17 17) u22 22),Z4720,(R Z7810 u108 108),(R (R Z1048 u17 17) u22 22)⟩,⟨(R Z2105 u42 42),(R Z5508 u87 87),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3086,Z6343,Z3086,Z3086⟩⟩,⟨⟨Z251,(R Z4034 u72 72),(R (R Z7164 u74 74) u108 108),Z251⟩,⟨Z1389,(R (R Z4874 u72 72) u102 102),Z1389,Z1389⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z5755 u36 36) u102 102),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3238 63),Z6548,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4327 u87 87) u96 96),Z7571,(R u79 Z551 79)⟩,⟨Z1659,(R Z5010 u96 96),Z1659,Z1659⟩,⟨(R u113 Z2622 113),Z5864,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3417,Z6707,Z3417,Z3417⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4542 u96 96) u120 120),Z7660,(R u15 Z734 15)⟩,⟨Z1912,(R Z5152 u36 36),Z1912,Z1912⟩,⟨Z2860,Z6092,Z2860,Z2860⟩,⟨Z3642,(R Z6892 u74 74),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3864,(R Z7101 u74 74),(R u1 Z90 1)⟩,⟨(R Z1154 u24 24),(R Z4746 u72 72),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2191,Z5630,Z2191,Z2191⟩,⟨Z3119,Z6438,Z3119,Z3119⟩⟩,⟨⟨(R u15 Z315 15),(R Z4082 u36 36),(R Z7338 u108 108),(R u15 Z315 15)⟩,⟨(R u84 Z1428 84),(R (R Z4898 u72 72) u120 120),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u49 Z2511 49),(R Z5781 u36 36),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3257 127),(R Z6584 u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z590,(R Z4364 u87 87),Z7591,Z590⟩,⟨(R u106 Z1753 106),(R Z5028 u102 102),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2681,(R Z5960 u74 74),Z2681,Z2681⟩,⟨Z3465,(R (R Z6743 u74 74) u108 108),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z753 79),(R Z4590 u102 102),Z7688,(R u79 Z753 79)⟩,⟨Z1940,Z5171,Z1940,Z1940⟩,⟨(R u49 Z2927 49),(R Z6130 u74 74),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3688,Z6968,Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z146,Z3886,(R Z7119 u74 74),Z146⟩,⟨(R Z1285 u90 90),(R (R (R Z4803 u36 36) u72 72) u87 87),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2249,(R (R Z5677 u102 102) u120 120),Z2249,Z2249⟩,⟨(R u127 Z3163 127),Z6467,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4118,(R Z7391 u108 108),(R u1 Z414 1)⟩,⟨Z1494,Z4919,Z1494,Z1494⟩,⟨(R u113 Z2534 113),(R Z5805 u102 102),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3291 127),(R Z6634 u108 108),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z643,(R Z4458 u120 120),Z7615,Z643⟩,⟨Z1808,Z5053,Z1808,Z1808⟩,⟨(R u113 Z2731 113),Z6002,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3524,Z6815,Z3524,Z3524⟩⟩,⟨⟨(R u79 Z788 79),Z4630,(R Z7724 u108 108),(R u79 Z788 79)⟩,⟨Z2016,(R (R (R Z5454 u36 36) u87 87) u96 96),Z2016,Z2016⟩,⟨(R u26 Z2972 26),(R (R Z6151 u74 74) u108 108),(R u26 Z2972 26),(R u26 Z2972 26)⟩,⟨Z3730,Z6991,Z3730,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3774,(R Z7029 u108 108),(R u65 Z22 65)⟩,⟨(R u84 Z1004 84),Z4696,Z7766,(R u84 Z1004 84)⟩,⟨(R (R Z2077 u102 102) u120 120),(R Z5487 u87 87),(R (R Z2077 u102 102) u120 120),(R (R Z2077 u102 102) u120 120)⟩,⟨(R u127 Z3051 127),Z6271,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z4006 u72 72) u96 96),(R Z7146 u74 74),(R u1 Z211 1)⟩,⟨Z1349,(R (R Z4858 u72 72) u96 96),Z1349,Z1349⟩,⟨(R u110 (R u106 Z2381 106) 110),(R Z5738 u96 96),(R u110 (R u106 Z2381 106) 110),(R u110 (R u106 Z2381 106) 110)⟩,⟨Z3216,(R Z6514 u108 108),Z3216,Z3216⟩⟩,⟨⟨(R u15 Z517 15),Z4174,Z7443,(R u15 Z517 15)⟩,⟨(R (R Z1549 u90 90) u96 96),Z4989,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u113 Z2572 113),Z5834,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3359,(R Z6679 u108 108),Z3359,Z3359⟩⟩,⟨⟨(R Z697 u46 46),Z4506,Z7643,(R Z697 u46 46)⟩,⟨(R Z1869 u108 108),(R Z5128 u36 36),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u86 Z2788 86),Z6050,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3615,(R Z6864 u108 108),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3829,(R Z7072 u74 74),(R u1 Z39 1)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R Z4728 u120 120),(R Z7825 u108 108),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R u106 Z2112 106),(R Z5602 u96 96),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3092,Z6404,Z3092,Z3092⟩⟩,⟨⟨(R Z268 u22 22),(R Z4044 u72 72),(R Z7171 u74 74),(R Z268 u22 22)⟩,⟨Z1394,(R Z4879 u72 72),Z1394,Z1394⟩,⟨Z2454,(R (R Z5759 u36 36) u102 102),Z2454,Z2454⟩,⟨(R u63 Z3242 63),Z6559,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z562,(R (R Z4336 u87 87) u102 102),Z7576,Z562⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5015 u36 36),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2633 113),(R Z5872 u120 120),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3437,(R Z6713 u74 74),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z741 15),(R Z4550 u96 96),Z7665,(R u15 Z741 15)⟩,⟨(R Z1919 u102 102),(R Z5156 u36 36),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2880,(R Z6106 u74 74),Z2880,Z2880⟩,⟨Z3649,(R (R Z6896 u74 74) u108 108),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3874,(R Z7106 u74 74),(R u1 Z101 1)⟩,⟨(R u26 Z1239 26),(R Z4750 u72 72),(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨Z2199,(R (R Z5653 u36 36) u96 96),Z2199,Z2199⟩,⟨(R Z3123 u108 108),Z6446,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4088 u102 102),Z7350,(R u79 Z344 79)⟩,⟨(R (R Z1443 u90 90) u96 96),(R (R Z4902 u72 72) u120 120),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u49 Z2516 49),(R Z5785 u36 36),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3263 127),Z6595,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R Z4426 u96 96),Z7597,(R (R Z613 u74 74) u108 108)⟩,⟨Z1783,(R Z5033 u120 120),Z1783,Z1783⟩,⟨(R u84 Z2688 84),Z5978,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3491,(R Z6774 u108 108),Z3491,Z3491⟩⟩,⟨⟨Z758,(R Z4602 u102 102),Z7694,Z758⟩,⟨Z1977,(R Z5187 u120 120),Z1977,Z1977⟩,⟨(R u113 Z2940 113),(R Z6135 u74 74),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3694,Z6974,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z3931 u96 96),(R (R Z7123 u74 74) u108 108),(R (R Z164 u20 20) u36 36)⟩,⟨(R u26 Z1291 26),(R (R Z4809 u72 72) u87 87),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R (R Z2264 u36 36) u42 42),(R (R Z5711 u36 36) u96 96),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨Z3175,(R Z6474 u108 108),Z3175,Z3175⟩⟩,⟨⟨(R u1 Z426 1),Z4138,Z7412,(R u1 Z426 1)⟩,⟨Z1499,(R (R Z4956 u36 36) u87 87),Z1499,Z1499⟩,⟨(R u113 Z2538 113),(R (R Z5811 u102 102) u120 120),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3317,Z6644,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z648 79),Z4466,Z7622,(R u79 Z648 79)⟩,⟨Z1814,(R Z5090 u87 87),Z1814,Z1814⟩,⟨(R u113 Z2739 113),(R Z6010 u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3542,Z6819,Z3542,Z3542⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4638 u120 120),(R Z7736 u108 108),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2028,(R (R Z5459 u87 87) u96 96),Z2028,Z2028⟩,⟨(R u106 Z2994 106),(R Z6160 u74 74),(R u106 Z2994 106),(R u106 Z2994 106)⟩,⟨Z3738,Z6995,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3797,(R Z7055 u74 74),(R u65 Z26 65)⟩,⟨(R u88 (R u84 Z1014 84) 88),Z4704,Z7786,(R u88 (R u84 Z1014 84) 88)⟩,⟨(R (R Z2081 u72 72) u120 120),(R Z5498 u87 87),(R (R Z2081 u72 72) u120 120),(R (R Z2081 u72 72) u120 120)⟩,⟨(R u127 Z3062 127),Z6287,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4014 u72 72) u102 102),(R Z7151 u74 74),(R u65 Z226 65)⟩,⟨Z1362,(R (R Z4864 u36 36) u72 72),Z1362,Z1362⟩,⟨(R u110 Z2390 110),(R Z5742 u96 96),(R u110 Z2390 110),(R u110 Z2390 110)⟩,⟨Z3221,Z6524,Z3221,Z3221⟩⟩,⟨⟨(R u15 Z529 15),Z4182,Z7467,(R u15 Z529 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5001,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2594,(R Z5854 u120 120),Z2594,Z2594⟩,⟨Z3378,(R Z6684 u108 108),Z3378,Z3378⟩⟩,⟨⟨(R u110 Z713 110),(R (R Z4518 u96 96) u102 102),(R Z7647 u108 108),(R u110 Z713 110)⟩,⟨Z1885,Z5137,Z1885,Z1885⟩,⟨(R u63 Z2808 63),Z6068,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3619,Z6882,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3842,(R Z7079 u74 74),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R (R Z4736 u72 72) u87 87),(R Z7847 u108 108),(R u88 (R u86 Z1116 86) 88)⟩,⟨Z2121,(R Z5606 u96 96),Z2121,Z2121⟩,⟨Z3099,Z6411,Z3099,Z3099⟩⟩,⟨⟨(R u86 Z281 86),(R Z4064 u87 87),Z7306,(R u86 Z281 86)⟩,⟨Z1400,(R Z4889 u72 72),Z1400,Z1400⟩,⟨(R Z2478 u46 46),(R Z5764 u36 36),(R Z2478 u46 46),(R Z2478 u46 46)⟩,⟨(R u127 Z3249 127),Z6566,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z578,(R Z4350 u87 87),Z7581,Z578⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5019 u36 36),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2647,Z5930,Z2647,Z2647⟩,⟨Z3454,(R Z6733 u74 74),Z3454,Z3454⟩⟩,⟨⟨(R u79 Z745 79),(R Z4574 u36 36),Z7672,(R u79 Z745 79)⟩,⟨Z1925,(R Z5161 u102 102),Z1925,Z1925⟩,⟨(R Z2884 u24 24),(R Z6117 u74 74),(R Z2884 u24 24),(R Z2884 u24 24)⟩,⟨Z3665,Z6921,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3878,(R Z7110 u74 74),(R u65 Z115 65)⟩,⟨Z1247,(R (R Z4758 u36 36) u72 72),Z1247,Z1247⟩,⟨Z2229,(R Z5659 u96 96),Z2229,Z2229⟩,⟨(R u63 Z3128 63),Z6452,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z374 u24 24),Z4102,(R Z7357 u108 108),(R Z374 u24 24)⟩,⟨Z1464,Z4909,Z1464,Z1464⟩,⟨(R u113 Z2526 113),(R Z5790 u102 102),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3267 63),Z6600,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R Z4436 u102 102),Z7604,(R (R Z617 u74 74) u108 108)⟩,⟨(R Z1788 u36 36),(R Z5044 u120 120),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2700,Z5988,Z2700,Z2700⟩,⟨Z3498,Z6806,Z3498,Z3498⟩⟩,⟨⟨(R u15 Z762 15),(R Z4608 u102 102),Z7706,(R u15 Z762 15)⟩,⟨Z2001,(R (R Z5440 u87 87) u120 120),Z2001,Z2001⟩,⟨(R u113 Z2952 113),(R Z6140 u74 74),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3701,Z6979,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3959,(R Z7128 u74 74),(R u84 Z175 84)⟩,⟨(R u26 (R u18 Z1297 18) 26),(R (R Z4827 u72 72) u96 96),(R u26 (R u18 Z1297 18) 26),(R u26 (R u18 Z1297 18) 26)⟩,⟨(R Z2317 u46 46),(R (R Z5715 u36 36) u96 96),(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨(R Z3198 u46 46),Z6487,(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4146 u96 96),Z7422,(R u65 Z449 65)⟩,⟨Z1504,(R Z4962 u87 87),Z1504,Z1504⟩,⟨(R u49 Z2543 49),(R (R Z5815 u102 102) u120 120),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3321,Z6652,Z3321,Z3321⟩⟩,⟨⟨(R u79 Z659 79),(R Z4472 u96 96),Z7630,(R u79 Z659 79)⟩,⟨Z1847,(R Z5094 u87 87),Z1847,Z1847⟩,⟨Z2750,Z6019,Z2750,Z2750⟩,⟨Z3574,Z6827,Z3574,Z3574⟩⟩,⟨⟨Z934,Z4648,(R Z7743 u108 108),Z934⟩,⟨Z2033,(R (R Z5463 u87 87) u96 96),Z2033,Z2033⟩,⟨(R u106 Z3008 106),(R Z6167 u74 74),(R u106 Z3008 106),(R u106 Z3008 106)⟩,⟨Z3758,Z7001,Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3763,Z7013,(R u1 Z9 1)⟩,⟨(R (R Z941 u17 17) u20 20),(R Z4682 u120 120),Z7752,(R (R Z941 u17 17) u20 20)⟩,⟨Z2044,(R (R Z5472 u36 36) u87 87),Z2044,Z2044⟩,⟨(R u63 Z3025 63),Z6248,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u84 Z183 84),(R Z3978 u72 72),(R Z7134 u74 74),(R u84 Z183 84)⟩,⟨(R u26 (R u18 Z1303 18) 26),(R Z4845 u72 72),(R u26 (R u18 Z1303 18) 26),(R u26 (R u18 Z1303 18) 26)⟩,⟨(R u110 Z2329 110),(R (R Z5721 u96 96) u102 102),(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨(R Z3203 u46 46),Z6495,(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨(R u26 Z465 26),(R Z4156 u102 102),Z7428,(R u26 Z465 26)⟩,⟨(R u26 Z1513 26),(R Z4981 u36 36),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u49 (R u18 Z2548 18) 49),Z5826,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3327,Z6664,Z3327,Z3327⟩⟩,⟨⟨Z682,Z4490,Z7635,Z682⟩,⟨Z1856,(R Z5101 u87 87),Z1856,Z1856⟩,⟨Z2765,Z6026,Z2765,Z2765⟩,⟨Z3585,Z6838,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3813,(R Z7061 u74 74),(R u65 Z31 65)⟩,⟨Z1037,Z4714,Z7802,Z1037⟩,⟨Z2099,(R Z5505 u87 87),Z2099,Z2099⟩,⟨Z3079,(R Z6330 u108 108),Z3079,Z3079⟩⟩,⟨⟨Z244,(R Z4028 u72 72),(R (R Z7158 u74 74) u108 108),Z244⟩,⟨Z1371,(R (R Z4870 u72 72) u102 102),Z1371,Z1371⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z5750 u96 96) u120 120),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3234 63),Z6539,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4320 u87 87),Z7568,(R u79 Z544 79)⟩,⟨Z1629,(R Z5007 u96 96),Z1629,Z1629⟩,⟨(R u49 Z2609 49),(R Z5860 u120 120),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3397,Z6703,Z3397,Z3397⟩⟩,⟨⟨(R u15 Z730 15),(R Z4534 u96 96),(R Z7655 u108 108),(R u15 Z730 15)⟩,⟨Z1896,(R Z5146 u96 96),Z1896,Z1896⟩,⟨(R u127 Z2846 127),(R Z6084 u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3637,(R Z6889 u74 74),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3860,(R Z7098 u74 74),(R u65 Z68 65)⟩,⟨Z1141,(R (R Z4742 u72 72) u102 102),Z1141,Z1141⟩,⟨(R u110 (R u106 Z2179 106) 110),(R Z5619 u102 102),(R u110 (R u106 Z2179 106) 110),(R u110 (R u106 Z2179 106) 110)⟩,⟨Z3112,Z6426,Z3112,Z3112⟩⟩,⟨⟨(R u15 Z305 15),Z4076,Z7331,(R u15 Z305 15)⟩,⟨(R u26 Z1410 26),(R Z4894 u72 72),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R Z2505 u108 108),(R Z5778 u36 36),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨(R u127 Z3254 127),Z6580,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z585,(R (R Z4358 u87 87) u120 120),Z7588,Z585⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5025 u102 102),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R (R Z2671 u20 20) u36 36),Z5956,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3462,(R Z6739 u74 74),Z3462,Z3462⟩⟩,⟨⟨(R u79 Z750 79),(R Z4584 u36 36),Z7685,(R u79 Z750 79)⟩,⟨Z1934,Z5167,Z1934,Z1934⟩,⟨(R u49 Z2920 49),(R Z6123 u74 74),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3682,Z6959,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3883,(R Z7116 u74 74),(R u65 Z129 65)⟩,⟨Z1280,(R (R Z4800 u72 72) u87 87),Z1280,Z1280⟩,⟨(R Z2240 u108 108),(R Z5671 u36 36),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3152 127),Z6460,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z379 u24 24),(R Z4112 u120 120),Z7369,(R Z379 u24 24)⟩,⟨Z1478,Z4916,Z1478,Z1478⟩,⟨(R u113 Z2531 113),(R Z5802 u102 102),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3272 63),Z6623,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z630 15),Z4452,Z7611,(R u15 Z630 15)⟩,⟨Z1798,Z5050,Z1798,Z1798⟩,⟨(R u49 Z2718 49),Z5996,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3517,Z6811,Z3517,Z3517⟩⟩,⟨⟨(R u15 Z767 15),(R Z4618 u102 102),Z7716,(R u15 Z767 15)⟩,⟨Z2009,(R (R Z5451 u87 87) u120 120),Z2009,Z2009⟩,⟨Z2965,(R Z6147 u74 74),Z2965,Z2965⟩,⟨Z3725,Z6986,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3769,Z7021,(R u65 Z19 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),Z4690,(R Z7760 u108 108),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R Z2051 u36 36),(R (R Z5479 u87 87) u102 102),(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨(R u127 Z3045 127),Z6260,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z199 1),(R Z3998 u72 72),(R (R Z7140 u74 74) u108 108),(R u1 Z199 1)⟩,⟨(R u26 (R u18 Z1308 18) 26),(R (R Z4855 u72 72) u96 96),(R u26 (R u18 Z1308 18) 26),(R u26 (R u18 Z1308 18) 26)⟩,⟨(R u110 Z2377 110),(R Z5727 u96 96),(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨(R u110 Z3211 110),Z6503,(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩,⟨⟨(R Z481 u42 42),Z4168,Z7433,(R Z481 u42 42)⟩,⟨(R u86 Z1535 86),Z4986,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2568 113),Z5831,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3353,Z6671,Z3353,Z3353⟩⟩,⟨⟨(R Z694 u46 46),Z4498,Z7640,(R Z694 u46 46)⟩,⟨(R Z1865 u108 108),Z5125,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R Z2777 u22 22),(R Z6031 u74 74),(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3595,Z6855,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3826,(R Z7067 u74 74),(R u1 Z36 1)⟩,⟨(R u86 Z1057 86),(R Z4722 u120 120),(R Z7811 u108 108),(R u86 Z1057 86)⟩,⟨(R Z2107 u42 42),(R (R Z5598 u36 36) u96 96),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3087,Z6346,Z3087,Z3087⟩⟩,⟨⟨Z258,(R Z4036 u72 72),(R (R Z7165 u74 74) u108 108),Z258⟩,⟨Z1390,(R (R Z4875 u72 72) u102 102),Z1390,Z1390⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z5756 u36 36) u102 102),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3239 63),(R Z6551 u108 108),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4328 u87 87) u96 96),Z7572,(R u79 Z555 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5011 u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2623 113),Z5865,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3418,Z6708,Z3418,Z3418⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4544 u96 96) u120 120),Z7661,(R u15 Z735 15)⟩,⟨Z1913,(R Z5153 u36 36),Z1913,Z1913⟩,⟨Z2862,Z6094,Z2862,Z2862⟩,⟨Z3644,(R Z6893 u74 74),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3866,(R (R Z7102 u74 74) u108 108),(R u1 Z91 1)⟩,⟨Z1235,(R Z4747 u72 72),Z1235,Z1235⟩,⟨Z2192,Z5643,Z2192,Z2192⟩,⟨(R Z3120 u108 108),Z6440,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4084 u36 36),Z7340,(R u15 Z318 15)⟩,⟨(R u84 Z1429 84),(R Z4899 u72 72),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u49 Z2512 49),(R Z5782 u36 36),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u127 Z3258 127),Z6590,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z599,(R Z4366 u87 87),(R Z7592 u108 108),Z599⟩,⟨(R u106 Z1758 106),Z5030,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u84 Z2682 84),Z5967,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3467,(R Z6745 u74 74),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z754 79),(R Z4592 u102 102),Z7690,(R u79 Z754 79)⟩,⟨Z1943,Z5178,Z1943,Z1943⟩,⟨(R u49 Z2929 49),(R Z6131 u74 74),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3689,Z6970,Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z152,(R Z3895 u72 72),(R Z7120 u74 74),Z152⟩,⟨(R Z1286 u90 90),(R (R (R Z4804 u72 72) u87 87) u102 102),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2252,Z5700,Z2252,Z2252⟩,⟨(R u127 Z3164 127),Z6471,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4120,Z7396,(R u1 Z415 1)⟩,⟨Z1495,Z4920,Z1495,Z1495⟩,⟨(R u113 Z2535 113),(R Z5806 u102 102),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3293 127),(R Z6635 u108 108),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4460 u120 120),Z7617,(R u79 Z645 79)⟩,⟨Z1809,(R Z5054 u120 120),Z1809,Z1809⟩,⟨(R u113 Z2732 113),Z6006,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3525,Z6816,Z3525,Z3525⟩⟩,⟨⟨(R u79 Z791 79),Z4632,(R Z7726 u108 108),(R u79 Z791 79)⟩,⟨Z2024,(R (R (R Z5455 u87 87) u96 96) u102 102),Z2024,Z2024⟩,⟨(R u26 Z2978 26),(R (R Z6152 u74 74) u108 108),(R u26 Z2978 26),(R u26 Z2978 26)⟩,⟨Z3732,Z6992,Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3793,(R Z7030 u108 108),(R u65 Z23 65)⟩,⟨(R u84 Z1005 84),(R Z4698 u120 120),Z7767,(R u84 Z1005 84)⟩,⟨(R (R Z2078 u72 72) u102 102),(R Z5495 u87 87),(R (R Z2078 u72 72) u102 102),(R (R Z2078 u72 72) u102 102)⟩,⟨(R u127 Z3056 127),Z6272,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4008 u72 72) u96 96),(R (R Z7147 u74 74) u108 108),(R u1 Z213 1)⟩,⟨Z1355,(R (R (R Z4859 u36 36) u72 72) u102 102),Z1355,Z1355⟩,⟨(R u110 Z2384 110),(R Z5739 u96 96),(R u110 Z2384 110),(R u110 Z2384 110)⟩,⟨(R u110 Z3217 110),(R Z6515 u108 108),(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩,⟨⟨(R u15 Z518 15),Z4176,Z7444,(R u15 Z518 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z4991 u96 96),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2573 113),(R Z5835 u120 120),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3372,(R Z6680 u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u110 Z706 110),Z4508,Z7644,(R u110 Z706 110)⟩,⟨(R Z1870 u108 108),(R Z5129 u102 102),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u86 Z2797 86),Z6054,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3616,Z6868,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3830,(R Z7073 u74 74),(R u1 Z40 1)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z4730,(R Z7826 u108 108),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u106 Z2113 106),(R Z5603 u96 96),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3093,Z6407,Z3093,Z3093⟩⟩,⟨⟨Z269,(R Z4046 u72 72),(R Z7172 u74 74),Z269⟩,⟨(R u26 Z1395 26),(R (R Z4880 u72 72) u120 120),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R Z2475 u46 46),(R (R Z5760 u36 36) u102 102),(R Z2475 u46 46),(R Z2475 u46 46)⟩,⟨(R u63 Z3244 63),Z6560,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z565,(R Z4340 u87 87),Z7577,Z565⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5016 u36 36),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2634 113),Z5874,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3445,Z6718,Z3445,Z3445⟩⟩,⟨⟨(R u79 Z742 79),(R Z4552 u96 96),Z7666,(R u79 Z742 79)⟩,⟨(R Z1920 u102 102),(R Z5157 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2881 u24 24),(R Z6107 u74 74),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3651,(R Z6898 u74 74),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3875,(R Z7107 u74 74),(R u1 Z102 1)⟩,⟨(R u26 Z1241 26),(R (R Z4753 u72 72) u87 87),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2204,(R (R Z5654 u96 96) u102 102),Z2204,Z2204⟩,⟨Z3124,Z6447,Z3124,Z3124⟩⟩,⟨⟨Z354,Z4092,Z7351,Z354⟩,⟨Z1447,(R Z4903 u72 72),Z1447,Z1447⟩,⟨(R u49 Z2518 49),(R (R Z5786 u36 36) u120 120),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3264,Z6596,Z3264,Z3264⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R Z4428 u96 96),Z7598,(R (R Z614 u74 74) u108 108)⟩,⟨Z1785,Z5034,Z1785,Z1785⟩,⟨(R u84 Z2689 84),Z5982,(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3493,Z6778,Z3493,Z3493⟩⟩,⟨⟨(R u15 Z759 15),(R Z4604 u102 102),Z7696,(R u15 Z759 15)⟩,⟨Z1978,Z5189,Z1978,Z1978⟩,⟨(R u113 Z2943 113),(R Z6136 u74 74),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3696,Z6975,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z3939 u102 102),(R Z7125 u74 74),(R (R Z165 u20 20) u36 36)⟩,⟨(R u26 (R u18 Z1293 18) 26),(R (R (R Z4810 u72 72) u87 87) u120 120),(R u26 (R u18 Z1293 18) 26),(R u26 (R u18 Z1293 18) 26)⟩,⟨(R (R Z2266 u36 36) u42 42),(R (R Z5712 u36 36) u96 96),(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨Z3177,(R Z6476 u108 108),Z3177,Z3177⟩⟩,⟨⟨Z429,Z4140,Z7413,Z429⟩,⟨Z1500,(R (R Z4957 u87 87) u102 102),Z1500,Z1500⟩,⟨(R u113 Z2540 113),(R Z5812 u102 102),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3318,Z6646,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z656 79),Z4468,(R Z7624 u108 108),(R u79 Z656 79)⟩,⟨Z1815,(R (R Z5091 u87 87) u96 96),Z1815,Z1815⟩,⟨(R u113 Z2743 113),(R Z6011 u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3543,Z6821,Z3543,Z3543⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4640 u120 120),Z7739,(R u113 (R u65 Z857 65) 113)⟩,⟨Z2029,(R (R Z5460 u87 87) u96 96),Z2029,Z2029⟩,⟨(R u106 Z2997 106),(R Z6163 u74 74),(R u106 Z2997 106),(R u106 Z2997 106)⟩,⟨Z3739,(R Z6996 u108 108),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3799,(R Z7056 u74 74),(R u65 Z27 65)⟩,⟨(R u88 (R u84 Z1015 84) 88),Z4706,(R Z7790 u108 108),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R (R (R Z2082 u72 72) u102 102) u120 120),(R Z5499 u87 87),(R (R (R Z2082 u72 72) u102 102) u120 120),(R (R (R Z2082 u72 72) u102 102) u120 120)⟩,⟨(R u127 Z3063 127),Z6288,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4016 u72 72) u102 102),(R (R Z7153 u74 74) u108 108),(R u65 Z227 65)⟩,⟨Z1364,(R (R (R Z4865 u36 36) u72 72) u120 120),Z1364,Z1364⟩,⟨(R u110 (R u106 Z2393 106) 110),(R Z5743 u96 96),(R u110 (R u106 Z2393 106) 110),(R u110 (R u106 Z2393 106) 110)⟩,⟨(R u110 Z3222 110),Z6531,(R u110 Z3222 110),(R u110 Z3222 110)⟩⟩,⟨⟨(R u15 Z530 15),Z4184,Z7473,(R u15 Z530 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5002 u36 36) u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2597 49),Z5855,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3380,(R Z6686 u108 108),Z3380,Z3380⟩⟩,⟨⟨(R u110 Z717 110),(R (R Z4519 u96 96) u102 102),Z7649,(R u110 Z717 110)⟩,⟨Z1886,(R (R Z5138 u36 36) u96 96),Z1886,Z1886⟩,⟨(R u63 Z2811 63),Z6074,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3620,Z6883,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3847,(R Z7081 u74 74),(R u1 Z44 1)⟩,⟨(R u88 (R u86 Z1117 86) 88),(R Z4738 u72 72),(R Z7848 u108 108),(R u88 (R u86 Z1117 86) 88)⟩,⟨Z2135,(R Z5607 u96 96),Z2135,Z2135⟩,⟨Z3101,Z6412,Z3101,Z3101⟩⟩,⟨⟨(R u86 Z290 86),Z4070,Z7320,(R u86 Z290 86)⟩,⟨Z1401,(R Z4890 u72 72),Z1401,Z1401⟩,⟨Z2479,(R (R Z5765 u36 36) u120 120),Z2479,Z2479⟩,⟨(R u127 Z3250 127),Z6567,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z579,(R Z4352 u87 87),(R Z7583 u108 108),Z579⟩,⟨Z1712,(R Z5020 u36 36),Z1712,Z1712⟩,⟨Z2652,(R Z5934 u108 108),Z2652,Z2652⟩,⟨Z3455,(R Z6735 u74 74),Z3455,Z3455⟩⟩,⟨⟨(R u79 Z746 79),(R Z4576 u36 36),Z7677,(R u79 Z746 79)⟩,⟨Z1927,(R (R Z5162 u102 102) u120 120),Z1927,Z1927⟩,⟨(R Z2885 u24 24),(R Z6118 u74 74),(R Z2885 u24 24),(R Z2885 u24 24)⟩,⟨Z3668,Z6922,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3879,(R Z7111 u74 74),(R u65 Z116 65)⟩,⟨Z1248,(R (R Z4759 u72 72) u102 102),Z1248,Z1248⟩,⟨Z2235,(R (R Z5660 u96 96) u120 120),Z2235,Z2235⟩,⟨(R u63 Z3136 63),Z6453,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z375,Z4104,Z7360,Z375⟩,⟨Z1465,(R Z4910 u96 96),Z1465,Z1465⟩,⟨(R u113 Z2527 113),(R Z5791 u102 102),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3268 63),Z6603,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z618,Z4438,Z7605,Z618⟩,⟨(R Z1789 u36 36),Z5045,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2705 49),Z5991,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3500,Z6807,Z3500,Z3500⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4610 u102 102) u120 120),(R Z7707 u108 108),(R u15 Z763 15)⟩,⟨Z2002,(R Z5441 u87 87),Z2002,Z2002⟩,⟨(R u113 Z2953 113),(R Z6142 u74 74),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3703,Z6980,Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z176,(R Z3963 u120 120),(R Z7129 u74 74),Z176⟩,⟨(R u26 Z1298 26),(R Z4834 u72 72),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R Z2318 u46 46),(R (R Z5716 u36 36) u96 96),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3199,Z6488,Z3199,Z3199⟩⟩,⟨⟨(R u65 Z450 65),(R Z4148 u96 96),Z7423,(R u65 Z450 65)⟩,⟨(R u26 Z1506 26),(R (R Z4963 u87 87) u120 120),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2544 49),(R Z5816 u102 102),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3323,(R Z6655 u108 108),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z660 79),(R Z4474 u36 36),Z7631,(R u79 Z660 79)⟩,⟨Z1848,(R Z5096 u87 87),Z1848,Z1848⟩,⟨Z2753,Z6020,Z2753,Z2753⟩,⟨Z3575,Z6828,Z3575,Z3575⟩⟩,⟨⟨Z935,Z4674,Z7745,Z935⟩,⟨Z2034,(R (R (R Z5464 u36 36) u87 87) u102 102),Z2034,Z2034⟩,⟨(R Z3013 u90 90),(R Z6168 u74 74),(R Z3013 u90 90),(R Z3013 u90 90)⟩,⟨Z3759,Z7007,Z3759,Z3759⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33462 ok33462)
