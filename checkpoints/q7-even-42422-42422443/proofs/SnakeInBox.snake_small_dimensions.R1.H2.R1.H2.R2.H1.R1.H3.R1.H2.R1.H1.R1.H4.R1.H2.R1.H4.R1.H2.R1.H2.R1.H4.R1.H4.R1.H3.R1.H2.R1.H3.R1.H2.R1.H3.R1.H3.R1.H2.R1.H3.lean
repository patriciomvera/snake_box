import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s31738 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309867) (lf 7748461263454904713252) (lf 90117)) (node (lf 4362346525) (lf 7526974227183351070744) (lf 4362346525) (lf 4362346525)) (node (lf 8634058123378647646346) (lf 8043708269816829296716) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 131957033582820) (lf 1044956072647655516) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 2751602697) (lf 3342685) (lf 8707691958588081111082) (lf 2751602697)) (node (lf 837765199679471754) (lf 9150548914451132366872) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1089988771729391762) (lf 860278797419986952) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1657395039200706664) (lf 9002776794681489833992) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 1224996691971784712) (lf 83568521404440) (lf 9002956971651933814852) (lf 1224996691971784712)) (node (lf 135802102669463) (lf 918834384642424872) (lf 135802102669463) (lf 135802102669463)) (node (lf 104576584825608357357895706) (lf 1004413777510744084) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 136905775554793) (lf 8560036924712169029644) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 101715631349909) (lf 1135020366734786638) (lf 101715631349909) (lf 101715631349909)) (node (lf 1441222253865320504) (lf 1117010363385823276) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 942183) (lf 1004418177570586674) (lf 942183) (lf 942183)) (node (lf 2023615) (lf 6789167512429386874900) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1335435) (lf 3277113) (lf 8560199067492894195748) (lf 1335435)) (node (lf 352291) (lf 83569326489624) (lf 352291) (lf 352291)) (node (lf 15906480331) (lf 963883575726997582) (lf 15906480331) (lf 15906480331)) (node (lf 16846250155) (lf 6124949611188743929864) (lf 16846250155) (lf 16846250155))) (node (node (lf 10403029131) (lf 3244397) (lf 7305793456577180106802) (lf 10403029131)) (node (lf 16040452267) (lf 85768349745180) (lf 16040452267) (lf 16040452267)) (node (lf 7852433477) (lf 1004418174752014344) (lf 7852433477) (lf 7852433477)) (node (lf 7852679219) (lf 8560172030501967134728) (lf 7852679219) (lf 7852679219))) (node (node (lf 10134659219) (lf 89620667334684) (lf 9003074068540780544074) (lf 10134659219)) (node (lf 35737953443865) (lf 1135019264605519912) (lf 35737953443865) (lf 35737953443865)) (node (lf 53332555817045) (lf 1004410480049553444) (lf 53332555817045) (lf 53332555817045)) (node (lf 8255135803) (lf 7748461250260765179916) (lf 8255135803) (lf 8255135803))) (node (node (lf 14698111123) (lf 136350381572192) (lf 14698111123) (lf 14698111123)) (node (lf 5704884293) (lf 864791189650931766) (lf 5704884293) (lf 5704884293)) (node (lf 1876069) (lf 1062950674377728056) (lf 1876069) (lf 1876069)) (node (lf 17249018097) (lf 7305793440084505690132) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 10000343173) (lf 3227973) (lf 8707664934791293583398) (lf 10000343173)) (node (lf 30239724216359) (lf 819738701508034584) (lf 30239724216359) (lf 30239724216359)) (node (lf 1695823) (lf 1080983764853276756) (lf 1695823) (lf 1695823)) (node (lf 139104396091621) (lf 7305577260705321746440) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 81000833945388945089052676) (lf 3449251) (lf 7453367412465659838520) (lf 81000833945388945089052676)) (node (lf 32439284424723) (lf 9150449837458353291292) (lf 32439284424723) (lf 32439284424723)) (node (lf 999917328870719638) (lf 801717705861644300) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 13724936103172250681428) (lf 9003056017858387312648) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 10182981046451145187332) (lf 112161125400620) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1116998273120780440) (lf 864791188308672556) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 68725718556749) (lf 1004396186532397094) (lf 68725718556749) (lf 68725718556749)) (node (lf 139105067245805) (lf 8707773006888699510796) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 121506840682645) (lf 918813493921382416) (lf 121506840682645) (lf 121506840682645)) (node (lf 963883583311200390) (lf 981886979388637242) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15906676933) (lf 1098986069003329604) (lf 15906676933) (lf 15906676933)) (node (lf 3375377) (lf 8707854076080038838292) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4765048839) (lf 3490127) (lf 8707755006783841157158) (lf 4765048839)) (node (lf 31338833174537) (lf 8855355973274968883224) (lf 31338833174537) (lf 31338833174537)) (node (lf 131955221430416) (lf 1080983764853325914) (lf 131955221430416) (lf 131955221430416)) (node (lf 16175194319) (lf 9002749773083725561864) (lf 16175194319) (lf 16175194319))) (node (node (lf 1171471) (lf 819744752043212816) (lf 8560280143281303289912) (lf 1171471)) (node (lf 1515669) (lf 981870487116922908) (lf 1515669) (lf 1515669)) (node (lf 6510256153) (lf 1044912086343999500) (lf 6510256153) (lf 6510256153)) (node (lf 16712130803) (lf 6567779557548658819084) (lf 16712130803) (lf 16712130803))) (node (node (lf 14429642899) (lf 981884785264377910) (lf 14429642899) (lf 14429642899)) (node (lf 16980074653) (lf 963882476215304236) (lf 16980074653) (lf 16980074653)) (node (lf 1135028616763637916) (lf 1099000915765919782) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 1056879) (lf 7231862348601457147924) (lf 1056879) (lf 1056879))) (node (node (lf 1319067) (lf 927820694518611984) (lf 1319067) (lf 1319067)) (node (lf 58829979639883) (lf 981890277923520576) (lf 58829979639883) (lf 58829979639883)) (node (lf 16577781959) (lf 1004418179181199434) (lf 16577781959) (lf 16577781959)) (node (lf 3473695) (lf 7305676355290286866468) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 155659) (lf 3522861) (lf 9002839860469435924516) (lf 155659)) (node (lf 6509830169) (lf 8043483061248158040088) (lf 6509830169) (lf 6509830169)) (node (lf 59928551710789) (lf 112156629172300) (lf 59928551710789) (lf 59928551710789)) (node (lf 1925227) (lf 1062972122370768988) (lf 1925227) (lf 1925227))) (node (node (lf 684626317392527492) (lf 3473761) (lf 8707746001783609655338) (lf 684626317392527492)) (node (lf 8633913991695749628042) (lf 9298140881439586730008) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5704933445) (lf 860288693024784392) (lf 5704933445) (lf 5704933445)) (node (lf 1974511) (lf 8117369107938839773192) (lf 1974511) (lf 1974511))) (node (node (lf 88520417976457) (lf 981874339165716504) (lf 8707908145663846449220) (lf 88520417976457)) (node (lf 7010591510958326464662) (lf 918839882200645672) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138003542139083) (lf 1004423673115541524) (lf 138003542139083) (lf 138003542139083)) (node (lf 141303956283577) (lf 7231889365801174908940) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 720660063086346376) (lf 10939531348) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 17248559289) (lf 131948912312364) (lf 17248559289) (lf 17248559289)) (node (lf 1925349) (lf 1098983324385181746) (lf 1925349) (lf 1925349)) (node (lf 2105473) (lf 7305712375291212873748) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1089541) (lf 3440955) (lf 8707809048879858073636) (lf 1089541)) (node (lf 1400995) (lf 918817891967926296) (lf 1400995) (lf 1400995)) (node (lf 130305886871693) (lf 1117005965339295822) (lf 130305886871693) (lf 130305886871693)) (node (lf 68727060930667) (lf 7231754255613330292744) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 13624270987) (lf 3285391) (lf 9002893911361545863218) (lf 13624270987)) (node (lf 8781505959233624260750) (lf 981870486713892892) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51132995510293) (lf 1044909887320743944) (lf 51132995510293) (lf 51132995510293)) (node (lf 7718199347) (lf 8560181037701221892104) (lf 7718199347) (lf 7718199347))) (node (node (lf 14161207443) (lf 10939105320) (lf 8707908158857985982556) (lf 14161207443)) (node (lf 11511308765289750265880) (lf 6443139112) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 51133398294605) (lf 909817291058266148) (lf 51133398294605) (lf 51133398294605)) (node (lf 16980598971) (lf 9002839847275296391180) (lf 16980598971) (lf 16980598971))) (node (node (lf 1286173) (lf 684626313834856464) (lf 1286173) (lf 1286173)) (node (lf 112163408068740) (lf 918834385179476022) (lf 112163408068740) (lf 112163408068740)) (node (lf 7047258149) (lf 1004411581708681284) (lf 7047258149) (lf 7047258149)) (node (lf 3187075) (lf 8560172037099036901396) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074117765) (lf 3162439) (lf 7748461264554416341030) (lf 11074117765)) (node (lf 88859811120682653817520134) (lf 837753100017549336) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13893198023) (lf 136347495694420) (lf 13893198023) (lf 13893198023)) (node (lf 1135039063399416036) (lf 8559955857719852957704) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 86321394720907) (lf 3391869) (lf 8707746009480191049784) (lf 86321394720907)) (node (lf 12550856883) (lf 918820092333621276) (lf 12550856883) (lf 12550856883)) (node (lf 6510272597) (lf 1004403881369075724) (lf 6510272597) (lf 6510272597)) (node (lf 139104933028083) (lf 6272559594774731063308) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 86321931657349) (lf 5637693484) (lf 86321931657349) (lf 86321931657349)) (node (lf 12550824107) (lf 1116992771199516716) (lf 12550824107) (lf 12550824107)) (node (lf 105181121531399715726983244) (lf 1004410480183771174) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 16980599021) (lf 8707809035685718540300) (lf 16980599021) (lf 16980599021))) (node (node (lf 121506572181645) (lf 79170474704912) (lf 121506572181645) (lf 121506572181645)) (node (lf 581701) (lf 963872581281824826) (lf 581701) (lf 581701)) (node (lf 15369543845) (lf 945864779774967878) (lf 15369543845) (lf 15369543845)) (node (lf 3522833) (lf 9003074038853966594068) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13355786375) (lf 3277139) (lf 8560280133385698639910) (lf 13355786375)) (node (lf 57728185999397) (lf 7896134288639582126104) (lf 57728185999397) (lf 57728185999397)) (node (lf 1728595) (lf 1117024657037197408) (lf 1728595) (lf 1728595)) (node (lf 16040911055) (lf 8117315064743311228936) (lf 16040911055) (lf 16040911055))) (node (node (lf 9731956875) (lf 89619862028304) (lf 9003056044246666379320) (lf 9731956875)) (node (lf 16443187349) (lf 9150666010240467468316) (lf 16443187349) (lf 16443187349)) (node (lf 991329) (lf 1098955282677751820) (lf 991329) (lf 991329)) (node (lf 16577880279) (lf 7453223273088327909388) (lf 16577880279) (lf 16577880279))) (node (node (lf 7896026202252887867526) (lf 1135007172595253302) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 2072733) (lf 1117004865827602476) (lf 2072733) (lf 2072733)) (node (lf 794719) (lf 1004410480452206634) (lf 794719) (lf 794719)) (node (lf 909407) (lf 8117306064141126238228) (lf 909407) (lf 909407))) (node (node (lf 1826977) (lf 1080943082922999824) (lf 1826977) (lf 1826977)) (node (lf 99740291179273090748661770) (lf 8043744292016778559552) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1908841) (lf 1044946171204460618) (lf 1908841) (lf 1908841)) (node (lf 3195173) (lf 8560054952304818077732) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1106053) (lf 3522863) (lf 8117450188125295378468) (lf 1106053)) (node (lf 10805813401) (lf 9297861658262689251352) (lf 10805813401) (lf 10805813401)) (node (lf 59928551710733) (lf 963882476886474828) (lf 59928551710733) (lf 59928551710733)) (node (lf 7181262891) (lf 1062977062656868447) (lf 7181262891) (lf 7181262891))) (node (node (lf 83572548509828) (lf 3162467) (lf 8707809052178392956970) (lf 83572548509828)) (node (lf 59926403915789) (lf 9150666008041444212760) (lf 59926403915789) (lf 59926403915789)) (node (lf 64327672045651) (lf 882780300131205128) (lf 64327672045651) (lf 64327672045651)) (node (lf 1974509) (lf 7305739390291907379208) (lf 1974509) (lf 1974509))) (node (node (lf 1187981) (lf 1116999920173121560) (lf 8707908146763358076998) (lf 1187981)) (node (lf 9076653868811560468630) (lf 1116998268757737512) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 120410684874907) (lf 1062972117538930708) (lf 120410684874907) (lf 120410684874907)) (node (lf 9445854497302812360888) (lf 9002776796880513089548) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 828750302635262088) (lf 136352529055828) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 581699) (lf 1135043453861691436) (lf 581699) (lf 581699)) (node (lf 1925351) (lf 1004410481391730744) (lf 1925351) (lf 1925351)) (node (lf 8658067521) (lf 7231952420594004721684) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 4630585349) (lf 3375425) (lf 9003001990056021557284) (lf 4630585349)) (node (lf 10773096719422698307588) (lf 1080947480969183256) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 15906611405) (lf 1117005965339394126) (lf 15906611405) (lf 15906611405)) (node (lf 68727060930605) (lf 8559919828922833928200) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 7453250302387237781643) (lf 3457393) (lf 8560235103986494619698) (lf 7453250302387237781643)) (node (lf 16174817425) (lf 819740899725983772) (lf 16174817425) (lf 16174817425)) (node (lf 5839151175) (lf 1098953083654496264) (lf 5839151175) (lf 5839151175)) (node (lf 16443662515) (lf 9002920909869565952008) (lf 16443662515) (lf 16443662515))) (node (node (lf 1220629) (lf 10939433000) (lf 1220629) (lf 1220629)) (node (lf 16711622839) (lf 117654187327528) (lf 16711622839) (lf 16711622839)) (node (lf 51133398229021) (lf 1004423674189283364) (lf 51133398229021) (lf 51133398229021)) (node (lf 16846119099) (lf 8560172032700990390284) (lf 16846119099) (lf 16846119099))) (node (node (lf 10478164982626875818004) (lf 702640712344371216) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1630279) (lf 1116992771199762486) (lf 1630279) (lf 1630279)) (node (lf 7852564549) (lf 1004418178778546244) (lf 7852564549) (lf 7852564549)) (node (lf 3293443) (lf 9002902902068126203924) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221798021) (lf 3162443) (lf 9002839861568947552294) (lf 13221798021)) (node (lf 819750800901554310) (lf 8043645190834743672856) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13893165199) (lf 1135043453861691476) (lf 13893165199) (lf 13893165199)) (node (lf 1135039063399366860) (lf 6272631650169745866760) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 112710479126669) (lf 3383707) (lf 8707755016679445807160) (lf 112710479126669)) (node (lf 12416606357) (lf 963856087936303132) (lf 12416606357) (lf 12416606357)) (node (lf 794711) (lf 1004411577950584844) (lf 794711) (lf 794711)) (node (lf 16980582645) (lf 7453151215494289850380) (lf 16980582645) (lf 16980582645))) (node (node (lf 702645114753925252) (lf 131952334995500) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 16845856923) (lf 927847081589604396) (lf 16845856923) (lf 16845856923)) (node (lf 105181121517887267174711324) (lf 1004413778718703654) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 17249050861) (lf 9003001976861882023948) (lf 17249050861) (lf 17249050861))) (node (node (lf 270351) (lf 7084369458605781860368) (lf 270351) (lf 270351)) (node (lf 581641) (lf 918839882737614912) (lf 581641) (lf 581641)) (node (lf 7047274535) (lf 1044943978019749958) (lf 7047274535) (lf 7047274535)) (node (lf 3293461) (lf 7453232293481722200100) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13355901063) (lf 3342681) (lf 6789203553321033809962) (lf 13355901063)) (node (lf 1400875) (lf 981868287690965016) (lf 1400875) (lf 1400875)) (node (lf 63228026183699) (lf 122610311200831) (lf 63228026183699) (lf 63228026183699)) (node (lf 1974385) (lf 6567806576947399835656) (lf 1974385) (lf 1974385))) (node (node (lf 13892706443) (lf 1116982327450206224) (lf 8707755023276515573828) (lf 13892706443)) (node (lf 16443023509) (lf 112155286667304) (lf 16443023509) (lf 16443023509)) (node (lf 12691900407449786155032) (lf 1004393986301149204) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 16577650871) (lf 8707601870102859120652) (lf 16577650871) (lf 16577650871))) (node (node (lf 3825410069) (lf 927847087293972544) (lf 3825410069) (lf 3825410069)) (node (lf 516151) (lf 119852807913516) (lf 516151) (lf 516151)) (node (lf 1827035) (lf 1004423674591936554) (lf 1827035) (lf 1827035)) (node (lf 2105583) (lf 6272640663966070390804) (lf 2105583) (lf 2105583))) (node (node (lf 1826971) (lf 981863890047156240) (lf 1826971) (lf 1826971)) (node (lf 129206509478091) (lf 9298122889031309770816) (lf 129206509478091) (lf 129206509478091)) (node (lf 66528037642281) (lf 1098989367538212938) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326245) (lf 7453286336677250744356) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1138823) (lf 3326259) (lf 8560181053094384680996) (lf 1138823)) (node (lf 12953329817) (lf 918817891967893528) (lf 12953329817) (lf 12953329817)) (node (lf 59929625468941) (lf 1080976068271931468) (lf 59929625468941) (lf 59929625468941)) (node (lf 15906726059) (lf 1099008059235991647) (lf 15906726059) (lf 15906726059))) (node (node (lf 5033271307) (lf 3342691) (lf 9003074050948594499626) (lf 5033271307)) (node (lf 11142328850567594852366) (lf 864776894657396764) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 64327135158293) (lf 1004411577682149384) (lf 64327135158293) (lf 64327135158293)) (node (lf 2105585) (lf 9002839845076273135624) (lf 2105585) (lf 2105585))) (node (node (lf 1204243) (lf 819744752848519196) (lf 8560280153176907939914) (lf 1204243)) (node (lf 66524816023607) (lf 981896874993221672) (lf 66524816023607) (lf 66524816023607)) (node (lf 8191345281055680184474) (lf 1004396186398179364) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1153058410180968632) (lf 9002812825677532119052) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 10537361555) (lf 119853210615843) (lf 10537361555) (lf 10537361555)) (node (lf 1630403) (lf 1116988373153251374) (lf 1630403) (lf 1630403)) (node (lf 1925315) (lf 990893079265796152) (lf 1925315) (lf 1925315)) (node (lf 8657969217) (lf 8117396136133673811988) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 2483200005) (lf 3506497) (lf 6789167522324991524902) (lf 2483200005)) (node (lf 10773348923200854310916) (lf 7084369463003828371480) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 121509793800333) (lf 1080981565829988436) (lf 121509793800333) (lf 121509793800333)) (node (lf 110016382146554406048989228) (lf 6272559592575707807752) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 42333143965709) (lf 3178869) (lf 8707908135768241799218) (lf 42333143965709)) (node (lf 131954281660560) (lf 837755299040804892) (lf 131954281660560) (lf 131954281660560)) (node (lf 118211661586583) (lf 738667311078342668) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846315699) (lf 8560280116893024223240) (lf 16846315699) (lf 16846315699))) (node (node (lf 83418980732527781374738436) (lf 136350381572136) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12953526425) (lf 136347495694376) (lf 12953526425) (lf 12953526425)) (node (lf 53332555767837) (lf 1062939679261450276) (lf 53332555767837) (lf 53332555767837)) (node (lf 68727329366109) (lf 8707754992490189996044) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 121506572230805) (lf 9297861653864642740240) (lf 121506572230805) (lf 121506572230805)) (node (lf 98531217821735768159698950) (lf 8043645209526441345082) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16443580645) (lf 1044942872669577284) (lf 16443580645) (lf 16443580645)) (node (lf 3178765) (lf 8117513229723985657876) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4764803079) (lf 3293515) (lf 8560172046994641551398) (lf 4764803079)) (node (lf 8486322024707295297670) (lf 9298023787849274884120) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16174932113) (lf 9298140915524447191126) (lf 16174932113) (lf 16174932113)) (node (lf 7584210991) (lf 7453223270889304653832) (lf 7584210991) (lf 7584210991))) (node (node (lf 918813498284261508) (lf 102265520676922) (lf 8707773031077955321912) (lf 918813498284261508)) (node (lf 12013838485) (lf 1116978477548601372) (lf 12013838485) (lf 12013838485)) (node (lf 712729) (lf 1004418175020449804) (lf 712729) (lf 712729)) (node (lf 8121147447) (lf 8707529812508821061644) (lf 8121147447) (lf 8121147447))) (node (node (lf 10268893319) (lf 95668451147822) (lf 10268893319) (lf 10268893319)) (node (lf 12953542813) (lf 1080969471201902636) (lf 12953542813) (lf 12953542813)) (node (lf 139103053652125) (lf 1044940128051331110) (lf 139103053652125) (lf 139103053652125)) (node (lf 16980549853) (lf 6125057704176870785044) (lf 16980549853) (lf 16980549853))) (node (node (lf 188431) (lf 9150449830861283524624) (lf 188431) (lf 188431)) (node (lf 7046995977) (lf 9150503900445091135552) (lf 7046995977) (lf 7046995977)) (node (lf 15638257863) (lf 1062972120894373958) (lf 15638257863) (lf 15638257863)) (node (lf 3473693) (lf 9002758795676143108132) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1677795335) (lf 3178845) (lf 7453313361573549899818) (lf 1677795335)) (node (lf 90068884478223274941366282) (lf 1134990677303263256) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 102158438020455122562727954) (lf 1004384089891045384) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13577380161132323242088) (lf 7453250292487068925960) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 7600842263877932630150) (lf 107212584615960) (lf 9002920942854914785348) (lf 7600842263877932630150)) (node (lf 93696104730989123407757334) (lf 131948911886376) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 51133398212635) (lf 1004410478975811604) (lf 51133398212635) (lf 51133398212635)) (node (lf 8121131113) (lf 6789149493632830849036) (lf 8121131113) (lf 8121131113))) (node (node (lf 84122774184073) (lf 112155823800355) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564855) (lf 138546787287084) (lf 1564855) (lf 1564855)) (node (lf 843877) (lf 1099000916034355242) (lf 843877) (lf 843877)) (node (lf 2056431) (lf 7748380189865518874644) (lf 2056431) (lf 2056431))) (node (node (lf 8191210140627507527822) (lf 1134986279256850448) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 120410416439435) (lf 1135012667535917120) (lf 120410416439435) (lf 120410416439435)) (node (lf 136905372803303) (lf 1044950569250971730) (lf 136905372803303) (lf 136905372803303)) (node (lf 3424553) (lf 9002812838871671652388) (lf 3424553) (lf 3424553)))))) (node (node (node (node (node (lf 155653) (lf 3326251) (lf 8117396144929766834212) (lf 155653)) (node (lf 6509830173) (lf 7600761203478323494936) (lf 6509830173) (lf 6509830173)) (node (lf 8634058124478159274122) (lf 927853679867445324) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 136355080093924) (lf 1044956066809110620) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 2751668233) (lf 3318163) (lf 9002839863767970807850) (lf 2751668233)) (node (lf 1053944579064422562) (lf 9298122867041077215256) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1089990970752647314) (lf 747672311309844488) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 132507192107241) (lf 7231925392399170682888) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1224996691971768328) (lf 107212584943640) (lf 8560280149878373056580) (lf 1224996691971768328)) (node (lf 100617327796375) (lf 100061195714600) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510733439179) (lf 945837291984273428) (lf 121510733439179) (lf 121510733439179)) (node (lf 136905775554745) (lf 8707610877302113878028) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 101715094446217) (lf 117653516222531) (lf 101715094446217) (lf 101715094446217)) (node (lf 11806492703664705568800) (lf 119853210615852) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 942187) (lf 1004423675128807474) (lf 942187) (lf 942187)) (node (lf 1958111) (lf 8560054943508725055508) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1597579) (lf 3309881) (lf 8707773020082839044132) (lf 1597579)) (node (lf 417827) (lf 1080947480969150488) (lf 417827) (lf 417827)) (node (lf 13758980237) (lf 981897974504915022) (lf 13758980237) (lf 13758980237)) (node (lf 15772246187) (lf 6272523563778688778248) (lf 15772246187) (lf 15772246187))) (node (node (lf 11476770955) (lf 3260781) (lf 7453367409167124955186) (lf 11476770955)) (node (lf 11745419407) (lf 1116978477548240924) (lf 11745419407) (lf 11745419407)) (node (lf 5704818709) (lf 990866691188293640) (lf 5704818709) (lf 5704818709)) (node (lf 7986896947) (lf 8707745983091911983112) (lf 7986896947) (lf 7986896947))) (node (node (lf 10403094675) (lf 981874339434151964) (lf 8707854110164899299410) (lf 10403094675)) (node (lf 66524816023593) (lf 113256140750888) (lf 66524816023593) (lf 66524816023593)) (node (lf 53332555817037) (lf 891817740586237988) (lf 53332555817037) (lf 53332555817037)) (node (lf 16980599027) (lf 8117396131735627300876) (lf 16980599027) (lf 16980599027))) (node (node (lf 14698111115) (lf 136352529055840) (lf 14698111115) (lf 14698111115)) (node (lf 97926681115943859833552900) (lf 864791190456238134) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315726437) (lf 1062972119954849848) (lf 7315726437) (lf 7315726437)) (node (lf 17249018049) (lf 7453367392674450538516) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 11074084997) (lf 3260741) (lf 9002812839971183280166) (lf 11074084997)) (node (lf 56628003282983) (lf 9150404799263056248856) (lf 56628003282983) (lf 56628003282983)) (node (lf 43435743043599) (lf 1117012562409111636) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104396091597) (lf 7453151213295266594824) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 81000834017446539126980612) (lf 3187075) (lf 7748515317645549535288) (lf 81000834017446539126980612)) (node (lf 63225878470707) (lf 9298023790048298139676) (lf 63225878470707) (lf 63225878470707)) (node (lf 1108007568553951382) (lf 1004400582834143244) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 13724918087124272316500) (lf 9003074032256896827400) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 86321931657363) (lf 113260637044780) (lf 86321931657363) (lf 86321931657363)) (node (lf 1531963) (lf 100061195714604) (lf 1531963) (lf 1531963)) (node (lf 51132995575837) (lf 1004400584578973734) (lf 51132995575837) (lf 51132995575837)) (node (lf 139105067245789) (lf 9002920912068589207564) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10805813389) (lf 79171279978512) (lf 10805813389) (lf 10805813389)) (node (lf 1035941177349128326) (lf 102261024522298) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15906676901) (lf 1099000917779185732) (lf 15906676901) (lf 15906676901)) (node (lf 3408145) (lf 9003001981259928535060) (lf 3408145) (lf 3408145)))) (node (node (node (lf 9597689991) (lf 3162451) (lf 8560199068592405823526) (lf 9597689991)) (node (lf 57728185999399) (lf 9150503878454858579992) (lf 57728185999399) (lf 57728185999399)) (node (lf 131955221430416) (lf 1117012562409160794) (lf 131955221430416) (lf 131955221430416)) (node (lf 16175194287) (lf 6272640657369000624136) (lf 16175194287) (lf 16175194287))) (node (node (lf 3154255887) (lf 837759150552727568) (lf 8707854095871248138296) (lf 3154255887)) (node (lf 2007225) (lf 9298140883638609985564) (lf 2007225) (lf 2007225)) (node (lf 991317) (lf 1044957718492545036) (lf 991317) (lf 991317)) (node (lf 16712130791) (lf 6789140486433576091660) (lf 16712130791) (lf 16712130791))) (node (node (lf 12282159239) (lf 100066497658934) (lf 12282159239) (lf 12282159239)) (node (lf 1581213) (lf 981896874993221676) (lf 1581213) (lf 1581213)) (node (lf 1135028616763637916) (lf 828755794152849450) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 1056863) (lf 7305649324896429572116) (lf 1056863) (lf 1056863))) (node (node (lf 1319063) (lf 963849490866536464) (lf 1319063) (lf 1319063)) (node (lf 50033081278475) (lf 105559559405632) (lf 50033081278475) (lf 50033081278475)) (node (lf 16577781927) (lf 990902975072010314) (lf 16577781927) (lf 16577781927)) (node (lf 3490079) (lf 7453250307880231714852) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 286739) (lf 3359023) (lf 7305793448880598712356) (lf 286739)) (node (lf 4362346513) (lf 702645111196188696) (lf 4362346513) (lf 4362346513)) (node (lf 42336231399437) (lf 1117004865827668044) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449976939) (lf 1098999263142862940) (lf 7449976939) (lf 7449976939))) (node (node (lf 79174032212100) (lf 3490145) (lf 9002893906963499352106) (lf 79174032212100)) (node (lf 24741897609229) (lf 1080947480969609240) (lf 24741897609229) (lf 24741897609229)) (node (lf 7852433491) (lf 828737104602660872) (lf 7852433491) (lf 7852433491)) (node (lf 16175177961) (lf 8707664918298619166728) (lf 16175177961) (lf 16175177961))) (node (node (lf 9731940489) (lf 89620398997528) (lf 9003056050843736145988) (lf 9731940489)) (node (lf 9076653869361651925158) (lf 105558753935400) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510733373595) (lf 1044916484390510612) (lf 121510733373595) (lf 121510733373595)) (node (lf 136905641238713) (lf 7305676342096147333132) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 828750302635278484) (lf 13087014996) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1581217) (lf 136347495694380) (lf 1581217) (lf 1581217)) (node (lf 1990885) (lf 1099000916571226162) (lf 1990885) (lf 1990885)) (node (lf 8658067577) (lf 7453286327881157722132) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 872488965) (lf 3506491) (lf 9002956954059747770404) (lf 872488965)) (node (lf 1466531) (lf 83568521216024) (lf 1466531) (lf 1466531)) (node (lf 14832738501) (lf 963883576398102606) (lf 14832738501) (lf 14832738501)) (node (lf 68726792478765) (lf 7305541231908302716936) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 11476885643) (lf 3375473) (lf 9002902918560800620594) (lf 11476885643)) (node (lf 12953444497) (lf 85768349777948) (lf 12953444497) (lf 12953444497)) (node (lf 64327672045589) (lf 1044957718224109576) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577896691) (lf 8707754990291166740488) (lf 16577896691) (lf 16577896691))) (node (node (lf 12013756563) (lf 105564055535656) (lf 9003074078436385194076) (lf 12013756563)) (node (lf 11511308769138242289688) (lf 131948912214056) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 68725718605909) (lf 1004413778584485924) (lf 68725718605909) (lf 68725718605909)) (node (lf 16846315739) (lf 7305793435686459179020) (lf 16846315739) (lf 16846315739))) (node (node (lf 15944730714125) (lf 7895891089861657165840) (lf 15944730714125) (lf 15944730714125)) (node (lf 1026932878448541828) (lf 9150503894947532996662) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7852630117) (lf 909834883244310596) (lf 7852630117) (lf 7852630117)) (node (lf 3219847) (lf 8707745989688981749780) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221601413) (lf 3211591) (lf 8117396146029278461990) (lf 13221601413)) (node (lf 100617059360903) (lf 7527136356769936703512) (lf 100617059360903) (lf 100617059360903)) (node (lf 16040714443) (lf 138546787385428) (lf 16040714443) (lf 16040714443)) (node (lf 1080994218402152652) (lf 8707529810309797806088) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 112709673787531) (lf 3416479) (lf 9002893914660080746552) (lf 112709673787531)) (node (lf 12282388627) (lf 9298077833243826683932) (lf 12282388627) (lf 12282388627)) (node (lf 712789) (lf 882782499154460684) (lf 712789) (lf 712789)) (node (lf 16712114419) (lf 6567707499954620760076) (lf 16712114419) (lf 16712114419))) (node (node (lf 10537345173) (lf 117658683621420) (lf 10537345173) (lf 10537345173)) (node (lf 12550824091) (lf 102260219002924) (lf 12550824091) (lf 12550824091)) (node (lf 105180088500219139439820828) (lf 891803992060379174) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 16980599005) (lf 9002956940865608237068) (lf 16980599005) (lf 16980599005))) (node (node (lf 14832345237) (lf 963849490866208784) (lf 14832345237) (lf 14832345237)) (node (lf 7047012421) (lf 981886979791339578) (lf 7047012421) (lf 7047012421)) (node (lf 9003074085041038983332) (lf 1004418178912763974) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3178773) (lf 6272640672762163413028) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11208351879) (lf 3293523) (lf 8707854085975643488294) (lf 11208351879)) (node (lf 57727112224777) (lf 927825092565123096) (lf 57727112224777) (lf 57727112224777)) (node (lf 50033618231379) (lf 1135039055815114848) (lf 50033618231379) (lf 50033618231379)) (node (lf 16040911023) (lf 8560036922513145774088) (lf 16040911023) (lf 16040911023))) (node (node (lf 11745239183) (lf 963859940119330832) (lf 9003074058645175894072) (lf 11745239183)) (node (lf 1351829) (lf 9298275991627431346204) (lf 1351829) (lf 1351829)) (node (lf 794649) (lf 1099000914021089292) (lf 794649) (lf 794649)) (node (lf 16577880247) (lf 7748371178268217606156) (lf 16577880247) (lf 16577880247))) (node (node (lf 1253401) (lf 864793393975787578) (lf 1253401) (lf 1253401)) (node (lf 138551351525532) (lf 963883575726948396) (lf 138551351525532) (lf 138551351525532)) (node (lf 778331) (lf 1004411579963850794) (lf 778331) (lf 778331)) (node (lf 115457138689183988937637950) (lf 8560027921910960783380) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1269911) (lf 1116971880478834704) (lf 1269911) (lf 1269911)) (node (lf 99740291233316286277107722) (lf 963875879816708160) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 66527500754985) (lf 1044957722653294666) (lf 66527500754985) (lf 66527500754985)) (node (lf 3227941) (lf 9002776810074652622884) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1138821) (lf 3162419) (lf 8560172045895129923620) (lf 1138821)) (node (lf 10805813393) (lf 83565836828696) (lf 10805813393) (lf 10805813393)) (node (lf 59929625468997) (lf 9150548943038434689100) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040960235) (lf 1062977070374420584) (lf 16040960235) (lf 16040960235))) (node (node (lf 1138699) (lf 3228003) (lf 8707854088174666743850) (lf 1138699)) (node (lf 1351104630041640972) (lf 9298239960631389061144) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 51132995624981) (lf 1004410478170505224) (lf 51132995624981) (lf 51132995624981)) (node (lf 17248952553) (lf 8117396129536604045320) (lf 17248952553) (lf 17248952553))) (node (node (lf 10805715081) (lf 1134996726496591896) (lf 9003056051943247773766) (lf 10805715081)) (node (lf 1515577) (lf 1135012667535654952) (lf 1515577) (lf 1515577)) (node (lf 138003407855771) (lf 1098983322371915796) (lf 138003407855771) (lf 138003407855771)) (node (lf 1153058410315284664) (lf 6789203536828359393292) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 3959660571) (lf 117658683703382) (lf 3959660571) (lf 3959660571)) (node (lf 614467) (lf 7896125293534955274286) (lf 614467) (lf 614467)) (node (lf 1990887) (lf 891813887665029176) (lf 1990887) (lf 1990887)) (node (lf 8658034785) (lf 7305739396888977145876) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1409392645) (lf 3408193) (lf 8707908128071660404772) (lf 1409392645)) (node (lf 10773348923201055662114) (lf 1116976278525018136) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 14832738445) (lf 1135020364117311566) (lf 14832738445) (lf 14832738445)) (node (lf 62129722466349) (lf 8707493781512778776584) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1155085) (lf 3482023) (lf 9002956961756329164850) (lf 1155085)) (node (lf 12886327440) (lf 819740900531290140) (lf 12886327440) (lf 12886327440)) (node (lf 5839151127) (lf 1099000913752653832) (lf 5839151127) (lf 5839151127)) (node (lf 16577880275) (lf 8560235080896750436360) (lf 16577880275) (lf 16577880275))) (node (node (lf 15944596496403) (lf 117658683621416) (lf 15944596496403) (lf 15944596496403)) (node (lf 106115288719513) (lf 1117010363385823272) (lf 106115288719513) (lf 106115288719513)) (node (lf 68725718605853) (lf 1044940127917113380) (lf 68725718605853) (lf 68725718605853)) (node (lf 2072701) (lf 8707745985290935238668) (lf 2072701) (lf 2072701))) (node (node (lf 10478164982626875817996) (lf 8043483056850111528976) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 5839118407) (lf 963870382258569270) (lf 5839118407) (lf 5839118407)) (node (lf 7852564517) (lf 990899676537126980) (lf 7852564517) (lf 7852564517)) (node (lf 3318163) (lf 8560199058696801173524) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7231862348606289805445) (lf 3195211) (lf 7305793449980110340134) (lf 7231862348606289805445)) (node (lf 1035927981531652258) (lf 864774697781821464) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8781650092016033906830) (lf 981902372954128470) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1957999) (lf 6789140484234552836104) (lf 1957999) (lf 1957999))) (node (node (lf 112710479093893) (lf 3408255) (lf 9002902921859335503928) (lf 112710479093893)) (node (lf 1466533) (lf 981870486714220572) (lf 1466533) (lf 1466533)) (node (lf 8120967255) (lf 909804096918732812) (lf 8120967255) (lf 8120967255)) (node (lf 16712114405) (lf 7748299120674179547148) (lf 16712114405) (lf 16712114405))) (node (node (lf 3691192343) (lf 136350381572140) (lf 3691192343) (lf 3691192343)) (node (lf 102816351084699) (lf 105558753935404) (lf 102816351084699) (lf 102816351084699)) (node (lf 139103053766861) (lf 1004418176765280294) (lf 139103053766861) (lf 139103053766861)) (node (lf 17249050845) (lf 8707908114877520871436) (lf 17249050845) (lf 17249050845))) (node (node (lf 778273) (lf 9150404794865009737744) (lf 778273) (lf 778273)) (node (lf 7047012361) (lf 7896125303430559924288) (lf 7047012361) (lf 7047012361)) (node (lf 6912794663) (lf 1044943972181205062) (lf 6912794663) (lf 6912794663)) (node (lf 3326229) (lf 8117315080136474017828) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13356032135) (lf 3440987) (lf 8560090984400371990570) (lf 13356032135)) (node (lf 32438747504683) (lf 83569326850072) (lf 32438747504683) (lf 32438747504683)) (node (lf 102158438020456222141603906) (lf 127558314950719) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 62129856946281) (lf 6789167505832317108232) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11745222791) (lf 1134996725959720976) (lf 8117477227315245695044) (lf 11745222791)) (node (lf 1098979476094877844) (lf 5637505064) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 1794139) (lf 1004396185324437524) (lf 1794139) (lf 1794139)) (node (lf 9150697582724241866934) (lf 9002749775282748817420) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 2214797321) (lf 981890282822516800) (lf 2214797321) (lf 2214797321)) (node (lf 516143) (lf 6443139116) (lf 516143) (lf 516143)) (node (lf 1827031) (lf 1044940128319766570) (lf 1827031) (lf 1827031)) (node (lf 2105567) (lf 6789149498030877360148) (lf 2105567) (lf 2105567))) (node (node (lf 1237135) (lf 9298140877041540218896) (lf 1237135) (lf 1237135)) (node (lf 129207314784459) (lf 981890278326222912) (lf 129207314784459) (lf 129207314784459)) (node (lf 7584161833) (lf 1099000918181838922) (lf 7584161833) (lf 7584161833)) (node (lf 3162407) (lf 8117369123332002562084) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1204359) (lf 3424567) (lf 8707755005684329529380) (lf 1204359)) (node (lf 864779649611399312) (lf 927825091356852248) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 12249124504285601153036) (lf 1117004865827766348) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16040943819) (lf 1099008066416705644) (lf 16040943819) (lf 16040943819))) (node (node (lf 2885804043) (lf 3211625) (lf 7231952437086679138354) (lf 2885804043)) (node (lf 11142328850567594819598) (lf 918820090991149084) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 6241820741) (lf 909801897895477256) (lf 6241820741) (lf 6241820741)) (node (lf 1990771) (lf 7305793433487435923464) (lf 1990771) (lf 1990771))) (node (node (lf 3422724115) (lf 837759151358033948) (lf 8707854105766852788298) (lf 3422724115)) (node (lf 31339772715033) (lf 112156629106728) (lf 31339772715033) (lf 31339772715033)) (node (lf 9224371956933029609626) (lf 1004400584444756004) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056315) (lf 7231952416195958210572) (lf 2056315) (lf 2056315))) (node (node (lf 10537361547) (lf 119857706958938) (lf 10537361547) (lf 10537361547)) (node (lf 1663171) (lf 963865984212058158) (lf 1663171) (lf 1663171)) (node (lf 1925283) (lf 1004423675531460664) (lf 1925283) (lf 1925283)) (node (lf 8657838145) (lf 8560117993903508357140) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 4630683653) (lf 3522881) (lf 8560054953404329705510) (lf 4630683653)) (node (lf 15369281669) (lf 7527091320773662916632) (lf 15369281669) (lf 15369281669)) (node (lf 130305886822541) (lf 1117010363385823316) (lf 130305886822541) (lf 130305886822541)) (node (lf 110016824868412175078228012) (lf 6567707497755597504520) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 42334217707533) (lf 3277173) (lf 9003056040948131495986) (lf 42334217707533)) (node (lf 131954281660560) (lf 864776895999770652) (lf 131954281660560) (lf 131954281660560)) (node (lf 135804116164759) (lf 747674510333100044) (lf 135804116164759) (lf 135804116164759)) (node (lf 16309182643) (lf 8707854069482969071624) (lf 16309182643) (lf 16309182643))) (node (node (lf 10182981046451145187346) (lf 100066497314860) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 16711688377) (lf 138546787385384) (lf 16711688377) (lf 16711688377)) (node (lf 68725987057741) (lf 1062972118612672548) (lf 68725987057741) (lf 68725987057741)) (node (lf 14020102025499227619436) (lf 9002902897670079692812) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 10537361549) (lf 79167790317584) (lf 10537361549) (lf 10537361549)) (node (lf 127008023109831) (lf 864793389479493690) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638241477) (lf 1044957722250641476) (lf 15638241477) (lf 15638241477)) (node (lf 3244301) (lf 8707809040083765051412) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2617368583) (lf 3342667) (lf 8707745999584586399782) (lf 2617368583)) (node (lf 31338833174565) (lf 918817892505059352) (lf 31338833174565) (lf 31338833174565)) (node (lf 16174915729) (lf 1080981565830070358) (lf 16174915729) (lf 16174915729)) (node (lf 7449731119) (lf 8117306057544056471560) (lf 7449731119) (lf 7449731119))) (node (node (lf 918820095555379338) (lf 734172510832263184) (lf 9002920936257845018680) (lf 918820095555379338)) (node (lf 16443138213) (lf 1134992876326518812) (lf 16443138213) (lf 16443138213)) (node (lf 8120885273) (lf 990868890211549196) (lf 8120885273) (lf 8120885273)) (node (lf 7986896951) (lf 9002677717688710758412) (lf 7986896951) (lf 7986896951))) (node (node (lf 12282175639) (lf 837769597188259894) (lf 12282175639) (lf 12282175639)) (node (lf 16980123835) (lf 1116998268757737516) (lf 16980123835) (lf 16980123835)) (node (lf 138553297944780) (lf 1062940778773078054) (lf 138553297944780) (lf 138553297944780)) (node (lf 16980484317) (lf 6272631656766815633428) (lf 16980484317) (lf 16980484317))) (node (node (lf 516111) (lf 918813494458548240) (lf 516111) (lf 516111)) (node (lf 860169) (lf 9298077853035035983936) (lf 860169) (lf 860169)) (node (lf 15638257831) (lf 1098987168514957382) (lf 15638257831) (lf 15638257831)) (node (lf 3490077) (lf 6567806592340562624548) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2751537157) (lf 3244381) (lf 7748461266753439596586) (lf 2751537157)) (node (lf 90068884532266470469812234) (lf 8043744270026546003992) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 102158438020456222074355730) (lf 860277697908342792) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1657386792662171752) (lf 8117333079141820743688) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1187857) (lf 837759151089598488) (lf 8117513256112264724548) (lf 1187857)) (node (lf 101717107957927) (lf 136347495268392) (lf 101717107957927) (lf 101717107957927)) (node (lf 67626072694859) (lf 891794096455729172) (lf 67626072694859) (lf 67626072694859)) (node (lf 66528306077753) (lf 7231871351402665394188) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 101715094462613) (lf 112156629106723) (lf 101715094462613) (lf 101715094462613)) (node (lf 1564847) (lf 981902372551442476) (lf 1564847) (lf 1564847)) (node (lf 876645) (lf 882803389875388466) (lf 876645) (lf 876645)) (node (lf 2056415) (lf 8560036929110215540756) (lf 2056415) (lf 2056415))) (node (node (lf 1318945) (lf 9150666003643397701648) (lf 1318945) (lf 1318945)) (node (lf 8634058124478226456770) (lf 9298239982621621616704) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 136905372803301) (lf 1044957723190165586) (lf 136905372803301) (lf 136905372803301)) (node (lf 3162411) (lf 7231952429390097743908) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 90119) (lf 3391789) (lf 8560118002699601379364) (lf 90119)) (node (lf 2214797329) (lf 702645110390882328) (lf 2214797329) (lf 2214797329)) (node (lf 1679437) (lf 963882476215369804) (lf 1679437) (lf 1679437)) (node (lf 136355549880550) (lf 1044957723861254236) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 84122371432583) (lf 3375457) (lf 7305793452179133595690) (lf 84122371432583)) (node (lf 1053937981793255562) (lf 981868288093667352) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8929206034056095482002) (lf 1004393985495842824) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16175194349) (lf 7453286321284087955464) (lf 16175194349) (lf 16175194349))) (node (node (lf 9731956877) (lf 963859940656201752) (lf 8707854102468317904964) (lf 9731956877)) (node (lf 135801968418983) (lf 1116992771199516712) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003542139091) (lf 1004418175557320724) (lf 138003542139091) (lf 138003542139091)) (node (lf 136905775456441) (lf 9002758782482003574796) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 101715631349897) (lf 117660831105108) (lf 101715631349897) (lf 101715631349897)) (node (lf 1441222253865320480) (lf 1117012562409111596) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 106994141370981130044981282) (lf 1044957721042681906) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1958079) (lf 8707628896098669903892) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1335443) (lf 3359035) (lf 9002920925262728740900) (lf 1335443)) (node (lf 1351843) (lf 1116976278524985368) (lf 1351843) (lf 1351843)) (node (lf 121509793849541) (lf 113256140800078) (lf 121509793849541) (lf 121509793849541)) (node (lf 9224444023324234301610) (lf 6567671468958578475016) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13624254603) (lf 3309933) (lf 8560172053591711318066) (lf 13624254603)) (node (lf 16040452263) (lf 1134992876326158364) (lf 16040452263) (lf 16040452263)) (node (lf 7852433429) (lf 1004423672310235144) (lf 7852433429) (lf 7852433429)) (node (lf 8255332435) (lf 9002893888271801679880) (lf 8255332435) (lf 8255332435))) (node (node (lf 14161191059) (lf 89620667432988) (lf 9003002015344788996178) (lf 14161191059)) (node (lf 66524816023577) (lf 117653516222504) (lf 66524816023577) (lf 66524816023577)) (node (lf 68725987057755) (lf 891802892548751396) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980599019) (lf 8560117989505461846028) (lf 16980599019) (lf 16980599019))) (node (node (lf 14698373275) (lf 138549404860512) (lf 14698373275) (lf 14698373275)) (node (lf 125907840311429) (lf 9150449851752004452406) (lf 125907840311429) (lf 125907840311429)) (node (lf 7852597349) (lf 891820491177246788) (lf 7852597349) (lf 7852597349)) (node (lf 1157563659344281792) (lf 7748515297854340235284) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 13221568645) (lf 3293509) (lf 7231952430489609371686) (lf 13221568645)) (node (lf 56628540137479) (lf 7084387477402337886232) (lf 56628540137479) (lf 56628540137479)) (node (lf 12322920488879339945998) (lf 1135026961187029076) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 139104127590605) (lf 7748299118475156291592) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 81000834017453136196747268) (lf 3219847) (lf 8117450199120411656248) (lf 81000834017453136196747268)) (node (lf 11289920813158002606098) (lf 918820091528314908) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1108007568553853078) (lf 828739301478432780) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 13724936101522781798484) (lf 6051198665889813790732) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10268876947) (lf 5637505059) (lf 10268876947) (lf 10268876947)) (node (lf 11585104751532957909018) (lf 963870381587218476) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 68725718556701) (lf 1004403883113906214) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980599029) (lf 8117513225325939146764) (lf 16980599029) (lf 16980599029))) (node (node (lf 14832378013) (lf 1116971880478474256) (lf 14832378013) (lf 14832378013)) (node (lf 1035945575395639430) (lf 1080966172667183162) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443547845) (lf 909835982755938374) (lf 16443547845) (lf 16443547845)) (node (lf 3457297) (lf 8707908119275567382548) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10134560903) (lf 3195219) (lf 8560235097389424853030) (lf 10134560903)) (node (lf 57727112241161) (lf 9298077831044803428376) (lf 57727112241161) (lf 57727112241161)) (node (lf 16107815056) (lf 1135026961187078234) (lf 16107815056) (lf 16107815056)) (node (lf 16040943823) (lf 6789149491433807593480) (lf 16040943823) (lf 16040943823))) (node (node (lf 5301739535) (lf 864780748316999696) (lf 9003002001051137835064) (lf 5301739535)) (node (lf 12416491669) (lf 1116978477548699676) (lf 12416491669) (lf 12416491669)) (node (lf 696345) (lf 1062926485121916940) (lf 696345) (lf 696345)) (node (lf 16712130775) (lf 7231862344203410636812) (lf 16712130775) (lf 16712130775))) (node (node (lf 14429642887) (lf 1080963977066709046) (lf 14429642887) (lf 14429642887)) (node (lf 2072769) (lf 112156629106732) (lf 2072769) (lf 2072769)) (node (lf 138553297830044) (lf 1004403883382341674) (lf 138553297830044) (lf 138553297830044)) (node (lf 1007727) (lf 7453223277486374420500) (lf 1007727) (lf 1007727))) (node (node (lf 1319055) (lf 981863889644453904) (lf 1319055) (lf 1319055)) (node (lf 99740291233317385855918146) (lf 1080969471202066496) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 15503777959) (lf 1004423676739420234) (lf 15503777959) (lf 15503777959)) (node (lf 3522847) (lf 7748398213060121411620) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 548883) (lf 3408175) (lf 7453367401470543560740) (lf 548883)) (node (lf 6509830161) (lf 8855139800492854706200) (lf 6509830161) (lf 6509830161)) (node (lf 59929625469003) (lf 1135019264605585484) (lf 59929625469003) (lf 59929625469003)) (node (lf 7315742795) (lf 1099000919389798492) (lf 7315742795) (lf 7315742795))) (node (node (lf 83572078723204) (lf 3514795) (lf 8560181056392919564330) (lf 83572078723204)) (node (lf 59926403964965) (lf 1116976278525444120) (lf 59926403964965) (lf 59926403964965)) (node (lf 5704933397) (lf 1004403881100640264) (lf 5704933397) (lf 5704933397)) (node (lf 16175177961) (lf 9002812823478508863496) (lf 16175177961) (lf 16175177961))) (node (node (lf 9731940489) (lf 107212585041944) (lf 9003074065242245660740) (lf 9731940489)) (node (lf 9076653869361651925142) (lf 105559559241768) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138003542139035) (lf 1044957719029415956) (lf 138003542139035) (lf 138003542139035)) (node (lf 141303956185273) (lf 8117333081340843999244) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 828746454143238280) (lf 131952334995540) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 2105537) (lf 138546787385388) (lf 2105537) (lf 2105537)) (node (lf 1876163) (lf 882806686598291512) (lf 1876163) (lf 1876163)) (node (lf 8658067569) (lf 8560090972305744085012) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1409359877) (lf 3522875) (lf 8560280132286187012132) (lf 1409359877)) (node (lf 1351717) (lf 963853888912719896) (lf 1351717) (lf 1351717)) (node (lf 15906480325) (lf 981897974907617358) (lf 15906480325) (lf 15906480325)) (node (lf 68727060930661) (lf 7453115184498247565320) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 13624369291) (lf 3408241) (lf 8560199075189475590194) (lf 13624369291)) (node (lf 16174817455) (lf 1134992876326191132) (lf 16174817455) (lf 16174817455)) (node (lf 64327135043605) (lf 1062924286098661384) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846332147) (lf 8560199052099731406856) (lf 16846332147) (lf 16846332147))) (node (node (lf 14161240211) (lf 112161125400616) (lf 9003074085033454960744) (lf 14161240211)) (node (lf 12953526455) (lf 136347495596072) (lf 12953526455) (lf 12953526455)) (node (lf 51133398294557) (lf 1004418176631062564) (lf 51133398294557) (lf 51133398294557)) (node (lf 16846250203) (lf 7453367388276404027404) (lf 16846250203) (lf 16846250203))) (node (node (lf 18143888187405) (lf 684626314640162832) (lf 18143888187405) (lf 18143888187405)) (node (lf 125357547602052) (lf 927841585239539766) (lf 125357547602052) (lf 125357547602052)) (node (lf 7315693637) (lf 1004413780731969604) (lf 7315693637) (lf 7315693637)) (node (lf 3227907) (lf 9002893894868871446548) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11074183301) (lf 3293511) (lf 8560118003799113007142) (lf 11074183301)) (node (lf 127005875364007) (lf 864774696976515096) (lf 127005875364007) (lf 127005875364007)) (node (lf 13893197967) (lf 1117024657037197396) (lf 13893197967) (lf 13893197967)) (node (lf 1135039063399416012) (lf 9002677715489687502856) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 112710479093899) (lf 3473789) (lf 8117459206319666413624) (lf 112710479093899)) (node (lf 8929061901273685835922) (lf 927827290783072284) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8120885333) (lf 1004410478438940684) (lf 8120885333) (lf 8120885333)) (node (lf 16980549875) (lf 6789068428839538032652) (lf 16980549875) (lf 16980549875))) (node (node (lf 10268876933) (lf 119857706909740) (lf 10268876933) (lf 10268876933)) (node (lf 12550758555) (lf 102261024309292) (lf 12550758555) (lf 12550758555)) (node (lf 105181121531399715726983196) (lf 1004411579695415334) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 141304224719085) (lf 8560280119092047478796) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14832345229) (lf 79171280011280) (lf 14832345229) (lf 14832345229)) (node (lf 4765294601) (lf 1080966172667281466) (lf 4765294601) (lf 4765294601)) (node (lf 1892455) (lf 990900776048754758) (lf 1892455) (lf 1892455)) (node (lf 3227925) (lf 6789149506826970382372) (lf 3227925) (lf 3227925)))) (node (node (node (lf 13355835527) (lf 3342675) (lf 8707908129171172032550) (lf 13355835527)) (node (lf 57728185999369) (lf 9298086838244058185752) (lf 57728185999369) (lf 57728185999369)) (node (lf 63228026216531) (lf 1135043453861691488) (lf 63228026216531) (lf 63228026216531)) (node (lf 16040714415) (lf 8707610875103090622472) (lf 16040714415) (lf 16040714415))) (node (node (lf 13892722831) (lf 981874338628845584) (lf 7453376426261984362564) (lf 13892722831)) (node (lf 2007205) (lf 100059182366760) (lf 2007205) (lf 2007205)) (node (lf 8120967193) (lf 738671709124853780) (lf 8120967193) (lf 8120967193)) (node (lf 16577781975) (lf 8117306059743079727116) (lf 16577781975) (lf 16577781975))) (node (node (lf 31337759285257) (lf 102265520914490) (lf 31337759285257) (lf 31337759285257)) (node (lf 532543) (lf 113256140750892) (lf 532543) (lf 532543)) (node (lf 778327) (lf 909820589593149482) (lf 778327) (lf 778327)) (node (lf 2105595) (lf 8707601874500905631764) (lf 2105595) (lf 2105595))) (node (node (lf 1269903) (lf 1134986279256752144) (lf 1269903) (lf 1269903)) (node (lf 99740291233317385788735498) (lf 8855401031261475225664) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7047274537) (lf 1062960569982378058) (lf 7047274537) (lf 7047274537)) (node (lf 3260709) (lf 6789203550022498926628) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1204357) (lf 3277107) (lf 8707745998485074772004) (lf 1204357)) (node (lf 12953329821) (lf 819738698689347608) (lf 12953329821) (lf 12953329821)) (node (lf 51132458639373) (lf 981896875395989580) (lf 51132458639373) (lf 51132458639373)) (node (lf 16846266603) (lf 1099005860212703327) (lf 16846266603) (lf 16846266603))) (node (node (lf 1006739467) (lf 3260771) (lf 8707908131370195288106) (lf 1006739467)) (node (lf 1351139264859291684) (lf 9298275989428408090648) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 64327135158341) (lf 891817738707189768) (lf 64327135158341) (lf 64327135158341)) (node (lf 17248952553) (lf 8560117987306438590472) (lf 17248952553) (lf 17248952553))) (node (node (lf 1187977) (lf 89620666974236) (lf 9003074066341757288518) (lf 1187977)) (node (lf 35737953558569) (lf 112155823800360) (lf 35737953558569) (lf 35737953558569)) (node (lf 138003407790235) (lf 1099000914557960212) (lf 138003407790235) (lf 138003407790235)) (node (lf 1121531563521933496) (lf 7231925394598193938444) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 6107144219) (lf 117660831187030) (lf 6107144219) (lf 6107144219)) (node (lf 680003) (lf 981880382318870574) (lf 680003) (lf 680003)) (node (lf 1892515) (lf 1004411580903374904) (lf 1892515) (lf 1892515)) (node (lf 8658034753) (lf 7453313349478921994260) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 2483134469) (lf 3440961) (lf 9003056033251550101540) (lf 2483134469)) (node (lf 88255274378863047984037892) (lf 1134990677302935576) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15906480269) (lf 981902372551442516) (lf 15906480269) (lf 15906480269)) (node (lf 68726792233005) (lf 9002641686692668473352) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 42333143932939) (lf 3506545) (lf 8560280139982768406578) (lf 42333143932939)) (node (lf 16107700398) (lf 9150404801462079504412) (lf 16107700398) (lf 16107700398)) (node (lf 5839052823) (lf 666609717040283660) (lf 5839052823) (lf 5839052823)) (node (lf 16577880243) (lf 8707809033486695284744) (lf 16577880243) (lf 16577880243))) (node (node (lf 46731190542357) (lf 10939531304) (lf 46731190542357) (lf 46731190542357)) (node (lf 136902151184567) (lf 119853210615848) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332555767885) (lf 1044925280483532836) (lf 53332555767885) (lf 53332555767885)) (node (lf 68727732084845) (lf 9002893890470824935436) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 86322065875085) (lf 702640713149677584) (lf 86322065875085) (lf 86322065875085)) (node (lf 5839052807) (lf 1116992771199860790) (lf 5839052807) (lf 5839052807)) (node (lf 6778560549) (lf 1004423676336767044) (lf 6778560549) (lf 6778560549)) (node (lf 3326211) (lf 8707773011286746021908) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1105927) (lf 3244363) (lf 7453367402570055188518) (lf 1105927)) (node (lf 1035923583015338118) (lf 8855301930079440338968) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16174932173) (lf 8855419057754612645974) (lf 16174932173) (lf 16174932173)) (node (lf 7584211047) (lf 7231862342004387381256) (lf 7584211047) (lf 7584211047))) (node (node (lf 702640716170477700) (lf 3539327) (lf 8117477220718175928376) (lf 702640716170477700)) (node (lf 1466517) (lf 85768350105628) (lf 1466517) (lf 1466517)) (node (lf 6510272537) (lf 1004413776973873164) (lf 6510272537) (lf 6510272537)) (node (lf 1135043461982863588) (lf 8117234002149041668108) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5838921751) (lf 138549404860460) (lf 5838921751) (lf 5838921751)) (node (lf 9224227823600260169882) (lf 963875879145439276) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 121510733389981) (lf 990883183862710310) (lf 121510733389981) (lf 121510733389981)) (node (lf 139104664527069) (lf 9003056020057410568204) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 221199) (lf 7527136352371890192400) (lf 221199) (lf 221199)) (node (lf 860229) (lf 918839883542921280) (lf 860229) (lf 860229)) (node (lf 16040927463) (lf 1044957722384859206) (lf 16040927463) (lf 16040927463)) (node (lf 3424537) (lf 8560036937906308562980) (lf 3424537) (lf 3424537)))) (node (node (node (lf 7305658333200028598407) (lf 3490139) (lf 9002812842170206535722) (lf 7305658333200028598407)) (node (lf 58827026571307) (lf 1080947480969510936) (lf 58827026571307) (lf 58827026571307)) (node (lf 102157552558725185994768402) (lf 630578720997998600) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 70926084186217) (lf 7231889363602151653384) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 13892706439) (lf 734172511369134104) (lf 8560199085085080240196) (lf 13892706439)) (node (lf 1499191) (lf 117653515894824) (lf 1499191) (lf 1499191)) (node (lf 51133398278219) (lf 1004403881905946644) (lf 51133398278219) (lf 51133398278219)) (node (lf 2039929) (lf 6272640659568023879692) (lf 2039929) (lf 2039929))) (node (node (lf 3825410057) (lf 105564055797824) (lf 3825410057) (lf 3825410057)) (node (lf 1581247) (lf 131948912214060) (lf 1581247) (lf 1581247)) (node (lf 1827023) (lf 1044957720505810986) (lf 1827023) (lf 1827023)) (node (lf 2105535) (lf 7231871355800711905300) (lf 2105535) (lf 2105535))) (node (node (lf 1564823) (lf 1080943082923098128) (lf 1564823) (lf 1564823)) (node (lf 120410282221707) (lf 1080969471202164800) (lf 120410282221707) (lf 120410282221707)) (node (lf 8121032745) (lf 990907373118521426) (lf 8121032745) (lf 8121032745)) (node (lf 3211559) (lf 8560090981101837107236) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1335431) (lf 3506487) (lf 9002902910864219226148) (lf 1335431)) (node (lf 303139) (lf 83568521183256) (lf 303139) (lf 303139)) (node (lf 13758980293) (lf 1135019264605683788) (lf 13758980293) (lf 13758980293)) (node (lf 16040943787) (lf 5460866824533992112136) (lf 16040943787) (lf 16040943787))) (node (node (lf 5033517067) (lf 3260777) (lf 8707691962986127622194) (lf 5033517067)) (node (lf 11745452199) (lf 85767544438812) (lf 11745452199) (lf 11745452199)) (node (lf 7852499029) (lf 1004413776705437704) (lf 7852499029) (lf 7852499029)) (node (lf 7986913395) (lf 7453367386077380771848) (lf 7986913395) (lf 7986913395))) (node (node (lf 5570207763) (lf 864780749122306076) (lf 8707908148962381332554) (lf 5570207763)) (node (lf 66524279136297) (lf 1080976068271767592) (lf 66524279136297) (lf 66524279136297)) (node (lf 9224371956382669815962) (lf 860288694903832612) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8389615707) (lf 7305739392490930634764) (lf 8389615707) (lf 8389615707))) (node (node (lf 14698127515) (lf 1135026963804553306) (lf 14698127515) (lf 14698127515)) (node (lf 1728707) (lf 837769592691966006) (lf 1728707) (lf 1728707)) (node (lf 1990819) (lf 1044940129259290680) (lf 1990819) (lf 1990819)) (node (lf 17249050873) (lf 8707691946493453205524) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 4630814725) (lf 3547567) (lf 8707628905994274553894) (lf 4630814725)) (node (lf 125355399856260) (lf 819738700702728216) (lf 125355399856260) (lf 125355399856260)) (node (lf 130306960629901) (lf 1135024762163740756) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104396091627) (lf 6789068426640514777096) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 42334217805837) (lf 3309941) (lf 9003074055346641010738) (lf 42334217805837)) (node (lf 16107700368) (lf 864776896805077020) (lf 16107700368) (lf 16107700368)) (node (lf 135804116066455) (lf 1004393985764278284) (lf 135804116066455) (lf 135804116066455)) (node (lf 2007157) (lf 9003001974662858768392) (lf 2007157) (lf 2007157))) (node (node (lf 10182981044251920580612) (lf 102265520603180) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 16711622809) (lf 95663149137964) (lf 16711622809) (lf 16711622809)) (node (lf 53332555702301) (lf 1098968476817285156) (lf 53332555702301) (lf 53332555702301)) (node (lf 14020102025499227619420) (lf 8117477196528920117260) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 14832345243) (lf 819734300642836496) (lf 14832345243) (lf 14832345243)) (node (lf 118211393151111) (lf 918836585008037946) (lf 118211393151111) (lf 118211393151111)) (node (lf 15638241445) (lf 1062957271447494724) (lf 15638241445) (lf 15638241445)) (node (lf 3293453) (lf 9002956945263654748180) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4764852231) (lf 3457357) (lf 9002893904764476096550) (lf 4764852231)) (node (lf 22542605918217) (lf 7896125281440327368728) (lf 22542605918217) (lf 22542605918217)) (node (lf 16107815116) (lf 1117010363385905238) (lf 16107815116) (lf 16107815116)) (node (lf 16175194347) (lf 8560027915313891016712) (lf 16175194347) (lf 16175194347))) (node (node (lf 918820095354028164) (lf 89619861667856) (lf 8117513249515194957880) (lf 918820095354028164)) (node (lf 16443138197) (lf 8043744272225569259548) (lf 16443138197) (lf 16443138197)) (node (lf 794709) (lf 1004423672578670604) (lf 794709) (lf 794709)) (node (lf 7986798647) (lf 6125057699778824273932) (lf 7986798647) (lf 7986798647))) (node (node (lf 14429659287) (lf 864791194952532022) (lf 14429659287) (lf 14429659287)) (node (lf 1532061) (lf 927853678659469356) (lf 1532061) (lf 1532061)) (node (lf 121510666272924) (lf 1062972118746890278) (lf 121510666272924) (lf 121510666272924)) (node (lf 9445872513900345131228) (lf 6567779561946705330196) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 778255) (lf 918813495263854608) (lf 778255) (lf 778255)) (node (lf 1663051) (lf 927847082797678656) (lf 1663051) (lf 1663051)) (node (lf 16040911047) (lf 1099000917913403462) (lf 16040911047) (lf 16040911047)) (node (lf 3359007) (lf 6789167521225479897124) (lf 3359007) (lf 3359007)))) (node (node (node (lf 22541666230281) (lf 3277149) (lf 8117396148228301717546) (lf 22541666230281)) (node (lf 102816082649227) (lf 963853889584152600) (lf 102816082649227) (lf 102816082649227)) (node (lf 1089990970954113218) (lf 738665112055087112) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1657395039200723052) (lf 8560054936911655288840) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1224988445433233416) (lf 864780748853870616) (lf 8560235113882099269700) (lf 1224988445433233416)) (node (lf 101717107859607) (lf 95663149137960) (lf 101717107859607) (lf 101717107859607)) (node (lf 50033349713947) (lf 1004411578487455764) (lf 50033349713947) (lf 50033349713947)) (node (lf 8121131065) (lf 7305658327697637818380) (lf 8121131065) (lf 8121131065))) (node (node (lf 101715094462601) (lf 113260637093966) (lf 101715094462601) (lf 101715094462601)) (node (lf 1581121) (lf 117654187327532) (lf 1581121) (lf 1581121)) (node (lf 942181) (lf 1004410480989077554) (lf 942181) (lf 942181)) (node (lf 2023663) (lf 8707610881700160389140) (lf 2023663) (lf 2023663))) (node (node (lf 2214830105) (lf 9298275985030361579536) (lf 2214830105) (lf 2214830105)) (node (lf 8043708269824413548682) (lf 927853679062138956) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1117024664621465828) (lf 1062972121699680338) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3195179) (lf 7305739405685070168100) (lf 3195179) (lf 3195179)))))) (node (node (node (node (node (lf 155655) (lf 3457325) (lf 8707691955289546227748) (lf 155655)) (node (lf 4362346521) (lf 7895909108658213191704) (lf 4362346521) (lf 4362346521)) (node (lf 51132458688581) (lf 981896874993287244) (lf 51132458688581) (lf 51132458688581)) (node (lf 136355549880548) (lf 1062970465587028060) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 684626317392527492) (lf 3408225) (lf 8560172049193664806954) (lf 684626317392527492)) (node (lf 1053944578863022218) (lf 9150566928849641881624) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 6241820755) (lf 1004396184519131144) (lf 6241820755) (lf 6241820755)) (node (lf 16175194345) (lf 7748434226463977652232) (lf 16175194345) (lf 16175194345))) (node (node (lf 1187983) (lf 963877532842246168) (lf 9003002007648207601732) (lf 1187983)) (node (lf 135801968320663) (lf 102261024309288) (lf 135801968320663) (lf 135801968320663)) (node (lf 121510733439131) (lf 990873288258060308) (lf 121510733439131) (lf 121510733439131)) (node (lf 141303956283625) (lf 6789167508031340363788) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 6789122479188201341064) (lf 119857706909780) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1581241) (lf 1135026961187029036) (lf 1581241) (lf 1581241)) (node (lf 1892581) (lf 1062972119552196658) (lf 1892581) (lf 1892581)) (node (lf 9445859000902036996286) (lf 9002776801278559600660) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 7158066364012550996100) (lf 3391803) (lf 8117513238520078680100) (lf 7158066364012550996100)) (node (lf 1368227) (lf 864774695634173976) (lf 1368227) (lf 1368227)) (node (lf 130306960629963) (lf 1080977167783460942) (lf 130306960629963) (lf 130306960629963)) (node (lf 1941613) (lf 6789032397843495747592) (lf 1941613) (lf 1941613))) (node (node (lf 11476787339) (lf 3342701) (lf 8707746006181656166450) (lf 11476787339)) (node (lf 96218744414351) (lf 85767544471580) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327672045637) (lf 1044940126038065160) (lf 64327672045637) (lf 64327672045637)) (node (lf 8255332403) (lf 8117459179931387346952) (lf 8255332403) (lf 8255332403))) (node (node (lf 12013723795) (lf 1134996726765027356) (lf 9003074072938827055186) (lf 12013723795)) (node (lf 66524279021593) (lf 119852807913512) (lf 66524279021593) (lf 66524279021593)) (node (lf 53332555816989) (lf 1004411579561197604) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980599003) (lf 8707691942095406694412) (lf 16980599003) (lf 16980599003))) (node (node (lf 8043618171440365453450) (lf 684626311150501904) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 125358017388738) (lf 9298023804341949300790) (lf 125358017388738) (lf 125358017388738)) (node (lf 7047258181) (lf 891820484734795844) (lf 7047258181) (lf 7047258181)) (node (lf 3162371) (lf 8117450179329202356244) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10000375941) (lf 3342661) (lf 7453313359374526644262) (lf 10000375941)) (node (lf 88859811084653856798556166) (lf 837753099212242968) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12322920488879339913230) (lf 131948912312404) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 9298240007368016167116) (lf 8117233999950018412552) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 81000834017453136398098436) (lf 3375485) (lf 8560172056890246201400) (lf 81000834017453136398098436)) (node (lf 11289920815357025861650) (lf 8043699236229295472668) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 9076798001593970114710) (lf 828739303625916428) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13724936103172250566740) (lf 6124985642184786214924) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10537312403) (lf 10939433004) (lf 10537312403) (lf 10537312403)) (node (lf 11585104751532957843482) (lf 100062001020972) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 68725718491165) (lf 882796792805621798) (lf 68725718491165) (lf 68725718491165)) (node (lf 139105067180253) (lf 8560235083095773691916) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10537312397) (lf 1134986279256391696) (lf 10537312397) (lf 10537312397)) (node (lf 8486466157489704943750) (lf 1116994970223018042) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16443547813) (lf 1004413780866187334) (lf 16443547813) (lf 16443547813)) (node (lf 3490065) (lf 9003056024455457079316) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11208302727) (lf 3227987) (lf 9002956955159259398182) (lf 11208302727)) (node (lf 31338833158153) (lf 927825091759816728) (lf 31338833158153) (lf 31338833158153)) (node (lf 16107798672) (lf 9298276025712291807322) (lf 16107798672) (lf 16107798672)) (node (lf 16040943791) (lf 7231871349203642138632) (lf 16040943791) (lf 16040943791))) (node (node (lf 5301985295) (lf 927831143100301328) (lf 8707908139066776682552) (lf 5301985295)) (node (lf 16443187365) (lf 1134992876326617116) (lf 16443187365) (lf 16443187365)) (node (lf 8120868889) (lf 1062972117002059788) (lf 8120868889) (lf 8120868889)) (node (lf 16712130743) (lf 7305649320498383061004) (lf 16712130743) (lf 16712130743))) (node (node (lf 14429905047) (lf 1116992774085738550) (lf 14429905047) (lf 14429905047)) (node (lf 16980123805) (lf 1080976068271767596) (lf 16980123805) (lf 16980123805)) (node (lf 1826911) (lf 882798991828877354) (lf 1826911) (lf 1826911)) (node (lf 1007711) (lf 7748371182666264117268) (lf 1007711) (lf 1007711))) (node (node (lf 1564833) (lf 79171280338960) (lf 1564833) (lf 1564833)) (node (lf 99739700883462732043010058) (lf 1116998268757901376) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9076870068535266164902) (lf 1044946177043005514) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178789) (lf 8117333094534983532580) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506479) (lf 7748515306650433257508) (lf 77978150488493595035746308)) (node (lf 6510092321) (lf 9150287705672744402968) (lf 6510092321) (lf 6510092321)) (node (lf 51132458688525) (lf 8043744298613848326220) (lf 51132458688525) (lf 51132458688525)) (node (lf 7315742763) (lf 1062977068226936936) (lf 7315742763) (lf 7315742763))) (node (node (lf 83572548509830) (lf 3539297) (lf 8707755008982864412714) (lf 83572548509830)) (node (lf 59926403964941) (lf 1134990677303361560) (lf 59926403964941) (lf 59926403964941)) (node (lf 51132995625029) (lf 882810539452432392) (lf 51132995625029) (lf 51132995625029)) (node (lf 17248952557) (lf 7231952413996934955016) (lf 17248952557) (lf 17248952557))) (node (node (lf 10805715085) (lf 1116982327987077144) (lf 8560280150977884684358) (lf 10805715085)) (node (lf 9076653869361651826838) (lf 1080969471201902632) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138003407855819) (lf 1062930883168428052) (lf 138003407855819) (lf 138003407855819)) (node (lf 1153058410315284712) (lf 8560054939110678544396) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 828750302635278472) (lf 136347495596067) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 565315) (lf 1117024657037197356) (lf 565315) (lf 565315)) (node (lf 1876131) (lf 882806688410271800) (lf 1876131) (lf 1876131)) (node (lf 8658067553) (lf 9002812830075578630164) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 2483101701) (lf 3350935) (lf 8707854084876131860516) (lf 2483101701)) (node (lf 55528357437477) (lf 83569326522392) (lf 55528357437477) (lf 55528357437477)) (node (lf 13758931085) (lf 1080977167783559246) (lf 13758931085) (lf 13758931085)) (node (lf 68727060930637) (lf 8117197971152999383048) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13624500363) (lf 3441009) (lf 9002920932959310135346) (lf 13624500363)) (node (lf 16174669969) (lf 7084369465202851627036) (lf 16174669969) (lf 16174669969)) (node (lf 1761367) (lf 1062972116733624328) (lf 1761367) (lf 1761367)) (node (lf 16443662547) (lf 8707773004689676255240) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161436819) (lf 113260637044776) (lf 14161436819) (lf 14161436819)) (node (lf 12416639129) (lf 138546787287080) (lf 12416639129) (lf 12416639129)) (node (lf 68725718605901) (lf 990882084351082532) (lf 68725718605901) (lf 68725718605901)) (node (lf 16846250171) (lf 8117450174931155845132) (lf 16846250171) (lf 16846250171))) (node (node (lf 51129237020685) (lf 702640709391581200) (lf 51129237020685) (lf 51129237020685)) (node (lf 1026932878448541828) (lf 100062001266742) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7315693605) (lf 945863680263340100) (lf 7315693605) (lf 7315693605)) (node (lf 3285391) (lf 8560181044298291658772) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221666949) (lf 3342663) (lf 8707691956389057855526) (lf 13221666949)) (node (lf 127005338427527) (lf 7896071238244798824472) (lf 127005338427527) (lf 127005338427527)) (node (lf 16040714439) (lf 1135039055815114836) (lf 16040714439) (lf 16040714439)) (node (lf 1135037413930598604) (lf 6125057697579801018376) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 86321394720901) (lf 3359103) (lf 8560181064089500958776) (lf 86321394720901)) (node (lf 1515699) (lf 927827291588378652) (lf 1515699) (lf 1515699)) (node (lf 5839167513) (lf 891789698409218060) (lf 5839167513) (lf 5839167513)) (node (lf 139104933028069) (lf 7231790286609372577804) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10537312389) (lf 10939531308) (lf 10537312389) (lf 10537312389)) (node (lf 16845856939) (lf 918839882200645676) (lf 16845856939) (lf 16845856939)) (node (lf 105181121531399715726917660) (lf 909818390569893926) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 141304224653533) (lf 8707854071681992327180) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 8117288054694580748428) (lf 1116971880478507024) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 860231) (lf 1135009369001033786) (lf 860231) (lf 860231)) (node (lf 7047274567) (lf 1004423676470984774) (lf 7047274567) (lf 7047274567)) (node (lf 3277077) (lf 7231871364596804927524) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11208417415) (lf 3277145) (lf 9003056034351061729318) (lf 11208417415)) (node (lf 10920940896786378424328) (lf 963853888913047576) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 50033618214931) (lf 122606552866852) (lf 50033618214931) (lf 50033618214931)) (node (lf 8855513644349823500462) (lf 9002758780282980319240) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11745222795) (lf 89619862126608) (lf 8560181070686570725444) (lf 11745222795)) (node (lf 2007189) (lf 105557411594280) (lf 2007189) (lf 2007189)) (node (lf 991257) (lf 1004392886789505044) (lf 991257) (lf 991257)) (node (lf 16577781943) (lf 8560027917512914272268) (lf 16577781943) (lf 16577781943))) (node (node (lf 1677893641) (lf 1135009371618508858) (lf 1677893641) (lf 1677893641)) (node (lf 516155) (lf 117653516222508) (lf 516155) (lf 516155)) (node (lf 778319) (lf 1004418177033715754) (lf 778319) (lf 778319)) (node (lf 2105591) (lf 9002749779680795328532) (lf 2105591) (lf 2105591))) (node (node (lf 1564827) (lf 963849491537641488) (lf 1564827) (lf 1564827)) (node (lf 120410416455883) (lf 9150548936441364922432) (lf 120410416455883) (lf 120410416455883)) (node (lf 8121098345) (lf 1062972121162809418) (lf 8121098345) (lf 8121098345)) (node (lf 3309861) (lf 7231925407792333471780) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1335429) (lf 3309875) (lf 9002893903664964468772) (lf 1335429)) (node (lf 10805780625) (lf 864774695634141208) (lf 10805780625) (lf 10805780625)) (node (lf 59928551661581) (lf 9298140910026889052236) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726091) (lf 1099005867393450088) (lf 15906726091) (lf 15906726091))) (node (node (lf 2885787659) (lf 3309923) (lf 9003056036550084984874) (lf 2885787659)) (node (lf 1433647) (lf 819740897712603164) (lf 1433647) (lf 1433647)) (node (lf 46734814781461) (lf 891787499385962504) (lf 46734814781461) (lf 46734814781461)) (node (lf 1974505) (lf 8707691939896383438856) (lf 1974505) (lf 1974505))) (node (node (lf 1319057) (lf 89620667007004) (lf 8707809069770579001418) (lf 1319057)) (node (lf 35737953558553) (lf 963882476215304232) (lf 35737953558553) (lf 35737953558553)) (node (lf 9224371956933029675210) (lf 1004393987374891044) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153058410315186360) (lf 8560090967907697573900) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 6107389979) (lf 1117010366271782998) (lf 6107389979) (lf 6107389979)) (node (lf 1614019) (lf 95663954755630) (lf 1614019) (lf 1614019)) (node (lf 1990891) (lf 1004413779926663224) (lf 1990891) (lf 1990891)) (node (lf 8657969249) (lf 7748461254658811691028) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 4630618117) (lf 3473729) (lf 9003074047650059616292) (lf 4630618117)) (node (lf 10773348921001831055364) (lf 783709903683698712) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 130306960629957) (lf 117654187327572) (lf 130306960629957) (lf 130306960629957)) (node (lf 110016824881924623630630988) (lf 6051198663690790535176) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 24740957921293) (lf 3539313) (lf 9003001997752602951730) (lf 24740957921293)) (node (lf 16107552912) (lf 837755298235498524) (lf 16107552912) (lf 16107552912)) (node (lf 135804116164807) (lf 1004384090159480844) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846315731) (lf 9002956938666584981512) (lf 16846315731) (lf 16846315731))) (node (node (lf 10182728842672787832836) (lf 131952334995496) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 136901614297241) (lf 131948912312360) (lf 136901614297241) (lf 136901614297241)) (node (lf 68725987057749) (lf 1044957720103157796) (lf 68725987057749) (lf 68725987057749)) (node (lf 70926889558125) (lf 8560181039900245147660) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10537361557) (lf 9150287701274697891856) (lf 10537361557) (lf 10537361557)) (node (lf 47834057990151) (lf 1135007169977778230) (lf 47834057990151) (lf 47834057990151)) (node (lf 15906709733) (lf 1044942878508122180) (lf 15906709733) (lf 15906709733)) (node (lf 3350935) (lf 9002920916466635718676) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617319431) (lf 3260747) (lf 7748515307749944885286) (lf 2617319431)) (node (lf 1035927981061849222) (lf 9150449835259330035736) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13893214353) (lf 9150566962934502342742) (lf 13893214353) (lf 13893214353)) (node (lf 7584211023) (lf 7305649318299359805448) (lf 7584211023) (lf 7584211023))) (node (node (lf 7526974222789667537028) (lf 100066497421366) (lf 8560199078488010473528) (lf 7526974222789667537028)) (node (lf 2007219) (lf 1080949679992766492) (lf 2007219) (lf 2007219)) (node (lf 991319) (lf 945832893937762316) (lf 991319) (lf 991319)) (node (lf 8121147479) (lf 8559955859918876213260) (lf 8121147479) (lf 8121147479))) (node (node (lf 10268893331) (lf 95668451049518) (lf 10268893331) (lf 10268893331)) (node (lf 1581243) (lf 105559559241772) (lf 1581243) (lf 1581243)) (node (lf 139103053766813) (lf 1004423674323501094) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980549869) (lf 9003074034455920082956) (lf 16980549869) (lf 16980549869))) (node (node (lf 778267) (lf 864770298930003984) (lf 778267) (lf 778267)) (node (lf 565257) (lf 8855355995265201438784) (lf 565257) (lf 565257)) (node (lf 16577798375) (lf 1062958370959122502) (lf 16577798375) (lf 16577798375)) (node (lf 3391773) (lf 8707610890496253411364) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1122313) (lf 3539291) (lf 7231952432688632627242) (lf 1122313)) (node (lf 90067113590792198824411146) (lf 1116976278525345816) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 102158438002440724053245970) (lf 666607518017028104) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13577380161132323242088) (lf 7305676339897124077576) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13892968591) (lf 89620398571544) (lf 8707773037675025088580) (lf 13892968591)) (node (lf 31339772796967) (lf 6442811432) (lf 31339772796967) (lf 31339772796967)) (node (lf 67626206978123) (lf 882786897200971796) (lf 67626206978123) (lf 67626206978123)) (node (lf 70926621122617) (lf 6567788564747913576460) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 84626873552489231146975240) (lf 1135012670153392192) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1564859) (lf 136347495596076) (lf 1564859) (lf 1564859)) (node (lf 12987084341976450695200) (lf 1062972119015325738) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2056439) (lf 7453232284685629177876) (lf 2056439) (lf 2056439))) (node (node (lf 1826967) (lf 1116971880478933008) (lf 1826967) (lf 1826967)) (node (lf 129207314800843) (lf 1116998268757999680) (lf 129207314800843) (lf 129207314800843)) (node (lf 108807751488355205487820840) (lf 1004423677276291154) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3326247) (lf 8707664933691781955620) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1204363) (lf 3211577) (lf 8117477209723059650596) (lf 1204363)) (node (lf 319523) (lf 963853888912687128) (lf 319523) (lf 319523)) (node (lf 14832738507) (lf 9150666036628746534988) (lf 14832738507) (lf 14832738507)) (node (lf 16846250187) (lf 6051162634893771505672) (lf 16846250187) (lf 16846250187))) (node (node (lf 9597722763) (lf 3178861) (lf 9002839868166017318962) (lf 9597722763)) (node (lf 11745452175) (lf 981870486713860124) (lf 11745452175) (lf 11745452175)) (node (lf 6241820693) (lf 945830694914506760) (lf 6241820693) (lf 6241820693)) (node (lf 7852679251) (lf 7748515291257270468616) (lf 7852679251) (lf 7852679251))) (node (node (lf 5570453523) (lf 927831143905607708) (lf 9003056054142271029322) (lf 5570453523)) (node (lf 66524279136281) (lf 1117004865827602472) (lf 66524279136281) (lf 66524279136281)) (node (lf 1810525) (lf 882795693293994020) (lf 1810525) (lf 1810525)) (node (lf 8389615675) (lf 7453313345080875483148) (lf 8389615675) (lf 8389615675))) (node (node (lf 12550627475) (lf 131952334995552) (lf 12550627475) (lf 12550627475)) (node (lf 1613893) (lf 7527136373262611120182) (lf 1613893) (lf 1613893)) (node (lf 8929278100447367282850) (lf 1044957721445335096) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249050865) (lf 9002839851673342902292) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 9463472261) (lf 3178821) (lf 9002776811174164250662) (lf 9463472261)) (node (lf 1368103) (lf 7896026202248525037592) (lf 1368103) (lf 1368103)) (node (lf 8707854107422429315212) (lf 119853210615892) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127639757) (lf 7231790284410349322248) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 80999653353768227677749252) (lf 3252619) (lf 7305793459875714990136) (lf 80999653353768227677749252)) (node (lf 1466419) (lf 8855301932278463594524) (lf 1466419) (lf 1466419)) (node (lf 1108007568553951430) (lf 765688908842614796) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 112434676557187077582389332) (lf 8707908112678497615880) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10182981046450943836164) (lf 105564055535660) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 136902151184537) (lf 963865983540641836) (lf 136902151184537) (lf 136902151184537)) (node (lf 68725987057693) (lf 1099000915631702052) (lf 68725987057693) (lf 68725987057693)) (node (lf 14020102025499227553884) (lf 8560199054298754662412) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 88521223348365) (lf 864770297587630096) (lf 88521223348365) (lf 88521223348365)) (node (lf 1035945575865442498) (lf 927843784262795322) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16443613413) (lf 1062972120760156228) (lf 16443613413) (lf 16443613413)) (node (lf 3326221) (lf 8560280123490093989908) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4764917767) (lf 3359055) (lf 8560181054193896308774) (lf 4764917767)) (node (lf 57727112241189) (lf 918817893310365720) (lf 57727112241189) (lf 57727112241189)) (node (lf 13826097296) (lf 1135024762163822678) (lf 13826097296) (lf 13826097296)) (node (lf 16175194343) (lf 8707601867903835865096) (lf 16175194343) (lf 16175194343))) (node (node (lf 918820095555379332) (lf 89619861700624) (lf 8707809059874974351416) (lf 918820095555379332)) (node (lf 1515685) (lf 963856088607408156) (lf 1515685) (lf 1515685)) (node (lf 8120967253) (lf 1044940126306500620) (lf 8120967253) (lf 8120967253)) (node (lf 7986667575) (lf 6272631652368769122316) (lf 7986667575) (lf 7986667575))) (node (node (lf 12282159251) (lf 927841589735833654) (lf 12282159251) (lf 12282159251)) (node (lf 2072763) (lf 112155823800364) (lf 2072763) (lf 2072763)) (node (lf 138553297944732) (lf 1098969576328912934) (lf 138553297944732) (lf 138553297944732)) (node (lf 1056891) (lf 6789140490831622602772) (lf 1056891) (lf 1056891))) (node (node (lf 86441664369572614215221262) (lf 9150503874056812068880) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 50033081294923) (lf 963875879145603136) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040911015) (lf 945866978798223434) (lf 16040911015) (lf 16040911015)) (node (lf 3408159) (lf 7231889378995314442276) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1677860873) (lf 3293533) (lf 8560118005998136262698) (lf 1677860873)) (node (lf 129204361715851) (lf 8855401009271242670104) (lf 129204361715851) (lf 129204361715851)) (node (lf 981902380672499858) (lf 1004392885984198664) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1657395039200723048) (lf 8707628889501600137224) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1224996691971784716) (lf 89620398899224) (lf 8707809066472044118084) (lf 1224996691971784716)) (node (lf 135802102669479) (lf 864791188308672552) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584825608357357961242) (lf 909808494965243924) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8121032761) (lf 7748380185467472363532) (lf 8121032761) (lf 8121032761))) (node (node (lf 88520954912905) (lf 113260637192270) (lf 88520954912905) (lf 88520954912905)) (node (lf 1441187619047669792) (lf 1080981565829988396) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 876647) (lf 1004411580500721714) (lf 876647) (lf 876647)) (node (lf 2023647) (lf 9002758786880050085908) (lf 2023647) (lf 2023647))) (node (node (lf 2214830097) (lf 7084252369413516525592) (lf 2214830097) (lf 2214830097)) (node (lf 8634004080183119200394) (lf 7896134317226884448332) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1117024664621465828) (lf 1099000918718709842) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3244331) (lf 7453313358275015016484) (lf 3244331) (lf 3244331)))))))
set_option maxRecDepth 524288 in
private def p31738 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x481445e525b80d6495c8a452598bc6176c388489b8b82226a1e3c0730bca0f1a92bc0f301de009a92ac3790dce056c1865057891612942508fa489030e742404f75894a12847ba4f79a4aa3de42569056a4ab126424a8f74a4a70894021922f0b0e08f2928c2250bb6458c0088256a49f08040c981b0a49b126487d40e9834603a40fc4aff8b6e180a51cc217030d0eb602283ac899b139c26f84cd14f9285632f865d0b3d0c9e1bc815b06110c961938325142e0c6450a4325864a0c7c57f4327864e0c741918a38a497176c2ff524980ce491e0208086a48b0a7414152438b8608f27a1c409082e3d0a920c5c923f548fe7d6848d220148f67e19107092e4492582c76f0eee1d72240c6bb0901290e5828a42a47715cc59f922f0dda1312833cf7f20ce125c82e4481825e120291cc39b0c46167a91bc0470121463e025918e974b07840f581869623183c04b858504f22264401c82f10052c165888321062e2c12588cb1106362e9252bc1e903ee061a1d7c051075d290e5218a25062a295a89bd145226e11ac62e5235824a120a919d22b245d48c600d8086a45f019c12b522d8ae215cc23e522b8bc6177c3c342c584460b12914c211030d2e165c0846b1709489e1ce8125090148961ce8480a447085c0c75221873217641e1521f844e176c129521d81c60a6a7a0c623015e0a1a13bc221012e09da79ec66b0cce167a13dc221012e09ea797c17502de3b32796cf2d1e7a3cbc2048f4e9e7b3cb479e84071e653cf62068f2d9e823cf42098f2ca43745bc3dc52199ce605bc7c052178eee1db438b521582ba130a882c40f08164412909c037241948460f081eb0311483e110809d04f548362d683a2908b220c422520b83c207ac0c75209823a00e424c918b240f461409e520591061f42901c6950d0e1e1a900c3270d8547fe1c78415035e46448e191fd908e1f4e41787d2a3f7014411e4b3f8bca2cfa06fc5b70bb6037a8fcc65906e6038c14c51f79192232c45643858f1e0db41078384a3eb1e441c151f38ad21e5c2bb51f18b5e183c1108097235a09e48b787e6a3df1a84252811b027a0b148f6c8130f9547ae06f879d0f0d47a61cc85750ae60f1a8f3c7050e1a1e1a8f2c16f094a04f28f1c09d04f1204e4618812a3c347843188633183947865b2862f1719477e8ef826704c23f3a8efd04504ba3fea0c8c1910b6616bc8864191a02a16ac80b418d831a078c0c851dd825e12128edc4c909aa296a897c36d225d09561138073054a09528ecc4c909aa29e28ebc0a507f947562b98651004e06640fc51d39062202e468880aa3a3221c3ebc8cb0fad1c9610c872382ba063a0ecc6d903b1037e39287230b3d036e06d801301bd45261138254967f089c8a449cb93960aac59f51cf8b6e185c32551cd8ad2083c89785771072222e446888aa39716f48e4c049047907661b882410cb20a6c0ec82f8a38f011c8ba8026a38b056c10c8333031d1cbe1bb872f0cba1e1a1d5c04f075546c62c291b10c75470e256811b027d4706190831b173d46fe2d48236a37b043404551bb821a035a38cc11101b11c5638c876f0e2946e63cf875ca36f22843f551b584d608d28d9c739083218ea2c6c58d0b0e0f0a8d8c89f118622428d7c73909561b128d6c21d006a0a4411c51ab8c1a18e28d1c03f234546a6307828f0c71469e0b5813ca34b08440c551a3821a03628d0c841114322fc450519b8ce20ada084c1c3021203523fdd19b0ff51ebe3d788bb0d89467e37881670619467608a808a90a321448cdc8c3107d46660d780c4a32f0064009808aa32b214446187e68047008c00983aca32705fc0bc81f8a32316c401d84ad0745463e21c83aea31b126408e813ea31716cc11c51898de2059c2615187827e46163f687cf91521f3a8c1c85111861ee28c0c7010e0e1e1a8bfc04b0755024605180d4811f0244008808ea2f30e6c8bc517d8bb60bf40378256a2f71834206863aa2f3188c05783fea2ef028c14e8284a2eb048c09081f8a2db0e5c8b647f78aea19b422947b78f6e1fda426c883109945ce3b5867f119e2344455517191862142424c397075d1ea63d4884890bb22cc42e515b872e456a7f1c60f0c1a3f8a8b7c8c30ff545b621685c1075d0ea61cb83a8a2d705740fc48698f5e21a244dc437075d1eae3d5889aa2d31a2c30048158f5e2052425c7ab1095459e2e49156a2cb215445f8866a2c716f411e51618f6620028afc5bb22b30e5c8ac515d872e10bc8adc5c5075d456621783aa90b31a5c30047fd872e10b41d547b38f6621623fac7f5118a1ff211ec2250479455e1cb83ac8fe7230c3f951559d8a0b8477147ff917e1ffa8a9c8890f8b22cc3e251518426033c0e7465182c20594013464d8ca21624326514f82c6057c013514d82b2055c013514b81c604028a4c07304ad076e0ed81d50e3e0d1c39f882511a2231a8a3c36d07090a9e11382a70501451627084df09922a028a1c9eb13ce134c4f15141a282431420590d4a283103c20a90c094c7298c60d84d5182544fe108815b031d44f60cd819d080144ee89d90d9082e430289dc4110816432211ac21d046944e6035806f03f144de89b84df099a314a89bcc630992315a89ac48909363ee2899d131226600ac0178ec4a26744c471b80351c3944c601680330072387a897c20f0705) (ReplayFast.packedGroup 6 0x451c0d987db10714bf607280fea5f7195c072920ca5f306640cd8026a5ef1abc91347c98be6020433d87c902050c0e0fc830305511f863e287e090bf217c97ac8ab0cf949c62f9808124e14bce31d92f18f7e229a977c6e90f0d4bb632d84448d6b1ad43c352eb8cb60a62974c7ab0fd1499e933843ea5cf1ecc3f152e58f4e1f9c11c52e381c603fa970c77d05514b7e29f878f0aed4b760c9871f068d4b6e30c8282a5b317148ab516b8ae645aa96bc79125ab451c39f92d3915220ca968c1490286009a967c273068d4b3603f8100a47f083c91f52cb80960ea295ac79925694b263f88846a58f202c3e052c581ce111a961c53f25194b06100853f247d4a3610180b723e64a3444481d50f8a03fa95fc5650a354af60ad830ca517195c94552bb81c64ada95cc04701ad4ade8a3880501fd4ad694a92b3a50619f2958c1970e420d1a957c1e503e60622956c15b061d4aae2ed92a980ce452292dd25b0aed4a9e2ed9148a54b17041d352a3900a451a950c791228d4a7e0ce851aa53b0204080529b8bca0f12280c1950a661c7428052998b5e0a448d69291a36e18ea946c2032519231e3c6929123e5076e38f873f03b6231c4058298a52f0fbc3b0c1a50e62146a340c77d098919ee34087610cf54a561009292a523221c44488a911624a42949c799228d4a4639f87650cf920163e388388527083c3cd9147106620141498295083248fa947c79b228d4a368f991d1036548fe3cd923ea51703942225289916219fa943c19303654a160d991d10aed4a0e41d88b6a50348cc045527f8be6195c33f527d8aee49ee44588b4a4f3217c3e05277822a023a93ac65b053549ce2ed922ea4e304043e4867ea4df1f143ec526d90d2210a935d1f70e7d49a60f9818ea4b71cfc4548886a48b03440e7523fa28e20e44458576a47721143f1523380c601940fc521d8f621f8a909c5b70bfd483607f867d0f931f2445b52098032021a8ffc5b7249547d60728100a3e322c433e51ef905a223a8f2c271068d478e39e85ab0e7d2c461108b10a39b089c91d5137899a44da8e1c227246546fe11191ee83b30c740ec51b3844e496a8d7d057247d462e01691e4a2ef16ac8d7514b8b5646ca882c36d239903a62b880e89487104488248d5882e484a469c227248923461b9921c864b0c9452140df844e037a467c36d23e9232e10e920891930e3c90648c5852247c2461c03b23fd22fe30891e2917700e48c548b3843a46fa084c03f0211223601d91c2910700fc8de4875845245da118c21d04610a661b9829884f3088413c43ed87260fb241ec20b229515de2b4857685f30dc417c4249843e0922123c21f048d0a6e1b9829a87d30e4c1f44237843a08da119c21d046508e610e8238858f088c163438386da0e0a1c0c36d07010dfe1b6837e87470e3c1d14477872a11da1dcc391077111ce1ca847288f70e5423d4475872a11d2280c56b0a0111162b784448fbb20f43ee483b907a20ea416c83d1059204641e8810901320f440447c9907a1f220efc88d03bd1f6e44687da90c32234430482f911a21d23e3c88d0f8d003e417800e8fe320bc3f847bf905e1efa40cc82f10311ec644187b090ff220c43f47bd91061ef2435c88310d522c645988b0900f22cc40348a991962322413c8cb104d20164658804912b234444a47b591a21ed242fc8d110bd20964688824913322a445d487d915221f2437c8a910dd2086454882090f722fc43d4855917e21523ddc8bf0f75207e462881e9123230c44847a791861e9a431c8c310c51dae46a876a912f234c3b54895919e1daa2c2c8950b09224e4498584912322442c247e5913216123f1c8970b09077e3f181de8fc31f840ef47dd8fca077a3dac7dd03bd003e3da800e8f631ec400747ad8f5a003a3d3c7a7001d499e2248402868b0dbc1a2434786de0d1a27fc56b09fd111e2b7844687cf0e4c1f343eb87260faa1f2c39307c911e61ca8478a26b128c89a489b872e226a1d6c397075948be113922ea31f0e5c8c743af872e0eba90ac573242948e61149238a46b0e7491a51f3841a47ca907c79b225d475e308920e87370e6c8eb51dd8d7647728c8c38f232146b62d791ac87570e5c1d5517f872e45fa3fec5bb0ff945660259158a4cb16ec8ab5263809e0ea2154c37b0551114e2ba8452850308a4140428584520a12141c2290505145e2b88516874f0e5c1d344038736100a1fec39b07f90fee1cd83fa86170de4185430f86f20c3a188c379062111f61ce847c86ab0ddc1aa4257844e095a129c22704a509661138258850f08a414342a7814e0a9a242c39d090911fe1ce847e84a3089c12843c587320f12263c573098d13162b984c4898715cc261430986f20c22186c37906190b3611582cc851308a414443c387320f0a1dfc399077d0f061cc83c087ff0e6c1ff440187361002241c39d090512fe2b984be898315cc260451d8ae2147228cc5710a31146e2b8851aa27b0e6c89e43c787320f1a92ac33724a948b62e191c8a33f0e749164f4184523d028c4c573231145f61bc919ea2bf012c8af515b844e45f2460c04f22b51f5646087d484ab179412a47df8fbe077a7bacf751efe128c82e47d191061f4409e47f991821fe291dc15d2476062240dc8c11035498603581f8a4bf1b0c833c84511793de67bc9066a4bb)) (q (ReplayFast.packedGroup 6 0x504c9e08ebf282244b2a09cf551c6250460b79410a7830474a09816f1d824f0472e5413823a504481a9207a40e46b2a08c11d0d3e11dc43691138fa604f2465d4111e6e406488891131d520a440b788caa823047425883d11d7e3b0472e8e3127831a7c10e829108ee4f0445d540f891a122c7e3533b8de24ceaa06c5890b0e11241e1801907fd502e01e8238a81300d40178e28a80f49b41d154058a0648d2a01c5b30d4208dc16288130fcd50063da8830a5ff080497f53ff8222036a9fdc11f27f54ff63ac8564a7f71aa423c53f98812183431d53f785ee0ca29fac89911454fce16388190fc9026e3ca838280b7087c04d805b001d4fc62c493d38b2e1b529ded1ed05894eee3d387caa767112423051b78fe6091a707c60f0c71380600c80d89bcf00fc9d940d7802a007c06b4dd18746468431c4db789b61b0a6d2c58b0b2e193a6b9c2910469348e307914a99bf13d41f54c95a36e18e2640c53322f50a26640828906f20dec9f94c8f8b0e455a144cc81192a323c1448c81277a369264acc95051332049b08288994f05c409e4289a7a6329c9fa8289085e4eea144d3d30512383c65393d327764fc42168db685134f4c66f8d23194e00bc9dd84050b5e0a441448d731bce02646e887e70fde1fac8b887bd11420fac062863b0a66380421593f5a7e236da6e8d1ad1a4535ce9dd841d27a636dc64093bd07923742144c60f0c1a35cc1448de6a7b717248e44d2399024f6c9e98d33277a348c9b083d318f536961e98da4a7e7094c2c382510022455a9edd3db1901325664a8c80a7e34f4c64093bd07b20f346e853dd8d5e48929dfc60d27b94eee64093bb277d4fb637a85fca7b70de41bd93db27d94fbe2c8864ea7db0de41bd825127d7004411e53dd8ce218e29dbc283276e0a029dfd3bf27ba32029f4c69105694f9e2e68252a7cb0c545d853e391321b0a9f0c1a90ac94ba697485f6992b0f6464a53dda77a4f746db8dd126c20f3465353df812e030a9eed3dd192a323e9b08c8e992b4ef41e5936119294f769de83d307b23692144c37706f6188c0578288a77f32041bc837b277e4f6e2c38252a7b300bc45953d78c1e22429ead3cd18224ce452e53d3a77632029e8c01110914f3e30883e8a79b12bc53184d309b6297a9e5c59107fd4f2627a8ac6a77f4efc64053c789da314a631c4d518c54de608d9378a78b11049e1c0fb0ce2118205ac7e70fde1e9c90280b5027d4f0643587eea77f0de41bd8849002209429dec37906f617940398258a7770de41bd921ea77300e40b69378a76f164400c8258a76b170421683aaa76702249d8c01901ad4ebe2dc8858a75b1a5c22e53ab81321fbc3de80c4a75311248bc53a7822a02229d2c06907894e8e04e861107d54e862e29396a73f0264062539d8d1a19329cdc6f9094a1b0a8c7c5c5231d4e6635786d4a72f10ac1d353958b760e9a9c9c12f0d760b32323c6170c8d4e462dd938f808a21229c6c04f24c94e2e9be80c2902310ec424476b90221daa9c4c5c704794e1e14182810b12004c11e538586f60dd408882b2a5b70ddc1bd92daa4031a8408d9385058a205c40992051172480409e538586360c749c1c13d24ba1b0a9c0d2f101894dfe04b80c4a6fb1eec3f5537b81460a029bcc13d230a22ca9bbc5c1086e0e9a9bac039027a461411b53738866036a9b8c23926df1b0c9b6c8990fd94dae2e283aca6d31a843614c8199020dec1ba8d59822a0aca640c37506f632041ed8d5926cf1a5c15a53658b760eb215dc69705754d8e35792348eeb1dd43c0870ea6c30de41bd935f80ce09429aec36f0e3e225295bc20b256d1ae696482348d6b1ae435a473f8e3e1cfa118c03904614d6e05c81ff03654bb607392eca6b305740c44805900a0e0a9abc19326ab1c7c1a253538dde0c429a8c78f0a4a15da97ec20d25f94d3e29f81b2a69b10d4326534b8fe21f929a4c53f165d4d1e8a7802705960c328e3c0a30452471a8f0ce9702de3e7260ccc1923c22e229a2c5330a5a312a9a1c31f02a61b6417c4c19a3c231ac31a8c18a6834cfc54684d714f94cfe26c84ef18b92e1e27484dd14ed2ab699f8b870a4e2ab299fc5250a7e2aa22cccf410452147405581a1050e1664013511b89d6446a99ec4d1143d4cee0b384c694231494508511b89d22a062688a80a1e73cb452190f3082e446a99cc4ed14c54cde096812903f14cd629d853d0a462b8a999c04501194cc651a862f14612a4e3198a9294034cc429d853f14014cc6532853d14214cbe29d853d0a6a2b6a996c339030d4cae38f8c66a5eb06741f9851aa51f09cc9584721841e09cc3908197251e0d1c4138832a3a718641424299a3a60a6296fc20f251d47c62a3862f0f1a080c96f91f124b5181e44a92f48c0b18142c38606a64f02e4993532981ca4c9e0ff9153a5be454c07f5325878a114a97dc797041a4bea991c03f01a94c863108286a63f080c96f531d8e3a1cfa98dc8b50cf94c660b384c4a627057426241db84e6076a92dc78f24b547e613991f926260d1a98bc3f50346146a98ac78d03fe18c405b920ca4f349e40805313904e2032463c631118d47c6444876523e14c4602380d4a61f0afc18652e7a5ce0faa986c04b11354c2e0209233004d4c269198086a60f01141d453058bc20f12981c15b03154c062c48284a5ff) (ReplayFast.packedGroup 6 0x116c218843313c6384c6718037253602dc91f8ad106c62f7a0ecc57303b20a645bf851f085636ec5aa838717be48fc61b4b5596aa31665a28d0c96ab50dc5aa4b7f880a19c47028c59086a10bc2118e131b7637ac2d68b7f0c1a44bc5ff8637114a211426e83a2a25f15cc2b88c53186e13d425484a71bf634349b18e1698b338143bd87730ae607a40f8857119c631646298c370a5a14ac56f8c5f039e190c3ae82f116fa47cc7094c5999c638142b98bff1726190c7098c5518b214845b74c598ae615c426e8c3497ff15cc2b885250a6e30d25c9c5730ae230f42908c5896ff00f401d8d3705ca34325b5d1fd02710a660ec8b6b16fe0c4c34885730aea2ffc6088e1302220ac41578b6119c62f4c5c9828f0f3644bc073865b053147ce1488d3696ff2dfc6f586911c2610440888ce296ff15c42ba83fb07fa2dec2c48013109236ea5bdc5710aea0e6ca168ce3082e384a5b5c57508bd2d562448dfa83b3076450f4b45895a125c70b8a69a87237ea50fc57508b9272e9448382915f1e5c8f98445a4f619fa0ecca1f062631cc2b985670ae215d45348b7f16fa2dec5b587970cae19fc45788b5115622dc40d888b10c2202c41d920f16aa0ccc19f8af5168a2e0436c81d9112a272c07291f309ee1112534ca691c263154671944b822251261c382bc98ab0a4416f8d3694d30c4c2b985710c4e10c4702838714d2316c62a8521187129a62b9867b116e20ec5348beb17d31e641c04a698ae615c49078be90a422f7a50fc3130ae615d45348a7d145a287c53f86570f2e512a50fca1f288f15d42b98a690ae229ec52e9449288e0f7c6718e131bd60a3c8bc8d74943f15cc50f845b011e26ac0408caaa89719fc45b883b241e0e1c5275289a51220daa23c5750ae629a42b88a7b285a511aa24c5750ae629a42b88a7b0736511e52e83df1bd5511607d8464a887083c3cd871d0a4a233ca20d2d30e794cfe37a857309da4cfaa1fc067011950f6033943b8082060c9d354378ae615c4a1b54398d5e467aa1bc12508fd50d61ce91dca8671d6ca18c1cb0abd490e0219242a85f33441e38cbca85b15c42ba861707f550ae2b8875b0ab550a603483c0a84f2b6ca12c52515a54b563c8871d25a94a6e3068dd18b5a3742353c6a70e3e0b1a508c073253528265048a111415508e3d08716a3db046c350813d23da0b1a9cdc5a52735504e1a1828690d748144359412a84301841234cdf8132103c66f541f852222eaa0ec28b1cfd506e04c811d035e103c27a813f0f9645c443183eb2833160c23c46a58d4a1aa41a2541786923d02a0ad1872359504e09e84db08ed503e37c86bea78b0e941d3446988d2147c9e253e186920a1a9e2c51709ea103c60353c18c32193a8e9c6190c953efe14e91d29ec7185c1ff4f3b850a16448a443b58c4610021d2c04b008a01440278029002600442e285c1074a16ec05a848d0769391e14e91489c7719c423348cb8c1a10442b188cb1c5f026420880c2895f004c14243b5a81e0ed42458e4c876b16242d08587076a12bc2458e2e8bd7156c2b2819d0a3912be257848b1f9112be71d8f6f0d3e12447b485eb10b6215c8b887b30f7e21a41e98f63078a12bc44f84110c1a02641ca8e470fc617447ac8f3b0c76031439993e09e770a3c7ad829d0509391e005847b09e618aa2f5c56308820f0c2f54e3b8822183404c826b052208d43f387ef0fd645c43de88a10ac6030c465d3c50c710ed62458eda816b00a400988cb016a0f6c1da4e2f9f6e0ffc224897987a63ec2315c55b06d215722f5c3d31ec5158e04c860d1f7d0ed62c485a11c9638dc7268e1d05221a7c8d687e70fde1fb443187bd11321b1436187330e721bec7238e3d059e38ec9fd84f30802158c72181a90132104406240b58b1216842c380290026004408e80b50d3e3cec2f58e5f1c3e0ed443688630fa622e472f869f231a1b148bb81a90e66159472d43b5872a11dc23c84af09e60f142008e571cb2173c04c860d082225e41da921c8bd71a7c08e8395043a4f0471985eb08ee11e425784f3078a10047158e2d0b9e183427a85851c5e22643e786c5231a1ccc0d485628bd70874436886910c61fc445c88b311761b1436185eb0c5616129e0c69f278221b443187f11172504645985f50d854f069e0869f023a11dc25783c509623aaa9e0c69f235a1fb444c939a9e77168434f8f3b117a4e6a79dc11d1e754ee6307828f04f540761e9901a9e7748148c54ebd85f6095a05ac11d0b42161c0148011016a3bcc71a826b1d7a3c6435482370fce218c23b84af078a0f4c79d4ebd823a3bcc13593b9059e3ca205ac11d0b4200a41ca8ebd206e3b0c1359037043a3b0c05a82369d7b04742c485a10052004c80e8e61052246b43f387ef0fd6218c90288a1027e06a40d78ebd27823a349fd84f30802158c75887330c1a104431d53c19cc20b3c74c82691cc20a44579501d8b42161c0148011278250442089025281a0f4c80e5411823a0e544bc83d3203a0f0c2248441204a026430683e910b61f4c007807902794f0608e8029072a0874148826b016a08d27dfc41107d102d63f79205027a01e405a8b14919716842c380290022232c7e28fc71ed63b5c7df84af078a12c47d74fbf8d3e46b43f387ed10c6226423986c509e61ccc39c855b1f7d232e46583c5095e))) (q (q (ReplayFast.packedGroup 6 0x384c2df889b19c60f8c6f584f51a6e124c2478d0d1b7610ec4604d379136338c70983e31bd615c421a9159180e101c6dd489b9c260f8c6f5889b1a6e38148978dbb287237ec27a848f283544be69b85bf07c637ac2168e05081e02cc2b981e903e215c442488c1002a34340e7847f035e4f246fd4d378eaa15c4218855a9137384c70b912f1c0a47b4a1b8dfb28aa36ec24a83e31bd6226c69b85b3006a4f34a285455886e514e2e083aaa8a3102c1d153cd8b6650dc6fd869f0ae2210c44c93cd0d89226ea1b8dfb0d3e0f8c6f583df0ae2013444d8dbb081600dc2d884950746210c44c86c50e66052c2af51ed9c2e47b4686803328a237eca2987cf108646446dd84372855514e08e944f006615c409c81a90eb6157aa28d44f0ae615c423f80150232226c09e8dbb0f9e210c8c8544f8ae615c425684991b7637ec44d801508fd47b61f18deb080a102c9528dbaa25f384c8978033006e34348f68dbaa25f385c89791ed25d60f8c6f584f51c2e36ec253941b83b215c42688c3ea3db0f8c70b94371bf612446f5877b085a11a2897c51f01660f8c6f5857303d207c42b88d0d039e06bc255912f1b760e5c9208d370b66506c0a08dfb0f9e48148ee87ed117a361411b86a123da480436283431b3e1ccca26c38706d544be25581af07c637ac20788c323223614423927b0fa637ec08e8138a2270e8c964940a9a470a3c6914a858ae615c42ba83fd07f6007c2cb848487c715cc2b883e31bf615d45428403003e11fa6bad113108d2a161f18dfb0b2e467a1f1c5710aea0f8c67184230735260e2b88adb188a149c62543e3a88e35d45428d0d2862384c1f1828f1306381489782f11c2e1ce42488b78a25f2a14686943113060f8c3bd8773225d260e5428d0d2862384ca238d75051e183c1ca85710396260c39987591c2e16ac2ae8405084a18ec6dd88a5092a211446a49838ae2157a1f1cd37150a3434a188e130ae2260c202841907c638124c1c3df150a34340a594311c26511c6ba89830f7a1fbc8d654478ae215d4a21c0af0c46100a4c1c0352862384c148857527be03ec4c18dbb083a117a4c1c3950ae2510c247849513063812a21c8d5108e50d63f891ac950b2a147099431884250b2542ca8516d64b4c6dd53f9884a2b72969c41d15b92dae019811d072a125c5b588d49307260c70b4a85835e38140d485710aba06bc20f8e0494f71ccc2af446b803203521efd2d314d20f7c0ec8a8525a61af43b9877f14f61c5c189846b14e6510c1c38a4ca79b1ccca184a858ae22a142648a70a5a71dcc3bf92d30e1e343453d92eba86e37ea366c5730ae211b43508dfb23ba3612315c5730aea0f5c1e0806919550f7e1ef86cd0ae218aa89bc3690ab52b762b8857507fa0fec544c0130b1221224f1cb7b081237aa1efc6cd15ba15645448d0d080a0f7c709851f0aea107c219842b1bd6338c6dd860d006602642d68b45074629cc5028a67108e21043df88a127f218dc946865713c52b765448d0d0d9a29e45a2842b1b752a260ec8571286e37ec56e8a8908d629e256ed4371bf629ec3688adc94f707642b98571226e29ea56ed4371bf61dcc3bf8e1705c2367c388848b0dfa29da457c7730efe2b721efc5710aea22bca168deb25d62a2453683df14c94bae3ad86cca5a7385c0ec87730efe1c3c2528a7a95bb1c3c9e648af88621b363668e050ae222bc702857115ba2a125bfd2d30e7522be2928b7e8d9b38142b886cd151222bc5474c598ae2316293dc5730ae250d28f9c5730ae215d41df83c10b22006420146b9807a1ae41d1512f85e21d725ffc415074529ee53984d314ed1b363668e0514f61ccc167875705c20b7c6c28e171a1a34dc08d86a1095616cc01c8b93827a2a1e92e86c494f71dec3b98a0f85c61d72366ce050ee61dfc2b886cd0e2229ec1b48b9317fe2a1c2938a0e97ff367c36686fd1c2d2e4e2b88a0b150a14b45394a7b9c0a29ec702857117251b36702857117fe1b34504ca09225e2a1429f8a88a25f149c2998a8e8d9b15c4366919f1bf6121c62cca7114e6149c5024bff9c0a15c41b48a7b17272a145448b7f8a6e29c253dca7b151e2b762958a7294f71494457c52114f10a6607392ea83b307642b98571053222bc7028a7b15ba314c2948c1116fe50dc6fd84f5091e37ac20e8dba96ff343452b84ab0952385c9b58dba95bb38142b985710a6a148429c8c0f15ba2dfc2178dbb168a071c6864b7f8ae6381429085710a722b740f481f1039e50dc0a48dfb091e12446dd92d91c2d29ee2b9857114f6148453e48af915e10ac6dd8299168a3434a1b8dfb092a385c5aac5710396260e3ac855e915f0a640ec88af0ae6511c51648af930636ec62c857107c7072c2ae429983b215cc53783e3053236ec4578983a60e498c52b48af88560f8e2b88573186a30dc3bd877303d207c4702852317fe149c6028b9315a20f8c6f584f51bf6467ca1b86af039e10d43ae43e39c0a15cc2b88c35186e149c5688bff1726148c602877b0ee607a40f884230842338c0e78e130eba0bc48f98b6e85330a646f5841f0ae62dec60242998a3e15c42b98c35186e15d4610898307be0f8c60282991872195c21884331c26338c46a8037108e1efc45789e38f2e0304222c203088a15da14cc6710ae615d46108571186a0f7c602851f186e) (ReplayFast.packedGroup 6 0x183468843e188d20f845b587b30fc6103ca1b87730efe15c438789e309ea121c62149e38ef61dcc2b88dff093a310c6058c490a4a3144216875c8fc70f8423487b3286e15cc2b887e31bfe121c4f147e38df200023d9c00107b60f3c64e91591b8d002e27a839319be215c3d988690fc6002c23c4b7b8ae615d42e885cf16e335241e38da896d70f8423480010ee61dfc3878aa91b5a370c37c849d160613d45a2d4371b612c0e2b88c4295530f5400049e389ea30fc2698c34931f15cc2ba8d61078e37721f0c46907c122be08a84648fcb3294315d1591b9d0f861f08029006e00d46da91671a610f8670694371bee1a7c00085a51bca02643f288af1552514c6da8495081615cc2b88575180a301c5fe83a308de0f84315883e915f50dc6fb8e090822383400087730efe1c3c24586f918151f9670694371bee1a7c0008a870b4a379404c83930ee615cc3bf857113c63824306870f09161be461d8c43131e11bc25887e5115e003a4f1c9e3085a36d24f1caa9080a50dc6fb869f150e16946f28099072612541d1883f10c622444f193fb05aa360a4f1d4371bee0e4c2b9857513c60f846104aa9843a088c69882d91b052a1e2b985750ba2173c534cd57078e373a457c8af1b9d11a6177846894c70b746c149e388de1e9c45784b11b9d22be02a85730aea0f02315d17107260fa43d3889100aa0edc315489b8eae4f0243bc5710a5a14e460a4873893636c2408c6190c9111a6a1c80b303d207c42b88d091a02073c68284f5102211a42438ad288d3340468494391a0a13d4059877b0ae221cc2348c3f0a7e31143ab8d11087e0a442e291fb19dd21cea1c882d890e3412408c4f50ae22dc4554853917051f762d4803504711f3627a93fa8c5717348f48dce872f16d4a054139a67e15cc1cb8c3a800304e43158dbb0b8a00048f68d0c800304e43158dbb0b8a00040b783ad19551bde2b887590856156a0e4cb0b062e2c0a09cc5730ae2385c09c84050dee36ec5bd85b113c637ac70984070816381467193ef0aba156c0d481c90e66343401d87cd1bf60e748ee919f1b0a1a6c89747cd8d3e2a1c8c646f7827210142b885750dee338c1cd8deb0f9a384c20693cd1c091f3609c86f709fe338a37bc40500021bdc6f58411081e384c70294550b8234349c7816f19551bde2028adc87c710bc1f144ff8096170440843e38aea0f7e088845e827304e43158dbb00021dcc3bf870f07c610bc1ef43e38efe1dcc38784ff07c6000209cc4ff00021dcc3bf870f02720f8e26d839789aa312209cc62b1b7613fc67183e30efe1dcc3878139072e37ac000841d07bf05ac2b983de872f00040b58573072e3814215933f14c51b362158848872f02648ac8dd5072201141cb800102d615cc2b884f51bf64774a1b8d851a1a088c08d8033035e04fc3e587cd0f4e1eec02a80c101f6021a1f1c6cd1bd618ac6dd800102d61dcc2b9877f0e1e10741f146cd99561b347028001027205bc27a92ea8d9b18ac6dd84ff000205ac2b9842b115e3012353c5730ae211fc8cf801b0b2647a227fce1709fe129468644ff9c2e50dc2458dfa89f70a3c9bf43e3915e0f7e99c8c1080b71a843e985b1071e223408d86c50d8607f40ca86a7058e0b1429984ff02a621cc43b881b105a1f749a1805b25b904e600087730ae61dfc2b8870f0272318c62b41398ae615c426d93c680030f8c6f5889b0c1a0f7c6dd8409027238143668dfb09ea123c00084fb1c2e1a7c23c800900060fac42888c889f71b346fd81391c0a0f8c6f584f507be36ec247889b00024fec6c284fb05ba3432000c4090c1a219c434885510860fac00088c889f70f7c6dd81391c0a1b346fd848f07c637ac44d84090076047427d46cd8272381444d83e31bd60f7c6dd84090ae615c41ce91dd1b0a50dc686803b0952046c27dcd751191076603491e882730f7c6dd857103b2157c09c8b450396343209cc57103b2157c0d483df1b7629a42198ce3006e0f8c6f5889b081215cc46488470fa6072c6868b6b027237ec08c847e83b30f7c6dd8a690866338c01b83e31bd6026444d85ad081218340ec8c730ace1ccc3ac8e1727de232441f8843108245c444c88a107d6158c31d86370cae31546cf86cd1bf61a7c27d86bf0dae1bdc8b946cd87be36ec9f7889b0b5a07641ce86cd0d894fbe256849525d74bac6864a698ae215742ad851f11360f7c6dd83e31bd610240e583671a1a2d14604923f17a10f7e2b88a69085615740e583dea79b15c421c81cd0ab929a69868dfb14d2385c44d862707c637ac3bd87730ae238143ae849109ea1ce462243dfa61a37ec1ef81d903ee07a40c484b122b23752986c5730ae211fc8cf80150b16455a534d30d14d14f262e291eca61b17141ef81d903ee07a42588dd522b206248f6c04f22ad45662b98575285118ae31583c91ba934de2c393ee9137226c6718e130ae615c469b8dfb073a4774a1b847f233e50e46c28d0d002a006c2c9869b0b16385c8f48dd5225e381421a84ab07c637ac0ec8575109236ec20383b317f944be2b8843d261a513c2ad855d1b761ccc0d485b10d8a49744464d379136338c7098d371c0a10f4a154d37a25e385c44d8ce31c260f8c6f5857109ea124469b85c11b76101c21a8c06a25f226c6718e1322b244bc70251598ae21d5421e855aa25f)) (q (ReplayFast.packedGroup 6 0xb661f0800b196e0b9400081f70ee61dfc6648469061e32f45aa871119d61bec5aa8ceb286e336402685ed17620bdc16c8cc28bdb12548b38ccc88d3332400087730ae61dfc2ba83c719a20bc438882f119d61beca1b8cd9009a15cc6578ccd092a12c461d44378442168c9eb43e185d634241f08d11086e345439c877b0ee61d74000877f08d217b429082df19ea1c4437d8c508bdb0b7c68a80010ee61dfc2b88cf50e221bec633446985be345400087730efe33d438886fb18d910de0058cb700924e221f0c00b05d648b465b40c7823e1aa49f9400b801650c400080c7001611bc9698cf8818f0f84063800b288e000421b8d190bda34c423492d31a4111a620c860f051e025c2d1838f006e11a469f94371a5a123c46a883f108e210443187bf11420b74062863b1a3614cc9fd47e38a661a9629f8c3e8bdb4fe4236c3d51a4110de00083e1001615c42ba92d3086e2aa420f83fd07f600642c891e9079e36a221bd2d30002168ca23843708da35c46b4838f286e35bc24788d5108622642f6869f096517b6a2382f11af112ce39c86be88db4b4c000943708da2ff400092d3286e11b435285a3096617b41788dff0d520b646c546a5800217442e782f1131d17b620b8037071e183c1478221112622448d887bb107e4dfc2a288d489670bc4706446d8c1e08842d1846d071e11a45438df7092a1a7c91d88d488db183c14782210b4636c45bd846d1b6910de969843688db0e5420c87390d3e46c221bc0010df210da234c38f094e348c8d088d4886f000417883d51b850f8600084370015031e005800107c2031c21bd1f3079e3762063c0c7012e002ca2383e1086e00d400085a9043a183c25987e30bda341423791f319f233f420e846908da106468445ed8966002c0008a8508de107467c446f96060f2c67e446d872a15cc2b8857516c62d745b0846f076e11b490e44b3818e002ca2383e1086e00d400085a90ae215d42598a8507fa0fec00c85910b1247a42f691ad0c1e15d43f787eb0f7a22849ef93c30c7117b620b83ab006a16a410e8da916f636c41c885ed0fce35cc655826904be34322f6c60f11221aa434f8d7d05ba370a259c405018e183c005944707c210dc01a80010b5212cc9bf87bf0f7a229c3f785ed0c7112ce00583e1018e10143079447086e00d400085a90aea107425986390ce21a943f787bd288a4f7a352c0350b5217b62f98d728967183c04b80350b52087444f88a5114e45bc3de87f1277209e49ef8d731956064c07181ff04d2097c6868101071e1f041e585ed104a50dc8f98dcb0d4a2242063c00b288e0f8467994471aee000421b85a9043a15c42ba80c7150a0ff41fd8d6f003218242c8839523d235ac2e784b30fce224434f82ef1af1031ea2384371aee00040638a7b083a35c46bb8437006a16a46b484b30fde21145ff848f286e35ba53dc41f0ae21572259c0350b5235cc13484b31ac9031e01a85a9288e15c42ba81a903960b846b88d65083209a411a87ef0fd61ef445080c5018e024c07d84030c1218e43acc67108c912ce01a85a91ae632ac12f8c87287a350221bc291051635da1f0d43100150b462e483ac8017002c21b8c0107c20b446808b850822183404c8c210002168c53d91ad096513f68b885628967345c005843718020f846808b85286e00042b88d2d1a7e1be42598c7f18aa34046788d20896734fc63787730ae6159c3bf85710aea01dc08a870f091631248a18c3b188630a410680e5096613f43ac4d1780162d5421b4a7b8ae21fbc3f587bd14f534366498d91287a35225c2cc2105a234ac5aa94371bc200042d182e11be61a7c00087730ae61dfc2b88d970e2209a437d8235170a4dba680c2eb086d29ee45080c50c7606a453d4cf187b20002671c42b260d32be2e486cc85a30b446f74cab8b5246d264ec5a9046931ce020919c98af01049d342d181320e4ca1b8dfd0002315c17282d11a76361c10e80350fba047c3f387a700aa31cca1d8cae98e715cc2ba805900ae37641e38d5c98af0bbc6d194371bfa000470d85a50d3e1bec1758d3b0fba1fb444c848b0d850f86600800b086e315c2b881cb07c22aa46df4c57886e002c2b88c55086e0a441758c5698c72b6405b89ea98af2aa46904c218ae2308462ac1cb07c1308601a803705d63482600c4371802002a607c183010d30062b8943297fb0bc46e14b6b8c320a1a4f1c11508bd1f862e885cf08e3345c1e38d26886f002c23884368eb31f84080447188e233e41e5800088e30004234c42b07a64c1c63c44379a02002c0008cfd08d21d6467c84711a22170421b86a78ae615d49e883c088e315d42b983c719e2456463c805704ca00ac3538d05043e02641c987e30b46183423887e71ae633bc028c5c900a21b32238c7a708e222423acc75919f911a667e846919f21d66581800088d315d42b983c719e2087c04c839300021f8c2b886a7085634142ad942b0eb2344468a85a30c1a104434f92e687c310ac2ae400b800211a41f08d091a02002c67c89e319fa2c0e8ac83d918f1278e1e58cf88fc715cc2ba85d10b9e33c41e38cfc8017345400580008f672c0c624852715b1002e2d2840f0ae615c42ba930d1a0a13d434f84910f6633f42e7800b0c1a34442168c0f076630023d9c5730aea0efc1e085870b9a0044424800b085a) (q (ReplayFast.packedGroup 6 0x2e2c26a8b808feb06ec06a42478fea091a6f9c2fd04ad37ae6f58e550792395a6f5c3d107ae402a6f0c013241137761a682869bab073406d4dbb87a60f648784da3803e03526cfc0692441367620f940c9b2f365c80684111dc9365e20b84091dd1362e05180d89b0f4eec09f4d85a21a44842058f569aff01a41e14d7d8d42046c1634d79827e00240624d7782362d826b9c0190509031e1ca80c69adf00d4a0a4d6b806a481a588c28f162112ce2d584b29ad3102494d4d6580724de26b0c203269d357610592ba994f4d848e144cd899a329a614c5b518512dc62938b709aa7042c9914d51806a35ca6a6c039046d0b6e2df82da9a9300dca284d45843a507a5ffc03717fd350e29393449a8308649964d19851e3462655c02f195521de2a188769a5b00f4a044d2b8aaa4bd2691c201254123561c788d4917f088445f48bb843a22ea68dc04322c5346604b860f04f1345e28184009a231bc498c4d0d8baa175c3c34d0184b64fda67ec5db1c8d0f0603883c099e707ac0f181ce99e317741e14ceb80da07e266cccc3189613945474cc389ba13ac53c4cbd87b20f3482f4cb78512097c12d8d9c995f48ac12b815924c1241e2ba80ed03f1241648289070b3d268643d8866932f265c26a89a0994f45145469145099e3172650c6650b3d321e3cd9104990b18c43c6867c888f039432b84468d631ac436a4c6f883e31b6056850b080130a601e91129843028c1434bfd8f3a1c3a5c2c33d0315263e24684a50946263c6e14b71832a2dc25bdc20d26a12dc610181b28b93080494343af8b920eba5b0c6a105892d76025915c950f047408d8d8095030ccc0c5498fa87236c2426c039230e08da366c1c7246d1a9ea138ad488e31aa421b446f853a0d249548591050511a601f806723790bd614e8280857f13d4a0c8cde811b0f3c0464139811a0f2c09c9439057e12346d8413988d216a410e82bf011a0e4409c85730ae215d42378d491b8612646d8839d23ba11fc8cf8d7d0232007c00d85930d36165c2018dad07a6324c91782f522920b1440a8585053a18446b4446f87960232234c2bf08d2128c2528dc288d311a415f808d28720f2c6d84469857e125c24c8d2105da370a15fc08d057e162c8cf85c508d2338c23742bf875a02342b98571057e11bc23f80150d9911be1e9848d194111a62348e0d093237da234c4ab092637fa1e3c84d0fdd0afe15f9439093e129470642bf893e12346fb408d857e0f1c920808d17fa0f645b843c78ae615d423842bf8bd22a1c23782bf286e308215fc5e9150e002c5ae808d17fa00bc2d4821d02720e545bd898f0d3e0f1c6a682bf11221f9c54042bf8c1211a415f8dc6878f2a1c2b98575078e2d842f4800b16ba02345fe83d916e2170421d86a696c32dec4c7869f072a17a4543800b16ba02345fe802f0b52087409c8d5d170a22443f38b6119552e16304860d08d235425bdca870bd211bc0058b5d16f623045b84b7b811a0f645fe4b618bd22a1c237800b16ba011c6ae828d1a8204445b04b718ae615d45b84a87811a2ff40b7826b026207a40fb81890ae6076699e8a20811b04548ac81d91a4e3534033808d0b2616442b985710aea17a4232845f0ce21014348808b1bb2004c00a8029007e01040228403090a2d742378da91b8e3084148849725350b6e3ab864885b3071c98842bf8c2221d46b541d9811a161c021823c811b17a40ec8d4d00ce0afc543927b16f630845c28c291a4e0b6402182db131e1bec04692411b51023634f811d0b4e00ec24b86c3117a023490291a698530afc54385e918520b542374c67807e028c8dd4c29857e2a1c93d8c2116f62e1401c82690b5208dc3f79205180304742468ca685f7126436142bf83b2353403381f70efe0afc17d830d04ad17b6409822311220b1c304941285f707646a6922f25520bec6938d4d0086019c197808c85f717b42d482971a9a019c14e8d6b05f6220c5ae42fb80720a2c04b82390fce45bc40982790b060bea2f6cd4d0bd2002c23785ed16b92dee0ec8c66950f15cc2ba8c28950309ac11b42fb85ea0bec6bf811b05891f869b68236827304e42e785d116f6263c37c877f0bd21dcc3878a871502300416c846f0fc229dc0c18b2d04d62ff2600c1390b9e17445bd898f0df21dfc2f487730e1e2a1c54085cd026229dc0fb81e903120cbc60041398efe17a43b98b7b0e1e2a1c09c4c679a9a019c75e48c1885e230262ac03902792dee1718a80950f173c2e88c55131e50e45438c2109122dea62ac5cf0ba217a424584a518aa3082543c5cf0ba217a4a1c8c21091a121c0058a87231e2d72540c5cf0ba217a4540800b16ba319c6108c6d090e12242458a8716f6463c4c74c6d8ba2173c5c285e915020b643f082690dfe1dfc3b987171659319e2f48a8118ab50dc2374c299afe0f1c6a14a8183ee07a4098818b0b9e17445c281710efe17a43b987170dfe2a342b98a80984315cc2ba8d53078e372a600d159245e35325fec5730aea32641e38c84970b15cc2ba8d95078e35125b1c26b27b12d860e3809096bb15cc2ba942e9607097c1358c848fc315cc2ba87e0950b1a4415b4a7b80ce4cca2f6c183021649221f0c4350aea1a441f0446f8002002c65b846f07c633e2234c5710aea029420143e18222118a16cc2d907c20b962ba843307bd) (ReplayFast.packedGroup 6 0x388e7358e229fb7455414782911fb63d6c92e8feaa2ab2d4c8aa8ef324ba3b825a9c25d28b128c61048b5328562e245ba84e114612d4e5138b5309c22d5aa41d41d290a520c7b68ff7206e497608d86a124b95216781825d1de1520e12e828b207950ce5778c8715ed41365848c87163539ae14782911ca119e6507851f0ca6288ca158679161931a6634906d2066097475f4c6998d2397c12f8e6c98d309ac73546bb8d761df4a33946128be2a3410b818d0e460bac3c28b328d771df4a33946106d20d94a41943328ce189c088875b0eae0b7c16782e128be31a410b935903122e040ac82b5054219ac1e286bb209a37aaa41c2e1151a2ccc10b9358a87b50f49494cbda87a0dfa35dccbd04d61aeaa3ec4a70745404671583cb1c611aee35d901123ba51f2a3cc5f50be63132548c5f3152132f6a3d8cbd04ba51f47ea5433885a51e2634c65309ce50cc634943da50650f29e7c09d279d4976252918b24ba1b02892c48d093e44927dcc4a5093a122c7dc5481894a38fa33cc79724fa19e2a3fcee507b23bba72dce691cb6097c75c547da06a404c7b588c31fe951ee777825d1e012a7e2908a9ea8f3170499c504da0620a2ca3650319c42097c71850279dde099476e4fd5a05a09947e94f69a04e3da424c9030962f2c5c26a8a189fa340841328fd09cd73f5c132903296830c8c18e8b409c9f0b849ac94628f0b3f543c28e5d1c9e098c72947858f0a09a412d8e6a8f0b1e1474a4fd5a09a09b413082671fa941368268fcd04ca4012826c26b04ba4132a3bc5ad0b4e40caa3ac5a90b5e16d488454278bbe452275bc5df054a45223c2c25f1cc91e0e3c28783003601c4a134e9fa09e0a3481c4e459d3e38fc72284951c993a7e74f84ad092e3ada74fcea509323a7aa39c497205551c635086c4a8df20fc8b883eaa8db39f412f8e62a8d71a7c3625469a01e3d8424c9016a8cf175494dc5b70c0128b694d8a2c96b32d646438b8896672ccc26b84e916615196175818ca8c70d041679208944b518c27484eb1449518e51084ef167151863688bfca8bf0a94a2ec3650569307e2fa85f3183d516ea2d826504d63f2aa2dcfe904ba40ea711ce23051a387aa2cc28d1de942561459094a83b38cca0e8e5ea8af1dc43be942ea8ab45340c7545399e24f6400d8482a5230a4494846bb9dca0f34773412f8d7604baa28c5af046d4bce307828f012e4bcc061544f8b5a064294ace73051a394a942d077051a3fea104d2850411283e3bc8771141d4a263cc9289252951162938c06a7df439c1489004841308249f753d98efa1774986941498d34a146348795228d2e1e7dc84951f4d2a365c393d914e6138c546543d8f3219f2a1dc3cd1e6d50ce9ec8b8714a550c63b8877d0da21c42a17c6d10e2550ae3cc867925064a4a897c28b225d509e0d381f898d34a1496f929318d14a1610482070402282a8f7d31f23de4b7287bc1eb03e602c48a650f38c36112c1fd4f2d841a4a12521cf2d21e6290c20c841521ed4a1605c853d25090926030824897731c745dc412f825e120a8dac0612369508601f8088877b0ef403a53d989de4f629d8c01127614aee01a92ba87071e641c1541f824a0542a0dc40b1f5508261078203041227faa0ccd11223550562ee83bea683161ca0a511ba2364d029f7ca5303fa2af25f7cbef09ae4fbaa0ac5890cdd504e2a3853318290ffe30d83fea817028404f81f8a813004400980f8a7f7187414253f98a7a2c52599cb3909a22cca9fbc0ab03f14fbe2658be697df2fbc2718bdea6c345349b08026a7b313ac2728c48a7af007c0a853c7845208ac4b98e1712d54f0e00c83c2a7771c745e553b98c3a0a0a9bcc04901214dbe2ea8600a6db00741e15361828a061a9a7c30d0616058c8a440c78446031a9a2c6130c914cfe113822b0615493e41c87db249d4cf62ea85fca673184c3254ca18cd23282516ca2b099628b2999cfbb09123eaa996c1a506d528ce9968a3309ca2dda996c4ef09c628aa98cc04702a14c3626184bf02ca0f0a97ac39d073212fa975c22b073a1aec2cf48f991ee23e42cf4b819702135c2658b7697032dbc2718b80a5cf40641e69012a57716bc11a529b89ca49862758b7295f317bc2fa8af8a49302f42e4523b833a073a91bc5530a3505862628161097d32f665e9058a45b06742aa851a8aaf155c94f521d86920a0a904c1670621481e19a8710a3f70d5c16682f2a3e7084c483416182c2120a8f4c51b0a2e06849125011a05a0f6480851dd87b20f4c8054c3989aa30e28e1c03d074546f689d8f271e36102478f51bb8e6a22528dbcefb22ba3caa8dac5d3077146c620488c8833f06940cf8482a34f059c18751a19c463c2c1e98f0ea32b00f411b5187a36e1f9a8b9c02f006a38ca8b3cebf22120f34888515d8ba650826fecdfd1bf5451688e8f53081644228a1c41d0856146a897c03527be4df411a512187ae0f448785113a32a0faa882c34905e5417e01c8234a0471bd4302500d80de095a774c605067e023a3fac0a10fe93af680a8ef10816408a511ca231656138459b4e478c622f6a70dc5530eb9139e2738a91189a13846344e17834a0d52709c073229137ce0378df289cf139c54584df14e9139e27684e7188d2e1e2758b8688d700442354e05945e134c5164dfd89da136c5be4dfb9466))))) (q (q (q (ReplayFast.packedGroup 6 0xfb2a67c5910c955336a5d94b12979532e3d086e50e1d532602292f2a98f09a411b54c5917e530e14b82b6a96f15bc2b594b6a98312b400154bd8ad615a4a5e44738ad615b434f8472934315ac2b6869f092253044d08472a98315ac2b4873909221522a5fc0a5004d49b62b5856d092a1a7c93688c8a97b1ce42a4526da4da11caa5dc56f0ad618341f254b984d23532a5bc09907cd52d60d7854a88eb15ac2b6811d08e952ce1f394b1a2e221e2a57c125004d52b6283848308fe1ba49894085810a488aa55c60d07d51ff602287fca953010c033808aa94f0de43738786876b02bc1da54a58972241aa51c07329494b9e3728710a273005c01080d884b344e412c5085a10a421c1e98e74a3bb528c8ee92e6a94b17941e154a39cba39541e58e56a9431bb42625321869e4c829b8c5b326e1527e35b86b30f0d131e37487870d6e131aa4ec5db04ad1ab635686ab0f0d4a762dd9396a4eb07fc05b81b291a3082c94e40e781ce49d232dc65b04822342a4dc6e30dc2167a402c20b1009526619b92aca92f38bc8c18562900b201408054938f3a1d72a47c18b291b0104979548986f20d041928cb71a39521625c80710789520e37284c4a61b161c2c5930d02c2120c00d83c2a82b0efca0a947f8bc21e1aa3bcd0d0bf951ce0a4814306f6495c0fc819b25a1519e11382a8a8bf005c00e808aa8b33d041545457841650f2970d2e106211dae1059146853715bc1b9865b0ed60a6aa29c15b030d461650882a8826f461409b53d38b7e4f4c324544f8d5e11f29b6c59526d94a8e9518102a863195c09d542786c60af29f9c5870b2219229a0c28705514bce034808aa58b2cb42f78b2aa567187c1fd527d8c2a1922930c29925da21844074141811a000209dc79925660e02001c141000604ea774cee9057949762ec8600a36f16dc2c8861523ce17fa222c79708892906190831514812fee3cb878f17f52fce5fc853317e546be59a8b3b0a662a8254fc539153d469e2f9867a9fa716d4a3b4e138c4e513a702c65b258935462d78d508aaf1c9c2ab4dfd8de2469a695c5e51c2533c63968d2a8447088c9f9486b823a21aa181c37b06052fbe7928f1d07963c6a5d8cbef16b20c5419184dd17612eae33686610569172614885c8973f523c5d58b9f17b12eae18a832317552e7e18e8b9e889f113c67846838d06519a6fdc321064629da4cbcdfb1bfa38124c9c2911fb9243e13182691fa52416828825f2011136e82590e104be400a269c4d3132e243a269c4d31216136c4c944d389da134c4825155a4c228aa7efc5d50b761802784cf0905220a3c7ef4f099e120a347725095a06642547a9505780d233c25f0d1af20ae128c2448fbc8d771aec6234abb97c62aec2938be0a24317041d64fdb80ce509a7eac549108321ec4204e6b8a6214f461f407b822a01ea72dce5b28e63dba72dc495095a3d9a61cc1af027e00240604beda216097c82e4bd39df63b9412f8f3080f71a2403d4a0f941e42025dace4f18d12d6618a832317692c3e72d8fd504d6097483445df8bbe094a518c4d517d9229e52584d517a51aee35d8a750f07132453f46bb89c230e233cc79724fa19f2335c4cf166113362668a1d165a13b4594407b80f60b7c335943105d60634546466b8baa16862de860080f719ac1b286bb02221ccc07d87790ee219e43c186d128621d742ea86010b4216ec518945f056a5224a4382970cda1174202841f114e34b403d8e1f006e3952453c8a722aa523472892f31c3d229e587863b114a229c3de87f104723f749ef8ee2961f18343079078946319ac33c87832862175430085bb0b420d9435d81110e6603eca2f9489290e388c8aa8b53141f3f741478ee28f0719ac302945f0f0919e633594570cd6045c5468723166519ae08886bb14620cec19e8b0f0da20b8489982cf06be0da433c8a0f0a3e0c4c39980fb0efa517c15a9489022e041c14b866b0cda1174202842b0aa6513c3c18e6b16b217cc7ed86010b1605845164fdba2423f6c72e4e6b8dea0c4c7354b0f82221aec1898a0f0a3e19e4518833b24ba175430085bb0b160b848998b0f2866115c2a99453268237ac14b945105221f9c3f9945f291246dc1eb8e22a4bb1df4a308a3186ca28c2890d48528b2516a727ce2316a64974a2d4a31856a19b408b948928be28c430286790d76283c088877d08ba10ac7278a8d22424c4c5c051218efa524a7edd45b25e651ea727ce2316a6516c147947e9463517c08b877d1c9e2cca33cc3650d76044439991210dea1b4419e8369059e0b8433c8fdb0bd2517ca4494830ca628c2a4ac08314a919e635d912106d20cf41048678a2431aec507851f062604443028fdb28be0ad4a4481170cda11742159433283a1df489094939c9e50523c1ccf100321e0a33cc77d28c217a433c54919c62098c7104b0194322c2418b8b00a2ab098413391df1f963b74018915495db2bbc57d831915d9523e58f8b0906322c02a46c25b1cc62314710548ba9163afc1318e6ca91709b4130906ca9130a8415a5487a912401ca438e5ea9135224a43825b1cd9522674b825d209d521e13382611fad42068038f27051642025a9c29116a52c3ea19904d0c662c3c6438b36a90b40c4462946ca8b3097413588c51e0149761479026a2ab105c9794fdb8d76517c6344e6b9fb6) (ReplayFast.packedGroup 6 0x29d453c932914ce0ab451b80e3264e115452d4a479456076c8cd81db13520d8c50280b703fe307c53c8631148d307e53981db13520d8c5028c1f14b614f49464c1f983e29dc3d18363140a0dd447f890318aa147c2938a710ae21c9c638875d0d9e1b2479e87870dca526c1f991e898e30d8c5028c550a4e29c4393857103b626a405b8c1f14ee1e8c1ba88ff1206189c31f864525f6526c533866d0f0d31560ed89a906c64a345024c1f8dea2a32523c7c91439076e1b28a79183e0aac51b8a2b056229d43c686590c62076c5234c1f86c6307c5024a4786ae291a60fc53f14e52c7612982510b2235ca534c28f2105298e348864c935b0a0405393f691a70cd437387169193141423e489b9f3a125c864488d8b5208ca43ac59b0b1e193a40ec5b50b52431a2d6c5ad0b4e16c489645ef983e2c7c2f78b1c902b12242508f4a8ffb00d411c937d017d1f962c885890bf91f7e11494668f7734446958dfc8f5b1b9c186462b9e12422480a828b1e6517b62248d9e8aff16bc64a8d508af74ccc251848d21fd11de103820b13590f8e1978dfc87c32b14606853f18110ede978937e85eb01348b1405d80ba17b209cc221012e1e9a02ec05d248234c2046c5730aea53da02ec05d011a0f8c6da408d811a0f84652408d811a00041e5862a811b01742ba881480bb017404686970aea1eb44578ca480bf10749c8405d8f5a32942b885750f7636d402e8de500be0fec2c4938e80bf1eec6da805d083a379202ec7ad194a1eec6da805d0b5e16a470487fd0001017666e80990f5a32943dd8db522b2373c1c8803505ea087411a87ef0fd61ef4450805f0af61ec4030813926d60174706413982724d94000405f813215d40059391080a030c07d87fd08ca4efc704405d8afe0bd401a82350fda22643f792050fce218c8b780990722087463885670aea15ec3d89375027e1b149b8806100be01740fe81ab0fbe077c413881d09da4d0ca018d8326ae49ec8eb8df71ae211dc1a483b7177d1eee66e803505ea16d411a87ef108a1f946a487bb1bc91f963f28e0d287212246fb47e5895a1254a858d088f770e8c46a84050f751eb63d68de525a621d23ddd42d1c111eb63d68e0d0b6633743dd808d04ba355c2ed87e510eb0f846da47e58b7621623ddc09907261eec01a82f5043a15d411a83e10fce1fbc6da87a70f7a15ec684800b0b7621d407d87e490eb030c20283aa8f5b1eb43ddc5730aea015c02c8a688f5b33742ba87ad080a1eec6f284111c121a4422e47bb880a50b4704841725a636d23d6ccdd0f763794a238d71012e50e46fb83950f5a15ec08f8a631a111eee66e839301320f846da87ad0af621d23d6c03505ea08742ba87b10f5a1fbc3dd8cab018603ec3f2800090eb17148f68d08902b04343f2c69708c90bd617a85ed9b6a0f8465291590792373a1f0c5730aea0f641e6800129ee373a17ac2f50b8a0f8466e8291051638246b8842d11350f865ae82f585ea35c4146828b2a010bd6706857f0b66511c6f283e10af600e417a8cdd0522026470486190fca36d42568d49107e211c42188130fe222642f682370d8a234c3998d5729fe097c00047e58c3200e42bd857f0b6608743f287e7117208dc40a8d571f7e006467e939b0001205612f825d00021ff465247e5a88e37941c988130f4e17b44698d5700c2015c3f245ed86860d241638d8285eb38341f0857b288e37941c9857f0b66028c40a88c91b0621d440985ed058e1734446834305ea355a43ac0390b661f9c11b8d3718aa21d46ab4d378b6600e43f382370f9615ec2c88c551aae0a74954918b1949315612f825d00024d9465248c9814600e4a238de5072615fc2d9821d24f60d246fb8287050218242c8829d1aae223444887cb0fce463411b81a904ba540a446c5730aea174c1df8dce902b028c70683e1007215eca238de50afe16cc6da84ad102a360c93d83491bee2dac7048409119220fc423884310c61f4c44c84771b6e315240ac3e11c1a12b401c857b288e37942bf85b30ef61dcc40a8e090eba1024464883f108e204c3e987f116c20b1c4468c55046e0c6c1a181a9289a366a40ac4ad007216cc5b58343058e205c40a8813108a1fb445c91910d8a1b0c20294110e661bd469b8aff00010f867069507000254142db86191a12511c6f285b30d1a53fc325873307c233742168db52a12542ea1b8df6aa1312546a4906728d51f862d987e128d554166848e0905225412a83cd090bd2002ca82ccdd0146071c0889310aa07354c652550199ba0f8470454ff8b6e1a34324457b823a046c2bd408d8002097c046457f8d421a7c2bdcd8324f637da2bcc11d093211e634f8478848f025c2bf857b0af2091c13c457f846a461c3f3857f22de09e28c3d187046953f637284bea9f70bbc171818aa9f30b5c8be54f78bb20efa0d0c1a3034152fe01f94bea9eb17141d354f38b721b52a78c56b0ada36ac6d78ccb023e11ec8b294b6a9df129468541a18342009aa69c49d29a553b6250849d091636cc2818daea9d70cf40c654e983da1472a73c56b0ad230fa395c72b0e5a167aa72c6f52425538e00b802502a14f5e00993d6a9c3175c374859ea9bf15bc2b48c24a9bb0a7469554dba96e53660d7885729af21f42a548718fe221c2a6ac4a518ed534e2528d06a9a315bc2b5809d0c22)) (q (ReplayFast.packedGroup 6 0x1192475c15d2905237646e88eb11e213ac47e48f1844e08a44ab8663055207cc0f2893f0d221a5c49582250042005ca2f8c6903124d0c72748eb92ae0ab4a8848e98bd219fa46ed51325be20e43e3820f12ae256411382290cc61a4434b82a901c207cc47488eb11ba0404478936d290613a449c48f1844e08a44ab866305520384a8a48dd844e08a44ab86630552038400e801711ba237ca8a808b2a1123ae113822912ae198c15481f301c21e6c4ac80b3256e4db4a4184e911e123a6113822912ae198c15480e10f3623ac05992b711d123ae4ab82270452198c15480e112661a5c34892df10721f1c1078959044a23ac4738943020201dc5da48eb92ae089c11486630552038449986970d224b7c41c87c7041e54548fa88e991d61324474493389a224caa8ac077044a089c1148c691c9e234446f551392ae54464ac8464928f14dc4a3550f8a6e23a2402c0e51009262629c88e8930f413c873825f200d2486490899b13122492490c9871246148449049878a4e14e44c349898a5a2622a86c6570be6272e10383211395542e787828d1ddd542611282291b09541e1128227204f409c8188e1eaa0b3be4771825d1c4d540e12d9080aa0318cc317895492b303dc33687de92af256426e8956a95f195ca4cc20f28794bbe3c692eea85b0694a16548f8f2a2012a3dc6e52626057410c82b1067e523c3925201807616c490052b9853a0ad2956c0a5257149e693c92aca8eb1df43b8870ea8cf011404554418f2251041c0544d8f36201248ac8db01022452a23c52d0a8a14e4632542f88aa1592a16c22b04521cc41aa5411873207cc07880f5031e040c0c549cb8f32272aa03d3a70f09500e41d8382a7ef045415e53c587a642fa9dfc3cb1e394a5674883cb1d2943ee1e683d9219d43e694a8e969e87114c23248099012223a6c2ce232839207e40f87e893470f6484649958dce0c3a4c8d1411e45262e6c28f4321f2104479a4985891a43ea488c4871f4924360f5818a920703b422944ef8f2220121ccc399121a262a1ccc4d1130a0e644d18911132213bc481491189ca0e644d184e3122126164ca84dd13094e6e3738712a7074024841828b1e510e763c8838087330e641ce92d2a6fb0abc045537183e21e1a3e6c03d0b6a101ca0387cca6bb1a4415e51958b6a4652185c6e7061511ee2b6856b08f5003e007885b07d94d2e10e85af0c1a4d2c11c46b98b6a1ae2123c035048d4d5e01785af192a08d231cc60d081218e29a1c1c701a94cce2da8234a6531ddc3b68712a64f1e74a1752ff89ea4e8a124c5d304914bee1be82bca5eb17cc33f526f85fe095a813d02704d651ea5b8d26f16e14bbe318873ea5a7057426049a38dca4bd2486c39d09ba139427184cb121a268c7c48994a5674bf496382988fef03dc3fb4eb7866a1b9c1bc830d061607dc0b18eb70f0d3af66cb8ebca477084491d4b398a8a2b22596cb2d1672138c5944b2d89d2137459652a389d213745f351af8b7e192a5c2c15d17092a7e54f91ae8e8f1d3c3a38786a4f71b4c38a4f6388923d8a93cc5e10de24e92199c333064d496e29f820324b548262f086e52749360e20e8d82a3c714ec29a8b2ea0af198482b51d78c2618543c351598da6172a518ca5514622fd285ac4e118b53f4e3be87710e2d1b3ea3a8fd3202a168c80946c98d921b3c2cf48d38f46234a858c21128e6062a852c37b01de02b40fc50a39f5a12747d350a1894612847e450899f5212948854fbf8132030a7c6d0050df240224dec9bf063226f2526c1db149921ae246886a884f109c3234f8ba78a0ea27c4c15d0dca130a784c5db134d3a2630c8c20934f056c806407f80fe26ec04189a680ff020403f8a129d0f1bc49044e838a0604ba534d0eb14d23ca26dbc449078102d66db80b5082e3a1c1ed8e829d0f101408a845f016a105c20890a3089242841e78db69d0b0a5c68c4e0d8c3e14242004de58892528a2fdc5fb293536de05a8417214a10146db90a10d2e3794704c11508cd37dea4f84829bcb0f447414db7816a105c8528411214611246db43fd815211341fe4dcf84ba35426dbc405275936d62c9858b0bf9366e28492b29a631a5c30240b5880a498c20280b51a624e547c64d31882210642028d3107a602d420884051b36360c9318f889b37498c7c54d83a81a1124424801100264f2c1e14d7388920f0a6b8c69708cd02d620280b5002a0ea269bc4a51ad502d66c18d371ae201dc20283af0262189c0599395074e53d41d480b507b642c269bcd9b1ae635c420284111a6e4e541ed90ac9b3735c4202841907b64e5485a4d839ae610142088419094a12346c18d9b1a6e53d48574d9b880a53d485b4d83880a53d48594d73880a162c1d34d71880a104420c8d309ac310149834d578d5e34de28184829a630e9c98383a90b123a247428013074a345c7434d098dce526267ec539190d337610580b72545329621592628f4f129c5ff42459026087c350811b11221e9c1228b6098e3165c2414c5582821ab2588c57325dd1b7635a82cc8db7209429f871f03264b749ae873f23c6358436d86dd1621307e34f811d2705291e151914886970d2c16641d1891e16d45ff4103808252ba07ec0fd03a2040a515c791032a14cc97f49a981ca49e422341db86ca076c4d48a2b06c6281405b8a73148e) (ReplayFast.packedGroup 6 0x6c415988df070e00844a9820111ee021c18d82748043031c0d888df01fe0a5c1598363122e0d5c49e836512aa1c7c010801701aa038c1c382b701ba0904113831d0db21e2c77c829b0172250c22a89408403031c0d888df01fe0a5c1598363122e07fc1ab893d03260d944aa80e307160e1c1c680dd06e60ccc4a5856d02aa1ed426941b181ba090406380ff06e616742c7859b0b2a03ec0d8893d04020c4c18d831d062a23e44a9893f042e0d8c1b2838d0562245c4aa89510e3e19643c68333129615b436f889509a7221498f894e86671b945c282ef0e25080610082b1018e0d944aa8951048203fc3ef8227070e413ca80894106c6245c4a78333101e039c22b89428667222c98f4201818e090407f8297056a24fc43a891704020dfc418880b11d106c607f835d06be50b41ab891712aa253449f82011a4614cc51592d5032a20e441887db105e202c0d8850101ce00cca4b40dd818e037213ac07d1cc9090e7cd825f1ebd090606380ff04820376269893a818f0ccc08880ff052e090c1c382b50666031c1128227045209d406e82410446089c114843916a50376197833d062603fc06e896712ba1e541c0883110160a6422c895e8487090c19947df8b1e166c1b282b10c91037607f827312b603741ae942d06ae24644b0940712b90cce06380ff052e08940108229002e0acc1ab838706c60ccc06a87df048223844ad891904e602dc76f825b1e0d1f7e010801701fe0a5c159836301aa0e1c1ab8225044e08a43ef903d25f63f2c76e827311b91f7e11282270452088c11382291ab210e614682911de9090e13a81150485088e76e82231fad09d607f829704ea0e1c9f4427581fe0a5c5428115044a163c113859522d21e12121c111044a089ca438e9f045254245078261045f3b74111c28f1f95031e47d80ff052e031c9b340dd92b60d7c4b440c7803a005c9d38363070e0d941ab80c711f640f407f822b044a163c1138595290e037415885ff0616088c12089650c6225a2111c0ff044a089c1148fcd1f9609cc9b840dd81fe089401082270452005c06a87df2a12283c13982611f95031e47d903d01fe0a5c00e8017018e0acc04383871d3d031e11788fb207a03fc14b822b0042089c11480171226042c74f838705c20b8c15a887501ba23d421c8e8b1d8639b473f8e4b018e1a84121824104ea09cc08d8e8711ae088a21cc40501fe08ac1138229051a398c7388e391d02090408d86a116c2205c4098845117246448bb8e75087239ea063c0ff0b3a08ac012822704523a2c7618e6d1cfe392c350824304ea09cc08d8223018e236475a942d090923d617182e101fe089c12e88ff04e60a3447a816f1ef923fe11382291ee240fc0b784a511fd3a7e11282270452521c146936d04ba099c74f536d844e08a4739825b1cc5244e47d903d12260454a84503d81fe0a5c2cd868d28ba53fa6acc2250452540c5a9c22704522422489c227045209745a98909a07a0a2c78148fda8b651b472848fb81fe0a5c9b68387056604449b680ff052e0e1c15a8225044e08a46ac8e4f0d2231a247ac8fb11ea23f41af942d0402244c484853325a9356607f8297070e3562a03c2010a6628ac14792d4a6e3256c18d88faa6db089c00e8225002e501a9a1c2631fd1283e1128229141d4cce17194caa62b52949104d33851234cc1318d1ca5f7089c11492fb04d2096c780828b20754bee113822924ae0a2c97ad03904be41fa92bcef904be3c9291bc1ef26e11f3624787cc9d6f1e8c75b4c55851231528cdc5a9298d234607288d0a24b00f499948c98d6e23221a5c12b069539ae39392368f4f16c43d34c398b5252e2042c159010911de107847697f710f46ea499f8f362fea4b1c0a32641255e1cc829701fe495a02dc56b00b5251e0198c389273150c7354937894a449243ac111126e0da411282270452116c43a8697022a2ed249bc36912aa253c158893f128e48fa499d23f11c923c6499853f11e124ce4918525124923c6299899a91d3039c22c8942866708ac113833291bb246c05b88e28fbf238c49e88fb00fa542233fc297233503fe33f80ff12ea0d9433f80ff12ea255c4ac897f055623bc072894f055a267c32b89a5262a0d8c49240ff92ae256433f897f003a0894113801711ba0abc34b88ef126a039410587df016603fc3e2808b106e1e14189837e8fbf23a433f822712ae237415789350d2e1f7c00e82250452005c0458e4e91d319fc113895711ba0abc49a86970d2200741128017011631a246ec7df12ae256433f897f0456089c4cf865725f60454088893511ba081c48588e902760c4c18a832712c523a633f8935044a163c11385950452180472748dd8f32255c4ac867f12fe195c3ef8225044e08a4949943d106e393c45888e88fbf253c33fc67f12ae237407587df0ca60aac15788f112a224fc3cb92df106e22c497a48f192ae237407587df02220454157858f0b3623c4a84807b0c9123c6113822912ae237433f8111022a0abc4ac82250b1e16541ed936d0c02541ca2d83d10516406233fc95711ba03ac3ef865304520aac0888115055e089449b892912561e5c10792df287a20dc71188b107b619fa269c59d0456163c2cd82270b2a3a1c478832f0662134a478c22b044e3a1c2ce858f0b361654193830b09a523764ab895911ba))) (q (q (ReplayFast.packedGroup 6 0x15cc2b385710aea0ecc2938203186a308c62087970cae50f455d835b17820dbc0c9844708864c6c25a81de888f15c42ba8c230fc622d443084471c0a27941558b948fc715c42ba8c230cae1e5c33e43b38c4e04641b689830736190c6238575184a195c1b292b517c50db608c857106da509456a436d8ae21f8a0f8c1f10ae630dc2ba8c2502322b541cd843519aa06bc1d9800b29ee371a0f8c5730ae207c429384d1186907c608c857309a22b420aac6570f2e217c945411991e60464a1c8155093e20b20aac11903ee07a4a7d85730ae207c40aa8c3f186a135453841f1823207dc0f494fb06d215cc0cbcc4b23b230f20aac11903ee07a4a7d82e30efe0b5c186835d06c60e6c28f81f111e6073c06885730ace15d429289e717c62f0c6128c37175e29cc102836d0f221dac0cb80e502aa500248ac5b124be470a08cc8f30232127c478c49d1a29046647882df059e04641b48571122a12ce2b984e90877135c61b41198736147c0f881e911e6073c20286f5023233bc68a85b3093a246c36188bd108a470c2178cf882331dcc3bf870f0dea06a41cd8405093e046421d8d3f007204fc3e788430966370c2da83a289670e6c28f81f103d223cc21781ce8877046424f851f03e207a447981cf0352246c21d813f231600ec01c8c7f26ca348221dc39b080a1f3c9028843117a464436184b30b6634ec21d8d20823315cc2b8811908fe2a1a48dc69b0d3e1a848cf8d8091e307a447981f70ee615cc3bf818b11e124566248c430a4a3142479c2e102960bbc3b985730efe23c6389911a8a530ecc612439b87360da429448ef83ee07a4385818a91db00fc700808a91c72c842928b1887370e6c2b888db11c63052473d1db14ba138460248e59822133c60448e3983a14ac60448db91b614dc2908c1691bf21dc5658525158d236e6068525180d21de293853f182d14a61cd85710a5221dc29c944490ef2b1c2908ac487bf165c2c5864a8737287c2ba857107360fec34883df10ed0e6e348839a91170044700439b873621dc44588db1bde101c6df48db882610346d6488b8b1245fa43bc87719ce103c6f748778832103466a439b8ae215d41cd8add10ee36fc20c8ccc90ef104c20a8ce68a5315c443b8ad5159214a457048778ae221dc49c8c088b1b0ea41d380110b1919a63be87710cd2199441ec5950e25203e65b8d32901b0b8ca7c480b89ba139452f47c39eae0a2c84c47b78c7e1914417475f86c60ad2394c03f2611196e29d8c868b2b1b4c3658240853334ac6884273816e454a124c53b247d06ce3938e1a81cf1b9438940e3851e40da00bc0e7003a24a407182250b1e08a400b869108aa24b442491390c560e844984195a26a3e9a073d4c301fd038e07f827301c609240738595032a08340d9891f123a4b7c41c87c710c2250c08041b3841a03fc0d9865b016e4b8c3e28889106e4c7c96f897712d61ca49e341b38a4e0a6491f893e832b03fc4a7896d124a02dca1681ff25c6266c3e181950fae24840d9459584e6092407380ff0b2a253c4b68925016e50b41ad81ff25c6266c4d287c3032a23c4390c7d724e9165607380ff04e6038c124820d0b2a246ca16835b1246249c5bd88890f8a24540804595841a03fc2ca865b016e4b8c3e28889263e1c841b2896e8e4350b41ad899c8cb724f4a16894c8b2b0a641ab893c8533083407f80b716e24b8a139c24901ce236c47788e3285a23b429383571265092612480e701fe236c47388ef11be080c0c982730532203c406888b104e4b3c3af89890aed092607380ff049225fc4a7892504e607fc05b8299258e4b8a124c0e7125e092400e89288493083407f827325660a6405b880f0f8e24548fa40e786c603fc07388e711de239496f923f1072218497683dd0492543c479424981fe0d842ab88e311be1c8447640e781fe039c1248595134a25fc1b0896d129e09cc930829907ba20342ab8827251e266a2cac59506d226022cac0ff25be20e43e3883d10c2250a124c0ff12e225dc1b0896b127e09cc930829907ba20342ab8827251e25ca073c65b126a165496f923f107220c429d85370a4a2184405897d01fe4bb4702829901ce4e8c42d87b7003a092249ac01d1269196e07f894b12ea25fc3c8876b1062202c32d8934929703fc2ca92df247e20e429b87c710c220f44be894387a238124a0c3c91e6d24be00e892e92770a6c0c448fb8aaa067447d492b8b6e192248cc07119d5245e43a81ce922702bc311828491ff115415e48fb8426491247cc23f2456176c0a048f7865e4c0a47ac5710aa6460458287868b2b007449540758b2a176c2ec8075004d23a63be87710e2123862ed82270b721c1c8c086ad0c42090246ec5db0c0117762ee947e87330e6485846c987321b222fdc3990bf5040e1cc810291b30e64a5f472b87321caa46bc39929c106861cc81a090eb0e6497c482f8732526a40bc39928e51f7e1cc94548f6b0e6487b478b87324d8235bc399194119661cc93468ca30e64968459f8732471a2cec3991e79166e1cc930a8a030e648d944d38732285206fc39901bd12161cc91ea87030e648ea43738732453a14dc399229909d61cc8650804f0e6401342418732167a100c6b70a0a12120d8c5832295037692783808043104420b9054803b090406380ff052e0074113801701ba) (ReplayFast.packedGroup 6 0x1c425e49a5a2ce36ec75183cb1d55268e84289a5134639da4d2c3cb079a39f24cec82f0e211d1e45587470c9d266e2f1926e931f121432449899f3a127c8714983a1d6438c2558f9c9303095c43a837303f125fe3bb876d0e2125f60258977885e362a4bac21122d51216417848492e71d3435649718b8210b4325496f830a05f40fc496d90ea07e24b5c10f020a07e24b4c9691de2168c77749698b5216bc7a94967853646924b2c37706be0d3c3d2872e92c31fbc4afc033240a1ef46bc495da1ba06bc790495b8b6635324aacaf709a22bd24a9c5af0b663f224a8c0351f7d07de14881f6929f183488940a9815a02a43bd4935926a253c79c828b211d253e14682911e15253626c8c5e92971a1c9b745138a2648da4a1c03305ee46fa3e5c72b0a350afe08e81af00660afc3e5813e927f02640fb436f8b5618341c984f50d3e224c2c2885510d20dba49ec33f0f461c4a49ccee3200606bc7af43f587ea146249acee720360a3c7f049339fce3bb4147902e897b12f4982493186f2056c0fc492f828a05344ab492d842e03ac0fc472d87ee1cb4a74845292531a2c493c5b724b9249625b85050a0e14a4000844e924716d48e1492192ae0aa248fc29d12252476037806b03f1246e34b81151dd10d4e1a981f89233101c97f48f391e624647de84a71f49246624784911f5923ce5c38fc291e302ac0fc48ef8dce481a06fc5b701be49f2470c5bf0eae1a34a7f927d268a15d43f248df91be05d40b78f5e91bf394c0b88e368003000448c472980021ca245ac00111c1177600085dc915f000485248ab8002475a439c0011bed1d1e0008746873300041cc4861800226b236ec0010db9131e00084c690bf0004a3b48178002205a416c00128151f8e000949e8d5b000435647dd8002505212cc00104b11ece00092808f0f00048db477f8002529a3bdc00123251dce0008cae8e5f000468646f78002480a35ac0010d69167e000859e8daf000499b459b8002166a181c001060519f600092328cd7000465346438002479a242c001090915d600091808ae700043974567800245d2294c0010f0d07e600081f88a4b0844679818a89ef294c2648a4e83b3076427b8b2909aa2c9227bc4e10cd512d63ad800a8967010460744b1a72610743b04487905e1c4a236c00112320f0a1cdc001044e1d043a6863f24560902172d33511bd062601a80331ebd046608a839a80bb05ac93b400b88621932000c46d00022aa4000800b023201742ba8d9f05ca062466884b10862376424388d4896315d44f1800a85cb00041cf856709120b92243c00b0aea367c42387f1235a346c693446d87920006000800b023201742ba842b13c5111e9c587dc83ef46b401a938a811b164c2c58600800300040468567001615cc2ba8d9f1b52111c0fb846d186e13ac19e8a6e88db15d4268852883ef15cc25981f6888f02342b38dc30ee615cc3bf8d910e261bf40fbcc4903d3134461d408d896a02342438cf8811b12d4a1c8db1001615cc2ba8131131e02346cf8da9096207a438588ef1b2205c453741e98ae607dc0f494fb2235023625a8001888e0002005c00b062607dc3b9857303d21dfc0c7911b011a1c5a172d4391b95062608c82e500b9002e005811900ba14940c48cb309ee4e84649418983ee1dcc2b981e90efe1af4170818922361c3c046c08d08d913de1cf83c909ed0b1e35482c68ae30e1c1a04567931e159c6e18d15091250dc6ff4567931e12842458b4519f1111632b8444811b046402e85750119149608c805d0aea0f6c1e8800109ee023621593ac801707dc3b9857303d21dfc646800b0262061c88d83d10e2e02346ca400b991a33d4005808d271a36541e68d908017046402e8001001633249e683d91b2111b623684f689f310ac7c544f7888e00040468c9907ae36a2223c3d5088d12d608c86f700b9121e08c8b5500b90afe8b88863057d0c7e8c8883f1026046c3508d770b6246440f88843063e4f8a23cc367057911b61e883c91925111e1e785730aea36a41ed942919250e6e0c1808e86df52ac004847886db16cca384345937226cc29289b485cf169c01d83a283e3464401d8d748283044415b4119828204641b684b282830dbc0f883450ee61dfc38b82e7028200041cd825f08d9110e8ca85b52592470a08cc36d02321eca1d9c32327c90d1622381f1068a0ecc36882ef0885111e34b8575115d110e2b98a5722350ece17181f0873707c40fb81e90766110c0c4844706de121c000814104c609941cd82e71919121e2b9911b0e16121c67a817518f1121e0b781711919111e1b6811918b10dbe1b681190ae20dba221d36b03e10ece9e481f0873708fc581826518fd0dbe54e8b290a4e2c9a1b6c48703e250e443981f12872171424f91ed1a0907c63b9877b0a3e0d143ae839b084207c21a2c119068a0db44c143458ae2511c1a285210a562b9a1a2c571288e2b8c29b8ae083e307c41d98345286e0dbc25588f086df0e6c68a84a906dd0ece1cd8491091e0dbe2168dc2868b0e6c6ff84a7085a36c20f8c62702320e6c2b8857506da260c32181f107662b545668ad315ae13dc27c865729322aec1ad8ab706de15d4566865715aa1e5c2b98ad103ee159c3bf867d0c0e22ac36b86df104a2b645588345066a4c3a1d9c11906da260c1cd86430c4e)) (q (ReplayFast.packedGroup 6 0x1a5c34c8117022a0a6415780c7101e37763918b8099131a5c34c811505320abc0638ddd1912284a6eeca33101f1c54a11921705da1b9c4074d1d89ba2bca644c0c718f713ac57b4b4985123224130825b18f52d065a08b5b062a2d22644c2891912097468e4dd9a3be3a3a223c035088d372e794841921c9197632e865f0b2a23a26ddc23f04a623e614488f88533031c14c8217022a0b8419e8dba96ef2ddc2748b728de70b3c25745738b22165c37985729b774d645c042b18bba303a14cc2b11b760b3c1a082af0532446a6e3c3932695370e513808315dd36fea7a870e9b77031c34b933314590a6614c8e86857f124c15f4db1a6922a721b9c1eb01620dca6bcc53b1af11b562df86d49b5b16fc3564ba796260c6c5d34da99d26438413590029b2b4ba44594d918a7214dc5524d819b022a6c29a8a9c9b0314e49fc46ad8d5a1b526bcc5471541031e34880c69aeb131ca5082409ab341fc792828b200934fe01d8ec49a7741147fd825f218d34ce13182691f9d2b8e12d906e9547495c7714a97a0ee3c6c1458ffa86332a8c54b8319153114862908ae2921324247eb4d2780220064980823c85930dac16483549a430a341488f0e9a1b159c98c4ceb85a630d2664cfd11cb1310e2c385930da92ed667587de97630dac1678c7e973f0a6c013856703152c7e8648f1b051e41da544c40527291e064c98d8504ce0984117948686ef0a4486440c78d2e031c1bb87a10dce0cc438b437782220ddc34b80c705be0bb438a43538f421c3c3c08352941f09b4133909508b73bbc1478fe888b30b8c387437788b611641bb81151b0a0f5c1e8862b0b1a24d21bbc0c708b611641578115020e1a5c34481170f420dda1a9c7a10e1e532c1a94377987a349c6908a8906ee0d340fc85290dca53d438a833d141e0a142c48849002200540b44a2586ee0d242ba864305e5031e0638a8d05be0454a3243e396f6268c14789a4864b0b4c63f40c7822a044422c82af020e1a5c3448699022e031c1928a251b0a0f8ca5183d112690f8e5da83e316652896a0c8a2529462ed21a9c7770fb90c96192835306f230f41a68c589473528c1df83c126a524ee74394a31a2112be88d941929463a1a1a9c379050621843108c42864b0c949058930864b0de4192911b02ce0d4c8be43259a1a5062063c11705621a5c08a82af0222116c25783250682031c49d8bb5147124ee129893b04a128e69318a389277161c9e840c786822c7c17080c7176a014c128801912752c7e1708a39a6b22cca192c1150222264c1928b9f163e18ac51c899317622cca58fcb1f1c46105c1ec950a963f50741ec90949327420458f828f13252c7e771828d1e0d12be08b86990d120ac434b8107022a0abc088845b08b212ba51cc11502ba498c51c44af9a4e2c7c1a08d211a7612bc664837715130a0c5448280999330f46648528895f161c2c884ae999333246994d3b8b2e162c2574d33850621842cb8d1582ba1bca58fcd27163e34841d4804f0319203e3c2880f1a29349e61e8d0d06ee1774686834d08d934868ee89a505222dea58fcc3d064a2c7c3c294891a2b23e41294b1fa2f228648de83a900260a142c483a69433286458d84ed163d1bc616982df06190c460b386f105920c42686c283050216449e14ba58e9218543274b21a7ae0b62569cb2115a503ce0f281f301e6063c0c58041011502ae0558ddc84b32e94a29825883e312b40f844af895e2122682c01f050107d625b852883cf1894120418783ce07d40c34c9999320daa67cc72f0c0133d6055828699df16dc3254ceb808e06324c0c5db123a2602673c5b10b6a384c81b4cd597c2076a668ca871f853336052845284b3176c12c478b829a1e2a664c34d22d61bca65bc5b724264fcc3a8874910bd32ce3be87710e2532be3c081f50989235e31288d68dd71ddc3754ca7a1923a5c1e690d093c7278c4304ca1905e1c3a64cc2cf06a9324e3ab85bf191b22ac3244c3d8c4230f2375c6250dd531fe3988e1698f3028c1ac82808e5300fc3fa872898bf191431f86ea941f00645074c5983f2310e1808528987b0d3c1414c3b8fc6489261ac35506d5308e3d1877e91df1e8c4774c178f464962607c0010789303648e825095bb084c0e7474b8e962b725f8d1e908f92fae375852897bf01ec1b54b7b96f640441ec943a9783164c9124b958f3a1dfa5c3c8f904ad2dee7958f3107a638a25b8c2ff0a51086e10d834105fa07e25aac4a911e52d1647984ad24792c465a28bf88ddb2c4437682409283250479583cf1e6125061ea894096a72d4c80583cf20252d4e1ea83c920312d1652c84d517e113de27b8a4d17be13545f144f789ee13842678bea964f05d40b88e4a96433cbc0b88e1c96333cd437d8f3096071f8c57ac6d724492b763a9852895a73cbc7134ac78df23c9255dd41b1f692aa67678ed908123b42549c63515252a1e25184a5093e441a538c5dd0785297652e8fa91c920f347d74a5d94ba0f641e58e4094bb38fc1e98fa08dd71bbc375824084fb0a5c07f837b04fa0d3414d81f894af0a1c527c59705991c2630f85288e071c0c384852894573fec80283cb1ff9287e1ed83cf1c55285630c8240941f007c0b449e59ff6400c2548f5e93c70d340fc49b98e921d4429449b386f60a6c49649ad9c4e3c6c1e68f1c897b) (q (ReplayFast.packedGroup 6 0x133c177831a899f1c54176871505de237c26788df0e2a1b4493d881124320a2c9a68ad2899f05d40b8847784d2392218dcb2723c107ee177871481d3037438a86d119b103765e7837b0bd2037418d8a8b151e18c42678a730d8e023449584cb14fa19ec45b883b01d215ec39f836314a629049498dfd1a2245f43dd81fb08ee092c98a819d025d03a62f486310cf622dc41d8a7312160dec39f8363029e051c529916314824a4ca4391890f76059c0fd84770bb6092c280923501d20e0239fc6310cf622b4454878d1416151439f8baf15bd1b1e06e86c6975f0d5c5244adf94a6082471c942a925749042dd88dd290d133e06e831b151e2a2c31886c7099e3a5a363c8e71255133e1eb83d121923344868431b81ba2f3c4738cd912562e8c3188adf164e0c8418d84cf175e1b1a56fc0dd19b2239c4958adf179d2ebe1788b4895bf2e8c3188ade974713946234adf81063a5a363c6e5265232cc3898bb70f462fd45d1863122fa0b5459344cf86360c843638b2705de4ca465984f70f461dfc26746c78d7618c44a645c9a1d6128486440dda64e1b9406e84d594fa132c53940dda64e1b9c37286e30eee1b4435d86010b6e16f4a49836906be0d9428f8209191228fc27b87990706037441c8131026a1f6c8f088df0b922f0a267cbaf099e2eca06ec6c709aa03745e146c7899e2b7c06e8bc88d831b1c2be86c0976f2fe46118bb696172c2c50b4ac7958e3ca2773c63318112c2e2708b0a9dbf0a849fd4ed19ee6097471e4ecf8dca28b2507ca0f1b093ad659f900d29053a7e9078e95906e22c47324e918a6627c2508ca11097f462459f84bf0982178c8064e539ca60a44146825d2a0a258c81c4e538c4e394c87c829112c6389a741c6e5284539f66ec83d707923a4273dc3db1d2d0dee1ba837b056536ee3d08785242e234c1568dba9ce31e1490b8e709cef04443c04e758b7223721c2c83b07092d265a485b90e0e1c049b786010a52176c3c194869ce31e8c46982ab1b753996318867a9cb713ac5864e179ca6385c720ce4107b60f5c8029241218d39067298e9524820f547474e178d2e385a488c7a31221385e1eb83d11ff63ff4668c5bb24b92f3e5e78a2109ba28725e7c4e509d62ca24c2c8e70b6e192430085d7137124463d082bc8a6f1a5c15e45218d2e1c5215ad4470a6e1482159c2b3018e0ad20cad135032a127c4884195a26a26140ca4a8799a22a1a5bfc5971c2d2d5672d94688467097c1194b4d97f218c45ab4833906622a44188825169a2d545bf8bcd256231825bfc63125de2dfa5aacbcf256231925a6cb8325622d3256fcadf099e282a5a2c5b322591bae0e281bd03f106860d0851c8cbf070c0dd81f882571df43754127824e04aa2f3c65f0bcd23ce5a288f309562d5255dc6e70e1d26468a089911c82101c78f4aa995522aec20884171f451e0e2df88ab0e82192235dc7830d75143e287843e9cc7165c1fd45138a262b2a72cc79d0e5d187e38484008c37186c30f86430fc931c6364855e8e13186c384440398e2100a23fc50308fd1d163a28a289aeb1dfc5c34b17962e2c6a073c7a301cd1a063408d749c83450478d4e3f9c7e431c1e490ce9c7f0f3c1ea90be974300f45d04021a0b6008477d4e398eca4b5a71bc82f264d38b64738cee9c5711249e58d7e9c4707942294beb86f22faa70dc78719dd0c7e256831e8cb31b9c32c46ef8dde4aa2560d17d1d064cea51fca3f0391239e2c885890c01239647388e514bd202e4058ac109d630224a1d10d1e663eac82d90a702e2250a51fc4f703b229041908315099228fa3c1ce1b0f062a2a70dc4cf216934fe01b8d3e974300d401c8ece96031d841b54a298eee1db438744ed96d228a42768b648393072451e8ba106362932502ca3b1601135656a8ad109aa281270bc58b0c91384e2c394ce9c0b00549184c5f98be2d9e03d89b88be32d9c57885f116d1380645f916127450e6e322839a86670cf41994dff83ca5042123c28b048d205e10888168a8f14f42a348778a7a21da396c4ad240119963cc927e87eb199439641a383460fd2320c0c7002d109628184250b12100400f858b090518f6320863d018e005c12048f9847e23e202dc81900b5003e1c9800e983f126460f457f852215fa096c12d29591e1e30987868cb34cfc32c4df78a822b9a517cac30a8e2b52500ca01145e14f429d83211549334624d8cd0950f2a1c8514def9bde3e4424690c283cf031c00b81e687670ecc5d0831d17cd33462508cd09bdf12242518f969477470451d4b5589262d548804bcb8b2200648a44a4b8d921c4a095c12b03f107260e48a1c907b38bc97891aa8bf717e43d085fb107928ee525831514752b064058a5a947b0c8418a8a3c887710ec6244aaf95820c745574ba7974e29622a3c5430a8e312a5bfd31d1795233e3c88b7f119d347650584d915bd322650584e515a92e2e13a84c283cf134c0f34a4594b229143c7873e927f104449f4b7796ee38b42048e3296ef105c2058eae968b48f45a2924d11e52b0e9978ac283d3137427481e895971b5c4394ac387c214dc29c8aca945f14ec29e8ac28ddb1bb4294492d934e085c48e892d2291033e06480cf004d235e8aa84dd09ca28ba407cb7709ba138c5c542af8eee235a14cc14d028a009a063c0c70532347457b42999912) (ReplayFast.packedGroup 6 0x7643c2810f170e004400c86911326189406ac42301b1033e38a80c98d2e008e54680d505da0354011921702d22f3c064878501ba234c15e92b90566092c368801d05ae1eb40f5815f0592033c50784b515b903765e78023019205a423b878501aa1b4490b801d01ba043c59f81050dca3ad425f94830e2e4fcc0f5806f02521e8c50782bd019e0b5c61a4105947e0d8c738810482d30bbc06a410f853a2c7206ac5ff0047181401191cb11c203745e780d50b721b4473a9487021e1de44b18cc30c0218c42ec86bb290607cc1548140821f0dec00e86cb0b7227942ba410583b6132426740d5a3960dec9948cb3021e0bcc28087a306c60d5c3bf81690dba041404f801501a905a649587a30d69039e13083d107ae414a011c02324820bac1769163002a065c1698169019203741bd82a7061613740e4402382d208a447080c9179e0dec153948711be008c073862112ca1652073cbcf01ba0324073816906f60a9c470948711be008c47380ab09d613446f585d905260af43d1836306ca1c4c37284ce8527115c08b846c804708a41bd82930e0e008c2ba872f0c3a1652011c5bb00464c82149c5bb05260d244738023050d0a4e2dd91ed05e505a60b4829305d6458c17680151966065c14a87ba832f23843d183650e261b8437286bb244a2f8466a81970c620c6a14ac5bd11b90a4e0b488e1121505a64708bcf248216ec46e878081cf039c1698bcf06f60d54153830b04e2458c00985bd045a089406480dd02d20a1c71b835706ba267c51d8209052628045d386350aee202414a416981ce0b4c5e7837b11c20d54153830b04e20bb49949163002a004c00882eb248208b406480dd0b2e188c1d586f10f460d8c1b2835707161c4c9c386e5053e05a40fc856523d2069a378ca3b052618cc554817114a90eae07382d306f623841aa82a704e20bb41759241045a032406e831b1286428414a8807106e4b7c526435581ce0bb465993290b7a0dec1aa86010e5e1e8c3dd435581ce0bb4659932905a60bac47085e901ba49443738b950de23adc8be81eb19d60d54679851f247e229c5188b110c66399418d91f71489039e4708bcf01ce32cc2ea85b905ae1b2c1d582290c3a09021d5c5d50efa1e04152934f243d039e47080c9179e0dec1d588e7121608a40738b490b2a22d446f89658bb237aa073cbcf019223841d5890b11ce02341bd932912ca521c46f80e705aa0d2490e80531e820a1c6cb801f1302255c4954981940a37f447240e7979e0324a4388df061637ac9d48d97140a039c472496586f60a9a485c62b07ae361246fc25b04ce0a4471040e39de6038c7f543ab8b76239c30083ab29ea21242ed82f300264f843c0473f84b639a2267ca07135629fc9618a8281930324267822d1c811be625084a31f3d133e0648bcf06f61e1415386f90e7e237c48584cf21f20f5c942490b8eae4d3246fc42f0222509c06d473f86f61e1415389931ab21d5c326842d07aa2a5a37cc0c90bff1c5454640e982224dca064c0dd11c203249209163239616f417682d3002603a437c87e50e7e17fa37cc0c90b7a089452080dd121617a459044e794c218c453240e9963e29a407484e909cd17267ce8f81051e3b32273c5b109424da445e83d7108a3a5c46a8e2681d34274838828f1e25032607488df0192139c3f28c2106ae44144b285b90bfd139e0518edf06f6258c512857518424dec1798597053e24ac28040c991be03246da85c909ce16e499e86f906ca53ca273c8e10b92032454888df0bd2242c06e8981057a1be403d84e693030d9427345c98192492c2dc8a9111c2237c2f4890b01ba2604273c4e70b9229e474f8a4c8b93137c2e48631152926061b2850081932a445e788e1003a237c074890b0192521c6ec89810b721b2c4c489e58b3a05024c4c37b0aea1be472981db09463d7a4c0c2f3265232cc37c87a306ae33543bf93928df30acc15e8105055103265488bcf11c2007446f85e901d2242c06e837b0bb62b7c2dc86d105ae032437c8c7f0e560dac2ba8eb7054a177a064c3630ebe07340e181bb057a0a8c8a880c913011be637c855f141226244f2828d20f92b7e2ed88df0bd203a448580dd06f60bcc9948cb315be2c8626e86f895bf0d949938b95057a1b84806834b12d52a468af88df91c22b7a310c61d0c4215d237cca79149a3a7c53a40e985d603a22b3cf251c4e099477c4307886a4ffa074c37b0ace2f3c1bd80e90f0a0a9c1778307121635649c186f915210c1e07481fa821f071c1bd810e81d318145908307038e011c048837b01d10c1e17a830706f6237a590c2f5060e2b7e5e7837b13260a9ca4395050522385a183c37b05de0c1a53ece4717ad29064738e3691c30dec65b88e1060f32cc4c242a7a5720a741ab838d071630f49db93b9054e14a418389e292571e8c1c5877f024e0b32485c4eb01b9237e4c98567838e043e0238b2102a2041408785668f770af43dd82b2915b0d5c140447782ea05c423b88de8f77041c15440dd81ba2a3239fc28706ae2592363c1111ba915ee80684c48a03044415e40e9821e041468640dd979e037438a86d101d22a2c5478a730c6217cc2658a7d0dca1c5c3d18a5305da140440693f31482439a280c7150f0a203475a44cfa1ce3a5c135900681d303a426786311745133e06e8715179e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xad635382b50a55283e44c86c094131d84393931716d5281e76a8f5109323d12502c09726fe486c13c4a01820a0ae21b9cedf0a510c361b9830c8cdf0a8433749c9817227224f2c0b915e114de6d48537082a0c6a4e8c323063a2742298d4130a6102c60cd80b09383019ca334251967e1fdc12849bd836e19f2227c069089d26ce9eb941f171526be00b80d711b10e261c487a493572a7c4a14531983a14c4632499f9b22250a4c4c47d17c107d63f181f4930b097c73349819d820974837496384d6097c73745df9a3a13ac2688a0684a334ac12885df00d6114a09cc0610271132e4b185288877049c36e41e9887607a427184cb18b91a1e6368686838342bc2058f18837307040dc81f892c723e433741f5a46a14140fa896292e7321c95149658ba2461a4b1c7e3244d23864708382928736c4594452b95ce14ac570492d88423d0a1f0ca2f07c124ae80b8ea504ba4172478ce61206a09947ec48e1a50619ea46fc43108cd234e19e9276887707a421d48b5865e49da453c105167e1fda44dce1f04da3bba424c40b082e4472416c9f701722b9240fcad5016e279a404c58919e90c6640483188a8b15145504809955e0c8c18a8ab4900f273405c8aaa8f6b277405b8ac884e70834139478b95862ce460e478185661a2415444d79836135c60847738c6a1b1239fc36b05aa31fa392c0a711e11bc600a8da281a7034c066829a8d7720b498846b58d6a38c41ea8e288d6b0f5c1ed8f308c43188487d929482d31b8c0b44687889a07e20cbc423255905960cb8a9b016e270207ac16501e9133e30784ce8c7b10d406d461d813e33321dec4170c3903d607a83bc8c43431c9e28e8e8c3b00dc6e8437383e60dca2ffc9730e82177431e44d389a617fc20a841721c517fe79384131e45167e81484971ed9166644d90de8af74a148644567814a036229bd0c71d1e09ac7fd45019d2e413c13290e689a7432486284191e35133e2d78c9504710ece1d98b2c899334442bd400b8eaa002a25ecb4115d912ee57c8afb0be62e3a23bc32b103e08da236c46d017a02ec4d8446d958a02dc4ed43c18d2212d21aad3ef1e490c3e87383d91d2d0c2e25d8af48393528c0e442f587b63a6a0afc66d230a1fda011c4bd08a5007600e815f0e2a008c177818c803b007459642ab845218842ca415f82be00740c741f7887e119a0c7c18f1662132c594418f89a21374592415f8d2e008c0ae872524460af20a6c60f0afd03ce1c68c3d0a51039e0f29268819726f44e240858296063200ec01d004606340fd80ca803b032c1bd8023031a0bd400e86270b6e1a345a488e70c024ca472c94fe803b008c073837b24160f04011818d01ce032c042814b0039021607980c702be1eea00ec023031a0dec06580e705560bd4159801d053e0c2c07d80c7010a488c10b808d02ba055c9c6920b099e521c0c6814d05de1e2c13e92252652024c1b585992926157420281f681e70acc15e80f3031d0c2e073853685570acc02382ab018e021410b80eb02be0d52155c2b3057a03cc048818f8d0e0aa2073c0cb06f6008c0c6920b043247143d180e70e2a485c17887730f09039e011818d271a0d8c011837b04321c940c78159238a52740c682f508ee521c00e830f0616031c15588e7022211b426480e6899f176460740e788ba08640c781590e4a06340a683650f161ed460c856507f236dc6f58e7d155a039c39f44c981f6007422b94f7080a063c0ac818d0f16024c0fbcdeb1cfa07dc073825b1c410c2e1bd80cb0046471410c818f02b252740f9801d0d2e0adc0af830b055111de346868313090c3e0118219031e05648e2949d031a0bd418780c7055639dc473846d86ae0a0a187c0230432063c0ac91c5293a063417a81f30196007418787812622029417793291966189415485fb056d0c3e01180cb003a0dec34b82b7061708640c781590f461c940c6920b0f160bbc0579329056211b20afccb30b724dba065c023031a0bac011920b06f60c3c159830b01960a940af80c7125a178c264415f861e4d74065cd31061e0acc185829d003a0dec011818d2416057c027880f0192032c23b913f085e036a23bc023031a057c027830f06160acc00e837b2416032c23b82110fbe033493140cb925a26cc0658587109111de027846b191e095a0afc80f061e008c23b815b24460af4159830b049a44fc698829d0192057c5a989a3051a269223bc30f061634c459f8e3f07670ecc26e84e316b22fda187c01d1a620dec011818d241608648e2818f02b20c3c185810f167e303480682ab054a178c26482eb08ed13264dc93f288ef37740648bb5014a11b63fb84648617008c698830b03190c6e18d8e268783176c496853687573f94775828f20510d562cf87ba84ff09fc154431b9e4a09ac771430f855a0944185c2eb0f090b2633687f701ee5162011c02311ad0a9e37c8f91094a432a130c1cd01d1076e21692a4839337f41df83c10bc20c3a0cbc0bd017626ba082c66d020905a637283c482bf031c23580db08aa0f0a082c0f70551008e0118a8c81bb159ca48826d04c23c02067c29d05660d5c1418bcb0501032650789928047033c17680dd00460324a1186e50dce07646dd8a3e81bb008c06e82ed0a4103761bd80230f42031c00b80cf0d961b4c26980c92846485c37286e7105e) (ReplayFast.packedGroup 6 0x1d6c063864c976f12d485b4bb5a1560f3c1e490bb26ca42a25c5c11514292d9e01f87f5232e04243d94b55807e1fd416c809f0ef63782376c6ed16492aae21180da94bb49dc00e498982c226220ccce4516aa09747bc407583da066403a4a458b7623724b5c5b719f1210642083a2824304844b549c9806a4eac266402383e6008a28dc053142a146a3bac9c916bd146e02986910b0e007404787750c9a1084232851b04320adc3fb93a525e60574487c04103151dd602986910c8a119a28dc05326b9136e26d890f14890c461ab81a685270a2c83f40eb9f1a1bfc37e903480a7045400e89bd022a085c02986910b82170c2db8587062210c421a845715260cc407586e515562972075c5870b6e170c2e0869100a604544de831115260acc07583310b7e51d4514877508ae108421a8431042e162c2c48aab0552297428d80ab0525146e26281eb0a36058252ec6b5077e07642ef8b0f035e0b8452e4aab967e3ad495c8adf14590c46348864d042e16dc18894610dca0764348864d0b6e0c44a3086e5066226f40888115042e014c2e085c315564ae459f8adf11ad2aae10b9027145a239405e85de86231a44326837b022e041c4de82170b120d0418882ff16cd0c461bd807b042e1eec88d831102ce33d40fc458f96ae2f5405e8abc80a7163c5d3858f0d220da4326845717160f045558213042e17042e185b70b1616241ae8bb3033a066467a811509060acc0db805311ae2b7c9ec94a312412ece17081ce974f045400e4b8b8222163a555c58f137b045440bc3870039163e348858f0579187e25c87f68b1f0e1c34882b70d224d741b3864d269a10c400e858f102e149430f4817842a0dd44de80878082205c043414f829e014a40bc179102d26be55584a3135d2aae807848d1ec12a9e08a8a9180864bca53ec68b19dd2996063808e94972a9c26e8aaa9433085c15e498f8c2e46ba3c3c787131d265e10b88d686df17441b743779ff60ddc78d4373a6420dca4a1c61705b51ede7648ed9051a3b123d2cba11a7d1b063ce87b70c7e292a2a2c5451285187e047801c890b16dc24292128bdf17646b945718e1a1a4c30244ed8dae355a266c035046912ee33684bb06be4ee225dd3c108aa204222fc45d018e117a172c51f24ce0b92045c0150036022a07cc06301f112ce03484b2895f0f5c1e48ea8871329945c58e5c86a31ce436093f522f50d3e1a78457042e0b3c25782170ae10d3e1a781a90626085c06380fb06c60b7c1b4835d0682044454f81070f4a0d4428f86eb02ce0c0417e83890976409c6348411099a0a847a0852919924c842d7829101261ff2266c2171c9e265a25dc21709990e2610b80c7143229f46344351869e0da41b18107153e0b7c10b834102220b3c1c48a9115ba06740cd8cf3018e1e9410b834101f64b8417f861f06a2031c5c784ba8713085c2768389019e3a1c9ea4389818e17bc22d434f859e085c1a7836506820e24548c0cf1d0e085c88d438982220b7c5c7821714650d465d38a90869f085c0638387153e041c08b834106d60e241a882a1069a0d3c62c4351818e0e241c3836b022e117408282fd15ca0d444834baf946209ac75e4ba7974e103c20c911c974f3cfc2068f5297473d2487f840b222d29de2528a76971f116c1ed8d849527085c54644e7842e031c5498217018e139a5c5c3d120312dde3728bfc96e33cac876841121e11f2e73593f30f9529f660c8c8714f92d66518816f15512d26328818a968b0d9c159417b82f606dc0fc4b4186720aca377c3090dde4af259cc5cb19412c9e2d792911aa1085e08a801d022a085a592c5dd0789085e170821696430f5c1ea8e5c842f085c9ac94eb03d12c761728b0e94632ddc51847538b5e2a52200c753071102b622580ad080248da588c09929552bee7bd9065092e416257cd4792589088e4c9845b04c609a41114af5885e4b2a0c8cce703212bc61138073004d2bb6725826b1ed92bae063860489970d340d34289847e0a2445584ca8803145420044cb8ea21d244dc82a509952b9e6c2862b07b2116a572c2a516e116b62d68ae5221616ac8844ae58b4616948864ae184b6416256fd1dd13460a2c5bd48499092104487a4ab59caa0f6c8094a7d94fa2d3a3c1c7832212105489447838832105c881476d8eee1db43c14aafa1c23e6c0d78f24948b291426d493588b636141e98934949f0d24527921c955b438474983d321992a7e1c382b295371694a074a95952a40cc2d59034952b16a42d285a3206d2a467a6902d225209fc88c4a618b82192c99c8e1322da185c008932488b74254530845a94ff17048e94a6587b60f3c72b4a619a42425211bc23728a22d12522d02d04b641a2520c673237528fe59b8b1b0c5e2cea51dc28d1e2128c67518e9d082238a2517c37b1919289605b8aea942b1a44a24499f8ad215b42b78c2a8a8b267c2a28b3a935f12247b345318e3e4eea172c53105ca2b24573852f15c126367bb825d1c8524be0f281f3125e062a426c11d0926213249fc5230a7631120c3d2ab030d0dbe206836e90ef4ec44d7453190ee14c2119c5a904651966198865884ff0a4449f40ef81de09fa47ac4211ec51e3e28f8a428db708a450a46a7802e031c4c6452b8f1e1b6a02dc03b00b50abe3ce88f484b31df41574187830e09621b7c49106dd)) (q (ReplayFast.packedGroup 6 0x2f2e34b8fc68f0f176c11387869717019c8ce4b6f9c9a1c647e349798c86007249ed2411f5a1c647e38043022a4bcc1e58fb08e331c649b28fac8e331c6434b8605022a023c904893d05791c661e48fb08acf00fc2b3404980921c62132c2651db60f6457a8fac84cb3dfc5b78979005e099464e87eb11421fbc3de87e722e216a45c58fc915f62ede6c18fb7176b104430688cb0132272459383eb085614cc7e14b8b87b2076c7d64b6f96de3b6c148828b1f923e1c348861912e22bea5b7cb6f1f922b2e21a8aca96df04441468f8712fa2bee1ec8fac95971a44326811108f20c1a213c6170a06345c879801f090621cc2c5874f0d1e109a542c41d2729035605280d4861314fc748416382c60c22389c7a10e251e063c082bc943312a409fc03b027e47f41d141139596120c089808a8a6314c4a204a09935e096c1348afa93af0a441c448e393ce48fc4eb452f91c62cec2978b1a91c7148c4714a01867e28624f1c411235602649c047df842e005c2cd87de92d734cc69d48f583d607bc4f147b982de307a337c03505164f7a31ec405075d0a5634b82948c73085c241847d246a022c9ac43358f460cd49cd42fb8d3e0bea2f7d2171fa635d20f2c2a9124207940f9890e89772dcc2688b6e890b07940f9818a85b3464450788428577019c129c0452339091e3858604846722d491740c380d2022205fc11525e501be12d8d4c80af2f2c7fc806f2086015c12f90bb04ba3a3412d891b213d015e05f90a900ae0f5c7464057822a08cc3f7884517963fe405f90a900ae101449184a3176a52347c74057817e42a45e58ff900ae42f42d782330fde1ef412380fb022a04447468f19079a0a4405a90ab018644bc9d49074848f2f2c7fc80bf215200f402b90bd0b5e08cc3f588a10fde1ef43f39171048e3c6414888cb215e094c74682bb21560f2c85d86971c110aee11987e722e2091c78c8bcb1ff202fc854803d0fde1ef43f588a100ae42f414885af119642bc05a93a9089241d423086712351094e1ec83cd217642ac34b93b2848f2f2c7fc80bf215200f402b90bd04661fbc4228247002200fc0238e8d1f1e094c85791b10952375485b4253817e42a41ec83cd217617bc8554247817e42a45e58ff900ae42f42d782330fd622843f391711b1641d41468567215e102431c93cf0ce2110423040bf817e2bd478c41c1885e4c1a05fc1c1017e4c1c74641c180ae42f405a825317963fe42d782330fd622843f39171083a10ac85790b7013245ec4e48533295502fe5e58ff904a608cc3f39171006a1fbc3de87eb1142015c85e85af119642bc6c181c12155015e11987ef0f7a1f9c5e58ff90d22015c129842d0b8244848e98e8d20ea00bc12380fb02223c6404b93b5017e3e3c0d78bb6848f44847468691085a17048e9907522e213fc78c8461088207048558d83215e4f3c2079377216d07061e993952175015e348806f00ae3c640888435060e07049a64057a152091c07d8056848f0f5485d82d91d1a2f2c7fc82bb20ea0a2c05982330fde1ef41e680c3215623d400c85ee80af01bc82190a9057641d45e58ff907aa42ec16c8e8d00ae091c14b8a8485b31a4411987e70fe601bc8218115124e42aca61915c857708cc3f7884505760f5485d42bb8c3208a43488bcb1ff236242db94ff14fa10142108431124642dc504848f095242cc7c792350b260b642424233846642ec25d81151d1a2f2c7fc82bb1e32354485e8697124e0f4485544bb846642ec5e58ff905763c646a890bd0b6e1a5c03784bb224a42a4216846123a6041415b44bb846642ec5e58ff905763c646a890bd0b6e1a5c6c4828b20ea20443a8874912d50b6625d866e857708cc85d806f17963fe4088915f215216d489282bb217a0a3483a80a305b235347c742bb82221a5c21a8307273a07060e083671402118a119c23304a60f54854425397963fe41298f1905160a4483a90bd085a1a4453f425397963fe4088897d20ea0a3427f90bc84672f2c7fc806f0466410a0e0ce890c7a0d849a640c39e322f2c7fc90af03822542037c25321760aec037891b1d1901be0378d89044e0a9412990bb0bb60aec3c390bd01863c64a2582530d2e42ea3c3c68d0b6e1e1c57f42bb80de0a7483a82970f5a3a3403387b9057642f23dcc253217649cc08a85db0d1a2bfc15e80df1d6d1eb603b801c8187094c85d80b50185094e037829d20ea2f2c7fc87ad1d1a1ee414582531e311ee65e58ff90f5a3a34037829d20ea0a5c65587e722de22fc85783d907a642a46c190aa8f5b1eb4033806f053a41d414b82ba8f5b019c85e8b8b233a2f2c02082f2857746745e58ff9007e231478c406f80de42ec69583cf2155094e1ec8af52151050610b81430de101be0378f190d2e0502037d2a700de4aac74685db04a636240618405016a42f43468aff1c361eb2061c5db0186094c95382bb00de1eb469840c397963fe460e90bd052200bc14e8bd720ea20048b780970f7a1f9c06180811aa10aee3dc838705751ee65e58ff9183a42f401780fb17963fe41488c2101861ee48b78a9f17af0a5c14e8bd69843026404b90af123e41d260ec5db0d1a4a6a606c04323392f2e5e58bfb85be007242cc5d910b12f2e5e58d1b21752f2e0219241179642a25ebcd1920e92f2e08a92f3079642aa21ecbfb087a) (ReplayFast.packedGroup 6 0x1cd61bd821112d90e660ad8398862f0c5c46746d9808a02fa362c4a1094606ea305c697148913f627e87e688db129c0dd4379856626f415b407d835e1f4c3df87f1128e000c03e895a85f711b43ba8a4a85f31fb444c82fa848b06bc00142438d22237a0fec72f0e2d051e1218f72804b009400d8147122d077e75d83db225106ae0d78eba82a74ea44c5413f8b7a216204ac4ad00760e3c350811b082e1b1446a81f1027e1cdc39a883f108607f40d58813113235dc6be936902a64b7436c88291056209c40d81df112e0be404a860b04890d3e0638605069d0dd610b834f06ea0de41a043518b560d42480c43f08aa510a464c8c917c104b610b92f3025a1eca471c5c311b7185c34884210c9522ee20f8115232e38aa362c5ab0d8a419c46a48498116120a34ac6950e1a36d229ac53511b503ce9dc80f28f1b3214318878d24d51f567678a328c7b085c405417782ee2e9a31ac6e7264d05de55c8313070e2eec198821714922e740a98b0703fa031c5e68383106a1f540418177026a2f0a2c6cb0517f9160600d80152339109621293968a2716bc43688630fe222e431a823882471f9c3f687a9113200261dc858122ed001e3138405000e10242088123045a2124798800908b63e2c1d483a71e8e004c00a85890b16120c990828701560d7c1ae92be8013001c204841110923cc431e81230b5e18340048ca51dad0026202800927423d52004c8bb0a261f9c3f78f4722e248149838e312316002408d8f17025e13cc1f6844107a2163479b46358c6a51aa424c4050d8e18f60038409081a440c2088a071e99048e0038409081a10140919103075e40b20bac11b0d422e4a091c123000e102420882611e61048e0038411140e01447774007800e048c79f862710921014a7a911f0e2a435c37e8405260e3ab40ba92631f66063453b400785c2048c79f8627109218f431381231e7e2124202841922323ecc81085af05224c1c756803311c605bc9d0911f094a24046b58009000e0b3c52348e382463cfc20c91190c4e212465281231e7e189c424841922323ecc31e90210522085c0b593a1223e129445d87ef240a000c05c833911c5291e810821d1f6642b408d92e494271a242334123940e43d4209911902224dcc50390f50826073488c41218246048406b4a07880a4b2a435c1111b151dce2d5869f093215e443688630fe222e43b988ba8a271fb444c87ef00721a7c43582fa89cf10142738217018e4cc20f7c1ef0a25253e2548afa927f16bc4a748f583da23d20afc0f702bd14d629a893e8617078c18547a5883e0992061c045018501ae0358a4680471df40114667873e1e92077c66701dd014e06380528a5715a4295405b895a016a186d33f061926cea7189b28d0f107c34340f386ea03ca289c1e10a251a066578680855f1c9c15746bba70a1aea2ffc79f0bfd0c2e0f9830a9377284c10b89ba93cb1b24a4941e784820fcc0f3416582ca292c4f289ba90bf281c42f81bb09263d2a42fc49109563b4a360cf690d823dbc249902a8d8312442558f668987191442f872f0d81014e08a88170566130c30c881725b6085c11482a1003a014c40889b918be20bc1a044c38a36474a149c29320090c461b183108787130c26085e107852bee20382e695c3409c0ec4a7f95c2404a3c5c78b07c10a6614c924692a7485c7e98624927b4904179471985e644149c941bb83763eb41eb83d516dd0996224845e8377307438c841d1f6e10ac7e1842d1f9209948af8edb0376254c4a74719a72a09920ddc2650e3239342dd81bb04ba23747bf426584ca2bd476d426584ca393449e8fb7083a4c1a49ec2651c9a24f47b791211f9229fc6a887eb11421fbc3de87e722e20a4401a8fc70b522ed253fc2651c9a045457d494f882202646a88a7f129d2bee1328e4d127a3dbc7e3825f13823dfa53fc60d08220a444e48533164d25f62d4885b22e21fc444f8c9d0be646aa132cfc7037625f476d8afb1f9217049208f6f04ca2edc65587e722e20f4c7d8842d272e528c6c18a7f1f8611047db8f87081e4f3a5dbd2411ede2bec7e485c112fa3b6c0dd828b1f0e10b48e94afb92fa3b6c7e392411ede0a442d1802b04d632ac3f387ef0fd645c43de88a107a62edc7d8497d9f8e4f6c7b7804b0376044406a897d09fe3edc7c38fc9051a32ac3f3916f298923b620283a8907b104441e41bb83763eb45eb8e4d0d2e0f647e341bb979606ec7c392411ede2f5c726826507a653747d841bb97ae393434b8fc711da3b6c21793db1ede09941e98fb1037634aa476c6911f921a5c7e3860f15f60a3c60e86911f922f5c726867126ae0f4c20888ed1f6130769208f6e95f72f2c5eb8e4d04d63dbc5eb8e4d24822bea5ebcc2100d23ec460e912117ae24f47b787191f8e30840338f7f04be01a47d885cf00aa16a43388fc918563b6c01a857f0522461c307860d052e308a615cc2100d23ec460e80c7085e222a611cf8712263eda610c0c71842519c7d64c218e320f547e34bd79ac23eb4063839f183a3ec4034905717ae3b6c60fc03f25e52f5e0638017082e3f243478bd6983b3eb438c83cb1f8d2f5e2028d13082a102c7e18fb71b3a185c2248d9b0dd923b66c18fb683772f2c06380db11da0a8c689865f038606ec726829d045a198c1e98fb10bca2cfc6f9830305e5))) (q (q (ReplayFast.packedGroup 6 0x536a0e8c617060e04fc2108a7d11b61704348864d0e6607446708db9084e12d470144278ad615a43d38415094e3f520e8c421027e0c1c46d85c30b82503434881d11b4e0f4c7048c9083a31a4421381d1094e125425a8df483a329341e58d251b9211cc43483d91086325c0e8811504863732213c427149b0f2c66744278842109c348864d0e6615ac2b48a4d079637343d384151fa929362108427094e0f2c6e64a3d8ad615a45c14a1d881652dc4288d48924f16c401b83a3107e45c4a5b83c91b8910a634d9404878f1fc4440430782220c1a1dcc56b0ad2101c2a443078d220ee40598627060e4d343b4856b03a607743b185690aae318490689f087731a442148466827f0f1c09f8e1907724a946e043b9877232c409f8e190d220f341ec8ddb124e38521e3c13f1c320ee4658842d078d0ee61dc813f1c3224a470a9121143928de34884668773376c09f8e19224237042b7856d0772101421a842119d237c4a5b88530796212c70a85b70d1623748da8d5e877304fc70c83b91c2a045434584668773376c09f8e1922420f2c6e0413f946e0ee469e813f1c2a0ee469e8a4d19620f6451e4a4d946e0ee45538d3c946f0ee469e8ddb146e38541e58a3c946f376c1dc8d3d146e32c41e68a3da482370251bcddb26ca0f246e045d380862e2a1e3c3d71b810ee61e38dc107ae0ee2204c40929750f1e1e38af519d10f1e1e38e150b76174c5428df08ba70ee42b7856310b61a5c46e87f11b9e357a1e3c291077215bc65587e722e20f4c2b18ddb1b0637c21dcccb1022a32c42e98ce9052215bc1dc83c71c2a4d946e08a37083e37c42b1885b0fe20e5a51bd3651b82174c313843f0bda0f246ed43c78ba633a41ea8dc1085610747058df1127e097c1e343b9877235c470a43b999620ee450ec3d51b810ee62e98ce9006a0a442d793911c2a28746f88d831bb60ee41e3c9c11abd0ee62e7856f0ada097c0308235078e0ee250ed3911c2a174c674856f0ac6216c3f889c11aa2097c6af45d38ba607046e045d38ba637c4086c03f021a03522e9c03f021a15bc2b5856d0c1a10241f2885310964bcc4418ddb00aa019c1dc85d31abd243e2b48bd490371c7c5dc40f3850603cc40d85910b2e056c68a4735822a07ca257d087051e44220f9c313003906e627584d114dd04de01c81370471056610b8017002200640ac81b912cd03c61088217002e07cc03180f116910bd617a83d5095d0bd617a83d1079e3a8217ac2f521dd0dee1bd896a8c6b2e5c31a84eb146d18d631a833d0c6a0acc3d18afd040e2cf40c3801d056e25949af86970e2a1c5c176936b2412281c71f8b5305221a444dc466582ba084439a890f0e4518d65cc84e9172d18ce0ae84c11bfe114a103c2071652085c2758a1c840f031c10b820714ea0e0e2758c46840f085c526820714fe0e0c1898a3d1bf60c842f9863514f23a549504207841e081c539438394fe293410b8383106e22c43328a67234e18cc22b8a5a8ccb29341c18837116229fc2758665184a115c77391a694cf19945334a7f842e455253bc82b10e529364de8217149a13ac5f146798c6219e2123c697048d24de49b8fb9037529c63db828f05223d6a11bc8b3046d13d67ff900109ea400a524d0491df23dcc82382bf2095291e2d78a468357392c0d58e32948f16ac8044a338d82217c14582911f0a424c2499090940f25e4551496b9a7625ac53f49b9940e096c134906c92f326e412d82691e010dee4bc837b1372105c503d03304c63f5a4dcceef04c63b724bcc987082e2a8a1bdc25b04d23c0420b906c825b0dec096434f86f60d3a0fec37b03f9130e1bd84c292df0dec4b7412186f604823c3c37b0f0d0aae1bd82aa884f0dec213411386f6044a4bac37b23e51f7e1bd87de81530dec054496d86f62d52392c37b0e491bb61bd86ec8bdf0dec2f7496586f62d9a1b9c37b06e5251e1bd8b2489db0dec276417b86f605ea492c37b15c924761bd8dac83eb0dec0fa41b986f606e221dc37b08751a1e1bd86868bff0dec2ff430b86f60c2a48bc37b1875049e1bd81268dd70dec375461b86f6186a3b6c37b0ed9197e1bd865e8e130dec384490786f635d246fc37b192523561bd89b88d5b0dec35642b186f60ac2467c37b173d1d2e1bd874a91570dec607421b86f6086a394c37b0e51225e1bd8a7090e70dec5c3470386f61c0a430c37b12e921661bd892490570dec48e474786f61d1a1cdc37b07350abe1bd82ae80030dec00045dd86f61772414c37b1155209e1bd887290370dec43046dd86f61b72263c37b098d1f8e1bd87e28fbb0dec3ee47b386f61eca3bdc37b120d1cbe1bd916a8e270dec3bd46f786f61cba36bc37b0ded1a961bd86d68b370dec2cd467d86f619f2321c37b0c850e061bd83808aeb0dec2ba452986f614a20fcc37b03f114d614f940889b30a947ed44d589aa139426c8c368a2b0dec58141ef86f63e2437281ef12e911be1f787f688db01a444142b5856a350ca2386a518890cde29f8203263e474494342cb895211b2102c2052599061e0ad8d0924aa0cdc10b82cb0a6a1e8c10c833305ae0b544778c171a82061c035846f232e0a9418182ad0efe0c4428a815f08c914d692a82d70dce0cdc10b8713057914be29a852f16691dd61bd897882a30dec020859b02fe054239bc5a912c9) (ReplayFast.packedGroup 6 0xf2464d8dc5008202fa0fac0370b56105c1d1884310fa109c42387f1107e1ea48d681f483c704fc02f83ed036200dc2d584170746210c43e8427108e1fc441f87a91a8a07d409f805f07da06c40f18417044a539c2b4855529be2b5422a84570cde2dca112c5691811078e01b85ab082e0e8c42387f11a8a210c43e8427107e1ea42b581e303ea107c2818c0683eb34bc0fa83d7194507d65538115295237343a38d5483c700dc2d584170746210c43e8427143a15ac2b48de3187e30242a98c4a83630fb402f813f08fe078c0fa841d085606c4098924104e906c609f805f07da11fc0f181f5085610746f1842710fe22f443e88a30e7233fc9c692411bd234a414881b1153507d602f847f03c60ebc0fa82250a920fb402f85690832302213acd291bc633fc21383c71a8908962129395260e37a41ed8c9a83eb078c23f83ed00be04fc0fa8ddf08e621b443387f110f6109c6f1842b24c60ebc67f8d451a5107d60f1841d1b064e549838f8b1bf213e464f41e388fe0fb409f805f0b5615ac2b685691b56144c6d783950d3e11cc436886510d2200c425874f08be11246d387471a8e078c1da899918a6359c99d860f1a32161414b93e683c711fc6d5813f00be144c6d7874f08be11246d3844d07da11cc433887b084e36cc432884b091615b42b4850b07f230dc99d81f503c613020fac7471a8e089441581f9293a09d46dc804303e91d3e202841f134236ca289c47f1b560fb402f85131b6610642b494e729be0fbc604451388fe36ac1f684fd8ad615a42818c3e891704fc68f805f07da11fc6d5848b09fa36bc20c8db30522140c51e44fd806a12ce28984728917122c6d78473286a21b2245c3491b6652f4a1a888088ff0fb402f84110ad230241f6813f00be10442b7856310ae21f4a5e847f1b6615bc2b58569184a30fc22a8553188e312c3188b7288ff10442b7856310ae21f4a5e856908fe10ac604447f88fe4904697447f8ade13f21f6c05f027e15bc1f383ed0942534c6d992632482107469784fd1bc50fb61f3805f027e122c25084b3194a04943a78dab0a06107ca0283ed08fe165c3598d172626004c89b941e8e9f15bc3a784fd8ac650d442d44b3894212942b78cf7248210ac94e842519da4c1ca778cff0522535427e8caa891712cc250848a896710ac93184a50965122e2458dae8e9f0bac68f47478ade15b48da46db93e21a166309271166919be31880b713e9178620884171b5515262b78d2f235a1f9c8b885631bc610746c18a85260e373470183d3194513e61e98dc88967341c27c8d0287cf127409f4243813215bc2b5840f2966090a02fc093096636f42f085491bae19bc65683cf1c22017c2dd83e71bd919be04984b31b7a17842a483d11bad1786049813f094a12746878ca51c0d152604984b31b7a360c6f685490db232b21f3c099012612cc6de856f0ad64e3c202842b07ce381c42b887d048647b468745498132024c2598dbd0ade15ac1ed8e110b7615241f3885710fa47b46878243272e381a2a4c09307b62a2470844b3812604fc2d884a107aa28747088ded0792375c2f683d71959109e20c94bc87db1124a769405083e398a1f2c29119550d262b585690a06107c60a43079ace53446d542298452089400b8d671a3e03ec33741f587a632420e8c11518e9024e0e8809303b60c1c09f851b03ea0d242d884a1143a336c20383d519c21a2c1f283d7124631d468d8cb887cb15ac2b4883f108645c443e94d1084e15221a4c51b0ad615a46658cf71b66103c24e94b710b6215c3f8887d0a921ccc1758d1f006a0f946dc83db079e466c64883491b1e045425943e58d160ee6473864883eb04fc18381db03a207d41a483e5079e0ee46dc43e587920d266d38349199d07d6342851b086216940e8809303b60c1c09f874f03ea0fb46d7848b08e6219c42a94d107ca359a1f6c6850a3610c42d2813f060e076c04981d10e9e07d43a385e10692335c40a847307da219c39988551b4a534436d8cbe8e9f33dc1a48cb48d0b10c4347874f0c991696342933887db04fc25083070d3e11cc43188b9153624a467043498b62128450e41d183b60744183813f19a60d246d543b98d1612d21a4c3490782378a1a4c415094e249c28d83d51bd21a2c92e409383b60744183813f0ad615a404983491b5612b41e08de30f4e10545074349827e0c1c0e881db01260fb42d28a4d077212ac1a443b987da16940498a4d0772215ca5b840f06910ee604983b907d90f9634891d287731694526887d04860d261e08db2848715ac2b4840f2969024e1f6856f0ad6332c6698243080a464441f881322e253441f383e5197e024c304828706860d246be8cc084870ee44218857129e534466d8cbf00a6090a1dcc69110fa12b43268733077212d466d43ed8ada15a425283ed1996334c67085b70d16204453e91d3267218543f28cbf0c861bd4a688cc710ae05c443784f090231014218919119b620fc421917110fa53441dc8427997e1ccc40843ed894a15ac2b483ed1b5637a42138405086246446f18a0f941e210a213c68b273a1ccc21384b51bc50fb61f685b114390fb604c856b0ad236e41f68405086252dca6c8db2941f06bca6b43ed8d1615bc2b5939d14fa1ccc30487e507da1bd45078856949b12b450e45c38ad615a464d8ca3081e)) (q (ReplayFast.packedGroup 6 0x7449208d3480f30024a7a800e80b3002400785c500b210741d34059801e4d9400485c5279200ec2b5856905da44cc03c93a10d2e237402c8cff1936378c6948d4f083206bc12e82911aa21f9c3f787a910c61ef443f8747044a4dfc2a78dc51bbe35b439985d905564e6202cc41103a233b402c8d2e80f31a5c00493c9026601e49d08e068267239c16d40799a1e37b402cc49f0485003e01d8009001e36cc03c8db90b721a5c46e8d47045236ac0b7885310961d1c6d385d90b4217f468f87070e0204cc6de8059105253fa114c697001208a44a18dbc84531a5c00485b90c021a5c00485b911ba351c30285d91b4e1d1c42787f100121c2c6c782ed1a3e0a4412d92ba844b124c23a407980f20726171800880f30f6c64883cf1b4e113c2f4800900f208942ff868f078d01e60e4803b00f236f20e4cd8f001215bc2b484491bca07246a38bad05ae0bdc6bd422587b632441e78da7089e01a42f4800f007600242df82f1080a10846d594b710b61efc1148349078e0f9c36a86b127321a6c11243e7801201a42278405084236aca5b885b0f7e08a41a487a327e635fc22b935c878f24749048716869316fc3a6863f0e821bb2178cdb300121d5c00485bf0c8e36ac20781e38c7a119a007c009001e36f421887550c9a003c3488dbc801f00ec00780c700f2107c0f18c91232e0bc422583fe85e3107c06391971c1a22ec6d3800905e20c1e1e78db885e316e434985750dee180a0f1c1e30d2e36e20f1c3d30f4a369a03cc00902660bb468f400f8076003c0f18d1f00f204ce6d585e103a101e620f845e801f00ec2b7800f080a115c20f8dab0ac607444298d1f10962feca548d470e8e2a9c6d3400f807600242b7856b0ad2119c07d8217060e36ac2f080990ac618344bd8a5f03a2216c68f87bf022a324401580790182003c09982f119ed0c1e2248da707a204546484225a9e235ea0f1c2ed001107462b7856322e2227c42d87f10f7e1da40e981dd0ec616bc1488d5112a249c48d541cd8eaa19320cbd4b723064e7a0b7c40f296d04fe9e48008807700ec02f8cb4824717649d7800881271aa408f847a80bf0bbc00440598eae002201dc05f1996078c02f8ccb0076016466d849f0246024c1e3412380be089466540938bda334c13a892919c9017e02c8cdb093e00242b6856926d6171463a83d102de333c6c183a722ae334c202842d002233941ed94bb19c2215c2ec922110de11549f684f080b3002402c93a1199501662518059199600ec049805f078d024e218841f19ca09d4669405f999615bc2b4805f19ca09d41a48cd280bf00243aa8a6280b34e84004c05f0012073402c8cdb08564a749838ce107b631d202cc05f039a065c65a809319ca002409f856f0ada12ac1fc8cd3083a360c5429307075e333c6708c75197201640918b62832f0734004805f03a231d40cb9241197107460e8800900be024c0e68ce5027e4c1c652841d19b60fe466941d18012017c0e6813f194a127466d419780be0734004938d19c2024c6728197080a107466994bb10b61fc45b141cd95ea00220cbd263001304fc0e68009032e12746d940098012065e1eb8306801307440e6805f012604fc2b58569199636f46d9873907f236ac0048879032d002602f8ccb027e024c6de81cd1b660fe46d5873903a215ac2b48009032f15340d48aaa801304fc0498dbd039a36cc1fc8dab00be332c0e8887f117a065c09f87a9012636f40e68db307f236ac183856f0ad233dc0048da70693112461240098ade15b402c8008860f07440e6805f012604fc1838ccb1b7a36cc64883e707f20d246d543f9881a53321f3c307039a0f9c6d94307827e12841fc81d1039a024c1838e071946101c68382eb1a5e00f413a8de3032f071c0cb44078126073470381d1007609d46f183498846159a183c3f9012604fc203803b060e32b401f83c90691101e1fc80930812343c65682eb1a720f54708846902320f246ad8da11bae096c2f68443080e37b2204c13f08e60c1c1ea8879007a45c420483c90826109c63b82eb18f9109e2138d290bda3492213c2eb154e33ea209cd0b05d634d21fcc13f03a2073402f809319ca336c63a8413094e52f41fc8879007a1ea48b88cb90812334ca548cbb0e8e333c1ea85ed19c10746213811100be0742213c1cd00be109c02f813f085211fc253811119b511fe018813f07f209d41838de3084609941e68dcc860f16c41834473882652f2214c05f0126044467244278222332a1fcc13f0b62017c0498ce519b60c1e2098841297907d605280a3060d07360fa81cd01d207d21f6cca9239631f21a4c0bf1bad07d602f8ccb03ea0d2465a43c78792333a1a4c05f0126339401d813f095a09d4669856b0f4a333c27e8cd70af249b44328773079a212c65c8c750e8e0454a548cba84eb102442891b083eb017c1758cb900be07d4112c3d718e907d602f813f094207d466b809319ca16ac08c8cc70dfa089441f884322e2226420486c30852334a112c05f027e00f425083d519c2024c67291b119a60f242f68cce83eb00f402f809319ca04fc24a84b324d9078e1ea8ce0836325846a2405f827e017c2d583ed036200dc20b926d07462874421887d084e078c6ef8df5083e08920f1c3ed036204fc02f85ab082e28740f181f5069233fc2d58a1d07ae) (q (ReplayFast.packedGroup 6 0x256c3f792050fce218c3f085790a664632090cde1007e50843fa81090cf903fe22f83f50ab9035e2d8947c8143028c991409f85920ada04ac62b07aa116a049c8f92291021e18285e304ae006c36e400f8f76003c1594079852e03fc2ce406f810e0aca032cb5f16d2137c5b240018002025202fc001148101660008606808f000444a402f80ca491a007c925068100261358e3c800300bc1eb800100f2017c1f6800e800301e402f8059000200bc25180090ada15a42da8047195216e40e48c8b02e21a5c46e80d719061bd4037887109e101e61ea802e80bf0164236800e80b301e40238c9724ee01e402c8d93008e325c007802f07aa374c2348d4b001216e42b68569239234c469288eb04b62cc202cc079005e0f540e88dd2808f0f5c017c079001e00240178b5d1b4d00be0eb800f005e11b4648402f83ae0f6c0918db88003003c004805f00b2017c0078001037e011c9eb821702fe0604175813f03ea347c6488d8f10b600bc13387f101b6003c21a94511b79011e00781bf0012024c0bf81810039000602f815f001e048410b8017013e011c0da80010ca1011e02f8121042e005c0078047013e0a6c35d409f801e002404f80a501421cbc16e92f7026a463c0fa8daf044a35ea09ac56b0ada15a428c8c528243003c09081c727ad0486004816f01274f24004800f008e507c6d782dd05d235ec6c7815f001e011c08f86a9012621b4433881910aa0b1409a82f702422bc46a3416f838e003a0afc079001e00244608da680bf017c007811102de057a0e8c247001105be03c8cfb183e003a0afc3d718ed035e2dc85d90bf901e61e4807903ae0c1a03cc1d7001e01e41e4813510a6212c3a3816f1a8d01e600480790d1a16e42d28e130eda15d4909407980f2075c1e48dbc80f3075c03c80d7079236ba06bc0090d5e057c08a80170c4e16e41d8800f03a2035c43b8c671bce489412c931283a3045400481d101164f720e8c115001e074404f80a110c237820e8d1a3001d057e0eb83c907a2324209ac00f080a10d42118dbd297636aa03cc3c9001e00240af848d00f2074c049813482bf0f240af886510961d1c0e881d7801e2d7400441d390ca212c1e4800f001223043a381d19a8e003c0b7c3d108d232420afc3c908ea024c007800900f204d616e88c11af501e6007800900b32d7467b403b883e140c1fe84ec801f016401d856b0ad2003c1d08c150ade30b422b89f103a607743b4876308aa1a1202cc56b0ad230fc01dc00900b204d42a9841f080a147c03c803b001e00dc35e87690ece074c0ee87630ad2057ca6f8c4b08ae11544f3881f188e49c435c873d119a22c40b78275143a169c33b416f80120bb4694415f80b2002409a8431083e101402f803b048633fc68781d105da33b209ac05900f24ff4004405980f2003c01d8569026a057c0eb816f00b22b220ebc03b018e003c2b489dd00b3105402c83d50d16380a0b7c135007601e4063815f0ad202dc102415f826a031c03c803b0ade15a422a8acf13c202dc5b6413580f2003c1cf8009026a05bc10a929707de115c21f80170b7e1db43e593170a2e07b45b586af0d6e114c114815f096e4f4c51787a306d5057e3b381d70ada15a45e489ef18b6057c8fc8b9a845316fc3a6863f0bba090210ac13500f200ec2b78569159e02dc4f0821714d61394a6f416f8ad204d40b7803b00f2065e31e87b482df00240b7898f00b104d60cb8217042a04d42b48b65001205bc02c83f7235d04d603c805f001e00ec2b78569159e300c53594df082a04d46834215832e15bc2b4845716d9065e007839f001215b42b48197042a11941f7843f0b7e2df43b685170d5e1d5c36a86490dca1e8c414421580f200ec2b48205900e2d920cbc079001e0e7c01d87690ade15a45b68b8916ae201c4e68b6507de10fc313945680f30024114807908aa065c1028cf105b50816004819700f21d5c313822908aa1af43b487670ad61d8c2b48c6118ca1cec46688b1190a2e0a0cbc22900f2115420281a9001e15ac2b48205083e15542ac8c6118ca30fc251805f0076003c01b8cff1a1e18c40cb4205845201e422b8455001e0e7c3b4856b03a607743b18569087e0fbc36d40798452017c2b581d303ba1d8c2b4807919e60aac02c8c15033a48ec4ba81cf14be277410a890f228e20e43e38204855701e4004856b0ad216fc3ab864f174a185c94f816f182901e600482ab0452003c03c800b0eaa16fc063868f0cc21a343568a151d050aae114800f0ad20aac0ce807905e2302418b834908a22184405434980be003c2518cfa862f0f2400742f1801e00ec20584171bda11241e48dd68557003c2b58569182a0e8461f422988be15a42b7805f0452107c0078c250556126c68342ab8ad215bc61282438946003a114c56b0ad215bc616819d133e017c007839f00121af43b381d30aae30cc22f8555087e48ec0e7862714d608544068bdd062e2eb2112d165012505be007803b081610546f140798ada15a460883a1186d0166007803b082e1054703400f8076003c02c8079080a002420e842d02de4dac00493c9044a33fc68781d1248233b2112c009274208942e182ab04520bb469782431a510aae70382431bd908a62b5856903a20f946f187ef035e21fc2a54225a482127c6f18d2f03a2381a0b7cde91c22) (ReplayFast.packedGroup 6 0x27049b28a071e463c84249812326d60142061c00900be04544e0936522424dac02880c301be1fb444c81c11e4612ac39c836d1e2604bc24093071bfa12c206fc039046e259492b40c3a2422bd4793405f822a27049b2912100ee00249b5805119c6037c9838405083a017c4c180c280bf002401982911a8a1fbc3de805f12be4e7c25590d480bf00246a287eb11421f9c8b882910b6608b401980b3035e06b45578d992096136c86a85d10c1a09fc6e3856323562c9c34e91f50cea017c3e040c3845a00cc873898721c622cc0d787ef079e4814868800302d6030a06fcce32242037c0d8d241200d037e9209307083a037c6b0936b00a202cc08a93650012401480189391ffe12ac39c8099075a162c0d88e05090613cca5594b10aa106c61d6858b01be4dac059811526ca44840d88adb160a2ff456c85f5153906c691d884881bf0114476936b01bd051e2d782911391037e06f811513824d9402893070856107492080090362437425581468363002401980b3023a1a7c24c81b1052235bc52481af155e17446e390d48363400c8028fcd1ffe087c1b741478166257480082910361037e02280090752448486f842b083a438c15f90d880a31eb474c804500a200249209009022a07340a3897701bd07368729241201200e489090eb148e01149b281151382414412c905f0fce1fbc3f987bd039a436c6c180d521a63ca46e5915d035e0a5c9bf89132105073689090eb2482291c8049365022a270412c905f0fd6228420681cd235610bc71d41cd9e52051c0d7840f1391051e794822d27060a4411290ea81bf420c1169383051a13fc8754051885601449838e9880a34a741ed90e88013002406f8f9100a24ddc7ce40518012037c7c8814700a23d7a0a3c1470012037c7c8842b039a1b1c76641cd9f36168c00480df1f2210ac9838035052238f465587e70fde1fac8b887bd1142232c7ca84251f163e5a0a3c00901be4a747c840df828e3e7406f801c828f00240a382611d99051e0e68f9b07b207347cd8147044e0c1a0a3ce3d039a3e6c00481471f2a22ec16541479c7a04540e68f9b082e18341e58f93154e3d7c0fb85630882528c0a387590afd07de20b803712f9073634b81cd07ae38f20e6c1cd082e2a9c92e8f5f0b720a4437c8c28839b0f247c94009839a3e440048279039a3e4400486970b4217647c983cd1a3638f20e6d2410013073400482e91f260c240fb82dd1c7a037c2f6843f1c110b7600482dc83ef00247c88f9b03ee0f6471e41f785d23e4c7cc81cd1d9a00247c88415060e3d7c0fb8de5028e0bc20fbc0df022a0c240e6800903ed0c260048f910d2e0f547cd42e980120f247c84009839a3b347af8f9903b63e74004893f1f2a10740ed8f9d1ebe07347668f99001224fc7ca8d831f264e547cd82e907a638f2004c0090d2e0c22004cf9b05d20022184c5bb11ba4d9476843079ebe0a441838f9c860b46a433f8d1885970f2c7c942799f36089e1ec83cb1c7a2a9c7c941cd82222bd47c883d7079238f460f8f9281bf037c08a8a3681bf037c92183050b6e4d947c884051ebe089413c8f8081bf073406f84050595037e9218f5f019e3e045658ecd0516136406f8f9b00ce448434883091c26193430a861704ae2e543ad91410be1073626c869101be033c7c0806724863d7c1a483170eda16fc7cd823f044e0a2c1d08c5510e62fac30b8f95073617c40e6840f1f310e6e1cd93d287431d349e943498eda019c4838345822a244206fc11524e61a3495591ff01be0a94488877e86131a44184864a84f300f42da88db086210d434883791f2a3e6476682970132184414582791c022814400852d108a2ffa182d243028e448418242cb819e3e04165831795963b32165c4311f32490c7af91211f220a2c1658c28861316dc7cd85c107aa3e42182c405086210d476692431ebe0c14183c28b044a3e02182cf991f220bc624d86b885d33e74983842b1f3210747ca811513820ba449f92411ebd0ba6920814685bb0f5c7c84031806e00c401e8e1e85b70ab448942c5822a1882155cac909ba2b1214dc1e1121909d668d801c84b32414874424384c63f62112c69100a64d7430c851b003a19241ad919716d5055e10a8067043208140c59273245e055c2c9836524a647ec62187a30bdd08560338c72840b08640ad8a8081b3085c00b815d0e4648540c58069232e040a036c06d0222175406385a1174e2a7c7ef82a1132e0454485406d8baa031c94d404b8d2e085410280c7111601b4441845f0c3a036402582f4842b08140638a12840b031c4b2869700da10bc17a407181ee117a036c06d0f42085434b8459284501b610280c700e201b432f93b0840b1154102801d1b3e0892102c2e308aa0812114c6890a510896a1192090039081634b835283eb0f541ed898483bb2c8455a41c9951a1e840e481dd03ea17148ab8011040a08563bb86e5128d081610282e3284508162e2820483eb1a5c0fa4205a2ae4e540088455244107d606380c30f421c5455d94cb05be2cfc57041dd818e023c0ebc69703a1074e9b5871483a3287c79b83d11c61072634b80c7011e1ad20e3cf1b07aa3c920dfc06308a505be26b84d109d2304a044c013003202a4044415f8fda160c3d741238072048a09fc345061227cc29389f8826b124424981ba8247))))) (q (q (q (ReplayFast.packedGroup 6 0x26c59689f717ee082c1bf88390f8e03f446880bb186223fc60d409b89c62f8c271821100ee085c1ae8b2d13ce17d41b4809a82f703840ea91e50551026e3ca820b291e201404d80e103aa20d441c8831106e07e43fc87c7104a22c40ce826f01fa0a4414580bb0cf605ec5de8bcd08aa2efa0bdc34725621c7c6324149828608449ac81e8828f0224302408f9266023c14682911e19050e0a18149042206dc10b87b30039050e1c3814302920acc4ab817a819b070c0668259003903c62088146810f1dbc04340e781e2039a012c015004907f637181fc80eb07ac03a41298252080a092c013024900f6333803c84eb0b7c13a42bf83c223d214cc6b30615044e3f1811283cf19040f34293885a2982016c02d0f710a264dc8986833712b416c4075833601d2139c25f0e6d02b638480ac84c7056c377425982161ca20c0c10b12c905ee0c0817a848723cc103422b856a136a0dac259036a09a412142218012088413482631eb108867b5825b1ef5080e25c8bc1290907b69d2801c83cb0e1c4c941b595c640d20c4c2e9139e02f44db41799c7250f20b6c273263e07543908886829700d45024141840614fc31886790eca496a099cd85132605b410f412fa9920072092c01f0146248208cc4a30011036e08580da819b03344b38211036a05043ef41098a8e37dc1f040d787e2119a047cf4f0516424a044c345022a023c34b80890da6237419e811503c9022608a808f067a1a5c47391970116005c9948cb30efe49cc044817f0b3607b415e835726820ada044c115011e0cf465993290efe005c34b88e7090e16f4046808b23f60af203ec6e30bf2179a018c0311a5a39540158ee48053045400b805b0052022406b8067053100a603e8115002e19a4014830681af01f406b8715022a005c02d844d0892022414c801b0212188c2fd891324ee052c38982bf0995042603e80d7022a005c226866905521c5434b837881af0bbc02d402f82f200ba03ec11900b7199c01e913326ca016c333803d03a644ca02dc8d3226500f65d08ee500663d8201bcb1b14be0c845ea400b80320044084810b0fea19f2000c05b00fa000417793828003016c000807d276a2a5c005803d006e0a2c83e80d707aa0a4a06bc5b711b641e43d38843113220fc8b884a7082a1a4406b907b19be1f34304907129fe33bc11587490ea2130a06bc1250c12035c35082d520e104962db94ff0e661d243a8836d0dee4bac83840d78b6a08741c7869111221734a728914806f002c02d8fdd012e000409784211ffe184401e90030d2201f49da8a97082a00dc80082ef27061e9c41f917107d211044218899094e16c4110838f024a164c34d8b7f0d661ccc3a888910d7e1bd41448aff1f9a17441494037882a00dc247891922e220fc1d180d70b4e04cc9c14125882a0494177938309061e9c279946e825f00f402d900300160004348807d276a2a5c20a8fdd012e19341ef875727061e9c41f9171025e06247ff93a309e648d427a4189800216dc02d93b5281a28aa097c69111b6192c7ff860907d2110422e407d80fa076c000407d8012016c000803d00162a5c09785b5051641f40d7841509522ffc42387d303124e0c03e94c100ba39ca0c4c009051641f40d7869105ae0624838412f80b60004348803d001604bc16b893920062a5c0048fed0313046c20a8a190b4e04ce0998292825f016c54b800b007a400c20a8fdd012e24e40c4800900024e0c06b88c3107e211c7f691710f7e030407d869105a210847ff93a309e604bc27a42d18c9a11e4155405b8002490c00e403d87820002005c0010d2212d40008f0703b63c6c0058f290b62088479184a70a36236c78f89910c2200f402d883f1086226416a8f1b1e5216c41c78f130d4222442e68f1b1e5216c49b486f515fe2b1a02dcf1b0746248c0148ee322c6071a01ec611013a3c8c7948f1b198a00248c8883f108e210c8b8889907d624642798f21025e3c4c08d805b03e1002e00582ed1dc5002e2df88db1e3e184404e86910016076c4c88f231e3616d401e849b074620fc8b883eb123213cc790936300120b4416b8f1285a300f42da849b0746211c3e9811b027a05ac93b8ad28003000416883491e350b46000899305a20c3c7138aa7277d0c3e1ec82d1873e00044c98f250d2e346c2de925d135900064c9800105da29a2000c00106922c7a000c99305a6264c168836f0b620002168c39f05a2264c18786970b7a4974653436f85d61722168c6bd1326346c55382d305a216b41758b1f0012000486883cb21cd00061478d63000241c21a4d24113250c5e0638378861b107422f412b82560c3217cc2f912b50c26348837a860f46740dfc069037d01360268217031a0a6c3d9404d808601340c640d982ba0364262417182e24dd2178c7ed04710ba605c80bb14950b7664384d483cb005c34b92771a62252c473808b232e0adc488882f06e60792165cf0922b6297215fc46508de119a13fc11d0fa109e66799228844f2a0c2688a8e843f29c43db8f6d05163e120fbc0c719a104d609a912709563eea0e6d1e31676150459440cb851a133a061c0cb13a2030a0d6ce2308c9024637880911241048e6438b5a81bf10e448440c3938a276418a89d280bf0edc707405180be01440e092411dc501466718af501860024116805f022a) (ReplayFast.packedGroup 6 0x4a604c90e321d600240d780c10f7a1fbc4ad81b0822f08b41488d85019e40c2068d4f506362e9c9ca8a29137a003c189821701a22ddca4984f70a3e0b72068cba7137a0c4c10b811711ca13dc068865b09a9045e094831b174e0cc408a83af272a045c0ce94830aca2cfc0848b0e833b045c094831b174e4e545149475022a26f422f83af018e07ac0ce84b9120610940848b0f257232620ced4fd097e112495f8324822f04a408b8111174e045400783af08be4e5406381df03d62ecc54f8243097e0672121c4250c3d077e5d39395063604a41988115001e0ebc0639483167e06766348c1909d6090a094c11708be0c6c0888ba7272a28a408a89bd001e0c4c0768217018e07645bb833302521dec0ce852f209a0b4437581de82530d74189800f075e07ac5d9851f153e50cc5c780cf1e8204a41644333974e0c4c4de811506364e5410b81d916ee031c00785650a8a077c168904c86372e9c0079395022a498c1ba42d186de18bc51f8c8716250b1e2f98b2c858b06440aa86ce85872ebc003c007228908bea5182f481bf242406f822e856f00041a68f40823f047c163429382161b3213bc5d70baa23549f942498d8a3d8425290168487085c273880a825304a42f542319322134c2028691239e2644121840509a61a44230844911c608c429b81cd1559090e4c884050486031c224845c8487031c4c884d3080a473c1624231822a08c42028466815302a492342318d22134a113c2d10635060e1798357272502a60bf80410306085c00b80a9089a233a112c08b0f66465c0d3420d97c20162105c3f108a5068e52c8a27028227fa0c9c4dd09a9055612380b9828e007202cc33b00b22972048c2250001022632b878c80b30d8c059808904321e8c4d882b706ca2b543cb818715620dc45258adb0c62231c28f8ac3056a024455b83330e3e2b4436f80590ca6195c56680f707de145445381a32642145a048c761252e0f740aa8acc81130d9405c8b7913da02dc597833f003a055c0488089140e0bb41b640b9830e02cc15b8297041a02e4105871f03264c7c0a0925b066e47bc4428887128a25245a186290c5a346441287d7115214ac3ff93550caa0b0c449420d81662bcc0a08b28817302cc05c820b93ce2dcc0ff8631016e1f2205cc0b302820d5c5a540b3817202cc62740b9840e08c2059c0b315ae0aa410389e902da311a059c20713d20d8c5f2820b0486313c3c8838314ea311c059851f0aee223c41d92a0816702cc1b18be48167081c4f48c47041a1e6c05980d5017231042918577111e20ec10389e90f361daa05cc0b301aa311c1248c4f0172155a059cc470f36050c10389e90486089c13b8c41184e48ec07280b3256d09de1218c470f36050c10389e90d4e089c620923b0166034c32f8d5d01ee18d2113cc4f040e27a41069351070a223a05cc0d5188e081c113853d01722f141ad923f17c902e629e820713d202e41ee87270d4e064c796935b0f121e6c3c987d917ca31343e2885d067e07f420d92fd0c4e309c1fb89e48487081c23c422788f22b5a0f7cc47042e13ac53a41e3828648a2068c22709d62532007ca15018e12d417182e1001e10b409d400f820e26f406880c700a61eec17082e30f0e12d410b864d0ea21d240078b7702760a4c22e413b950e081a068c61301a226f415982a5052e078c5ef8343018e1dc43be88df0d06194c16f821724ee014c189862712e212d40f782a902762bbc6e185f311fa2c3c8138ea11d8209dc3fd87a683df031c309897101a226f415982a517561dc43be88df0d061de416f821724ee014c56f87dd28ea518a0f1c0c70c260da428d864881a3031c0f180d106d219320f1c43d09fe031c3b8877d11be26f45ef81e300f60b845bf819f0485078e4de877900a601ec64c400d90262d84350800d112103860708478838b1b04148885e81c31b4434b869101c228a48dc40e181c21a24371874a81c3156422f86890e961e741b087770dce1b945a281bd038a29dc45582c881ab202c0f180d517a230242748c0b28f6134460240d59016035460584e91811035606a837d0566081c15e8663162a276c0408b5f122230243cd944d19ba134407082ab03de301206acb1501aa0c5440581871751029e05380af08a50c962b08b1c84df0c941b541ad8f4609ba050c10b014101d62ec8075039e2b740d6436f966e13745954323828614920b6c53f02d908c61b282bc81ab2c541918c0a819b22341cb82311f510246044833f056e1e8c00b803f0016035405f87f70bde3f4c23180cd01210db619f8714868f022438a426384c64d7a1a2c0e3052228ea190c7a325cd0c3e143892086170864175804c860f0c1c9b2912d079e1b6488a4307a21a051c1ea912c828f1a5c0a342d98e2a2cb2168c89b04d2099c71842a9971213745ba4109958604243c5428d930223c2137c82f0e2d0966047821f095218aa0e6c25906d2073212cc25904de150c594426f954209662028d80840731ec4dd41d58e86157a0dbc0670f0105ee812826b1d61052620694aa81370cf419c8313101e05240be835d03d2026c26e84e9178e0ce419e8be702860cbc10891cd042e0cf44f58313241e20c441288390f8e321c28f833d042e050c03b8339289a03f4059923b06d22d0407082bd0f02198c138817b25624caa04dc077042e)) (q (ReplayFast.packedGroup 6 0xae3629088804b019c4cd8be1150e22d49af922f0546164c4c4850712de49da010c23f0492097436282a7004200940a38bec804b08fc12e802104be129448d8fa8804352044954003809e01b4016802106be0d9403d800300560454549801d06260b840128037042e082437287d50bbe13dc91f837f02ee20e43ed924880db0454007801c805b008403d802b022a2e9c170834f005a1c1401bc74b027500b65d3811505c20d3c010879d00561d145bb802d08ae1f7417a402d842e2392012c51f00560b8409d4021818e009401082171516139405940258042000c4de8217018e009422b802d006e195c02985f3169a272c9448a0a80a72bdc3188b3a806f02345b6402d804a115c10b8209005a1e648a3943d106e195c45891a7164500b60128115042e031c5868abd16ae294c2f98083005a014c9f9843125363ae41b5934d01122fca016cb0d042e294c041802508ae2f7432b85f317f22d5c55e8115018e3afc1b5806d0c0a1dd438d873117e61e32012c21704120454063864d183200940168b0d14a6163c04181111c6500b63cc9147106e22c48d38b3b1af205e2012c209006e2c6c5ea85f311c100864de80b10182000c012814100410096063802d004a2afa016c217041248fc29d82ab08ae00b4010c4eb004100b6318802c8183085c66140b18162085c2758a348163000c52580c705524c7c29f888f1076348c4de8aef01622d3c22b8b510be61112058ca4b018e47c415440898ec21084137873f176204ca016c089005a52bc2758a02811352bc2758a6c805b14fc0bc4025842e13ac0d14021842e031c5068a8b25822952001c369137a00840018217018e0dbc66c863111ad00861ae83170042000c10b81d9174e0b7c08a802b0222053c00782c512b219b422b80ed0626000c1098217018e009416487bb01ea11241dd838110ea1c940778bb302ce521428f8341209a1bd42ca8a311746054c170802d1551009614e80250496093c75a8340804b0b7c0a7800f070221d405881f904ca456c4d24021974e0c4c00180c706de008458694311645008610b8b0b018e0dbc10b820f295e03ec50d4003974e081c00782e105c6000c47d845702220d8c1ae836905be1cd4109802b042e031c01088d70056085c063808909ba0094547408989c200ac063802517f230cca868c6a804b009440d8bdd01122fd2012c791073a14c44198271043e12b431540218a3e33cc01288f3087e0de44578402800718f4170840505be003c0d4802b022a031c060824703220444018835d020e0de40688a3115523af45ac898b07ae097425280210006033c3e7862b05e10346123802b0276084c08a80c71e82186c89e81f9059604141fd85030332081a060c11105be003c015811505860b8c0608213039e1e94015811505e9030601581bd027502366178631186501d617991051a0a293a015c0d1085610740638ba7137a00ac03681f715d601d404686430e0a03040b08727160103060688ba70056091c2b89265002a4e34036842b122e24dc103402b8056013e1718ba680572e9c068842b0182013c0b9842d1452524c063820701a24904015842b085e10b408a821719b2235c0948631011e288c0678b0e82e70454068842d069d0306549820701a2455c2c38ba7022a4b64920842b083a115c10b8a2906620304372930d1d6a48b44d98129161e13742728a208253127c24e81ba8183034420e842b174e4b648ab82071452162c5f882e1126d00ae08a81f300560f6c06040fb997a195c2758b22818300ac063812906de26f410b867b018222dc41d8be902e6285a060c0c706de085c4708e5b142d00ae063812906de00ac06889bd036210ac217842d022a085c06085e900ea0b8410481ab11c22a62060c0d1085a045421782df01f610147198e5f083a3abc04c91730856077c0f780c083bf1ef43f78236825300ac16f80d1137a10bc20e842d080a045406380fb03be31a40948ebf1c66397c7578099088e4ae46c2412980560b7c08a80d1085a077c22b8c69294604a480e903282530344216842f00560b7c0ef8243022a31a40d8841d01f609ac896911d0b66026409481a9019e116c3fe412981a210b40ef826b085e00ac16f811518d226f410b80c704120de414e845b0251090e778826b1ea5077e01582df01a210bc2168115018e29140ef8ef11c66097478141df836200ac06880c719a229142dd82df085610bc20e842d022a077c75d8ec31cbe3abc7558e6d093a08748b98393013201848f681ab1c96361c08d82cf1d1507be17081aa83bf00ac03a80c701a2291416f842b085a077c817825d20d501d62dd80c701a218045758705148a15c403689bd085610bc20e811523da01d400983730f75077e068806d15d626f4216821703be07bc04189ff14a6068c29382af14a107be10b80c72929077e10b82090bd2238410b80c701062834545853903dd04a610b80c7055219ec45b94031b8500ae068842d022a031c0ef90e7148a00ac92094868057034421681df21ce04542178f27083a43640d8842b080a03ec74b802b271a04a20efc11501a210b473d41b181a210b408a82e31d2e055487381df04d606c20efc0d1085a0b8c0aa90e703620344216842f1e4e045474b802b080a03ec9e480090856438c0d7841d21b2026406087bd0fde22ca0cecaed1f89) (ReplayFast.packedGroup 6 0x1994234869113262e0202bd3890e2900be85c828f20e500b67c18ed7051e3f12009ca650d2e013c0168057014e031c8cb802f0302004c00b808900864904169830b12ce0c9c036408994ca013c0168057014e031c0459197011a0222053c0c70116465c3488143008205fc97987b3057e0d340d382ad059202aa044c2f3220a295a02bc02f14ca1a5c02781810d22031c596822305d60c2c2428780805f1484016c02f05da1a5c039802d0da60eb45a9402f85da060402786970d22015c0639197011a004c01782ad0765015e1118b2c805b08b401682ef00ad00be45682b2805b004c016869704d20b62016c02d045a0604027869714ca031c00b869108b6029c0a18041005e05fc17781450e2a1c940a892f3069a0afc0d382c9011202ae1b5845f01531e7c0d940a79dae0a447e2402d845a013c34b8691026200b4148828900ae0b62016c131045a02340c0804f0d2e004c3488979014e3c0406f8057026208b478287190df600b477f40a78d221a5c0c0822d12d2004c02789791a9a1fa43d58671014e174437f85f6814f1a4434b8181045a25a4009804f12f235343f79205007204c4046845b014e015c17940a782620b5c38c8c011e8d015e16b8181009e1a5c0098a6502d61a4402b8039014e128c9b586cf12d635343f6882101620a44054905b01564422058cefb1e623c54055c6ff1a01015e34886710442015c4b48ec71d963b5c2e882f70dfe0ca42fb88211139015e3488671052200d47be80571f89029e3488039014e0a4414480a91aca046c8368171027a0bdc2be93bc81531a44338904100ae42e2053c0390d2219c44bc896926ea046c77b8f1700af174437f8056811b29940ad804f132a37f40f44089855a0864079406d9522030c18c80b71281013e0338883018e2704063804f00ce0a748cb8f3a809f1a442e986970129004e0c080010026010c0639197047a1624143835f233a349c15680630119004e34b804f0d220d54009837717de28ac1e5829121a1004e009805127920d1a009c06d14ca031c8cb84550d32004c156821901e603e415f82850e5e24c42b940138d22031c8cb808b00da004c159829f011a0224055834d056e16240d383ad0aa610fa044c697009e0224532408d8d2e013c0098a6506d60d34044c71300a238fa027c06d009e11546cf404f809e01ce9049422809f1a44063804f00a22a441aa83d506ed01b60098691018e00a40368697025e071c00093a9237a0aac3da80b709d2277a036ca6500da05fc01480511a6238fa036c0730052299434880c7053612143d9872f00da24c4028800100862ccc087869706f501ce014804e80db1cbc0b7401380da00040098589075a01ca009ca65042202ac33e835d05060a1c009937c80e7164422a86971afe38fa036ca6508be00a40a180e7053621840f4404f818e010497980c712da29940bf8041018e1ecc045802f002e1a440f4931309821df4374812d09061444319819f08be10fc8f68809069100ee26a8193037100a634b9307005229943d080c71426117ca118715242e07f4904804f090a114c04682110076031c07080170ab60fd42ca404f8e2a3a0c0a192f7011100a60fd802928461b8474180c70116035491281948053117c0638a1300e62994a3d806d0892029c156818726be0864025830b0052012c38a869108be1bd416d844d09da02340e58095009d029e3488073055a29940c380c726be012c22f8a4308920c2c191830902ca2502036c04b0dea1a4433881bf000e46f460680291d7a09a402b85cd0ba2173c0f687f7255201b483084171df901ce53280c71426117c00b9423241201cc05380a901621fdc229828501ce37fc07f40b19e820d7404640a98e2a508c35592170f4207f4741804b0d22290c91c891f0b8e0c240c74073a846482490b87a103fa1c547418a650096031c509845f0d22005c039848508a602a419180b101660fdc2ca40b3a8461c543558e8308f902c60ca82fb128102a6a119209018e1e84509845f14ca1214229808d02b217bc3c0408d8aba140c044d2170f4207f438a80c7002e15741fa86c9285d01ce00b814300824bdc03981bf148618940d08c7080e702a422681b6809f2d4c4a086910d9e19c41bd82350fce1fa43d5808900e643bc82c90fd210e3ea41c8804e81131a4433883d50792444484684170299020e14e93b680f7050c13c40738bee01b62e785d120a501ae284856080af16a46ca4037800600dc7fa85b70d1a0ee401b8ff502aa015c0358733002e00dc7fa81db1fde16c40368ff3094e01cc31f84351dc21e9c4218899204616dc35f869b04ee0902039c0371c5a3fd2036c4b500d700dc3468ff4809f047409c403787aa076c7f7402b940200aa016c5b305f100ae0158715279217141d6818c805716ec8f6818d26ca074a012c40501b50086012802104923dd401b826b0056013c165806b243e5274152801b005a1c14698402d8bb62f84264802d0d2a4892035c5db00d62f8454382ff1a220cbc198832d11921bac36b8db51312000c283821a809f092401b826b00561a5c124803704d600ac543804f0e1a1002027c25500e6266c59f8249006e09ac0158be1150e14a42828827002a007c32c8604806f1b14a408ea4804b00847ba80250bca08ca012c021004a3dd2016cbe1150e1f8c29485051311))) (q (q (ReplayFast.packedGroup 6 0x1483b80330082023486490771ff63c6c01a804786f219c406540418066043478d8003080a08c402082e904060de4159896b0d320d94033806b01250106027837880670234864810d1e363fec006c29711890016a0b8051003a015c04690c900063fec40e90c7008e043478d8035001a010400491ad0fce1fbc3f987bd006641dc48f8913208a25ac14b85d1230e457400290bf0f4a4314118919880673fec0868f1b011a432484d800d008200248d687ef0f7a1f9c8b7811b006a2074863821d012e183c68c829700aa41142e880990065015614b826324ed00360868f1b2136023486480031ff6207486380910fce1fbc3f5916f114200344b5891f287e41dc7428262801b03ac04c87bd0fe645bc0868f1b006a087400680090236015483b80970c1e346414b8033806604b202ac10d1e3600d448f8913208a0a5c8c3915d00aa42fc224937d01f1026640983950d52047c21b83431e8241da006c81322de043478d8035043a026414b891320ee025c307827b001a0e54238400d85de432c8a5800d058204b204cc035118a41dc48f8f41015e41141a19187023e015408190c2812302348648ffb01223542023c051003a015c0018ffb103a43040238f1b013241dc04e82390072040204ec09d00a23c6c00e8057011a43240018ffb103a1f9c3f59171018a22840748a4b218a32040a4410180de0022062c051003a015c001804f22de22fc14b875e8133426c0018ffb103a0a4c05080090352046c09b816b0241011e028801d00ae023486490c10c1a0e4c84d80031ff62074863821d1b1a00d489d809902b641dc0af87e70fde1fac8b887bd1142158c0ca80c51c5e46ac31d80e50e3a07fc08086750ce626a43e080470b9e1a8c448415f9ff63544067896a82b7014402b8ffb011a432440e91ad0fce1fac8b788a102c104b686190c51176140c85f83910b9e1ec444880610d424114865935f1582513a075c5cf017e42fa048cb8b12d5000e0018acb0121000e7fd881d06ee15ec01f886b0526028c0508433001206a402781c30016033c8628003004e25ac14f86a5109a430a02bc04300390146920801d03324d9402b8715165a4d9402881c1194a0aec02b871524ee498c20e8405008a04e409681b5140e136c39c849d033e057c075815b06a1067e8238fff04be435a0ccc01d224201449e4936505761c541448b2c80671064019419588222c42019c1af006613ea0a8c15102c7081452e415194ba4714020919d17160b540b140fd9a620bd2070c151000d031e058808f094e18aa007c0a7018e06540078bdb17aa0664155931f11121f14584808101c203f20ccc19510160cf4027801c832b2f542748bd881c3031c05b8b4e801f1b44070819503321c545fe8b77001e0cf446986e3160a0bd413083bf01821ad422a82e9101506560ca81998d2e03020cac6d10e2a003c5fe8b05067a0384215880b00e20ba40e480a682f305e43154135838a04d47e09123093244aa0c4c691031104b60a1812c81570cfc05541938c4e1d4a043c77d010d064634891b8806f00dc7fb418d860e3b0a0c5c08d05c9017e147805e831304440f3417f8d2224020afc5af235a057c94c4179843e12b4058417788aa0f0a0b3c699045105461ed8a30829b3cc478b8f25063e3d52046c00f003a008e348808d02ce003c07c84210a3605349a2838b071a06fc517802302ee31cc0c5408d8d2203e40bc87490ea2059c31f8645011a19b4034815082f31a441bc4177801e29720b3c691014d041e0b382ab16d202dc06f408d8d2219b407b808d014d03be0778107041505ce97a8fdc824b1bac0fc932d0abd02f62cf901480e34ffc04d944b00961a6454f838727fe0d04038944b153e198c1c3865f05fa0c040a9812506e5000e00180bc8167000c059408d800602320b8c003044905be001820c802f005c0d6405980060162070c00301c104ae00b812a82cf000c0c44165802e2ce20b0c0030609056e0018c62827f000c09f409f8006027a090c00302410566001853482a7000c3c04151802e1bb20a7c00315550536001935c828b000c41640d3802e034a0a0c00308d504ee00b86808273000c8cb413180064de2097c017133904b600b89668253005c2ca4103802e040a03fc00300fd045600b88d88223005c395410b80061eca083c0170d6d03ee001944881f3000c2324027802e009a07ac003137d03ce00189cc81df005c12040ed800627aa073c00313e9038e00189dc81bf000c4ef40db8006270a06cc003138d035e00189fc81a3000c4fd40c780062752061c00313f1005e001801680af4f240284043808649da026c003002e20bc90480d708a5010e021804d05be346c02b404d85be0bac2e98003009a0b4c68d924115220e2c19382bd002612f471f40c180060af205ecc79057102ce17480bd136902c607183450f8502ae10c86e501b1029e0018466811b1a44496408b848638ca044c2b50abe2c3a037c10b12d9013e027806d8026203a027c0c7011629941ae818702861e8400b86970cba1b74027936b1279013e5328697028608445c28013009e062ca11804d053212ec6f78a0912a9013e532821106c60acc063801700ce01bc0c583990d2e269c2f1942300da013c25e406d94ca0844063801700ce0d8c037818b0d2e269c2f194230566033c151839924a6) (ReplayFast.packedGroup 6 0x4407e81dd0d6a2cfc01a4011800e0b843cf869708aa026c16f83130d2204e42c0818502fa0b8c010835f036605c40d38827002225bc1e18159009e12ea018c2b30cc6002401283410d2e1a64018815d00760bd426392d3030a00fc31c8009004a0d040ae813b29420acc33184c7000e011c348818907e60a7c092843e807f0b7c34882e30b9500ee004802506821a5c34c803102ba001c22a82df008e1a4459f803b027206140348d7f02ee225c2c8803f10b2143a01fc00708aa0024012834101360b7c189804703164c84027805109d2048a01dc04700121a440ee86b5006b31a4148880e806300240f440258012001c22a832f0de5004e596800980120e1c00e8025001249dc021813900961a5c00982ad28f6061c4aa935f00fa1c541b280070d220d5c094803f05020fcc4a94025803a1a5c039400f8856023a004c69700120acc14b8061009606a401d800f000e10140238691006231a404594a3019e269449a830d0856009403f8eaf1cfe397c308814a80630024030804b00761a5c007804700621e14813833d05c60d4ca6589d7145900c634b800905660a5c030804b035200ec0078007080a011c34894a3019e00c449a830d0856009403f8065044e015401a805b1ca23f8c50240358ce216bc01a805f00d501960238691126a0b8c170805b00c9017e00384050ce200d42d7805e80cb011c338819300ca4684035c9e31cf101960038405008e19c402f80cb1c3d00c60038405008e1a4433886cf006226945bd805f13450186004804b17f501460798b6d168e2e345ab808101ca0c54277403f8abe08aa004c03b0d2e1a2400380470d2219c4004805100c2019400e870300d61b3c018806f161e409c634841f03ba07d4148803f1d5a3a846b484891d6614140ea406f8d2e0024030800f045d01ae176806580c2002434b800f06a60bd2030c69700ae001c34b868900c2107c2c092770f42234c741921700ca245c28e81e103d653ea032c6d10abd0186021805100761a5c34487a100c20194469921680cb1dfc381866b09b5018634b805791a61c52028c0090d2e1e8400380470d22147c21f805700a2010c030816507e60ad2030c0510012011c3488697008600ec3d086890ce20b8c90b80130efe07f43358289140e25ac24d83bd0c1204a2028c697001e01441a982e30039014634b82f500131a5c3d0800f000e1a44186842b00c201441a98a290e1e532c3ae86e1001247a415a405185c60142030c8d300a3014400e4025800e012c01240578da2163202ad3c90e29014634b81d280771a5c01d833d2666076201dce83031d00e647889630519003e22a8007808e0144007869700aa0b7c02b90270076001c04d82ab067a00e405b8064807300e4071400780ae015417082cf05c6003c028803b02d60b7c34b8007008e1a448138c69082202d4664898d0066046c69b4057800e015401d832f04a2117a028c03b00aa0cf4596403b80aa2a34469880b05be1a5c00380470d22014416194f500750146348869700aa2a34469880b000e011c0ec94cb29ea038201fc3d707b6020441e90f4806705ec88f400780aa00fc19e845f0d2e11243d0800f000e0bd43ea8dbe801300cc004910e807f203c003c00700a900a684b828f2259001e00386910052011c16f8697171d00eea65803a8053244c1568051007e3d041da873127521a5c48f816700aa015c372833d05be003c3488389052231a40148b1680af015c04d810709d202cc0cb4057a8320d0202ac00f0039014600781f2807f003c9d4804703ad00a634b81cd001e011c3488b8f27520b6c01480bb03a100a607a8c8701b5003e0038028801b0464001400791a60e1c003804b055601dc006800f1836038c3ca8cdd00c900361c38007001e012c15583130019001e023804b007e0114348805500861e3c521845f24ee0e1c18980110d2e001c1e783d500a211444b780570a1a141c0b38a1102d20f540238973165a17d40a28bd280af49dc023804b007e0114348805508be11444b78a43027216042b0835f034d015634b845f0cc249dc01f8011089a1a644b780ad13360154288811280ab49dc22f804b007e011402181391c562d4c0be818525a6015407f868680ab011c4a086910f060f540c783cf04be414a028c0470d222dc2027c0470d22025201fc03f0053004c014880e807f117c8ce8063009e0ea4033927712de0e1c0a98047007e3d02027c661037d011e0c08046809749dc04d804e808f1a5c0234041808226aa023c051102e11540258055008e00741a082f5059e24ec51c4055885e0146038801c808f00740388455085e007404d832f070e0bd41708b3f255e054c0a0869901464c8444b4041810204fa01fc623034a31bc0bf83b4804b026c01280d300f500e627480de80670f6c1e78ea6804b026c0f1400d99fa0352004c3d11d7100160c0801c800700740a3805100ae007400290c1001a3c6c01f808d2192000c7fd881d218e01bc05f8009217e00e4234904512d6018464e82730fd60a5c45083790ce2013c01291aa801b00140288057011a43247fd8035227600cc0679077001a033c83b808d2192011c7fd4033800a00740288057011a44ec86490c10c1a000c7fd881d208a25ac26680f1040615fc3f381ff0ce21fcc8b883790ac60a5c8ae89a8800b014400e8057021a)) (q (ReplayFast.packedGroup 6 0xbbc1c380050e2a051c40b4009902e0014004802b24ed002640b800f000a00243688155011a0d5c3698363008e00642c0800b01423d0421f81090021002e1c3808d04b2002c08a8953002d006628f8011800a002402386cb06c61b4c40b800f0da205541c387a306fa000400a92770b02060403c816b0156245c02d8019002225ac25182208033023436780010512166423b80bc802300fc3188053009e0362007c2ed0013002413a8005066a00141c38183009500261c58387000a1e8c04688e912fe0c8438888ef0dc21b8c00785cb05e604bc1a582b10062002407783f101ee01d4312400f800a0e1c3d187110dc60c84474801506ae003c00c801b27d600042c4823b061d003e00083c5001d0016009838700020054002836714ba050c1ac8085008604e42c08031020a0b2414392790b2e0b349f882f2800b00545968d3100020d9400f80050f0a00c408281310022037200fcb2d1a620234000804302720a246a98a070023007c3188010801f00ec0184005811a0004a458500800300140468009080a033c0308013070e0d8c007804324820bb41698001004e00bc01488ef009900a60468b2d005a00a413680351c6900b6046802d04da00d47128e290e5a387201ac5f3003d00b60168041029a0c7c0cd801f0c6242e2017c2d3006a1bec0168041029a0c7c0174035808600a401a80371c6a0f6458c4037851e06341ec910c806b422c1ec8e80805300a47aa4027852a003e067808d000a016400786ff0dfa009a007c013070e00740078037000a02340048013071a0e2c00a82a30d4a0e1c03092770576058c8e6843f040219aa013c0b102aa116a007c035001e0014067808d00c2087c02c801306fa009c01e80630656208c41092050fda015409c913080ab04f408e8064807b0014067808d00c2087c00983870012101402e83ab023a04e406481550c1604cc05881f10c55009e0078005019e0234030801306c600f402e83ab004e016c02a405d819e0234002805904d2099c22d81471b09009e00280cf011a018410f8013070e047401388470fa6017409e4027802a0a9400280cf011a018410f801306ae0e2c1c6838700121014033824b049a01a417980b1024e021c1819191004e14a4188862b074a0442034c005019e0234030821f00260e1c0048405006e055416b845b01920b9c31585c5008a04aa033c015054a0014067808d00c2087c009835707160e341c38009080a10ec179815508b603241738066807b003c00280cf011a018410f805900260df401e80630656208c41087ed04fe01961d5945121220a2c7a44063800a033c046806100260e1c02ec16b24ee04ca01ec061000a016c596400f800a033c0468061043e0164009837d00ca02c40aa8069001e18ac367803d092e0eac23b805d15cd003e00280cf011a0194058806902aa116c030821f00b2004c1be800900c60cac41087ed18720eac249800e80d30234067800502aa116c030821f00b2004c1c3826901920eac24b8067a6d618aa032c005019e023403080090d7a05e42158a3280c7004c1c38061019e0234002816b14f604ca030c01305c20074033815718ad00de01b804300bf00cc00e4041895e053201bc041084201042118041123e017c009891f00c2010420f841d028e096422d8047006d018610a80410842247c211805f80be1074573405f923e01042108423083a107c0aa80c70026011c6984049803a019c2f74041808209d40208013070e054402180492482023448f804d967e0f8a024c0a500910106026891f011a01641898041003901660f28012809b053c1b18012806b0a8c00a4005806a0012010c5f50099007e00f80b70041015662480ed15b205b41b28c5080a33f2c9a18172809f4a34552404d858e00fa003c007009900ae003802a8097001c0b74047800e0162020c0071c1100fe003836e8077001c04f4039800e4fda01bc00715f100d6003944a8067001c07d4031800e03e2012c00701cd008600380d0803f001c5744015800e0de2009c007018100465c88a2501ad00260538007800e0024036801d000f002401283870682026c00882b3002604e42c082bb030a094c022806302a6042c171802104fa001c0d34013801200941c3834101360b8c0098007002a0daa003c0070d2202a200ac0250026001c1708009070e0d0490880110e62450a009c3870026001c00480250682026c00882df002a0d7c34b842b0062043c00f4031801200941c3834101360b7c02386911b0a0104047401f81122cb200ac009165a1a5c0088007083a10ac1c38009004a0d0404d801306d61ccc16f804705c244cc16782e302d61a440188a95002a00cc80f8f65003e3fc2018c0470d2200c463480831b0a09ac22d4031808e1a4408b829104d6409c041845a802b1a5c003801108561ccc16f804705c244cc16782e3001200941c3834102d61a4454a8015033a40bc01b9037003f12ac0ba401585c61a4416f8697152a001c008842b03221e7c39982e1059e0e1c00982b30cc60024012834102d6101402386710c1a18dc45288a3240a226401a8031026a209c00a801f0036455c990858704ae393a018d471006100d60238691068a043c01c40319fe63d741228ee0802700244074011870e0044009402184fa0daa008c2b30cc60024012834105be011c34880310d2e) (q (ReplayFast.packedGroup 3 0xe01c814700060e3493b833900920012001d2770672008c0018181045a051c1448a07071a005414b88c5000a002c09c915905420a7c1b980070061000e93b818100ee08b41cf800922420114009821906720d8c1ab800304d2096c15d8289140e00548d682970fce23148b8800b1e82418c0ca84f302e1002e0b9805104d2096c81d400980664d9400e4005901e0006009838714ba00740c080050016023437a8d3106160d5437e84e900020d94004800f165900261c5800100120044503831d036a02dc177836311ee2aca008c053007d003e4dc80432915002e37a8020800b00140094009818618c401240058012) (ReplayFast.packedGroup 2 0x260e1c00080b9003a010c52e8005101e004c10c8fd30f4602ac0158515008e000c17081fa800b24bc00a4003935e017c0a3800305de015c0024003800e051c00181d30009000e0008013001205ac0a38003019a1fb4410800506fa01dc37a832b001a011a004c003179d001e93b833d0009)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31738 : (runProg 6 (evenMask 217) (s31738,get4 s31738 0) p31738).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4693 := (m.poolC true [44, 47] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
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
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 27] [30] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6477 := (m.poolC false [27, 45] [30] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h44 h84 h86 h88 h90 h94 h100 h104 h106 h112
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31738 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3524,Z7232,(R u1 Z4 1)⟩,⟨(R u15 Z761 15),Z4912,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1922,Z5791,Z1922,Z1922⟩,⟨(R (R Z2696 u84 84) u100 100),Z6690,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩⟩,⟨⟨(R u36 Z160 36),Z3749,Z7432,(R u36 Z160 36)⟩,⟨(R Z1070 u86 86),Z5045,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2133 u106 106),Z5966,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6792,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4095 u106 106),Z7758,(R (R Z378 u24 24) u40 40)⟩,⟨Z1377,(R Z5238 u84 84),Z1377,Z1377⟩,⟨Z2319,Z6140,Z2319,Z2319⟩,⟨Z3099,Z6929,Z3099,Z3099⟩⟩,⟨⟨Z603,Z4646,Z603,Z603⟩,⟨(R (R Z1628 u24 24) u30 30),(R Z5406 u86 86),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u49 Z2515 49),Z6428,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3259 127),Z7070,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3585,Z7269,(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4933 u84 84) u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z1953 104),(R Z5817 u106 106),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u113 Z2744 113),Z6715,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3813,Z7588,(R u65 Z225 65)⟩,⟨(R u88 Z1159 88),(R (R Z5069 u84 84) u112 112),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u44 Z2150 44),Z6008,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u49 Z2921 49),Z6845,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4162 u106 106),Z7817,(R u65 Z434 65)⟩,⟨Z1411,(R Z5284 u84 84),Z1411,Z1411⟩,⟨Z2349,Z6196,Z2349,Z2349⟩,⟨(R u63 Z3140 63),Z6976,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4714 u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u36 Z1723 36),(R Z5601 u106 106),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2541,Z6487,Z2541,Z2541⟩,⟨(R u127 Z3295 127),Z7128,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3635,Z7330,(R u65 Z63 65)⟩,⟨Z922,(R Z4987 u112 112),Z922,Z922⟩,⟨Z1977,(R Z5844 u106 106),Z1977,Z1977⟩,⟨Z2790,Z6739,Z2790,Z2790⟩⟩,⟨⟨Z269,Z3861,Z7644,Z269⟩,⟨Z1247,Z5146,Z1247,Z1247⟩,⟨(R Z2237 u108 108),Z6051,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z2988 u26 26),Z6882,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R Z485 u26 26),(R Z4278 u86 86),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R Z1445 u84 84),(R Z5341 u86 86),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2365,Z6236,Z2365,Z2365⟩,⟨Z3208,Z7014,Z3208,Z3208⟩⟩,⟨⟨Z710,(R Z4775 u84 84),Z710,Z710⟩,⟨(R Z1813 u100 100),(R Z5688 u106 106),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2573 113),Z6567,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3392,Z7168,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3686,Z7368,(R u1 Z104 1)⟩,⟨Z978,Z5026,Z978,Z978⟩,⟨(R u104 (R Z2079 u100 100) 104),(R Z5863 u112 112),(R u104 (R Z2079 u100 100) 104),(R u104 (R Z2079 u100 100) 104)⟩,⟨(R u127 Z2840 127),Z6763,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z300,Z3998,Z7682,Z300⟩,⟨(R u94 (R u90 Z1326 90) 94),(R Z5183 u112 112),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨(R u44 Z2255 44),Z6091,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u127 Z3045 127),Z6904,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4450,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u94 Z1536 94),(R Z5384 u86 86),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R Z2398 u112 112),Z6292,(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨(R u63 Z3234 63),Z7043,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4879 u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1885,(R Z5733 u106 106),Z1885,Z1885⟩,⟨(R u113 Z2634 113),Z6608,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3464,Z7193,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3534,Z7237,(R u1 Z12 1)⟩,⟨(R u15 Z765 15),Z4916,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1930,(R (R Z5798 u106 106) u112 112),Z1930,Z1930⟩,⟨Z2700,Z6696,Z2700,Z2700⟩⟩,⟨⟨(R Z189 u100 100),Z3761,Z7451,(R Z189 u100 100)⟩,⟨Z1075,Z5050,Z1075,Z1075⟩,⟨(R u44 Z2138 44),Z5982,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6814,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨Z390,Z4102,Z7766,Z390⟩,⟨Z1388,(R Z5259 u84 84),Z1388,Z1388⟩,⟨Z2329,Z6156,Z2329,Z2329⟩,⟨Z3110,Z6936,Z3110,Z3110⟩⟩,⟨⟨(R Z613 u108 108),(R (R Z4658 u106 106) u112 112),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u94 Z1645 94),(R (R Z5412 u86 86) u112 112),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u113 Z2526 113),Z6446,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3264,Z7098,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z35,Z3593,Z7281,Z35⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4943 u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1960,(R Z5821 u106 106),Z1960,Z1960⟩,⟨Z2755,Z6721,Z2755,Z2755⟩⟩,⟨⟨(R u65 Z233 65),Z3823,Z7596,(R u65 Z233 65)⟩,⟨Z1181,(R Z5083 u86 86),Z1181,Z1181⟩,⟨Z2154,Z6019,Z2154,Z2154⟩,⟨(R u49 Z2932 49),Z6853,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4190 u84 84) u86 86),Z7849,(R u65 Z447 65)⟩,⟨(R Z1418 u26 26),(R (R (R Z5294 u84 84) u106 106) u112 112),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨Z2353,Z6203,Z2353,Z2353⟩,⟨(R u127 Z3154 127),Z6981,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z671,(R Z4744 u106 106),Z671,Z671⟩,⟨(R (R Z1760 u100 100) u106 106),(R Z5618 u106 106),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u49 Z2545 49),Z6536,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3318,Z7134,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3642,Z7337,(R u65 Z67 65)⟩,⟨Z941,(R Z4998 u112 112),Z941,Z941⟩,⟨(R u104 Z2004 104),(R (R Z5848 u106 106) u112 112),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R Z2801 u86 86),Z6745,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z275,Z3874,Z7650,Z275⟩,⟨(R u90 Z1262 90),(R Z5161 u112 112),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u44 Z2243 44),Z6056,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z2992,Z6886,Z2992,Z2992⟩⟩,⟨⟨Z496,(R (R Z4287 u86 86) u106 106),Z496,Z496⟩,⟨(R u94 Z1478 94),(R Z5350 u86 86),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2369,Z6256,Z2369,Z2369⟩,⟨(R u94 Z3212 94),Z7025,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨Z715,(R (R Z4792 u86 86) u106 106),Z715,Z715⟩,⟨(R u44 (R u36 Z1820 36) 44),(R Z5694 u112 112),(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R u113 Z2577 113),Z6579,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3399,Z7172,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3703,Z7392,(R u65 Z118 65)⟩,⟨Z985,Z5030,Z985,Z985⟩,⟨Z2083,(R Z5869 u112 112),Z2083,Z2083⟩,⟨(R u127 Z2849 127),Z6775,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4022 u106 106),Z7686,(R u79 Z328 79)⟩,⟨(R u90 Z1330 90),Z5190,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u44 (R u36 Z2259 36) 44),Z6099,(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,⟨(R u127 Z3056 127),Z6909,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z562,Z4466,Z562,Z562⟩,⟨(R u94 (R u90 Z1545 90) 94),(R Z5388 u86 86),(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6312,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3244 63),Z7049,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4886 u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1894,Z5738,Z1894,Z1894⟩,⟨Z2647,Z6619,Z2647,Z2647⟩,⟨Z3489,Z7199,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3543,Z7253,(R u65 Z19 65)⟩,⟨(R u79 Z785 79),Z4920,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1934,(R Z5803 u112 112),Z1934,Z1934⟩,⟨(R u49 Z2719 49),Z6703,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3765,Z7477,(R (R Z193 u84 84) u100 100)⟩,⟨Z1095,Z5054,Z1095,Z1095⟩,⟨Z2142,Z5991,Z2142,Z2142⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6820,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4116,Z7794,(R u104 (R u88 Z395 88) 104)⟩,⟨Z1393,(R Z5266 u84 84),Z1393,Z1393⟩,⟨Z2339,Z6164,Z2339,Z2339⟩,⟨Z3119,Z6945,Z3119,Z3119⟩⟩,⟨⟨(R Z617 u108 108),(R Z4668 u106 106),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5417 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2530 113),Z6456,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3268 63),Z7108,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3614,Z7289,(R u1 Z39 1)⟩,⟨(R Z885 u26 26),(R Z4949 u86 86),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u104 Z1964 104),(R Z5833 u112 112),(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨Z2768,Z6728,Z2768,Z2768⟩⟩,⟨⟨Z244,Z3829,Z7620,Z244⟩,⟨(R u88 Z1228 88),(R Z5120 u106 106),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u44 Z2191 44),Z6027,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u113 Z2947 113),Z6862,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z459,(R (R Z4226 u84 84) u106 106),Z459,Z459⟩,⟨(R u90 Z1424 90),(R (R Z5299 u84 84) u112 112),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2357,Z6220,Z2357,Z2357⟩,⟨(R u127 Z3166 127),Z6998,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z694 u30 30),(R Z4761 u106 106),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1765,(R Z5636 u106 106),Z1765,Z1765⟩,⟨(R u49 Z2549 49),Z6548,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3325,Z7144,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3661,Z7342,(R u65 Z71 65)⟩,⟨(R Z964 u84 84),Z5007,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 Z2010 104),(R Z5852 u106 106),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R Z2805 u86 86),Z6749,(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨Z288,Z3881,Z7658,Z288⟩,⟨(R u90 Z1317 90),(R Z5172 u106 106),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u44 (R u36 Z2247 36) 44),Z6068,(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨(R u90 Z3004 90),Z6893,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R Z507 u106 106),(R Z4302 u86 86),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u94 Z1483 94),(R Z5365 u86 86),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2373,Z6264,Z2373,Z2373⟩,⟨(R u94 Z3218 94),Z7033,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u15 Z728 15),Z4827,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u44 (R u36 Z1827 36) 44),(R Z5718 u106 106),(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R u49 Z2598 49),Z6590,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3418,Z7180,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3732,Z7411,(R u65 Z129 65)⟩,⟨Z1023,(R Z5037 u106 106),Z1023,Z1023⟩,⟨Z2102,Z5938,Z2102,Z2102⟩,⟨Z2859,Z6780,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z341 79),Z4042,Z7739,(R u79 Z341 79)⟩,⟨(R u90 Z1334 90),(R (R Z5199 u84 84) u86 86),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u44 Z2265 44),Z6108,(R u44 Z2265 44),(R u44 Z2265 44)⟩,⟨(R u127 Z3063 127),Z6915,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u44 Z581 44),Z4522,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5398 u86 86) u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6336,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3250 127),Z7053,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4894 u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1900,Z5742,Z1900,Z1900⟩,⟨Z2665,Z6627,Z2665,Z2665⟩,⟨Z3496,Z7219,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3561,Z7262,(R u65 Z24 65)⟩,⟨(R u79 Z790 79),(R Z4928 u84 84),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1944,(R Z5811 u112 112),Z1944,Z1944⟩,⟨(R u113 Z2733 113),Z6711,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3774,Z7488,(R u1 Z201 1)⟩,⟨(R Z1153 u24 24),(R Z5062 u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2146,Z5996,Z2146,Z2146⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6828,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨Z406,Z4138,Z7812,Z406⟩,⟨Z1401,(R Z5280 u84 84),Z1401,Z1401⟩,⟨Z2343,Z6176,Z2343,Z2343⟩,⟨(R Z3123 u108 108),Z6970,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4693 u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5492 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2535 113),Z6477,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3273 63),Z7114,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3618,Z7295,(R u1 Z43 1)⟩,⟨(R Z889 u26 26),Z4980,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1968,(R Z5840 u106 106),Z1968,Z1968⟩,⟨Z2776,Z6733,Z2776,Z2776⟩⟩,⟨⟨Z262,Z3842,Z7630,Z262⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5134 u112 112),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2230,Z6035,Z2230,Z2230⟩,⟨(R u113 Z2956 113),Z6878,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z481,(R Z4246 u84 84),Z481,Z481⟩,⟨(R u90 Z1432 90),(R (R Z5308 u84 84) u112 112),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨Z2361,Z6227,Z2361,Z2361⟩,⟨Z3194,Z7007,Z3194,Z3194⟩⟩,⟨⟨Z704,Z4767,Z704,Z704⟩,⟨Z1791,Z5658,Z1791,Z1791⟩,⟨(R u113 Z2569 113),Z6559,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3372,Z7159,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3668,Z7359,(R u1 Z92 1)⟩,⟨Z969,Z5011,Z969,Z969⟩,⟨(R u104 Z2066 104),Z5856,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u63 Z2815 63),Z6756,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z296 u86 86),Z3927,Z7665,(R Z296 u86 86)⟩,⟨(R u90 Z1322 90),(R Z5176 u106 106),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u44 (R u36 Z2251 36) 44),Z6080,(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨(R u63 Z3025 63),Z6899,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4354 u112 112),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u94 Z1529 94),(R Z5370 u86 86),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2394,Z6282,Z2394,Z2394⟩,⟨(R u94 Z3222 94),Z7037,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u15 Z735 15),Z4857,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u36 Z1834 36),Z5723,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u113 Z2623 113),Z6596,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3455,Z7187,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3742,Z7426,(R u36 Z150 36)⟩,⟨Z1046,(R Z5041 u106 106),Z1046,Z1046⟩,⟨Z2108,Z5960,Z2108,Z2108⟩,⟨(R Z2881 u24 24),Z6785,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z349,(R Z4060 u86 86),Z7747,Z349⟩,⟨Z1366,(R (R Z5205 u84 84) u86 86),Z1366,Z1366⟩,⟨Z2304,Z6132,Z2304,Z2304⟩,⟨(R u44 Z3085 44),Z6920,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨Z593,(R Z4593 u106 106),Z593,Z593⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5402 u86 86) u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2509 49),Z6348,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3254 127),Z7062,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4900 u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1912,(R Z5749 u112 112),Z1912,Z1912⟩,⟨Z2678,Z6663,Z2678,Z2678⟩,⟨Z3510,Z7226,Z3510,Z3510⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3525,Z7234,(R u1 Z5 1)⟩,⟨(R u15 Z762 15),Z4913,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1923,(R Z5792 u112 112),Z1923,Z1923⟩,⟨(R (R Z2697 u84 84) u100 100),Z6691,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩⟩,⟨⟨(R u36 Z161 36),Z3756,Z7433,(R u36 Z161 36)⟩,⟨(R Z1071 u86 86),Z5046,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2134 u106 106),Z5967,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2886,Z6808,Z2886,Z2886⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4096 u106 106),Z7763,(R (R Z379 u24 24) u40 40)⟩,⟨Z1381,(R (R Z5240 u84 84) u106 106),Z1381,Z1381⟩,⟨Z2326,Z6147,Z2326,Z2326⟩,⟨Z3101,Z6930,Z3101,Z3101⟩⟩,⟨⟨Z605,(R Z4651 u106 106),Z605,Z605⟩,⟨(R Z1629 u30 30),(R (R Z5408 u86 86) u112 112),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u49 Z2518 49),Z6436,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3260 127),Z7079,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3586,Z7270,(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4934 u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z1954 104),(R Z5818 u106 106),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u113 Z2745 113),Z6716,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3814,Z7589,(R u65 Z226 65)⟩,⟨(R u88 Z1161 88),(R Z5071 u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u44 Z2151 44),Z6015,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u49 Z2927 49),Z6846,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z437 65),Z4170,Z7838,(R u65 Z437 65)⟩,⟨Z1412,(R (R Z5288 u84 84) u112 112),Z1412,Z1412⟩,⟨Z2350,Z6198,Z2350,Z2350⟩,⟨(R u127 Z3151 127),Z6978,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4716 u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1737,(R Z5604 u112 112),Z1737,Z1737⟩,⟨(R u49 Z2542 49),Z6488,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3297 127),Z7129,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3637,Z7331,(R u65 Z64 65)⟩,⟨Z924,Z4989,Z924,Z924⟩,⟨Z1990,(R Z5845 u106 106),Z1990,Z1990⟩,⟨Z2793,Z6740,Z2793,Z2793⟩⟩,⟨⟨Z270,Z3866,Z7646,Z270⟩,⟨Z1248,Z5147,Z1248,Z1248⟩,⟨(R Z2238 u108 108),Z6052,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z2989 u26 26),Z6883,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z486,(R Z4282 u86 86),Z486,Z486⟩,⟨Z1447,(R (R Z5345 u86 86) u106 106),Z1447,Z1447⟩,⟨Z2366,Z6244,Z2366,Z2366⟩,⟨Z3209,Z7015,Z3209,Z3209⟩⟩,⟨⟨(R u94 Z711 94),(R (R Z4780 u84 84) u112 112),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R Z1814 u100 100),(R (R Z5689 u106 106) u112 112),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2574 113),Z6568,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3393,Z7169,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3697,Z7374,(R u65 Z115 65)⟩,⟨Z979,Z5027,Z979,Z979⟩,⟨(R (R u104 Z2080 104) u112 112),(R Z5864 u112 112),(R (R u104 Z2080 104) u112 112),(R (R u104 Z2080 104) u112 112)⟩,⟨(R u127 Z2841 127),Z6764,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4002,Z7683,(R u15 Z308 15)⟩,⟨(R u94 (R u90 Z1327 90) 94),Z5186,(R u94 (R u90 Z1327 90) 94),(R u94 (R u90 Z1327 90) 94)⟩,⟨(R u44 (R u36 Z2256 36) 44),Z6092,(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,⟨(R u127 Z3049 127),Z6905,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4454 u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u94 (R u90 Z1538 90) 94),(R Z5385 u86 86),(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,⟨(R Z2399 u106 106),Z6301,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u63 Z3235 63),Z7044,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4883 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1886,(R (R Z5734 u106 106) u112 112),Z1886,Z1886⟩,⟨(R u113 Z2635 113),Z6615,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3465,Z7194,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3536,Z7248,(R u1 Z15 1)⟩,⟨(R u15 Z766 15),(R Z4917 u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1931,(R Z5800 u106 106),Z1931,Z1931⟩,⟨(R u49 Z2701 49),Z6699,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3762,Z7452,(R (R Z190 u84 84) u100 100)⟩,⟨Z1082,(R Z5051 u112 112),Z1082,Z1082⟩,⟨(R u44 Z2139 44),Z5983,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u104 Z2897 104),Z6816,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4106 u112 112),Z7767,(R u88 Z391 88)⟩,⟨Z1389,(R (R Z5261 u84 84) u106 106),Z1389,Z1389⟩,⟨Z2330,Z6159,Z2330,Z2330⟩,⟨Z3112,Z6937,Z3112,Z3112⟩⟩,⟨⟨(R Z614 u108 108),(R (R Z4660 u106 106) u112 112),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u94 (R u88 Z1646 88) 94),(R (R Z5413 u86 86) u112 112),(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R u113 Z2527 113),Z6448,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3265 63),Z7099,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3595,Z7282,(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4945 u86 86) u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z1961 104),(R Z5824 u112 112),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2762,Z6722,Z2762,Z2762⟩⟩,⟨⟨(R u65 Z237 65),Z3826,Z7604,(R u65 Z237 65)⟩,⟨(R u88 Z1216 88),(R (R Z5084 u86 86) u112 112),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2155,Z6020,Z2155,Z2155⟩,⟨(R u113 Z2940 113),Z6854,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4210 u84 84),Z7851,(R u65 Z449 65)⟩,⟨(R Z1420 u26 26),(R (R Z5295 u84 84) u106 106),(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨Z2354,Z6204,Z2354,Z2354⟩,⟨(R u127 Z3162 127),Z6992,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z676,Z4745,Z676,Z676⟩,⟨(R Z1761 u100 100),Z5623,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u49 Z2546 49),Z6539,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3320,Z7135,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3644,Z7339,(R u65 Z68 65)⟩,⟨Z960,Z5003,Z960,Z960⟩,⟨(R u104 Z2006 104),(R (R Z5849 u106 106) u112 112),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R Z2802 u86 86),Z6746,(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨Z277,Z3875,Z7651,Z277⟩,⟨(R u90 Z1264 90),Z5164,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u44 (R u36 Z2244 36) 44),Z6063,(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨(R u90 Z2995 90),Z6888,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u90 Z497 90),(R Z4290 u86 86),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u94 Z1479 94),(R (R Z5356 u86 86) u106 106),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2370,Z6259,Z2370,Z2370⟩,⟨(R u94 Z3213 94),Z7026,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u94 Z716 94),(R Z4793 u86 86),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u36 Z1821 36),(R Z5698 u112 112),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2593,Z6580,Z2593,Z2593⟩,⟨Z3412,Z7173,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3704,Z7393,(R u65 Z126 65)⟩,⟨Z986,(R Z5032 u112 112),Z986,Z986⟩,⟨Z2084,(R Z5870 u112 112),Z2084,Z2084⟩,⟨(R u127 Z2850 127),Z6776,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z334 79),Z4026,Z7687,(R u79 Z334 79)⟩,⟨(R u94 (R u90 Z1331 90) 94),Z5192,(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨(R u44 (R u36 Z2260 36) 44),Z6100,(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,⟨(R u127 Z3057 127),Z6911,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z565,Z4470,Z565,Z565⟩,⟨(R u94 (R Z1550 u86 86) 94),(R Z5391 u86 86),(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6316,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3247 63),Z7050,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4887 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1896,(R Z5739 u112 112),Z1896,Z1896⟩,⟨Z2656,Z6620,Z2656,Z2656⟩,⟨Z3491,Z7201,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3553,Z7254,(R u65 Z20 65)⟩,⟨(R u79 Z786 79),(R (R Z4921 u84 84) u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1941,Z5805,Z1941,Z1941⟩,⟨(R u113 Z2727 113),Z6704,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z194,Z3769,Z7484,Z194⟩,⟨(R (R Z1097 u24 24) u30 30),Z5055,(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨Z2143,Z5992,Z2143,Z2143⟩,⟨(R u104 Z2902 104),Z6825,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u88 Z396 88),Z4118,Z7795,(R u88 Z396 88)⟩,⟨Z1394,(R Z5267 u84 84),Z1394,Z1394⟩,⟨Z2340,Z6166,Z2340,Z2340⟩,⟨(R Z3120 u108 108),Z6959,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4678 u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5475,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2531 113),Z6459,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3270 63),Z7109,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3615,Z7290,(R u1 Z40 1)⟩,⟨(R Z886 u26 26),(R Z4950 u86 86),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R u104 Z1965 104),(R Z5834 u112 112),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z2769,Z6729,Z2769,Z2769⟩⟩,⟨⟨Z247,Z3830,Z7622,Z247⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z5123 u112 112),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R u44 Z2193 44),Z6028,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u113 Z2952 113),Z6871,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z460,(R Z4230 u84 84),Z460,Z460⟩,⟨Z1426,(R Z5301 u84 84),Z1426,Z1426⟩,⟨Z2358,Z6222,Z2358,Z2358⟩,⟨Z3177,Z6999,Z3177,Z3177⟩⟩,⟨⟨(R Z695 u30 30),Z4763,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u36 Z1770 36),(R Z5639 u112 112),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u49 Z2550 49),Z6555,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3326,Z7149,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z87,Z3663,Z7353,Z87⟩,⟨(R Z965 u84 84),(R Z5008 u112 112),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2029,(R Z5853 u112 112),Z2029,Z2029⟩,⟨Z2806,Z6752,Z2806,Z2806⟩⟩,⟨⟨Z291,Z3882,Z7659,Z291⟩,⟨(R u94 (R u90 Z1319 90) 94),(R Z5173 u106 106),(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨(R u44 Z2248 44),Z6071,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u90 Z3006 90),Z6895,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4306 u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1490,(R (R Z5366 u86 86) u106 106),Z1490,Z1490⟩,⟨Z2382,Z6272,Z2382,Z2382⟩,⟨(R u94 Z3219 94),Z7034,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u15 Z730 15),Z4836,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u36 Z1828 36),Z5719,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u49 Z2610 49),Z6591,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3420,Z7184,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3737,Z7420,(R u65 Z130 65)⟩,⟨Z1025,(R (R Z5038 u106 106) u112 112),Z1025,Z1025⟩,⟨Z2104,Z5942,Z2104,Z2104⟩,⟨Z2860,Z6781,Z2860,Z2860⟩⟩,⟨⟨(R u79 Z343 79),Z4046,Z7744,(R u79 Z343 79)⟩,⟨(R u90 Z1338 90),(R (R (R Z5201 u84 84) u86 86) u106 106),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2295,Z6112,Z2295,Z2295⟩,⟨Z3068,Z6916,Z3068,Z3068⟩⟩,⟨⟨(R u44 Z583 44),Z4534,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5399 u86 86) u106 106) u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6338,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3251 127),Z7056,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4897,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1905,(R Z5743 u112 112),Z1905,Z1905⟩,⟨(R u36 Z2666 36),Z6628,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3498,Z7223,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3575,Z7263,(R u65 Z25 65)⟩,⟨(R Z810 u112 112),(R Z4929 u84 84),(R Z810 u112 112),(R Z810 u112 112)⟩,⟨(R Z1948 u40 40),(R Z5812 u112 112),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u113 Z2738 113),Z6712,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3794,Z7568,(R u1 Z206 1)⟩,⟨(R Z1154 u24 24),(R Z5064 u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u44 Z2147 44),Z5999,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z2912,Z6839,Z2912,Z2912⟩⟩,⟨⟨(R u1 Z414 1),Z4142,Z7813,(R u1 Z414 1)⟩,⟨Z1402,(R (R Z5281 u84 84) u112 112),Z1402,Z1402⟩,⟨Z2345,Z6184,Z2345,Z2345⟩,⟨Z3124,Z6972,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z646 79),(R Z4694 u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5495 u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2536 113),Z6480,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3274 63),Z7115,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3619,Z7304,(R u1 Z44 1)⟩,⟨(R u90 Z910 90),Z4982,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1969,(R Z5841 u106 106),Z1969,Z1969⟩,⟨Z2778,Z6735,Z2778,Z2778⟩⟩,⟨⟨Z263,Z3847,Z7631,Z263⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5141 u106 106),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2231,Z6039,Z2231,Z2231⟩,⟨(R u113 Z2958 113),Z6879,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z482 u26 26),(R Z4262 u86 86),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u90 Z1433 90),(R (R Z5309 u84 84) u112 112),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2362,Z6228,Z2362,Z2362⟩,⟨(R Z3199 u30 30),Z7008,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u94 Z705 94),(R (R Z4768 u84 84) u86 86),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z1808,(R Z5659 u112 112),Z1808,Z1808⟩,⟨(R u113 Z2570 113),Z6560,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3375,Z7161,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3670,Z7360,(R u1 Z100 1)⟩,⟨Z972,(R Z5022 u106 106),Z972,Z972⟩,⟨(R u104 Z2072 104),(R Z5857 u112 112),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u63 Z2826 63),Z6760,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z297 u86 86),Z3978,Z7666,(R Z297 u86 86)⟩,⟨(R u90 Z1323 90),(R Z5177 u106 106),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u44 Z2252 44),Z6087,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u63 Z3031 63),Z6900,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z544 79),Z4422,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u94 Z1530 94),(R Z5371 u86 86),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R (R Z2395 u106 106) u112 112),Z6287,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R u94 Z3223 94),Z7038,(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u15 Z738 15),(R Z4869 u106 106),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u44 (R u36 Z1838 36) 44),Z5724,(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨(R u113 Z2624 113),Z6599,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3456,Z7189,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3745,Z7428,(R u36 Z157 36)⟩,⟨Z1048,Z5042,Z1048,Z1048⟩,⟨Z2109,Z5962,Z2109,Z2109⟩,⟨(R (R Z2882 u24 24) u40 40),Z6789,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z353,Z4074,Z7755,Z353⟩,⟨Z1369,(R (R Z5206 u84 84) u86 86),Z1369,Z1369⟩,⟨Z2312,Z6135,Z2312,Z2312⟩,⟨Z3086,Z6922,Z3086,Z3086⟩⟩,⟨⟨Z594,(R Z4605 u112 112),Z594,Z594⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5403 u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2510 49),Z6411,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3255 127),Z7065,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z758,Z4901,Z758,Z758⟩,⟨Z1918,Z5751,Z1918,Z1918⟩,⟨Z2684,Z6664,Z2684,Z2684⟩,⟨Z3517,Z7228,Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3528,Z7235,(R u1 Z8 1)⟩,⟨(R u15 Z763 15),(R Z4914 u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1924,(R Z5796 u106 106),Z1924,Z1924⟩,⟨(R (R Z2698 u84 84) u100 100),Z6692,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩⟩,⟨⟨Z172,Z3758,Z7444,Z172⟩,⟨(R Z1072 u86 86),(R Z5047 u112 112),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2135,Z5968,Z2135,Z2135⟩,⟨(R u104 Z2888 104),Z6810,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u88 Z382 88),Z4098,Z7764,(R u88 Z382 88)⟩,⟨Z1382,(R Z5245 u84 84),Z1382,Z1382⟩,⟨Z2327,Z6148,Z2327,Z2327⟩,⟨Z3106,Z6931,Z3106,Z3106⟩⟩,⟨⟨Z608,(R Z4652 u106 106),Z608,Z608⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z5410 u86 86),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u49 Z2524 49),Z6440,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3261 127),Z7080,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3589,Z7271,(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4935 u84 84),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1955,(R (R Z5819 u106 106) u112 112),Z1955,Z1955⟩,⟨Z2750,Z6718,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z227 65),Z3816,Z7594,(R u65 Z227 65)⟩,⟨(R u88 Z1162 88),(R Z5072 u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u44 Z2152 44),Z6016,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u49 Z2929 49),Z6847,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4174 u112 112),Z7839,(R u65 Z441 65)⟩,⟨Z1413,(R (R Z5292 u84 84) u106 106),Z1413,Z1413⟩,⟨Z2351,Z6199,Z2351,Z2351⟩,⟨(R u127 Z3152 127),Z6979,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4718 u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1757,Z5606,Z1757,Z1757⟩,⟨(R u49 Z2543 49),Z6534,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R Z3316 u112 112),Z7131,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3639,Z7333,(R u65 Z65 65)⟩,⟨Z937,Z4991,Z937,Z937⟩,⟨(R Z2001 u40 40),(R Z5846 u106 106),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2796,Z6742,Z2796,Z2796⟩⟩,⟨⟨Z272,Z3868,Z7648,Z272⟩,⟨(R Z1259 u26 26),(R Z5158 u106 106),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2240 u108 108),Z6053,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z2990 u26 26),Z6884,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u90 Z488 90),(R (R Z4285 u86 86) u106 106),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R Z1470 u30 30),(R Z5346 u86 86),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2367,Z6248,Z2367,Z2367⟩,⟨(R u94 Z3210 94),Z7023,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u94 Z713 94),(R Z4782 u84 84),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R Z1815 u100 100),(R Z5690 u106 106),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2575 113),Z6571,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3395,Z7170,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3699,Z7385,(R u65 Z116 65)⟩,⟨Z980,Z5028,Z980,Z980⟩,⟨(R (R u104 (R Z2081 u100 100) 104) u112 112),(R Z5865 u112 112),(R (R u104 (R Z2081 u100 100) 104) u112 112),(R (R u104 (R Z2081 u100 100) 104) u112 112)⟩,⟨(R u127 Z2846 127),Z6767,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4006,Z7684,(R u15 Z309 15)⟩,⟨(R u90 Z1328 90),(R Z5188 u112 112),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u44 (R u36 Z2257 36) 44),Z6095,(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,⟨(R u127 Z3050 127),Z6907,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4458,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u94 (R u90 Z1539 90) 94),(R (R Z5386 u86 86) u112 112),(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,⟨(R (R Z2400 u106 106) u112 112),Z6304,(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨(R u63 Z3238 63),Z7045,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4884 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1892,(R Z5735 u106 106),Z1892,Z1892⟩,⟨(R u113 Z2636 113),Z6616,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3467,Z7196,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3538,Z7249,(R u1 Z16 1)⟩,⟨(R u15 Z767 15),Z4918,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1932,(R Z5801 u106 106),Z1932,Z1932⟩,⟨(R u49 Z2706 49),Z6700,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3763,Z7458,(R (R Z191 u84 84) u100 100)⟩,⟨Z1083,(R Z5052 u112 112),Z1083,Z1083⟩,⟨(R u44 Z2140 44),Z5984,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u88 Z2898 88),Z6817,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u104 Z392 104),(R Z4108 u112 112),Z7768,(R u104 Z392 104)⟩,⟨Z1390,(R (R Z5264 u84 84) u112 112),Z1390,Z1390⟩,⟨Z2331,Z6160,Z2331,Z2331⟩,⟨Z3115,Z6942,Z3115,Z3115⟩⟩,⟨⟨(R Z615 u108 108),(R Z4662 u106 106),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u94 (R u88 Z1647 88) 94),(R (R Z5414 u86 86) u112 112),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u113 Z2528 113),Z6453,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3266 63),Z7104,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3596,Z7287,(R u1 Z37 1)⟩,⟨Z864,(R Z4946 u86 86),Z864,Z864⟩,⟨(R u104 Z1962 104),(R Z5828 u112 112),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2764,Z6723,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z238 65),Z3827,Z7609,(R u65 Z238 65)⟩,⟨(R u88 Z1217 88),(R Z5087 u86 86),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2156,Z6023,Z2156,Z2156⟩,⟨(R u113 Z2943 113),Z6860,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4218 u84 84),Z7852,(R u65 Z450 65)⟩,⟨(R u90 Z1421 90),(R (R Z5296 u84 84) u106 106),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2355,Z6212,Z2355,Z2355⟩,⟨(R u127 Z3164 127),Z6993,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z682,(R Z4747 u112 112),Z682,Z682⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5628 u112 112),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u49 Z2547 49),Z6540,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3321,Z7136,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3649,Z7340,(R u65 Z69 65)⟩,⟨Z961,(R Z5005 u106 106),Z961,Z961⟩,⟨(R u104 Z2007 104),(R Z5850 u106 106),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R Z2803 u86 86),Z6747,(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨Z282,Z3877,Z7656,Z282⟩,⟨Z1287,(R Z5165 u106 106),Z1287,Z1287⟩,⟨(R u44 Z2245 44),Z6064,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u90 Z2998 90),Z6889,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u90 Z499 90),(R Z4294 u86 86),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u94 Z1481 94),(R (R Z5359 u86 86) u112 112),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2371,Z6260,Z2371,Z2371⟩,⟨Z3214,Z7031,Z3214,Z3214⟩⟩,⟨⟨(R u94 Z717 94),(R (R Z4795 u86 86) u112 112),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u36 Z1822 36),(R Z5702 u112 112),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2594,Z6587,Z2594,Z2594⟩,⟨Z3415,Z7176,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3706,Z7395,(R u65 Z127 65)⟩,⟨Z990,Z5035,Z990,Z990⟩,⟨Z2095,(R Z5871 u112 112),Z2095,Z2095⟩,⟨(R u127 Z2852 127),Z6777,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4030,Z7733,(R u79 Z335 79)⟩,⟨(R u94 (R u90 Z1332 90) 94),(R (R Z5195 u84 84) u86 86),(R u94 (R u90 Z1332 90) 94),(R u94 (R u90 Z1332 90) 94)⟩,⟨(R u44 Z2261 44),Z6103,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u127 Z3061 127),Z6913,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z579,(R Z4498 u112 112),Z579,Z579⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5393 u86 86) u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6319,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3248 127),Z7051,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4888 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1897,Z5740,Z1897,Z1897⟩,⟨(R u36 Z2657 36),Z6623,(R u36 Z2657 36),(R u36 Z2657 36)⟩,⟨Z3493,Z7215,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3559,Z7255,(R u65 Z21 65)⟩,⟨(R u79 Z787 79),(R Z4924 u84 84),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1942,(R Z5807 u112 112),Z1942,Z1942⟩,⟨(R u113 Z2731 113),Z6707,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3771,Z7486,(R u1 Z195 1)⟩,⟨(R (R Z1098 u24 24) u30 30),Z5056,(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨Z2144,Z5994,Z2144,Z2144⟩,⟨(R u88 Z2903 88),Z6826,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z4122 u84 84),Z7796,(R u104 (R u88 Z398 88) 104)⟩,⟨Z1399,(R (R Z5278 u84 84) u106 106),Z1399,Z1399⟩,⟨Z2341,Z6168,Z2341,Z2341⟩,⟨(R Z3121 u108 108),Z6961,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4680 u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5489 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2533 113),Z6460,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3271 63),Z7110,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3616,Z7291,(R u1 Z41 1)⟩,⟨Z887,(R Z4951 u86 86),Z887,Z887⟩,⟨(R u104 Z1966 104),(R Z5838 u106 106),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2773,Z6730,Z2773,Z2773⟩⟩,⟨⟨Z256,Z3831,Z7627,Z256⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),Z5125,(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨(R u44 Z2198 44),Z6031,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u113 Z2953 113),Z6872,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z472,(R (R Z4238 u84 84) u112 112),Z472,Z472⟩,⟨Z1427,(R (R Z5303 u84 84) u112 112),Z1427,Z1427⟩,⟨Z2359,Z6223,Z2359,Z2359⟩,⟨Z3182,Z7000,Z3182,Z3182⟩⟩,⟨⟨Z702,(R Z4764 u112 112),Z702,Z702⟩,⟨(R u36 Z1774 36),(R Z5648 u112 112),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u49 Z2551 49),Z6556,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3327,Z7150,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z88,Z3665,Z7354,Z88⟩,⟨(R Z966 u84 84),Z5009,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 Z2059 104),Z5854,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u63 Z2811 63),Z6754,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R Z294 u86 86),Z3886,Z7663,(R Z294 u86 86)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R (R Z5174 u106 106) u112 112),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R u44 Z2249 44),Z6072,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R Z3012 u106 106),Z6897,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4310 u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1499,(R Z5367 u86 86),Z1499,Z1499⟩,⟨Z2383,Z6279,Z2383,Z2383⟩,⟨Z3220,Z7035,Z3220,Z3220⟩⟩,⟨⟨(R u15 Z732 15),Z4850,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u44 (R u36 Z1832 36) 44),(R Z5721 u112 112),(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨(R u113 Z2621 113),Z6592,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3434,Z7185,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z139,Z3739,Z7422,Z139⟩,⟨Z1027,(R Z5039 u106 106),Z1027,Z1027⟩,⟨Z2105,Z5955,Z2105,Z2105⟩,⟨Z2870,Z6783,Z2870,Z2870⟩⟩,⟨⟨(R u79 Z344 79),Z4050,Z7745,(R u79 Z344 79)⟩,⟨Z1341,(R (R Z5202 u84 84) u86 86),Z1341,Z1341⟩,⟨Z2300,Z6124,Z2300,Z2300⟩,⟨Z3071,Z6917,Z3071,Z3071⟩⟩,⟨⟨(R u44 Z585 44),(R Z4538 u112 112),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5400 u86 86) u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6340,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3252 127),Z7058,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4898 u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1906,(R Z5747 u112 112),Z1906,Z1906⟩,⟨(R u36 Z2667 36),Z6659,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3500,Z7224,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3578,Z7264,(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4930 u84 84) u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 Z1951 104),(R Z5813 u112 112),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u113 Z2739 113),Z6713,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3797,Z7576,(R u1 Z213 1)⟩,⟨(R u88 Z1156 88),(R (R Z5066 u84 84) u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u44 Z2148 44),Z6000,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u49 Z2914 49),Z6840,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u1 Z415 1),Z4146,Z7815,(R u1 Z415 1)⟩,⟨Z1403,(R Z5282 u84 84),Z1403,Z1403⟩,⟨Z2347,Z6186,Z2347,Z2347⟩,⟨(R u63 Z3127 63),Z6973,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4706,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5594 u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2538 113),Z6482,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3291 127),Z7116,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3620,Z7305,(R u1 Z45 1)⟩,⟨(R (R Z913 u84 84) u86 86),(R Z4984 u106 106),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1970,(R Z5842 u106 106),Z1970,Z1970⟩,⟨Z2781,Z6736,Z2781,Z2781⟩⟩,⟨⟨Z267,Z3848,Z7632,Z267⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R Z5144 u112 112),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2235,Z6040,Z2235,Z2235⟩,⟨Z2965,Z6880,Z2965,Z2965⟩⟩,⟨⟨(R Z483 u26 26),(R Z4266 u86 86),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u90 Z1436 90),(R (R Z5320 u86 86) u106 106),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2363,Z6231,Z2363,Z2363⟩,⟨(R Z3200 u30 30),Z7012,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u94 Z707 94),(R Z4771 u84 84),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1809,(R Z5676 u112 112),Z1809,Z1809⟩,⟨(R u113 Z2571 113),Z6563,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3378,Z7162,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3675,Z7361,(R u1 Z101 1)⟩,⟨Z973,Z5023,Z973,Z973⟩,⟨(R (R u104 (R Z2077 u100 100) 104) u112 112),(R Z5858 u112 112),(R (R u104 (R Z2077 u100 100) 104) u112 112),(R (R u104 (R Z2077 u100 100) 104) u112 112)⟩,⟨(R u127 Z2834 127),Z6761,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z298 u86 86),(R Z3982 u84 84),Z7674,(R Z298 u86 86)⟩,⟨(R u90 Z1324 90),Z5178,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u44 (R u36 Z2253 36) 44),Z6088,(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,⟨(R u63 Z3036 63),Z6901,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z545 79),Z4426,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u94 (R u90 Z1532 90) 94),(R Z5382 u86 86),(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,⟨(R (R Z2396 u106 106) u112 112),Z6288,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨Z3224,Z7040,Z3224,Z3224⟩⟩,⟨⟨(R u15 Z739 15),(R Z4872 u112 112),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1871,(R Z5728 u112 112),Z1871,Z1871⟩,⟨(R u113 Z2632 113),Z6600,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3460,Z7190,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z158,Z3746,Z7430,Z158⟩,⟨Z1063,(R Z5043 u112 112),Z1063,Z1063⟩,⟨(R Z2130 u106 106),Z5963,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6790,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4078,Z7756,(R (R Z376 u24 24) u40 40)⟩,⟨Z1375,(R (R Z5215 u84 84) u106 106),Z1375,Z1375⟩,⟨Z2313,Z6136,Z2313,Z2313⟩,⟨(R u44 Z3087 44),Z6923,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨Z599,(R Z4622 u106 106),Z599,Z599⟩,⟨Z1606,(R (R Z5404 u86 86) u112 112),Z1606,Z1606⟩,⟨(R u49 Z2511 49),Z6412,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3257 127),Z7066,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z759 15),Z4903,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1919,(R Z5789 u106 106),Z1919,Z1919⟩,⟨(R Z2694 u100 100),Z6668,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3519,Z7229,Z3519,Z3519⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3531,Z7236,(R u1 Z9 1)⟩,⟨(R u15 Z764 15),Z4915,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1929,(R Z5797 u106 106),Z1929,Z1929⟩,⟨(R (R Z2699 u84 84) u100 100),Z6695,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩⟩,⟨⟨(R Z188 u84 84),Z3759,Z7450,(R Z188 u84 84)⟩,⟨(R Z1074 u86 86),Z5049,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u44 Z2137 44),Z5972,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u88 Z2892 88),Z6812,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4100,Z7765,(R u104 (R u88 Z389 88) 104)⟩,⟨Z1387,(R (R Z5254 u84 84) u112 112),Z1387,Z1387⟩,⟨Z2328,Z6155,Z2328,Z2328⟩,⟨Z3108,Z6934,Z3108,Z3108⟩⟩,⟨⟨Z612,(R Z4654 u106 106),Z612,Z612⟩,⟨(R u94 (R u88 Z1643 88) 94),(R Z5411 u86 86),(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R u113 Z2525 113),Z6444,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3263 127),Z7081,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3591,Z7279,(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4941 u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1958,(R Z5820 u106 106),Z1958,Z1958⟩,⟨Z2753,Z6719,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z232 65),Z3817,Z7595,(R u65 Z232 65)⟩,⟨Z1167,(R (R Z5081 u86 86) u106 106),Z1167,Z1167⟩,⟨Z2153,Z6018,Z2153,Z2153⟩,⟨(R u49 Z2930 49),Z6852,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z446 65),Z4186,Z7842,(R u65 Z446 65)⟩,⟨Z1414,(R (R Z5293 u84 84) u106 106),Z1414,Z1414⟩,⟨Z2352,Z6200,Z2352,Z2352⟩,⟨(R u127 Z3153 127),Z6980,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z669,(R Z4735 u86 86),Z669,Z669⟩,⟨(R (R Z1759 u100 100) u106 106),Z5607,(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u49 Z2544 49),Z6535,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3317,Z7133,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3641,Z7335,(R u65 Z66 65)⟩,⟨Z940,(R Z4995 u106 106),Z940,Z940⟩,⟨(R Z2002 u40 40),(R (R Z5847 u106 106) u112 112),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2800,Z6744,Z2800,Z2800⟩⟩,⟨⟨Z273,Z3873,Z7649,Z273⟩,⟨(R Z1260 u26 26),Z5160,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2241,Z6055,Z2241,Z2241⟩,⟨(R Z2991 u26 26),Z6885,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u90 Z491 90),(R (R Z4286 u86 86) u106 106),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R Z1471 u30 30),(R (R Z5348 u86 86) u112 112),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2368,Z6255,Z2368,Z2368⟩,⟨Z3211,Z7024,Z3211,Z3211⟩⟩,⟨⟨(R u94 Z714 94),(R Z4783 u84 84),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z1817,(R Z5691 u106 106),Z1817,Z1817⟩,⟨(R u113 Z2576 113),Z6572,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3397,Z7171,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3701,Z7387,(R u65 Z117 65)⟩,⟨Z984,(R Z5029 u106 106),Z984,Z984⟩,⟨(R (R u104 (R Z2082 u100 100) 104) u112 112),Z5868,(R (R u104 (R Z2082 u100 100) 104) u112 112),(R (R u104 (R Z2082 u100 100) 104) u112 112)⟩,⟨(R u127 Z2847 127),Z6769,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4018,Z7685,(R u15 Z320 15)⟩,⟨(R u90 Z1329 90),(R Z5189 u112 112),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨(R u44 Z2258 44),Z6096,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u127 Z3051 127),Z6908,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4462,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u94 Z1542 94),(R Z5387 u86 86),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2401,Z6311,Z2401,Z2401⟩,⟨(R u63 Z3239 63),Z7047,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4885 u106 106) u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1893,(R Z5736 u106 106),Z1893,Z1893⟩,⟨Z2645,Z6618,Z2645,Z2645⟩,⟨Z3488,Z7198,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3542,Z7251,(R u1 Z18 1)⟩,⟨(R u15 Z768 15),Z4919,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1933,Z5802,Z1933,Z1933⟩,⟨(R u49 Z2707 49),Z6702,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3764,Z7459,(R (R Z192 u84 84) u100 100)⟩,⟨Z1086,(R Z5053 u112 112),Z1086,Z1086⟩,⟨Z2141,Z5990,Z2141,Z2141⟩,⟨(R u104 Z2899 104),Z6819,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u88 Z393 88),Z4114,Z7791,(R u88 Z393 88)⟩,⟨Z1392,(R Z5265 u84 84),Z1392,Z1392⟩,⟨Z2338,Z6163,Z2338,Z2338⟩,⟨(R Z3118 u108 108),Z6943,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R Z616 u108 108),(R Z4665 u106 106),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5415 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2529 113),Z6455,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3267 63),Z7106,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3613,Z7288,(R u1 Z38 1)⟩,⟨Z877,(R (R Z4948 u86 86) u112 112),Z877,Z877⟩,⟨(R u104 Z1963 104),(R Z5832 u112 112),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2767,Z6727,Z2767,Z2767⟩⟩,⟨⟨(R u65 Z239 65),Z3828,Z7611,(R u65 Z239 65)⟩,⟨(R u88 Z1218 88),Z5116,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2189,Z6024,Z2189,Z2189⟩,⟨(R u113 Z2946 113),Z6861,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4222 u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u90 Z1423 90),(R (R Z5297 u84 84) u106 106),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2356,Z6219,Z2356,Z2356⟩,⟨(R u127 Z3165 127),Z6997,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z689,(R Z4751 u84 84),Z689,Z689⟩,⟨(R Z1763 u106 106),(R (R Z5634 u106 106) u112 112),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2548 49),Z6547,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3324,Z7142,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3651,Z7341,(R u65 Z70 65)⟩,⟨Z962,Z5006,Z962,Z962⟩,⟨(R u104 Z2009 104),(R Z5851 u106 106),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R Z2804 u86 86),Z6748,(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨Z284,Z3880,Z7657,Z284⟩,⟨(R u94 (R u90 Z1315 90) 94),(R Z5168 u112 112),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨(R u44 Z2246 44),Z6067,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3002,Z6891,Z3002,Z3002⟩⟩,⟨⟨(R u90 Z502 90),(R (R Z4298 u86 86) u112 112),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u94 Z1482 94),(R Z5364 u86 86),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨Z2372,Z6263,Z2372,Z2372⟩,⟨Z3217,Z7032,Z3217,Z3217⟩⟩,⟨⟨Z719,(R Z4797 u86 86),Z719,Z719⟩,⟨(R u44 (R u36 Z1826 36) 44),(R Z5704 u112 112),(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨(R u49 Z2597 49),Z6588,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3417,Z7178,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3729,Z7396,(R u65 Z128 65)⟩,⟨(R Z996 u24 24),(R Z5036 u106 106),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨Z2096,Z5886,Z2096,Z2096⟩,⟨Z2855,Z6778,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z340 79),(R Z4034 u112 112),Z7738,(R u79 Z340 79)⟩,⟨(R u94 (R u90 Z1333 90) 94),(R (R Z5197 u84 84) u86 86),(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨(R u44 (R u36 Z2262 36) 44),Z6104,(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,⟨(R u127 Z3062 127),Z6914,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u44 Z580 44),Z4510,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5397 u86 86) u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6328,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3249 127),Z7052,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4890 u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1899,Z5741,Z1899,Z1899⟩,⟨(R u36 Z2664 36),Z6624,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3495,Z7217,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3560,Z7256,(R u65 Z22 65)⟩,⟨(R u79 Z789 79),(R Z4926 u84 84),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1943,Z5810,Z1943,Z1943⟩,⟨(R u113 Z2732 113),Z6708,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3773,Z7487,(R u1 Z200 1)⟩,⟨Z1129,(R Z5060 u84 84),Z1129,Z1129⟩,⟨Z2145,Z5995,Z2145,Z2145⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6827,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z4126 u86 86),Z7806,(R u104 (R u88 Z399 88) 104)⟩,⟨Z1400,(R Z5279 u84 84),Z1400,Z1400⟩,⟨Z2342,Z6172,Z2342,Z2342⟩,⟨(R Z3122 u108 108),Z6968,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u15 Z634 15),Z4686,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5490 u106 106) u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2534 113),Z6464,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3272 63),Z7112,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3617,Z7292,(R u1 Z42 1)⟩,⟨(R Z888 u26 26),(R Z4959 u106 106),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1967,(R (R Z5839 u106 106) u112 112),Z1967,Z1967⟩,⟨Z2774,Z6731,Z2774,Z2774⟩⟩,⟨⟨Z261,Z3832,Z7629,Z261⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5131 u106 106),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2229,Z6032,Z2229,Z2229⟩,⟨(R u113 Z2955 113),Z6873,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z480 u26 26),(R Z4242 u84 84),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1430,(R (R Z5307 u84 84) u112 112),Z1430,Z1430⟩,⟨Z2360,Z6224,Z2360,Z2360⟩,⟨Z3188,Z7006,Z3188,Z3188⟩⟩,⟨⟨(R u94 Z703 94),Z4766,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1783,(R Z5649 u112 112),Z1783,Z1783⟩,⟨(R u113 Z2568 113),Z6558,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3328,Z7151,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3666,Z7356,(R u1 Z91 1)⟩,⟨(R Z967 u84 84),Z5010,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 Z2060 104),Z5855,(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨(R u63 Z2814 63),Z6755,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z295,Z3923,Z7664,Z295⟩,⟨(R u94 (R u90 Z1321 90) 94),(R Z5175 u106 106),(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨(R u44 (R u36 Z2250 36) 44),Z6079,(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,⟨(R u63 Z3024 63),Z6898,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4342 u106 106),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u94 (R u90 Z1527 90) 94),(R (R Z5369 u86 86) u112 112),(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,⟨Z2384,Z6280,Z2384,Z2384⟩,⟨(R u94 Z3221 94),Z7036,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4852 u106 106),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u44 (R u36 Z1833 36) 44),Z5722,(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨(R u113 Z2622 113),Z6595,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3452,Z7186,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z141,Z3741,Z7424,Z141⟩,⟨Z1044,(R Z5040 u106 106),Z1044,Z1044⟩,⟨Z2107,Z5959,Z2107,Z2107⟩,⟨(R Z2880 u40 40),Z6784,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4058 u86 86),Z7746,(R u79 Z346 79)⟩,⟨Z1343,(R (R (R Z5204 u84 84) u86 86) u112 112),Z1343,Z1343⟩,⟨Z2303,Z6131,Z2303,Z2303⟩,⟨Z3084,Z6919,Z3084,Z3084⟩⟩,⟨⟨Z586,Z4550,Z586,Z586⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5401 u86 86) u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2478 u40 40),Z6344,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3253 127),Z7060,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4899 u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1911,(R Z5748 u112 112),Z1911,Z1911⟩,⟨Z2669,Z6660,Z2669,Z2669⟩,⟨Z3506,Z7225,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3582,Z7268,(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4931 u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 Z1952 104),Z5814,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u113 Z2743 113),Z6714,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3810,Z7577,(R u65 Z221 65)⟩,⟨(R u88 Z1158 88),(R Z5068 u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u44 Z2149 44),Z6007,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u49 Z2920 49),Z6842,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z426 1),Z4158,Z7816,(R u1 Z426 1)⟩,⟨Z1404,(R Z5283 u84 84),Z1404,Z1404⟩,⟨Z2348,Z6195,Z2348,Z2348⟩,⟨(R u63 Z3128 63),Z6974,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4710 u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1712,Z5599,Z1712,Z1712⟩,⟨(R u113 Z2540 113),Z6484,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3292 127),Z7117,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3632,Z7306,(R u65 Z62 65)⟩,⟨Z917,Z4985,Z917,Z917⟩,⟨Z1975,(R (R Z5843 u106 106) u112 112),Z1975,Z1975⟩,⟨Z2787,Z6738,Z2787,Z2787⟩⟩,⟨⟨Z268,Z3854,Z7643,Z268⟩,⟨Z1235,Z5145,Z1235,Z1235⟩,⟨(R Z2236 u108 108),Z6043,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2986,Z6881,Z2986,Z2986⟩⟩,⟨⟨(R Z484 u26 26),(R Z4270 u86 86),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1439,(R Z5321 u86 86),Z1439,Z1439⟩,⟨Z2364,Z6232,Z2364,Z2364⟩,⟨(R Z3201 u30 30),Z7013,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z708,(R Z4773 u84 84),Z708,Z708⟩,⟨(R Z1812 u100 100),(R Z5683 u112 112),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2572 113),Z6564,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3380,Z7167,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3680,Z7367,(R u1 Z103 1)⟩,⟨Z974,(R Z5025 u112 112),Z974,Z974⟩,⟨(R (R u104 (R Z2078 u100 100) 104) u112 112),(R Z5859 u112 112),(R (R u104 (R Z2078 u100 100) 104) u112 112),(R (R u104 (R Z2078 u100 100) 104) u112 112)⟩,⟨(R u127 Z2837 127),Z6762,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z299 u86 86),(R Z3986 u86 86),Z7676,(R Z299 u86 86)⟩,⟨(R u94 (R u90 Z1325 90) 94),(R Z5179 u112 112),(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨(R u44 Z2254 44),Z6090,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u63 Z3037 63),Z6902,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4438,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u94 (R u90 Z1533 90) 94),(R (R Z5383 u86 86) u106 106),(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨(R (R Z2397 u106 106) u112 112),Z6291,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u63 Z3232 63),Z7041,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4874,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1873,(R Z5732 u106 106),Z1873,Z1873⟩,⟨(R u113 Z2633 113),Z6607,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3462,Z7192,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3747,Z7431,(R u36 Z159 36)⟩,⟨Z1065,Z5044,Z1065,Z1065⟩,⟨(R Z2131 u106 106),Z5964,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6791,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4094 u106 106),Z7757,(R (R Z377 u24 24) u40 40)⟩,⟨Z1376,(R Z5236 u84 84),Z1376,Z1376⟩,⟨Z2318,Z6139,Z2318,Z2318⟩,⟨(R u44 Z3091 44),Z6926,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z602,(R Z4634 u112 112),Z602,Z602⟩,⟨(R (R Z1627 u24 24) u30 30),(R Z5405 u86 86),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u49 Z2514 49),Z6416,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3258 127),Z7067,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4910,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1920,Z5790,Z1920,Z1920⟩,⟨(R Z2695 u84 84),Z6672,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3521,Z7230,Z3521,Z3521⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31738 ok31738)
