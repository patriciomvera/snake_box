import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s36975 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9445854497302006923448) (lf 1062964968028782672) (lf 57349)) (node (lf 14698111115) (lf 3539313) (lf 14698111115) (lf 14698111115)) (node (lf 94905178124558541550665770) (lf 15033172008) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15101304989) (lf 1004411580903374904) (lf 15101304989) (lf 15101304989))) (node (node (lf 9731907717) (lf 2105591) (lf 9731907717) (lf 9731907717)) (node (lf 1318945) (lf 702640709391581200) (lf 1318945) (lf 1318945)) (node (lf 11806492703664705568800) (lf 8265006138411358617658) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 6912794663) (lf 6272640657369000624136) (lf 6912794663) (lf 6912794663))) (node (node (lf 11745222791) (lf 3227927) (lf 11745222791) (lf 11745222791)) (node (lf 129204361732267) (lf 9298275985030361579536) (lf 129204361732267) (lf 129204361732267)) (node (lf 14832722117) (lf 9150566962934502342742) (lf 14832722117) (lf 14832722117)) (node (lf 132507057823917) (lf 129752305074196) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 84023517546404981246148614) (lf 3178821) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 7852154901) (lf 9297933718055750565916) (lf 7852154901) (lf 7852154901)) (node (lf 103367511432038939215151126) (lf 1004396186532397094) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8389566579) (lf 107764756545596) (lf 8389566579) (lf 8389566579)))) (node (node (node (lf 1089541) (lf 16846250203) (lf 1089541) (lf 1089541)) (node (lf 85837127663780156267462668) (lf 3391869) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1548349) (lf 9150404810258172526636) (lf 1548349) (lf 1548349)) (node (lf 106389051217826615441096736) (lf 1062972120223285308) (lf 106389051217826615441096736) (lf 106389051217826615441096736))) (node (node (lf 13624254603) (lf 8658067577) (lf 13624254603) (lf 13624254603)) (node (lf 12953329817) (lf 9664004112) (lf 12953329817) (lf 12953329817)) (node (lf 1613893) (lf 9298086860234290741312) (lf 1613893) (lf 1613893)) (node (lf 13282196226605860044900) (lf 828737103596027912) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 720655664502898824) (lf 3490079) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1351139265865949226) (lf 94568200896536) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 1695823) (lf 1004393985495842824) (lf 1695823) (lf 1695823)) (node (lf 16175194343) (lf 103365233573926) (lf 16175194343) (lf 16175194343))) (node (node (lf 31337759285257) (lf 3440975) (lf 31337759285257) (lf 31337759285257)) (node (lf 101717107957927) (lf 113260167282716) (lf 101717107957927) (lf 101717107957927)) (node (lf 1549304248956297302) (lf 1099000915765919782) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 8121147479) (lf 134153707094086) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1613957) (lf 114852675792889672658288700) (lf 1613957) (lf 1613957)) (node (lf 6936696433977169445004) (lf 85764591607836) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 4094009373) (lf 138550008840236) (lf 4094009373) (lf 4094009373)) (node (lf 942187) (lf 1099000917913403462) (lf 942187) (lf 942187))) (node (node (lf 9887652997285959254020) (lf 17249018049) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 56628003282983) (lf 9297942718657935556624) (lf 56628003282983) (lf 56628003282983)) (node (lf 15503909063) (lf 119860592590926) (lf 15503909063) (lf 15503909063)) (node (lf 7315742795) (lf 111060070252556) (lf 7315742795) (lf 7315742795))) (node (node (lf 12013707411) (lf 3440941) (lf 12013707411) (lf 12013707411)) (node (lf 11142328850567594852390) (lf 7600923333064909127704) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8781650092016033906830) (lf 1004384090159480844) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 111225898279995991999184976) (lf 101166478721066) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 119309428007063) (lf 3359067) (lf 119309428007063) (lf 119309428007063)) (node (lf 8120639543) (lf 819749693805658152) (lf 8120639543) (lf 8120639543)) (node (lf 67626206978123) (lf 12819300408) (lf 67626206978123) (lf 67626206978123)) (node (lf 66528440295513) (lf 134155183489116) (lf 66528440295513) (lf 66528440295513)))) (node (node (node (lf 13355901063) (lf 9445872513900345131196) (lf 13355901063) (lf 13355901063)) (node (lf 86441664369572614215221262) (lf 15033983072) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1135012671898730652) (lf 7600923349557583544374) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7315693637) (lf 1062972121699680338) (lf 7315693637) (lf 7315693637))) (node (node (lf 11610988677) (lf 3211529) (lf 11610988677) (lf 11610988677)) (node (lf 57728185999399) (lf 8043708236831480463376) (lf 57728185999399) (lf 57728185999399)) (node (lf 127556637982856) (lf 123159664394326) (lf 127556637982856) (lf 127556637982856)) (node (lf 68727060930667) (lf 972854491232206860) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 86321931657363) (lf 3473719) (lf 86321931657363) (lf 86321931657363)) (node (lf 7718002739) (lf 9150593950447406153752) (lf 7718002739) (lf 7718002739)) (node (lf 120410953375891) (lf 1004396185324437524) (lf 120410953375891) (lf 120410953375891)) (node (lf 7852679251) (lf 118759201898546) (lf 7852679251) (lf 7852679251))) (node (node (lf 7969822190145161560200) (lf 3228003) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 66524279021593) (lf 864793387331960872) (lf 66524279021593) (lf 66524279021593)) (node (lf 9224371956933029675162) (lf 15570108479) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 136905775456441) (lf 1098979471933440056) (lf 136905775456441) (lf 136905775456441))))) (node (node (node (node (lf 90119) (lf 8389615675) (lf 9003074076237361938520) (lf 90119)) (node (lf 15944730714125) (lf 3252619) (lf 15944730714125) (lf 15944730714125)) (node (lf 103916399648923) (lf 981902372551442472) (lf 103916399648923) (lf 103916399648923)) (node (lf 1826911) (lf 972882535221231672) (lf 1826911) (lf 1826911))) (node (node (lf 1138699) (lf 2056439) (lf 1138699) (lf 1138699)) (node (lf 6509830173) (lf 7084252365015470014480) (lf 6509830173) (lf 6509830173)) (node (lf 1153027620231151800) (lf 8855364999165921312826) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638257831) (lf 8560054936911655288840) (lf 15638257831) (lf 15638257831))) (node (node (lf 1187857) (lf 3424537) (lf 1187857) (lf 1187857)) (node (lf 102816082649227) (lf 8264843990133075312664) (lf 102816082649227) (lf 102816082649227)) (node (lf 14832722061) (lf 9150593986731289870426) (lf 14832722061) (lf 14832722061)) (node (lf 16980484325) (lf 801722102901522452) (lf 16980484325) (lf 16980484325))) (node (node (lf 14429659287) (lf 3293509) (lf 14429659287) (lf 14429659287)) (node (lf 7852236821) (lf 8264961085922410414108) (lf 7852236821) (lf 7852236821)) (node (lf 119311441748119) (lf 860288695038050342) (lf 119311441748119) (lf 119311441748119)) (node (lf 13724936103172250681444) (lf 118759872987196) (lf 13724936103172250681444) (lf 13724936103172250681444)))) (node (node (node (lf 1409392645) (lf 2072701) (lf 1409392645) (lf 1409392645)) (node (lf 121506572230805) (lf 3539325) (lf 121506572230805) (lf 121506572230805)) (node (lf 68723839311931) (lf 8265006130714777223212) (lf 68723839311931) (lf 68723839311931)) (node (lf 123709890961569) (lf 122608700489796) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 13624369291) (lf 8658034801) (lf 13624369291) (lf 13624369291)) (node (lf 15101075617) (lf 1080943082922639376) (lf 15101075617) (lf 15101075617)) (node (lf 1459221259480481796) (lf 131954281152576) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13282196226605860028456) (lf 1062924286098538504) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 87970662170760) (lf 3227943) (lf 87970662170760) (lf 87970662170760)) (node (lf 11611234445) (lf 95667712540696) (lf 11611234445) (lf 11611234445)) (node (lf 44535523106831) (lf 9127583752) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040943791) (lf 115459861659686) (lf 16040943791) (lf 16040943791))) (node (node (lf 48932092846089) (lf 3211601) (lf 48932092846089) (lf 48932092846089)) (node (lf 135802102669479) (lf 119857237147676) (lf 135802102669479) (lf 135802102669479)) (node (lf 16711885015) (lf 1004410480452206634) (lf 16711885015) (lf 16711885015)) (node (lf 7986667575) (lf 14093533264) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 2617319431) (lf 139105067245789) (lf 2617319431) (lf 2617319431)) (node (lf 8117414155484147122316) (lf 138546786926627) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115557187757) (lf 102266258800686) (lf 106115557187757) (lf 106115557187757)) (node (lf 1990885) (lf 1004423676739420234) (lf 1990885) (lf 1990885))) (node (node (lf 9731940491) (lf 9482761497348356702400) (lf 9731940491) (lf 9731940491)) (node (lf 56628540203047) (lf 9150404794865009737744) (lf 56628540203047) (lf 56628540203047)) (node (lf 14564253893) (lf 138552290541646) (lf 14564253893) (lf 14564253893)) (node (lf 7181262891) (lf 127552744914956) (lf 7181262891) (lf 7181262891))) (node (node (lf 12013756563) (lf 3408175) (lf 12013756563) (lf 12013756563)) (node (lf 96218744414351) (lf 9150449835259330035736) (lf 96218744414351) (lf 96218744414351)) (node (lf 62128917192721) (lf 1004400582834143244) (lf 62128917192721) (lf 62128917192721)) (node (lf 13577380161132323209296) (lf 11409162282) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 101715094446217) (lf 3277149) (lf 101715094446217) (lf 101715094446217)) (node (lf 31339772715033) (lf 1008900880973791272) (lf 31339772715033) (lf 31339772715033)) (node (lf 104575551798932480008470554) (lf 14966816828) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 66528305946681) (lf 6936804531906789441586) (lf 66528305946681) (lf 66528305946681)))) (node (node (node (lf 13745036271623) (lf 9445872510601273245884) (lf 13745036271623) (lf 13745036271623)) (node (lf 1564833) (lf 16912449571) (lf 1564833) (lf 1564833)) (node (lf 516155) (lf 9150512902146787754038) (lf 516155) (lf 516155)) (node (lf 1908965) (lf 1062972122102333528) (lf 1908965) (lf 1908965))) (node (node (lf 1140973575) (lf 3178765) (lf 1140973575) (lf 1140973575)) (node (lf 1333122668064743462) (lf 119856431841296) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 1663051) (lf 123159932829786) (lf 1663051) (lf 1663051)) (node (lf 110016824881924623630630956) (lf 91269397528596) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 85772108734610) (lf 3440955) (lf 85772108734610) (lf 85772108734610)) (node (lf 133603213631667) (lf 9298275989428408090648) (lf 133603213631667) (lf 133603213631667)) (node (lf 981902380672499858) (lf 1004403881905946644) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577896691) (lf 134152364916786) (lf 16577896691) (lf 16577896691))) (node (node (lf 3959644179) (lf 3309929) (lf 3959644179) (lf 3959644179)) (node (lf 136902151184537) (lf 1135009369000722472) (lf 136902151184537) (lf 136902151184537)) (node (lf 68725987057755) (lf 15838576703) (lf 68725987057755) (lf 68725987057755)) (node (lf 141303956283577) (lf 972880879511273532) (lf 141303956283577) (lf 141303956283577))))) (node (node (node (node (lf 1106053) (lf 8255135803) (lf 1106053) (lf 1106053)) (node (lf 33537319477261) (lf 3449251) (lf 33537319477261) (lf 33537319477261)) (node (lf 102816351084699) (lf 1080987063388209192) (lf 102816351084699) (lf 102816351084699)) (node (lf 778319) (lf 1099000916973879352) (lf 778319) (lf 778319))) (node (node (lf 5033271307) (lf 2023663) (lf 5033271307) (lf 5033271307)) (node (lf 4362346513) (lf 8855139796094808195088) (lf 4362346513) (lf 4362346513)) (node (lf 565315) (lf 138550948364346) (lf 565315) (lf 565315)) (node (lf 16577781927) (lf 107761266884616) (lf 16577781927) (lf 16577781927))) (node (node (lf 44531361882121) (lf 3375389) (lf 44531361882121) (lf 44531361882121)) (node (lf 1053944578930204810) (lf 819738698689347608) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 15906414733) (lf 9298276029010826690656) (lf 15906414733) (lf 15906414733)) (node (lf 1957999) (lf 846758099175309332) (lf 1957999) (lf 1957999))) (node (node (lf 14429642887) (lf 3227975) (lf 14429642887) (lf 14429642887)) (node (lf 1387172460931514388) (lf 8264979100320919928860) (lf 1387172460931514388) (lf 1387172460931514388)) (node (lf 9076798002144061571222) (lf 1004411579695415334) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1135043461982863588) (lf 134153036005436) (lf 1135043461982863588) (lf 1135043461982863588)))) (node (node (node (lf 10000343173) (lf 70926889558109) (lf 10000343173) (lf 10000343173)) (node (lf 121506840682645) (lf 3441023) (lf 121506840682645) (lf 121506840682645)) (node (lf 68723570860077) (lf 113261241024556) (lf 68723570860077) (lf 68723570860077)) (node (lf 1153045214564941984) (lf 1099000917779185732) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 15944059559947) (lf 8657969217) (lf 15944059559947) (lf 15944059559947)) (node (lf 417827) (lf 7084324422609508073488) (lf 417827) (lf 417827)) (node (lf 1630279) (lf 9298122889031309770816) (lf 1630279) (lf 1630279)) (node (lf 136905372803301) (lf 6789149493632830849036) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 3422724115) (lf 3424553) (lf 3422724115) (lf 3422724115)) (node (lf 12684992653) (lf 100065759117336) (lf 12684992653) (lf 12684992653)) (node (lf 100949364644900102929432590) (lf 1004410478170505224) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8855513644349823500462) (lf 129753513033766) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 84628054252196339615170568) (lf 3277139) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 9076653869361651925158) (lf 138548935098396) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101272217) (lf 1004418177033715754) (lf 15101272217) (lf 15101272217)) (node (lf 16712130743) (lf 15838576720) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 4765048839) (lf 141304224719069) (lf 4765048839) (lf 4765048839)) (node (lf 270351) (lf 12885426211) (lf 270351) (lf 270351)) (node (lf 139100906021037) (lf 117659421818926) (lf 139100906021037) (lf 139100906021037)) (node (lf 1990891) (lf 122609640030288) (lf 1990891) (lf 1990891))) (node (node (lf 86321394720901) (lf 3219847) (lf 86321394720901) (lf 86321394720901)) (node (lf 100617059360903) (lf 8264979093723850162192) (lf 100617059360903) (lf 100617059360903)) (node (lf 14564253833) (lf 8855419053356566134862) (lf 14564253833) (lf 14564253833)) (node (lf 15906726059) (lf 8560090967907697573900) (lf 15906726059) (lf 15906726059))) (node (node (lf 1220629) (lf 3522863) (lf 1220629) (lf 1220629)) (node (lf 855780147877691534) (lf 117657945423896) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1513271053890756624) (lf 1004418175020449804) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 1153054011731837160) (lf 134151828045866) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 119307817394313) (lf 3408225) (lf 119307817394313) (lf 119307817394313)) (node (lf 4362543129) (lf 1116988373152940072) (lf 4362543129) (lf 4362543129)) (node (lf 138003542139091) (lf 14966898758) (lf 138003542139091) (lf 138003542139091)) (node (lf 113643749955258445950812216) (lf 9002857882564526833714) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 22541666230281) (lf 1056863) (lf 22541666230281) (lf 22541666230281)) (node (lf 1564827) (lf 6715299469142098378768) (lf 1564827) (lf 1564827)) (node (lf 1564859) (lf 8265105215404137693238) (lf 1564859) (lf 1564859)) (node (lf 2007269) (lf 1099000919389798492) (lf 2007269) (lf 2007269))) (node (node (lf 5301723143) (lf 3375377) (lf 5301723143) (lf 5301723143)) (node (lf 32438747504683) (lf 138548129792016) (lf 32438747504683) (lf 32438747504683)) (node (lf 14698537163) (lf 131956428636256) (lf 14698537163) (lf 14698537163)) (node (lf 13429788193594314358828) (lf 103364025614356) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 1237015) (lf 3350935) (lf 1237015) (lf 1237015)) (node (lf 133053122240658) (lf 10469310492) (lf 133053122240658) (lf 133053122240658)) (node (lf 1761367) (lf 1004413777510744084) (lf 1761367) (lf 1761367)) (node (lf 16577880275) (lf 111063023042616) (lf 16577880275) (lf 16577880275))) (node (node (lf 85232590957988797898440714) (lf 3309933) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 136351858475160) (lf 1116998268757737512) (lf 136351858475160) (lf 136351858475160)) (node (lf 1567320846287716380) (lf 16376127604) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 141303956185305) (lf 8707854098070271393852) (lf 141303956185305) (lf 141303956185305))))) (node (node (node (node (lf 1138823) (lf 16980599003) (lf 1138823) (lf 1138823)) (node (lf 51131384569869) (lf 3187075) (lf 51131384569869) (lf 51131384569869)) (node (lf 9224227824150620029098) (lf 1135039055815114792) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1827023) (lf 122608163618876) (lf 1827023) (lf 1827023))) (node (node (lf 5033517067) (lf 1958079) (lf 5033517067) (lf 5033517067)) (node (lf 10805813393) (lf 819734300642836496) (lf 10805813393) (lf 10805813393)) (node (lf 1614019) (lf 9298167921729048674362) (lf 1614019) (lf 1614019)) (node (lf 62129454243881) (lf 120955406614536) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 10035389081661512728588) (lf 3522845) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 59927477723179) (lf 1008889885857480728) (lf 59927477723179) (lf 59927477723179)) (node (lf 129755929673868) (lf 122609103093823) (lf 129755929673868) (lf 129755929673868)) (node (lf 7584210991) (lf 93469628776486) (lf 7584210991) (lf 7584210991))) (node (node (lf 13745439023113) (lf 3195211) (lf 13745439023113) (lf 13745439023113)) (node (lf 93694038668630720082395158) (lf 105563585773596) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 66526963769431) (lf 1004421475300212774) (lf 66526963769431) (lf 66526963769431)) (node (lf 138555110105316) (lf 134153572876356) (lf 138555110105316) (lf 138555110105316)))) (node (node (node (lf 1155205) (lf 68727329235005) (lf 1155205) (lf 1155205)) (node (lf 103914386137229) (lf 9664225296) (lf 103914386137229) (lf 103914386137229)) (node (lf 8389140541) (lf 119858310889516) (lf 8389140541) (lf 8389140541)) (node (lf 876647) (lf 1004421477447696454) (lf 876647) (lf 876647))) (node (node (lf 24740957921293) (lf 17249050849) (lf 24740957921293) (lf 24740957921293)) (node (lf 1867908) (lf 8264916043329066860560) (lf 1867908) (lf 1867908)) (node (lf 12027736550504384708614) (lf 9298167925027583557696) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1117024664621465828) (lf 101164465455116) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 5570256915) (lf 3244331) (lf 5570256915) (lf 5570256915)) (node (lf 1062952877763674252) (lf 102264782405656) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1071978770998051014) (lf 1004418174752014344) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 62129856913489) (lf 8560136018197622521894) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 101715094462613) (lf 3490135) (lf 101715094462613) (lf 101715094462613)) (node (lf 1515577) (lf 9150593952646429409308) (lf 1515577) (lf 1515577)) (node (lf 1794139) (lf 1099000916034355242) (lf 1794139) (lf 1794139)) (node (lf 16577781943) (lf 127557845188696) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 13355786375) (lf 139104664527069) (lf 13355786375) (lf 13355786375)) (node (lf 778267) (lf 1080977167783411747) (lf 778267) (lf 778267)) (node (lf 139101174472861) (lf 136351119769646) (lf 139101174472861) (lf 139101174472861)) (node (lf 7315726437) (lf 134155384815696) (lf 7315726437) (lf 7315726437))) (node (node (lf 10537279629) (lf 3318163) (lf 10537279629) (lf 10537279629)) (node (lf 126455515504774) (lf 8265006115321614434320) (lf 126455515504774) (lf 126455515504774)) (node (lf 15637979273) (lf 9150666037728258162766) (lf 15637979273) (lf 15637979273)) (node (lf 16846250155) (lf 7748461250260765179916) (lf 16846250155) (lf 16846250155))) (node (node (lf 1946361877) (lf 3424565) (lf 1946361877) (lf 1946361877)) (node (lf 8781505959233624260750) (lf 136349643374616) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12470404365078690807826) (lf 1062972117002059788) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 140753663541480) (lf 103366038880306) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 7969714099905612644488) (lf 3514795) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 8120639513) (lf 12214255656) (lf 8120639513) (lf 8120639513)) (node (lf 138003407855819) (lf 1826896) (lf 138003407855819) (lf 138003407855819)) (node (lf 136905775554793) (lf 9002857885863061717048) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 9740061028098951421958) (lf 974959) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 1826967) (lf 7895891089861657165840) (lf 1826967) (lf 1826967)) (node (lf 11806208975238779568160) (lf 9150666024534118629430) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7986815079) (lf 6789032397843495747592) (lf 7986815079) (lf 7986815079))) (node (node (lf 11745239183) (lf 3490065) (lf 11745239183) (lf 11745239183)) (node (lf 90068884478223274941366282) (lf 9150593946049359642640) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14698504331) (lf 138554572243056) (lf 14698504331) (lf 14698504331)) (node (lf 16980484331) (lf 115458653700116) (lf 16980484331) (lf 16980484331))) (node (node (lf 5838675991) (lf 3473729) (lf 5838675991) (lf 5838675991)) (node (lf 3825623061) (lf 1116978477548240924) (lf 3825623061) (lf 3825623061)) (node (lf 65426781003847) (lf 1004423673115541524) (lf 65426781003847) (lf 65426781003847)) (node (lf 16309182643) (lf 120958627840056) (lf 16309182643) (lf 16309182643))) (node (node (lf 14698127515) (lf 3441009) (lf 14698127515) (lf 14698127515)) (node (lf 32439015923739) (lf 1080977167783411752) (lf 32439015923739) (lf 32439015923739)) (node (lf 16980353243) (lf 1004411580500721714) (lf 16980353243) (lf 16980353243)) (node (lf 9445854497302812360920) (lf 8707908145663846449220) (lf 9445854497302812360920) (lf 9445854497302812360920)))))) (node (node (node (node (node (lf 90117) (lf 9445854496202495295672) (lf 1099005860212703312) (lf 90117)) (node (lf 14698373275) (lf 3178869) (lf 14698373275) (lf 14698373275)) (node (lf 94905178124558541550665754) (lf 16107044904) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103322218653) (lf 1004413779926663224) (lf 139103322218653) (lf 139103322218653))) (node (node (lf 10268778629) (lf 2105583) (lf 10268778629) (lf 10268778629)) (node (lf 2214830105) (lf 6420169578360718196752) (lf 2214830105) (lf 2214830105)) (node (lf 106115557171361) (lf 8855301948771138011194) (lf 106115557171361) (lf 106115557171361)) (node (lf 16040927463) (lf 91268592222216) (lf 16040927463) (lf 16040927463))) (node (node (lf 13892706439) (lf 3326231) (lf 13892706439) (lf 13892706439)) (node (lf 102815948431499) (lf 702645107438092312) (lf 102815948431499) (lf 102815948431499)) (node (lf 15906463941) (lf 9298167937122211463254) (lf 15906463941) (lf 15906463941)) (node (lf 16980517101) (lf 134150351650836) (lf 16980517101) (lf 16980517101))) (node (node (lf 10268893331) (lf 3195205) (lf 10268893331) (lf 10268893331)) (node (lf 4094107669) (lf 95667980976156) (lf 4094107669) (lf 4094107669)) (node (lf 103367511432038939215052822) (lf 14966636582) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8389599349) (lf 108864268189756) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 872488965) (lf 16846250171) (lf 872488965) (lf 872488965)) (node (lf 85837127663781805736230924) (lf 3416479) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4362575931) (lf 102266124582956) (lf 4362575931) (lf 4362575931)) (node (lf 106390194929471084095537184) (lf 1099000917242314812) (lf 106390194929471084095537184) (lf 106390194929471084095537184))) (node (node (lf 11476787339) (lf 8658067569) (lf 11476787339) (lf 11476787339)) (node (lf 15100813465) (lf 963849490866176016) (lf 15100813465) (lf 15100813465)) (node (lf 178127595151426) (lf 117660629778496) (lf 178127595151426) (lf 178127595151426)) (node (lf 13282160193960349040680) (lf 846751502105542664) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 720655664502898824) (lf 3522847) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 11068532865973856059404) (lf 8264916047727113371672) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 44535523139655) (lf 1004396184519131144) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175194319) (lf 107763280150566) (lf 16175194319) (lf 16175194319))) (node (node (lf 48929945329673) (lf 3457359) (lf 48929945329673) (lf 48929945329673)) (node (lf 101717107957911) (lf 8855364982673246896156) (lf 101717107957911) (lf 101717107957911)) (node (lf 1549304248486510616) (lf 14966669354) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 8121147447) (lf 13556645962) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1105927) (lf 114852675792889672121417788) (lf 1105927) (lf 1105927)) (node (lf 8117288054694580748428) (lf 85766403588124) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8389107757) (lf 8855446056262632734764) (lf 8389107757) (lf 8389107757)) (node (lf 106994141370981130044981282) (lf 122609103142986) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9887652997286160605188) (lf 17248952545) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 30239321546759) (lf 7084369458605781860368) (lf 30239321546759) (lf 30239321546759)) (node (lf 14430036103) (lf 123159127523406) (lf 14430036103) (lf 14430036103)) (node (lf 7315742763) (lf 9395896332) (lf 7315742763) (lf 7315742763))) (node (node (lf 14161191059) (lf 3457325) (lf 14161191059) (lf 14161191059)) (node (lf 11142328850567594852366) (lf 105563317338136) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 62128917192783) (lf 1004393985764278284) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577380161132323242088) (lf 103365502009386) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 88520954912905) (lf 3391835) (lf 88520954912905) (lf 88520954912905)) (node (lf 35737953558569) (lf 837764092583575592) (lf 35737953558569) (lf 35737953558569)) (node (lf 51133398212635) (lf 14966784056) (lf 51133398212635) (lf 51133398212635)) (node (lf 70926621122665) (lf 129757942218856) (lf 70926621122665) (lf 70926621122665)))) (node (node (node (lf 13356032135) (lf 9445872513900345000124) (lf 13356032135) (lf 13356032135)) (node (lf 1319067) (lf 16107044899) (lf 1319067) (lf 1319067)) (node (lf 1135011022429847708) (lf 105565330604086) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 7852564549) (lf 1099000918718709842) (lf 7852564549) (lf 7852564549))) (node (node (lf 11611119757) (lf 3227913) (lf 11611119757) (lf 11611119757)) (node (lf 57727112241161) (lf 9150512881256066826256) (lf 57727112241161) (lf 57727112241161)) (node (lf 1044953874094915720) (lf 131955757547606) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 62129722712109) (lf 8707854071681992327180) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 86321931657349) (lf 3506487) (lf 86321931657349) (lf 86321931657349)) (node (lf 63225878437907) (lf 9298167903037351002136) (lf 63225878437907) (lf 63225878437907)) (node (lf 133605092909203) (lf 12819005460) (lf 133605092909203) (lf 133605092909203)) (node (lf 7852679219) (lf 120958225186866) (lf 7852679219) (lf 7852679219))) (node (node (lf 1269787) (lf 3309923) (lf 1269787) (lf 1269787)) (node (lf 106115288719513) (lf 12482723880) (lf 106115288719513) (lf 106115288719513)) (node (lf 9224371956933029609626) (lf 15570821224) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 136905775325369) (lf 8707908139066776682552) (lf 136905775325369) (lf 136905775325369))))) (node (node (node (node (lf 155655) (lf 8255332411) (lf 9003074085033454960744) (lf 155655)) (node (lf 33537051025421) (lf 3375481) (lf 33537051025421) (lf 33537051025421)) (node (lf 138001394393267) (lf 1008923970718318632) (lf 138001394393267) (lf 138001394393267)) (node (lf 794719) (lf 1004421476508172344) (lf 794719) (lf 794719))) (node (node (lf 1006739467) (lf 2056431) (lf 1006739467) (lf 1006739467)) (node (lf 2214797329) (lf 85771570872336) (lf 2214797329) (lf 2214797329)) (node (lf 9445602264933595545760) (lf 119859250413626) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16040911047) (lf 97865662087176) (lf 16040911047) (lf 16040911047))) (node (node (lf 9346855575561) (lf 3473689) (lf 9346855575561) (lf 9346855575561)) (node (lf 837765199746654346) (lf 8855139800492854706200) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 15906463885) (lf 9298239996915272777818) (lf 15906463885) (lf 15906463885)) (node (lf 15906676909) (lf 6936804515414115024916) (lf 15906676909) (lf 15906676909))) (node (node (lf 12282159251) (lf 3342661) (lf 12282159251) (lf 12282159251)) (node (lf 1387141674337452052) (lf 8855256896282189807644) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 135804116164807) (lf 1004403883113906214) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104933028083) (lf 120958896275516) (lf 139104933028083) (lf 139104933028083)))) (node (node (node (lf 4630618117) (lf 68727732084845) (lf 4630618117) (lf 4630618117)) (node (lf 103914386186381) (lf 3359103) (lf 103914386186381) (lf 103914386186381)) (node (lf 4094124061) (lf 8855301941074556616748) (lf 4094124061) (lf 4094124061)) (node (lf 1153045214564942040) (lf 1004418178778546244) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 13624500363) (lf 8658034785) (lf 13624500363) (lf 13624500363)) (node (lf 8265006124671490523280) (lf 1116971880478474256) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1459221259480481796) (lf 136352327729216) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 136905372803303) (lf 81373255860236) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 87970662154376) (lf 3309863) (lf 87970662154376) (lf 87970662154376)) (node (lf 15906218155) (lf 9150368770466037219352) (lf 15906218155) (lf 15906218155)) (node (lf 100949364644900102929465414) (lf 14966390792) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040911055) (lf 118758396592166) (lf 16040911055) (lf 16040911055))) (node (node (lf 84626873552489231146975240) (lf 3244369) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 100617327796375) (lf 123155772080156) (lf 100617327796375) (lf 100617327796375)) (node (lf 14564384921) (lf 1004411579963850794) (lf 14564384921) (lf 14564384921)) (node (lf 16712130803) (lf 14496235600) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 4764803079) (lf 139105067245757) (lf 4764803079) (lf 4764803079)) (node (lf 8117414157133615890572) (lf 138546787147816) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 106115557187741) (lf 105564793733166) (lf 106115557187741) (lf 106115557187741)) (node (lf 1876163) (lf 1062960569982378058) (lf 1876163) (lf 1876163))) (node (node (lf 95118293049483) (lf 3162371) (lf 95118293049483) (lf 95118293049483)) (node (lf 88859811084653856798556166) (lf 9297978747454954586128) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15637995717) (lf 8265105228598277226574) (lf 15637995717) (lf 15637995717)) (node (lf 16040960235) (lf 129751768203276) (lf 16040960235) (lf 16040960235))) (node (node (lf 14161240211) (lf 3440943) (lf 14161240211) (lf 14161240211)) (node (lf 131403384971431) (lf 9298023787849274884120) (lf 131403384971431) (lf 131403384971431)) (node (lf 1513271053890756686) (lf 1004403881369075724) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 13577380161132188991568) (lf 120957688315946) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 119307280490633) (lf 3342685) (lf 119307280490633) (lf 119307280490633)) (node (lf 66524279136297) (lf 1116987273641295912) (lf 66524279136297) (lf 66524279136297)) (node (lf 104576584825608357357961242) (lf 13154902084) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 66527500640313) (lf 9002839868166017318962) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 22541129293831) (lf 1056891) (lf 22541129293831) (lf 22541129293831)) (node (lf 1826977) (lf 16912449603) (lf 1826977) (lf 1826977)) (node (lf 516151) (lf 119858981978166) (lf 516151) (lf 516151)) (node (lf 16443613413) (lf 1099000919121363032) (lf 16443613413) (lf 16443613413))) (node (node (lf 3154255887) (lf 3244301) (lf 3154255887) (lf 3154255887)) (node (lf 10920940896786378440712) (lf 123154966773776) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 12175256455500754599946) (lf 131956025983066) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13429734148749317144620) (lf 93468420816916) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 83572884127876) (lf 3473723) (lf 83572884127876) (lf 83572884127876)) (node (lf 133602945163411) (lf 819740897712603164) (lf 133602945163411) (lf 133602945163411)) (node (lf 1089988771729391762) (lf 1004406080929234964) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16846332147) (lf 103366441533496) (lf 16846332147) (lf 16846332147))) (node (node (lf 6107127827) (lf 3178861) (lf 6107127827) (lf 6107127827)) (node (lf 105565532897432) (lf 927847081589604392) (lf 105565532897432) (lf 105565532897432)) (node (lf 53332555816989) (lf 15838576735) (lf 53332555816989) (lf 53332555816989)) (node (lf 136905641238745) (lf 990895278289190972) (lf 136905641238745) (lf 136905641238745))))) (node (node (node (node (lf 1138821) (lf 114248065300118170422165562) (lf 1138821) (lf 1138821)) (node (lf 33537050976269) (lf 3473785) (lf 33537050976269) (lf 33537050976269)) (node (lf 138001260109995) (lf 1117015860944044072) (lf 138001260109995) (lf 138001260109995)) (node (lf 1843423) (lf 1004410481660166204) (lf 1843423) (lf 1843423))) (node (node (lf 2885804043) (lf 2023647) (lf 2885804043) (lf 2885804043)) (node (lf 6509830161) (lf 9150287701274697891856) (lf 6509830161) (lf 6509830161)) (node (lf 581699) (lf 8855401027962940342330) (lf 581699) (lf 581699)) (node (lf 15503777959) (lf 9127460872) (lf 15503777959) (lf 15503777959))) (node (node (lf 10035172900632860393480) (lf 3391773) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1053944579064422538) (lf 837753097467265048) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 15906611341) (lf 9298276037806919712880) (lf 15906611341) (lf 15906611341)) (node (lf 7584211051) (lf 9002857866071852417044) (lf 7584211051) (lf 7584211051))) (node (node (lf 14429905047) (lf 3260743) (lf 14429905047) (lf 14429905047)) (node (lf 1499191) (lf 8855274910680699322396) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061472918) (lf 1004413778718703654) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 138555110105330) (lf 13153992772) (lf 138555110105330) (lf 138555110105330)))) (node (node (node (lf 1122437) (lf 70926889492573) (lf 1122437) (lf 1122437)) (node (lf 103914654638221) (lf 3473791) (lf 103914654638221) (lf 103914654638221)) (node (lf 68723570860061) (lf 8265069181109560524844) (lf 68723570860061) (lf 68723570860061)) (node (lf 1153045214564909216) (lf 1004413780866187334) (lf 1153045214564909216) (lf 1153045214564909216))) (node (node (lf 24740152582155) (lf 8657838145) (lf 24740152582155) (lf 24740152582155)) (node (lf 1409156) (lf 7600833256674315042832) (lf 1409156) (lf 1409156)) (node (lf 47834057990151) (lf 8265123235300205346880) (lf 47834057990151) (lf 47834057990151)) (node (lf 16175145189) (lf 8560036924712169029644) (lf 16175145189) (lf 16175145189))) (node (node (lf 5570207763) (lf 3506473) (lf 5570207763) (lf 5570207763)) (node (lf 15906349229) (lf 8264961083723387158552) (lf 15906349229) (lf 15906349229)) (node (lf 131405532717255) (lf 1004411577682149384) (lf 131405532717255) (lf 131405532717255)) (node (lf 1974385) (lf 134151559610406) (lf 1974385) (lf 1974385))) (node (node (lf 84628054252200188107210760) (lf 3293523) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 9076653869361651925142) (lf 8265105201110486532124) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136904298930329) (lf 1004421475568648234) (lf 136904298930329) (lf 136904298930329)) (node (lf 16577880279) (lf 16375513168) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 9597689991) (lf 141304224719037) (lf 9597689991) (lf 9597689991)) (node (lf 778273) (lf 12885450816) (lf 778273) (lf 778273)) (node (lf 139100906021021) (lf 119858445107246) (lf 139100906021021) (lf 139100906021021)) (node (lf 1990851) (lf 122610042732624) (lf 1990851) (lf 1990851))) (node (node (lf 95117487743109) (lf 3227907) (lf 95117487743109) (lf 95117487743109)) (node (lf 127005875364007) (lf 8855274904083629555728) (lf 127005875364007) (lf 127005875364007)) (node (lf 15637995657) (lf 8855446074954330406990) (lf 15637995657) (lf 15637995657)) (node (lf 16040943819) (lf 8707664920497642422284) (lf 16040943819) (lf 16040943819))) (node (node (lf 15944596496403) (lf 3162419) (lf 15944596496403) (lf 15944596496403)) (node (lf 1071961176664260774) (lf 119856968712216) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1728595) (lf 1004421473555382284) (lf 1728595) (lf 1728595)) (node (lf 1153054011731837160) (lf 8117396148228301717546) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 119309428072601) (lf 3440993) (lf 119309428072601) (lf 119309428072601)) (node (lf 8120705081) (lf 837769590141796392) (lf 8120705081) (lf 8120705081)) (node (lf 121510733439131) (lf 14966931530) (lf 121510733439131) (lf 121510733439131)) (node (lf 113643491687329514818043960) (lf 1098976173398556722) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 9739988966106397196292) (lf 1007735) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1826971) (lf 7084234350616960499728) (lf 1826971) (lf 1826971)) (node (lf 1564855) (lf 8265123229802647207990) (lf 1564855) (lf 1564855)) (node (lf 1876165) (lf 1099008066416705644) (lf 1876165) (lf 1876165))) (node (node (lf 5301985295) (lf 3408145) (lf 5301985295) (lf 5301985295)) (node (lf 58827026571307) (lf 8265105194513416765456) (lf 58827026571307) (lf 58827026571307)) (node (lf 15772278987) (lf 136354475212896) (lf 15772278987) (lf 15772278987)) (node (lf 139104396091627) (lf 107762072190996) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1677910035) (lf 3375425) (lf 1677910035) (lf 1677910035)) (node (lf 133053390676114) (lf 963856087935942684) (lf 133053390676114) (lf 133053390676114)) (node (lf 48934106587207) (lf 122605479264276) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577880243) (lf 12348686392) (lf 16577880243) (lf 16577880243))) (node (node (lf 10537361555) (lf 3342701) (lf 10537361555) (lf 10537361555)) (node (lf 1116998273120780440) (lf 1135012667535654952) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1567320846489067548) (lf 16375513183) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 141303956185273) (lf 9003074060844199149628) (lf 141303956185273) (lf 141303956185273))))) (node (node (node (node (lf 1204359) (lf 16980598971) (lf 1204359) (lf 1204359)) (node (lf 85835946946058649289785356) (lf 3219847) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 9224227824150620029082) (lf 1135043453861691432) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1843297) (lf 1004418178241675324) (lf 1843297) (lf 1843297))) (node (node (lf 9597722763) (lf 1827007) (lf 9597722763) (lf 9597722763)) (node (lf 12953329821) (lf 837748699420753936) (lf 12953329821) (lf 12953329821)) (node (lf 1630403) (lf 9298276008120105762874) (lf 1630403) (lf 1630403)) (node (lf 66527500754985) (lf 127552476479496) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 10035389081661512728584) (lf 3359007) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 59926403964941) (lf 1116976278524985368) (lf 59926403964941) (lf 59926403964941)) (node (lf 129757137682572) (lf 14965932095) (lf 129757137682572) (lf 129757137682572)) (node (lf 7449927759) (lf 8560054953404329705510) (lf 7449927759) (lf 7449927759))) (node (node (lf 48929945346069) (lf 3244363) (lf 48929945346069) (lf 48929945346069)) (node (lf 93696104730989123407855654) (lf 8265006121918684200988) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332287348761) (lf 1004423674323501094) (lf 53332287348761) (lf 53332287348761)) (node (lf 2023543) (lf 13288210502) (lf 2023543) (lf 2023543)))) (node (node (node (lf 13221601413) (lf 68726792364093) (lf 13221601413) (lf 13221601413)) (node (lf 121506572181645) (lf 10200834072) (lf 121506572181645) (lf 121506572181645)) (node (lf 35738221912093) (lf 123156845821996) (lf 35738221912093) (lf 35738221912093)) (node (lf 942183) (lf 1004423676470984774) (lf 942183) (lf 942183))) (node (node (lf 9887580933094851559428) (lf 17249050817) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 15302230148) (lf 8855211853688846254096) (lf 15302230148) (lf 15302230148)) (node (lf 14430101703) (lf 9298239982621621616704) (lf 14430101703) (lf 14430101703)) (node (lf 1925227) (lf 103363488743436) (lf 1925227) (lf 1925227))) (node (node (lf 5570453523) (lf 3309867) (lf 5570453523) (lf 5570453523)) (node (lf 1433647) (lf 8264979098121896673304) (lf 1433647) (lf 1433647)) (node (lf 999912930287337614) (lf 1004423672310235144) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 70926084186217) (lf 9002857875967457067046) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 119307280507029) (lf 3539287) (lf 119307280507029) (lf 119307280507029)) (node (lf 4362543159) (lf 9298167905236374257692) (lf 4362543159) (lf 4362543159)) (node (lf 51133398278219) (lf 11945893938) (lf 51133398278219) (lf 51133398278219)) (node (lf 16577650871) (lf 129756868477016) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 11208351879) (lf 139104664527037) (lf 11208351879) (lf 11208351879)) (node (lf 188431) (lf 14630469667) (lf 188431) (lf 188431)) (node (lf 139100905906333) (lf 138550143057966) (lf 139100905906333) (lf 139100905906333)) (node (lf 7852597349) (lf 1004421478253002834) (lf 7852597349) (lf 7852597349))) (node (node (lf 11611021453) (lf 3326211) (lf 11611021453) (lf 11611021453)) (node (lf 126456052375686) (lf 9150449830861283524624) (lf 126456052375686) (lf 126456052375686)) (node (lf 15638143113) (lf 9298239990318203011150) (lf 15638143113) (lf 15638143113)) (node (lf 15772246187) (lf 8560117989505461846028) (lf 15772246187) (lf 15772246187))) (node (node (lf 1677893637) (lf 3506485) (lf 1677893637) (lf 1677893637)) (node (lf 1466419) (lf 138548666662936) (lf 1466419) (lf 1466419)) (node (lf 12470512451469747699730) (lf 1099000914021089292) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 140753663525096) (lf 107764085456946) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 7969822190145161576596) (lf 3539297) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 35737953443865) (lf 1008906378532012072) (lf 35737953443865) (lf 35737953443865)) (node (lf 120410684874907) (lf 14966997074) (lf 120410684874907) (lf 120410684874907)) (node (lf 136905775554777) (lf 882806687403638840) (lf 136905775554777) (lf 136905775554777)))) (node (node (node (lf 9740061028098951421956) (lf 974943) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 1564815) (lf 8264825971336519286800) (lf 1564815) (lf 1564815)) (node (lf 11806492703664705601592) (lf 9298239977124063477814) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7047274567) (lf 8559919828922833928200) (lf 7047274567) (lf 7047274567))) (node (node (lf 13892722831) (lf 3522833) (lf 13892722831) (lf 13892722831)) (node (lf 90068884532266470469812234) (lf 9298167898639304491024) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 129207314800843) (lf 138555109113976) (lf 129207314800843) (lf 129207314800843)) (node (lf 15906726061) (lf 118757188632596) (lf 15906726061) (lf 15906726061))) (node (node (lf 3691175955) (lf 3506497) (lf 3691175955) (lf 3691175955)) (node (lf 7852204083) (lf 1134992876326158364) (lf 7852204083) (lf 7852204083)) (node (lf 47834326425623) (lf 1062930883168428052) (lf 47834326425623) (lf 47834326425623)) (node (lf 9224480056519836713138) (lf 127555697705016) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12550627475) (lf 3457393) (lf 12550627475) (lf 12550627475)) (node (lf 67623924949035) (lf 1117005965339246632) (lf 67623924949035) (lf 67623924949035)) (node (lf 14832853149) (lf 1099000916571226162) (lf 14832853149) (lf 14832853149)) (node (lf 9445854497302812360888) (lf 9003056050843736145988) (lf 9445854497302812360888) (lf 9445854497302812360888)))))) (node (node (node (node (node (lf 155653) (lf 2056315) (lf 1099008059235991632) (lf 155653)) (node (lf 8043618171440365453450) (lf 3277173) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 94905178124558541550600218) (lf 16643981352) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16980353181) (lf 122607895183416) (lf 16980353181) (lf 16980353181))) (node (node (lf 10268844169) (lf 2105567) (lf 10268844169) (lf 10268844169)) (node (lf 2214830097) (lf 6715317483540607893520) (lf 2214830097) (lf 2214830097)) (node (lf 141300197728441) (lf 9150449853951027707962) (lf 141300197728441) (lf 141300197728441)) (node (lf 16577798375) (lf 6936723444023752441864) (lf 16577798375) (lf 16577798375))) (node (node (lf 13892968591) (lf 3375385) (lf 13892968591) (lf 13892968591)) (node (lf 129205167038635) (lf 7084252369413516525592) (lf 129205167038635) (lf 129205167038635)) (node (lf 13624713357) (lf 9298239994716249522262) (lf 13624713357) (lf 13624713357)) (node (lf 139104396091565) (lf 6789203541226405904404) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10268893319) (lf 3227973) (lf 10268893319) (lf 10268893319)) (node (lf 7852236857) (lf 9150368772665060474908) (lf 7852236857) (lf 7852236857)) (node (lf 119311441748167) (lf 860285396503117862) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121131109) (lf 111063291478076) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 1409359877) (lf 16846119099) (lf 1409359877) (lf 1409359877)) (node (lf 86322065875085) (lf 3441021) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738222026797) (lf 7600923344060025405484) (lf 35738222026797) (lf 35738222026797)) (node (lf 106390194929471084095471648) (lf 1004411581708681284) (lf 106390194929471084095471648) (lf 106390194929471084095471648))) (node (node (lf 13624270987) (lf 8658067553) (lf 13624270987) (lf 13624270987)) (node (lf 12953329809) (lf 981863889644093456) (lf 12953329809) (lf 12953329809)) (node (lf 178125514752004) (lf 119859653066816) (lf 178125514752004) (lf 178125514752004)) (node (lf 13282196222757368004648) (lf 8560136001704948105224) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 79724123619464) (lf 3162407) (lf 79724123619464) (lf 79724123619464)) (node (lf 1351139265865949196) (lf 9150359763266782461976) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 61028331806795) (lf 9127321608) (lf 61028331806795) (lf 61028331806795)) (node (lf 16175194287) (lf 108862791794726) (lf 16175194287) (lf 16175194287))) (node (node (lf 48932092846101) (lf 3490127) (lf 48932092846101) (lf 48932092846101)) (node (lf 135802102669491) (lf 9150512887853136592924) (lf 135802102669491) (lf 135802102669491)) (node (lf 1549304248956297240) (lf 1004403883382341674) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 7986896951) (lf 127556905664586) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 1006706695) (lf 114852675792886373586534460) (lf 1006706695) (lf 1006706695)) (node (lf 8117414157133615939732) (lf 10469269532) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 8389107741) (lf 100067235512366) (lf 8389107741) (lf 8389107741)) (node (lf 1892581) (lf 1004418179181199434) (lf 1892581) (lf 1892581))) (node (node (lf 86321394720907) (lf 17248952513) (lf 86321394720907) (lf 86321394720907)) (node (lf 56628540153895) (lf 100065222246416) (lf 56628540153895) (lf 56628540153895)) (node (lf 127008023109831) (lf 131955220676686) (lf 127008023109831) (lf 127008023109831)) (node (lf 8255266891) (lf 118756651761676) (lf 8255266891) (lf 8255266891))) (node (node (lf 12013723795) (lf 3522861) (lf 12013723795) (lf 12013723795)) (node (lf 11142328850567594819598) (lf 8265006119719660945432) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 53331750412305) (lf 12818939916) (lf 53331750412305) (lf 53331750412305)) (node (lf 13577312605488510992464) (lf 107763548586026) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 101715631349909) (lf 3490139) (lf 101715631349909) (lf 101715631349909)) (node (lf 35737953558553) (lf 864785690750451752) (lf 35737953558553) (lf 35737953558553)) (node (lf 50033349713947) (lf 12616982588) (lf 50033349713947) (lf 50033349713947)) (node (lf 66528306077785) (lf 134155988795496) (lf 66528306077785) (lf 66528306077785)))) (node (node (node (lf 7305658333200028598407) (lf 9445872513899808129212) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1319063) (lf 16107044931) (lf 1319063) (lf 1319063)) (node (lf 1135012671898615964) (lf 8265006136212335362102) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 15906709733) (lf 1004423677678944344) (lf 15906709733) (lf 15906709733))) (node (node (lf 6346382602072256233604) (lf 3293449) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 57728185999369) (lf 9298086833846011674640) (lf 57728185999369) (lf 57728185999369)) (node (lf 127557845958792) (lf 136353804124246) (lf 127557845958792) (lf 127557845958792)) (node (lf 62129722662957) (lf 9003056020057410568204) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 702645114753925252) (lf 3359035) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 92487031319406406267060242) (lf 9150666008041444212760) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 133605361344659) (lf 14966489108) (lf 133605361344659) (lf 133605361344659)) (node (lf 7986896947) (lf 127555295051826) (lf 7986896947) (lf 7986896947))) (node (node (lf 3959660571) (lf 3178857) (lf 3959660571) (lf 3959660571)) (node (lf 136902151184567) (lf 1008908577555300392) (lf 136902151184567) (lf 136902151184567)) (node (lf 9224371956382669815962) (lf 15570108511) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141303956283625) (lf 9003074058645175894072) (lf 141303956283625) (lf 141303956283625))))) (node (node (node (node (lf 155659) (lf 8255266907) (lf 155659) (lf 155659)) (node (lf 51129237069837) (lf 3408249) (lf 51129237069837) (lf 51129237069837)) (node (lf 103916399583387) (lf 1135024762163740712) (lf 103916399583387) (lf 103916399583387)) (node (lf 778331) (lf 1004423675531460664) (lf 778331) (lf 778331))) (node (node (lf 1812045835) (lf 2056415) (lf 1812045835) (lf 1812045835)) (node (lf 4362346521) (lf 7895909104260166680592) (lf 4362346521) (lf 4362346521)) (node (lf 1153027620231151776) (lf 123157785346106) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16040911015) (lf 101164197019656) (lf 16040911015) (lf 16040911015))) (node (node (lf 44531361898509) (lf 3490073) (lf 44531361898509) (lf 44531361898509)) (node (lf 1053944579064430763) (lf 9150287705672744402968) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 15906611397) (lf 9150666047623862812768) (lf 15906611397) (lf 15906611397)) (node (lf 16980484269) (lf 828743700665794580) (lf 16980484269) (lf 16980484269))) (node (node (lf 14429642899) (lf 3162439) (lf 14429642899) (lf 14429642899)) (node (lf 1387172460931514418) (lf 7084387479601361141788) (lf 1387172460931514418) (lf 1387172460931514418)) (node (lf 9076798002144061571270) (lf 1004406082137194534) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139104933028069) (lf 127555966140476) (lf 139104933028069) (lf 139104933028069)))) (node (node (node (lf 4630683653) (lf 68727732019293) (lf 4630683653) (lf 4630683653)) (node (lf 121506572230797) (lf 3383707) (lf 121506572230797) (lf 121506572230797)) (node (lf 8389107771) (lf 9150449846254446313516) (lf 8389107771) (lf 8389107771)) (node (lf 1013431976714764448) (lf 1004423676336767044) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 7453250302387237781643) (lf 8658034753) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 319523) (lf 1134986279256391696) (lf 319523) (lf 319523)) (node (lf 1876165) (lf 138551351017536) (lf 1876165) (lf 1876165)) (node (lf 16175145191) (lf 8559955859918876213260) (lf 16175145191) (lf 16175145191))) (node (node (lf 1204243) (lf 3326247) (lf 1204243) (lf 1204243)) (node (lf 103915460059277) (lf 7084369463003828371480) (lf 103915460059277) (lf 103915460059277)) (node (lf 100948774286038799349235726) (lf 1004403881100640264) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040911023) (lf 120957419880486) (lf 16040911023) (lf 16040911023))) (node (node (lf 84628054144109948558278664) (lf 3342673) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 135801968320663) (lf 131951865233436) (lf 135801968320663) (lf 135801968320663)) (node (lf 136903762043033) (lf 1004413778987139114) (lf 136903762043033) (lf 136903762043033)) (node (lf 16712130791) (lf 14764703824) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 2617368583) (lf 139105067049149) (lf 2617368583) (lf 2617368583)) (node (lf 270363) (lf 11677319203) (lf 270363) (lf 270363)) (node (lf 139101174472891) (lf 113261375242286) (lf 139101174472891) (lf 139101174472891)) (node (lf 1925351) (lf 1062972121162809418) (lf 1925351) (lf 1925351))) (node (node (lf 10537246859) (lf 3187075) (lf 10537246859) (lf 10537246859)) (node (lf 88859811120682653817520134) (lf 102264245534736) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13356277897) (lf 8855401038958056620110) (lf 13356277897) (lf 13356277897)) (node (lf 16846266603) (lf 134149814779916) (lf 16846266603) (lf 16846266603))) (node (node (lf 14161436819) (lf 3457327) (lf 14161436819) (lf 14161436819)) (node (lf 131403384971407) (lf 113259898847256) (lf 131403384971407) (lf 131403384971407)) (node (lf 1513262256791076880) (lf 1004411577950584844) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 132507192107241) (lf 127554758180906) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 119309428007061) (lf 3318163) (lf 119309428007061) (lf 119309428007061)) (node (lf 66524279136281) (lf 11677319208) (lf 66524279136281) (lf 66524279136281)) (node (lf 104576584825608357357895706) (lf 13154115652) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 113643749955258445950943320) (lf 846774591849726002) (lf 113643749955258445950943320) (lf 113643749955258445950943320)))) (node (node (node (lf 22541666164743) (lf 1056887) (lf 22541666164743) (lf 22541666164743)) (node (lf 1269911) (lf 1117024657037197347) (lf 1269911) (lf 1269911)) (node (lf 516143) (lf 123157516910646) (lf 516143) (lf 516143)) (node (lf 1941733) (lf 1062970465587028060) (lf 1941733) (lf 1941733))) (node (node (lf 5301739535) (lf 3293453) (lf 5301739535) (lf 5301739535)) (node (lf 1333122668064743432) (lf 131951059927056) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 12175328513094792527882) (lf 136354072559706) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13429788193594314407980) (lf 97866467393556) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 85771907383428) (lf 3506491) (lf 85771907383428) (lf 85771907383428)) (node (lf 102266796662930) (lf 837755296490520604) (lf 102266796662930) (lf 102266796662930)) (node (lf 1089990970752647314) (lf 1004410478975811604) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16443662547) (lf 107764488110136) (lf 16443662547) (lf 16443662547))) (node (node (lf 6107127819) (lf 3195245) (lf 6107127819) (lf 6107127819)) (node (lf 136352328261814) (lf 12885426216) (lf 136352328261814) (lf 136352328261814)) (node (lf 68725718605853) (lf 15839518828) (lf 68725718605853) (lf 68725718605853)) (node (lf 136905641238713) (lf 1044938474622943292) (lf 136905641238713) (lf 136905641238713))))) (node (node (node (node (lf 1204357) (lf 16980599027) (lf 1204357) (lf 1204357)) (node (lf 51129237020685) (lf 3506553) (lf 51129237020685) (lf 51129237020685)) (node (lf 138001260109979) (lf 1135030259721961512) (lf 138001260109979) (lf 138001260109979)) (node (lf 1827035) (lf 1004411581171810364) (lf 1827035) (lf 1827035))) (node (node (lf 5033287691) (lf 2023615) (lf 5033287691) (lf 5033287691)) (node (lf 6510092321) (lf 9297861653864642740240) (lf 6510092321) (lf 6510092321)) (node (lf 614467) (lf 9150566947541339553850) (lf 614467) (lf 614467)) (node (lf 1908841) (lf 115457848393736) (lf 1908841) (lf 1908841))) (node (node (lf 82209907356971112272592904) (lf 3473693) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1417261) (lf 864774695634141208) (lf 1417261) (lf 1417261)) (node (lf 129757137682628) (lf 122606687084582) (lf 129757137682628) (lf 129757137682628)) (node (lf 7584211047) (lf 972858889278717972) (lf 7584211047) (lf 7584211047))) (node (node (lf 7896026202252887867526) (lf 3293511) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 30239992635415) (lf 9297996768450533867548) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798001593970114710) (lf 122606687223846) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136355885498596) (lf 127556503011396) (lf 136355885498596) (lf 136355885498596)))) (node (node (node (lf 13221568645) (lf 68727329366109) (lf 13221568645) (lf 13221568645)) (node (lf 121506840682637) (lf 3506559) (lf 121506840682637) (lf 121506840682637)) (node (lf 4362575917) (lf 8855364991469339918380) (lf 4362575917) (lf 4362575917)) (node (lf 843877) (lf 122608834707526) (lf 843877) (lf 843877))) (node (node (lf 15944059559941) (lf 17249050873) (lf 15944059559941) (lf 15944059559941)) (node (lf 1867948) (lf 94567664025616) (lf 1867948) (lf 1867948)) (node (lf 12027736550504854511682) (lf 8855446067257749012544) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16712016101) (lf 93467883945996) (lf 16712016101) (lf 16712016101))) (node (node (lf 5570224147) (lf 3522857) (lf 5570224147) (lf 5570224147)) (node (lf 15906218125) (lf 8855256894083166552088) (lf 15906218125) (lf 15906218125)) (node (lf 113813078204559) (lf 1004413776705437704) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129856946281) (lf 828753596270444582) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 84628054252200188107194376) (lf 3359063) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 9076653869361651826838) (lf 8855401011470265925660) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711884953) (lf 1004423674591936554) (lf 16711884953) (lf 16711884953)) (node (lf 16577880247) (lf 127557442535506) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 10134560903) (lf 141304224653501) (lf 10134560903) (lf 10134560903)) (node (lf 221207) (lf 13825064995) (lf 221207) (lf 221207)) (node (lf 106115557073053) (lf 123156980039726) (lf 106115557073053) (lf 106115557073053)) (node (lf 1089999768121016514) (lf 122610311200848) (lf 1089999768121016514) (lf 1089999768121016514))) (node (node (lf 9731940485) (lf 3285391) (lf 9731940485) (lf 9731940485)) (node (lf 100067236438150) (lf 9150422809263519252496) (lf 100067236438150) (lf 100067236438150)) (node (lf 15638143173) (lf 9150593980134220103758) (lf 15638143173) (lf 15638143173)) (node (lf 16040943787) (lf 7231952416195958210572) (lf 16040943787) (lf 16040943787))) (node (node (lf 1677893651) (lf 3375413) (lf 1677893651) (lf 1677893651)) (node (lf 1071961176664260750) (lf 123155503644696) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 50033618214931) (lf 1004423672578670604) (lf 50033618214931) (lf 50033618214931)) (node (lf 132507124990184) (lf 8560280135584721895466) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 119309428007049) (lf 3473761) (lf 119309428007049) (lf 119309428007049)) (node (lf 3825541145) (lf 864791188308672552) (lf 3825541145) (lf 3825541145)) (node (lf 138003542139083) (lf 655423) (lf 138003542139083) (lf 138003542139083)) (node (lf 113643749955258445145505848) (lf 8707854092572713254962) (lf 113643749955258445145505848) (lf 113643749955258445145505848)))) (node (node (node (lf 9740061023700435124228) (lf 1007727) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1237135) (lf 7600743184681767469072) (lf 1237135) (lf 1237135)) (node (lf 1564847) (lf 9150593966940080570422) (lf 1564847) (lf 1564847)) (node (lf 1892455) (lf 6124949611188743929864) (lf 1892455) (lf 1892455))) (node (node (lf 9731956875) (lf 3440913) (lf 9731956875) (lf 9731956875)) (node (lf 32438613270539) (lf 9150548910053085855760) (lf 32438613270539) (lf 32438613270539)) (node (lf 13893197963) (lf 138553498501216) (lf 13893197963) (lf 13893197963)) (node (lf 16175177963) (lf 108861583835156) (lf 16175177963) (lf 16175177963))) (node (node (lf 1677910023) (lf 3408193) (lf 1677910023) (lf 1677910023)) (node (lf 1089973376620322962) (lf 1008892084880736284) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 48934106587159) (lf 1004418175557320724) (lf 48934106587159) (lf 48934106587159)) (node (lf 16846315731) (lf 115461069619256) (lf 16846315731) (lf 16846315731))) (node (node (lf 10537361547) (lf 3285391) (lf 10537361547) (lf 10537361547)) (node (lf 136352328261784) (lf 13825065000) (lf 136352328261784) (lf 136352328261784)) (node (lf 15101305051) (lf 16376389748) (lf 15101305051) (lf 15101305051)) (node (lf 141303956054201) (lf 1044942872669454404) (lf 141303956054201) (lf 141303956054201))))) (node (node (node (node (lf 1204363) (lf 16846315739) (lf 1204363) (lf 1204363)) (node (lf 85837127663781805736280084) (lf 3309947) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 9224227824150619963546) (lf 95669054717996) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332555800657) (lf 1004421476776607804) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 10403029131) (lf 9445859000902036996286) (lf 10403029131) (lf 10403029131)) (node (lf 15100813469) (lf 864770297587630096) (lf 15100813469) (lf 15100813469)) (node (lf 1663171) (lf 113262583201856) (lf 1663171) (lf 1663171)) (node (lf 66528037642341) (lf 129751499767816) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10035389081661512712200) (lf 3440927) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 59927477723149) (lf 1134990677302902808) (lf 59927477723149) (lf 59927477723149)) (node (lf 1062970471896088716) (lf 1004379691844468744) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 7449731119) (lf 97867675353126) (lf 7449731119) (lf 7449731119))) (node (node (lf 48929945346057) (lf 3293515) (lf 48929945346057) (lf 48929945346057)) (node (lf 93696104730989123407855638) (lf 8855301932278463594524) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526426882073) (lf 1062972118746890278) (lf 66526426882073) (lf 66526426882073)) (node (lf 8121147507) (lf 127556637229126) (lf 8121147507) (lf 8121147507)))) (node (node (node (lf 1220741) (lf 114852675792889672658419804) (lf 1220741) (lf 1220741)) (node (lf 121508719730837) (lf 10201096216) (lf 121508719730837) (lf 121508719730837)) (node (lf 68723839311917) (lf 131952938975276) (lf 68723839311917) (lf 68723839311917)) (node (lf 843843) (lf 1062958370959122502) (lf 843843) (lf 843843))) (node (node (lf 9887652990688889487364) (lf 17249018097) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1368103) (lf 95667175669776) (lf 1368103) (lf 1368103)) (node (lf 15503843527) (lf 9298276011418640646208) (lf 15503843527) (lf 15503843527)) (node (lf 7449976939) (lf 107761535320076) (lf 7449976939) (lf 7449976939))) (node (node (lf 10134659219) (lf 3375405) (lf 10134659219) (lf 10134659219)) (node (lf 61026049810471) (lf 8855274908481676066840) (lf 61026049810471) (lf 61026049810471)) (node (lf 1071978770998050958) (lf 1062972116733624328) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 62129722695761) (lf 891803991053746214) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 101715094462601) (lf 3211609) (lf 101715094462601) (lf 101715094462601)) (node (lf 3825655849) (lf 9150666010240467468316) (lf 3825655849) (lf 3825655849)) (node (lf 67626206978131) (lf 12819251250) (lf 67626206978131) (lf 67626206978131)) (node (lf 2039929) (lf 134154915053656) (lf 2039929) (lf 2039929)))) (node (node (node (lf 13355835527) (lf 139104664395965) (lf 13355835527) (lf 13355835527)) (node (lf 516119) (lf 15033172003) (lf 516119) (lf 516119)) (node (lf 864795044787617948) (lf 9298167915131978907694) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 7047258181) (lf 1004423677276291154) (lf 7047258181) (lf 7047258181))) (node (node (lf 95118293049477) (lf 3350935) (lf 95118293049477) (lf 95118293049477)) (node (lf 1035927981531652230) (lf 9298023783451228373008) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 127557845958852) (lf 9298276019115222040654) (lf 127557845958852) (lf 127557845958852)) (node (lf 9224444023324234301610) (lf 8707709956493916209164) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1946329093) (lf 3359031) (lf 1946329093) (lf 1946329093)) (node (lf 3959873587) (lf 8043744270026546003992) (lf 3959873587) (lf 3959873587)) (node (lf 12470512453668770955282) (lf 860278798225293332) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 1990771) (lf 108863597101106) (lf 1990771) (lf 1990771))) (node (node (lf 7969822186296669536392) (lf 3162467) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 66524816023593) (lf 1116992771199516712) (lf 66524816023593) (lf 66524816023593)) (node (lf 9224371956933029675210) (lf 14967046232) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 136905775554745) (lf 945857082321141816) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 9731907719) (lf 115457138689183988937637950) (lf 9731907719) (lf 9731907719)) (node (lf 1826959) (lf 8855121781696298680336) (lf 1826959) (lf 1826959)) (node (lf 96718788228421268288241696) (lf 7600923351756606799930) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7047274535) (lf 81372987424776) (lf 7047274535) (lf 7047274535))) (node (node (lf 11745222795) (lf 3277077) (lf 11745222795) (lf 11745222795)) (node (lf 102816082665643) (lf 9150666003643397701648) (lf 102816082665643) (lf 102816082665643)) (node (lf 120410416439435) (lf 8265123247394833252438) (lf 120410416439435) (lf 120410416439435)) (node (lf 139104396091621) (lf 120956211920916) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5838659591) (lf 3522881) (lf 5838659591) (lf 5838659591)) (node (lf 4094058517) (lf 7084324429206577840156) (lf 4094058517) (lf 4094058517)) (node (lf 65426781003799) (lf 1062972117538930708) (lf 65426781003799) (lf 65426781003799)) (node (lf 2007157) (lf 129754720993336) (lf 2007157) (lf 2007157))) (node (node (lf 14698111123) (lf 3482023) (lf 14698111123) (lf 14698111123)) (node (lf 67623924883483) (lf 14362001448) (lf 67623924883483) (lf 67623924883483)) (node (lf 139103053766813) (lf 1004406083345154104) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445854497302812229816) (lf 9003074065242245660740) (lf 9445854497302812229816) (lf 9445854497302812229816)))))) (node (node (node (node (node (lf 548869) (lf 8389615707) (lf 8707908156658962727000) (lf 548869)) (node (lf 1286173) (lf 3309941) (lf 1286173) (lf 1286173)) (node (lf 103916399648939) (lf 16912449576) (lf 103916399648939) (lf 103916399648939)) (node (lf 1135030266232520860) (lf 1004418177973239864) (lf 1135030266232520860) (lf 1135030266232520860))) (node (node (lf 684626317392527492) (lf 2105535) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 4362346525) (lf 6862891436130552741904) (lf 4362346525) (lf 4362346525)) (node (lf 869299194305118368) (lf 113262180548666) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15638257863) (lf 93467615510536) (lf 15638257863) (lf 15638257863))) (node (node (lf 7600842263877932630150) (lf 3408153) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 129204227498123) (lf 85772107743256) (lf 129204227498123) (lf 129204227498123)) (node (lf 15906611403) (lf 8855446081551400173658) (lf 15906611403) (lf 15906611403)) (node (lf 16175177901) (lf 6936777493816350752788) (lf 16175177901) (lf 16175177901))) (node (node (lf 12282175639) (lf 3260741) (lf 12282175639) (lf 12282175639)) (node (lf 7852204053) (lf 100066027552796) (lf 7852204053) (lf 7852204053)) (node (lf 135804250415315) (lf 1004400584578973734) (lf 135804250415315) (lf 135804250415315)) (node (lf 8389566565) (lf 12617121852) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 4630585349) (lf 9298289549712696230074) (lf 4630585349) (lf 4630585349)) (node (lf 103914386186389) (lf 3473789) (lf 103914386186389) (lf 103914386186389)) (node (lf 35738222026781) (lf 105564659515436) (lf 35738222026781) (lf 35738222026781)) (node (lf 106390194929471083827036192) (lf 1004413780731969604) (lf 106390194929471083827036192) (lf 106390194929471083827036192))) (node (node (lf 11476885643) (lf 8658067521) (lf 11476885643) (lf 11476885643)) (node (lf 15100813457) (lf 1008885487810969616) (lf 15100813457) (lf 15100813457)) (node (lf 1459221259480481796) (lf 123158187999296) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13282196226605860044840) (lf 1044909887320621064) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 87970662170764) (lf 3211559) (lf 87970662170764) (lf 87970662170764)) (node (lf 12684992683) (lf 6715398552731947221016) (lf 12684992683) (lf 12684992683)) (node (lf 61028331806791) (lf 12818907144) (lf 61028331806791) (lf 61028331806791)) (node (lf 16040943823) (lf 11140726822) (lf 16040943823) (lf 16040943823))) (node (node (lf 31338296188937) (lf 3539279) (lf 31338296188937) (lf 31338296188937)) (node (lf 101717107859607) (lf 117658213859356) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101272279) (lf 1004406082405629994) (lf 15101272279) (lf 15101272279)) (node (lf 7986798647) (lf 129755928952906) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1543577607) (lf 139105067245805) (lf 1543577607) (lf 1543577607)) (node (lf 8117414157133615939724) (lf 10469531676) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 68723570745373) (lf 9150404811357684154414) (lf 68723570745373) (lf 68723570745373)) (node (lf 1925349) (lf 1004421477716131914) (lf 1925349) (lf 1925349))) (node (node (lf 95117487743115) (lf 17248821441) (lf 95117487743115) (lf 95117487743115)) (node (lf 30239724199943) (lf 8264961079325340647440) (lf 30239724199943) (lf 30239724199943)) (node (lf 8486466157489704943750) (lf 136353267253326) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8255266859) (lf 120955675049996) (lf 8255266859) (lf 8255266859))) (node (node (lf 14161207443) (lf 3359023) (lf 14161207443) (lf 14161207443)) (node (lf 91277957943849737030778894) (lf 8855301930079440338968) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 62127843434513) (lf 14966423564) (lf 62127843434513) (lf 62127843434513)) (node (lf 13577380161132323242064) (lf 111062083518506) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 119307817394325) (lf 3539291) (lf 119307817394325) (lf 119307817394325)) (node (lf 66524816023607) (lf 11543085096) (lf 66524816023607) (lf 66524816023607)) (node (lf 67626072694811) (lf 12819333180) (lf 67626072694811) (lf 67626072694811)) (node (lf 66528306077753) (lf 134156257230956) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 1122313) (lf 9335178535360133824700) (lf 1122313) (lf 1122313)) (node (lf 1319055) (lf 16643981347) (lf 1319055) (lf 1319055)) (node (lf 532543) (lf 9150449851752004452406) (lf 532543) (lf 532543)) (node (lf 16443580645) (lf 1062968266563772504) (lf 16443580645) (lf 16443580645))) (node (node (lf 1171471) (lf 3326217) (lf 1171471) (lf 1171471)) (node (lf 1333096278779019272) (lf 117657408552976) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 127557845942408) (lf 138552827412566) (lf 127557845942408) (lf 127557845942408)) (node (lf 68727060930605) (lf 9003074034455920082956) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 702645114753925252) (lf 3391803) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 102816619585683) (lf 9298239960631389061144) (lf 102816619585683) (lf 102816619585683)) (node (lf 1089990970954113218) (lf 1004400583371014164) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 7718199347) (lf 129754318340146) (lf 7718199347) (lf 7718199347))) (node (node (lf 6107144219) (lf 3211625) (lf 6107144219) (lf 6107144219)) (node (lf 136901614297241) (lf 1116994970222805032) (lf 136901614297241) (lf 136901614297241)) (node (lf 1810525) (lf 15571083368) (lf 1810525) (lf 1810525)) (node (lf 141303956283609) (lf 8707746011679214305340) (lf 141303956283609) (lf 141303956283609))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8255266875) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 18143888187405) (lf 3424633) (lf 18143888187405) (lf 18143888187405)) (node (lf 138001394393259) (lf 1008926169741606952) (lf 138001394393259) (lf 138001394393259)) (node (lf 778327) (lf 1062972119954849848) (lf 778327) (lf 778327))) (node (node (lf 2885787659) (lf 2056383) (lf 2885787659) (lf 2885787659)) (node (lf 6509830169) (lf 8264843985735028801552) (lf 6509830169) (lf 6509830169)) (node (lf 1153027620231119008) (lf 131953878499386) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16577781959) (lf 103363220307976) (lf 16577781959) (lf 16577781959))) (node (node (lf 18143082815497) (lf 3244315) (lf 18143082815497) (lf 18143082815497)) (node (lf 1053937981860438154) (lf 774702701744554008) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 14832672909) (lf 9298240000213807661152) (lf 14832672909) (lf 14832672909)) (node (lf 9298240007368016167084) (lf 9002839851673342902292) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 12282159239) (lf 3211591) (lf 12282159239) (lf 12282159239)) (node (lf 11363716799950966112276) (lf 102265050841116) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 8191327264458147414166) (lf 1004410480183771174) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1135043461982863588) (lf 129754989428796) (lf 1135043461982863588) (lf 1135043461982863588)))) (node (node (node (lf 9463472261) (lf 70926889558125) (lf 9463472261) (lf 9463472261)) (node (lf 121508719730843) (lf 3408255) (lf 121508719730843) (lf 121508719730843)) (node (lf 33539064438813) (lf 9298023798844391161900) (lf 33539064438813) (lf 33539064438813)) (node (lf 9445746397716005191840) (lf 1062972120760156228) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 1155085) (lf 8657969249) (lf 1155085) (lf 1155085)) (node (lf 352291) (lf 6862963493724590800912) (lf 352291) (lf 352291)) (node (lf 1613957) (lf 8043744292016778559552) (lf 1613957) (lf 1613957)) (node (lf 16712016103) (lf 91268860657676) (lf 16712016103) (lf 16712016103))) (node (node (lf 1543675923) (lf 3375401) (lf 1543675923) (lf 1543675923)) (node (lf 130303739125901) (lf 7600878297068635340824) (lf 130303739125901) (lf 130303739125901)) (node (lf 100949364644900102929465358) (lf 1004406080123928584) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040714415) (lf 127554489745446) (lf 16040714415) (lf 16040714415))) (node (node (lf 84628054252200188107210772) (lf 3162451) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 7010591510958326464662) (lf 136349911810076) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16711950553) (lf 122606955659306) (lf 16711950553) (lf 16711950553)) (node (lf 16712130775) (lf 15570108496) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 2617434119) (lf 141304224719085) (lf 2617434119) (lf 2617434119)) (node (lf 270359) (lf 11677491246) (lf 270359) (lf 270359)) (node (lf 103916399599773) (lf 8265069182209072152622) (lf 103916399599773) (lf 103916399599773)) (node (lf 1990887) (lf 1099000918181838922) (lf 1990887) (lf 1990887))) (node (node (lf 11610988683) (lf 3195139) (lf 11610988683) (lf 11610988683)) (node (lf 88859811120685952352403462) (lf 8043618164838932889616) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15638143175) (lf 8265123242996786741326) (lf 15638143175) (lf 15638143175)) (node (lf 15906726091) (lf 7231925394598193938444) (lf 15906726091) (lf 15906726091))) (node (node (lf 7748434236364146507923) (lf 3506479) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 131403384938639) (lf 9150512885654113337368) (lf 131403384938639) (lf 131403384938639)) (node (lf 1513271052884099088) (lf 122604942393356) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 141303419347177) (lf 129753781469226) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 101715631349897) (lf 3375457) (lf 101715631349897) (lf 101715631349897)) (node (lf 4362543145) (lf 1008901980485435432) (lf 4362543145) (lf 4362543145)) (node (lf 121510733439179) (lf 14966882372) (lf 121510733439179) (lf 121510733439179)) (node (lf 113643749955258445950943288) (lf 8707709977384637136946) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 13745036271621) (lf 1056879) (lf 13745036271621) (lf 13745036271621)) (node (lf 1269903) (lf 5756068777307456864272) (lf 1269903) (lf 1269903)) (node (lf 1581247) (lf 131953610063926) (lf 1581247) (lf 1581247)) (node (lf 16443547845) (lf 1062972122370768988) (lf 16443547845) (lf 16443547845))) (node (node (lf 5301723147) (lf 3326221) (lf 5301723147) (lf 5301723147)) (node (lf 1400875) (lf 136349106503696) (lf 1400875) (lf 1400875)) (node (lf 12175328519691862294538) (lf 138553095848026) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 13429788191944845590572) (lf 101165002326036) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 85772108734596) (lf 3522875) (lf 85772108734596) (lf 85772108734596)) (node (lf 133053390700723) (lf 864776894657396764) (lf 133053390700723) (lf 133053390700723)) (node (lf 8929206034056095482002) (lf 1004411578487455764) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16443662515) (lf 108863999754296) (lf 16443662515) (lf 16443662515))) (node (node (lf 6107389979) (lf 3244397) (lf 6107389979) (lf 6107389979)) (node (lf 1116998273120780440) (lf 1008911876090232872) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 68725987057693) (lf 16375513151) (lf 68725987057693) (lf 68725987057693)) (node (lf 136905641107641) (lf 1098981670956695612) (lf 136905641107641) (lf 136905641107641))))) (node (node (node (node (lf 1597573) (lf 16980599019) (lf 1597573) (lf 1597573)) (node (lf 51131384569877) (lf 3539321) (lf 51131384569877) (lf 51131384569877)) (node (lf 7010609527555859234970) (lf 1117024657037197352) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1827031) (lf 1004413780195098684) (lf 1827031) (lf 1827031))) (node (node (lf 2885902347) (lf 1958111) (lf 2885902347) (lf 2885902347)) (node (lf 10805813401) (lf 774698303698042896) (lf 10805813401) (lf 10805813401)) (node (lf 680003) (lf 8855446063959214129210) (lf 680003) (lf 680003)) (node (lf 66528037642343) (lf 118756383326216) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10035389073414974177288) (lf 3490077) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 33538124898317) (lf 10200875032) (lf 33538124898317) (lf 33538124898317)) (node (lf 120959836651660) (lf 122608834625599) (lf 120959836651660) (lf 120959836651660)) (node (lf 7584211023) (lf 1098959680724140052) (lf 7584211023) (lf 7584211023))) (node (node (lf 1253401) (lf 3162443) (lf 1253401) (lf 1253401)) (node (lf 65424633258023) (lf 7600923335263932383260) (lf 65424633258023) (lf 65424633258023)) (node (lf 1777753) (lf 1004418176765280294) (lf 1777753) (lf 1777753)) (node (lf 138554908754148) (lf 129755526299716) (lf 138554908754148) (lf 138554908754148)))) (node (node (node (lf 10000375941) (lf 68727329366077) (lf 10000375941) (lf 10000375941)) (node (lf 121508719763613) (lf 3539327) (lf 121508719763613) (lf 121508719763613)) (node (lf 4362575901) (lf 117659287601196) (lf 4362575901) (lf 4362575901)) (node (lf 876645) (lf 1004418178912763974) (lf 876645) (lf 876645))) (node (node (lf 24740152582149) (lf 17249050865) (lf 24740152582149) (lf 24740152582149)) (node (lf 15302230148) (lf 8043555114444149587984) (lf 15302230148) (lf 15302230148)) (node (lf 12027736546106338197510) (lf 9150593972437638709312) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16712081641) (lf 97865930522636) (lf 16712081641) (lf 16712081641))) (node (node (lf 3422773267) (lf 3162411) (lf 3422773267) (lf 3422773267)) (node (lf 130304812884109) (lf 9150404799263056248856) (lf 130304812884109) (lf 130304812884109)) (node (lf 131405532717199) (lf 122604673957896) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129856946257) (lf 846767994779959334) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 84122774184073) (lf 3424599) (lf 84122774184073) (lf 84122774184073)) (node (lf 9076653868811560468630) (lf 8855446047466539712540) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1117015867454570648) (lf 1062972119015325738) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 16577781975) (lf 129756465823826) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 11208302727) (lf 141304224522429) (lf 11208302727) (lf 11208302727)) (node (lf 221199) (lf 13825065027) (lf 221199) (lf 221199)) (node (lf 139101174472877) (lf 131953073193006) (lf 139101174472877) (lf 139101174472877)) (node (lf 1876069) (lf 129757338239056) (lf 1876069) (lf 1876069))) (node (node (lf 95118293082253) (lf 3293443) (lf 95118293082253) (lf 95118293082253)) (node (lf 126456052433063) (lf 105562780467216) (lf 126456052433063) (lf 126456052433063)) (node (lf 14564237449) (lf 9298167932724164952142) (lf 14564237449) (lf 14564237449)) (node (lf 16846250187) (lf 7305739392490930634764) (lf 16846250187) (lf 16846250187))) (node (node (lf 1946329107) (lf 3391797) (lf 1946329107) (lf 1946329107)) (node (lf 1071961176664227982) (lf 131951596797976) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12470512453668972421186) (lf 1062926485121916940) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 140753663541484) (lf 101167015591986) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 6789122479188201341064) (lf 3490145) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8120639529) (lf 927841584031383592) (lf 8120639529) (lf 8120639529)) (node (lf 121510733373595) (lf 778320) (lf 121510733373595) (lf 121510733373595)) (node (lf 113643749955257345633878072) (lf 846777890384609336) (lf 113643749955257345633878072) (lf 113643749955257345633878072)))) (node (node (node (lf 9740061028098481635332) (lf 1007711) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1564823) (lf 83572547584016) (lf 1564823) (lf 1564823)) (node (lf 1581121) (lf 9298167919530025418806) (lf 1581121) (lf 1581121)) (node (lf 7449944167) (lf 76974940848136) (lf 7449944167) (lf 7449944167))) (node (node (lf 9731956871) (lf 3457297) (lf 9731956871) (lf 9731956871)) (node (lf 58827831877675) (lf 8855446040869469945872) (lf 58827831877675) (lf 58827831877675)) (node (lf 15772377291) (lf 136355548954736) (lf 15772377291) (lf 15772377291)) (node (lf 132507057873069) (lf 9932767252) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 3691192343) (lf 3440961) (lf 3691192343) (lf 3691192343)) (node (lf 4094107699) (lf 1080949679992406044) (lf 4094107699) (lf 4094107699)) (node (lf 48934106488855) (lf 1004421474092253204) (lf 48934106488855) (lf 48934106488855)) (node (lf 16846315699) (lf 118759604551736) (lf 16846315699) (lf 16846315699))) (node (node (lf 12550643867) (lf 3375473) (lf 12550643867) (lf 12550643867)) (node (lf 1531963) (lf 1008919572671741992) (lf 1531963) (lf 1531963)) (node (lf 139103322218715) (lf 1004410480989077554) (lf 139103322218715) (lf 139103322218715)) (node (lf 136904835801273) (lf 1062957271447371844) (lf 136904835801273) (lf 136904835801273))))) (node (node (node (node (lf 873778601320824964) (lf 16846315707) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 85837127663781805736280076) (lf 3375485) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 9224227823600260169882) (lf 7084369473998944649260) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 70925010313297) (lf 1004423675799896124) (lf 70925010313297) (lf 70925010313297))) (node (node (lf 11476770955) (lf 2105473) (lf 11476770955) (lf 11476770955)) (node (lf 10805780625) (lf 927820693310341136) (lf 10805780625) (lf 10805780625)) (node (lf 1728707) (lf 9150512907644345892928) (lf 1728707) (lf 1728707)) (node (lf 66528037642281) (lf 134149546344456) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 88520417976457) (lf 3473695) (lf 88520417976457) (lf 88520417976457)) (node (lf 1351112876580225036) (lf 7084324427007554584600) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 129757137633420) (lf 1004384089891045384) (lf 129757137633420) (lf 129757137633420)) (node (lf 16175194347) (lf 101166210285606) (lf 16175194347) (lf 16175194347))) (node (node (lf 18143619751945) (lf 3359055) (lf 18143619751945) (lf 18143619751945)) (node (lf 93696104730989123407757334) (lf 9298023790048298139676) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 66526963769369) (lf 1098983323579875366) (lf 66526963769369) (lf 66526963769369)) (node (lf 8121147495) (lf 129755660517446) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 13221666949) (lf 114852675792889672658419772) (lf 13221666949) (lf 13221666949)) (node (lf 121508719730829) (lf 13087473688) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723839311901) (lf 136350985551916) (lf 68723839311901) (lf 68723839311901)) (node (lf 843811) (lf 1062972120894373958) (lf 843811) (lf 843811))) (node (node (lf 9887652997286160605194) (lf 17249018081) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 30239724216359) (lf 8264925050528321617936) (lf 30239724216359) (lf 30239724216359)) (node (lf 13893165191) (lf 117661569302606) (lf 13893165191) (lf 13893165191)) (node (lf 8255283307) (lf 108861046964236) (lf 8255283307) (lf 8255283307))) (node (node (lf 10403094675) (lf 3391789) (lf 10403094675) (lf 10403094675)) (node (lf 11142112669538808283150) (lf 9150422813661565763608) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1071978770998018190) (lf 1099000913752653832) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 70926084186193) (lf 97867943788586) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 119307280507017) (lf 3277145) (lf 119307280507017) (lf 119307280507017)) (node (lf 3825655833) (lf 9298239962830412316700) (lf 3825655833) (lf 3825655833)) (node (lf 51133398278171) (lf 14966734898) (lf 51133398278171) (lf 51133398278171)) (node (lf 66528440393833) (lf 129757136912476) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 11208417415) (lf 9445872513900345131228) (lf 11208417415) (lf 11208417415)) (node (lf 778263) (lf 15033172035) (lf 778263) (lf 778263)) (node (lf 1135012671898730668) (lf 9298276001523035996206) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 7852630117) (lf 1062964968028889170) (lf 7852630117) (lf 7852630117))) (node (node (lf 10537246853) (lf 3178761) (lf 10537246853) (lf 10537246853)) (node (lf 31338833174537) (lf 113259361976336) (lf 31338833174537) (lf 31338833174537)) (node (lf 118760544960648) (lf 119861129461846) (lf 118760544960648) (lf 118760544960648)) (node (lf 1941613) (lf 7748515293456293724172) (lf 1941613) (lf 1941613))) (node (node (lf 10182728842672787832836) (lf 3424567) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 3691405331) (lf 8265123213309972791320) (lf 3691405331) (lf 3691405331)) (node (lf 133605361377491) (lf 1004393986301149204) (lf 133605361377491) (lf 133605361377491)) (node (lf 8255348851) (lf 11946033202) (lf 8255348851) (lf 8255348851))) (node (node (lf 7969822190145161576584) (lf 3195235) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 66524816023577) (lf 1135007169977434152) (lf 66524816023577) (lf 66524816023577)) (node (lf 8191345281055680184474) (lf 14967079004) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 136905775456473) (lf 1044936275599687736) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 10268778631) (lf 2105595) (lf 10268778631) (lf 10268778631)) (node (lf 8191210140627507527822) (lf 9150269686876188377104) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 11806492703664705601568) (lf 105565599039546) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7986798631) (lf 6789068426640514777096) (lf 7986798631) (lf 7986798631))) (node (node (lf 13892706443) (lf 3326229) (lf 13892706443) (lf 13892706443)) (node (lf 96218878664843) (lf 9298239956233342550032) (lf 96218878664843) (lf 96218878664843)) (node (lf 8634058124478159274122) (lf 8855419057754612645974) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175177957) (lf 127553281785876) (lf 16175177957) (lf 16175177957))) (node (node (lf 5838921751) (lf 3547567) (lf 5838921751) (lf 5838921751)) (node (lf 7852236851) (lf 94568469331996) (lf 7852236851) (lf 7852236851)) (node (lf 103367511432038939215151174) (lf 1099000914557960212) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121131123) (lf 134152767569976) (lf 8121131123) (lf 8121131123))) (node (node (lf 12550627467) (lf 3506545) (lf 12550627467) (lf 12550627467)) (node (lf 94902964506261946789871642) (lf 14630469672) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 16980386013) (lf 1004410481391730744) (lf 16980386013) (lf 16980386013)) (node (lf 9187586568371679461560) (lf 1044950569250865232) (lf 9187586568371679461560) (lf 9187586568371679461560)))))))
set_option maxRecDepth 524288 in
private def p36975 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22cc31190af204945b624e86db0ca945ae01c8335056d45a630985b1054622e4317441b88e2106a8b3c26304da075a8b2c03300ae021a8b1c5b1054618ba8b0c26b04f2075a8afc1430ad9457600d8086a2b7185c30985b6a2b3015c16d51578c2a185c2b351558d221a3444e5153852e075a8a8c49f028615aa8a7c81b0835453636182af0632422a850c8b72141452e45d848aa293127c2b551478cf6012c3528077228b27a4472c9cd11c9450e34482d6a0af1d244a3d057128d45060758344a27f0a64229860522751076238841ca27b11c440d841ca27707dc12351398db602ac188513791421e0c42051358532035c093435788ea0d5a899c46f0536121a898c671057544968929126a25f0ab402482cea25b1974352512b86a644a639687290ca9168e2b985a2a24f0abc04782fa8c67230c31944ab863612aa247c8c7091d12a632e84a8a24b266447451239d1a044475c51219dde3a340d18f76a23f222443f8800a23b228c420511b9e460b8c7ca511983121642889c4710ed61dbc20f5049892a1b248249112894f00ac253511784c609b40ec511588e21dac3b78418a2270abc04c82faa2230cc486944ab8cc21b0c24882af011e00ac17d8937095526264e68988a21f098c13681de808319cc02082b8a21b19c43c8510b80720aca884c85d0f25441e4c588ff92e223fa882c041056d40ae326864f104d27863238649104d24ee349902a927311bc46382a9091524a645d886491ef152414988af0c161c6423680eb07ee273c4ea8a2d13fa246c4a38a2b11ee27ec88083450232046c3a3874905de19f4024808f00461b0c32c82fb127624e44e68a0911ae2784494800f0c860b340bd87a504c221f40f188050839440e46382a90919440638c846d01d60d0a87fc0f9024d43f622c90fb9176123223fc8a508ce0a5421e847ea1f31c643738746a1ef229c23e50f58c1622bc2a48624a1e70a9424650f18922129e33084a6a1df023c84850518cbe4142876d0c3116a2272875c49b0c32185c26350e9854e42fa871c8c721c5439e3f087f31139254e04c82f8825728644a941258256099c09250e5807a0ae2871c613055218ca0f0c0fb024507760ee826503c115be0a6856e873b11ac1ce50e1804e129c03988e191c2260a86fc669056d42a623390a8a1bb009c25350db8936017408284c6a1b30e8481550d78b362d6a86ac01f206a0dac1d950d380720ada868c973219f28b44a350cd93a2432e5118912a19306240ef50c7915e182c38b85310e92431682b899ea187205c40a8654a1830a9485fc0f9025142f623788c107ca123a85dc46f091d42e633387ed0d7142de152812aa16b1c643a450b38e320afc1a2453d8c32041429e50b18c160a548548625215f25ec4ebc9d913ad42b646088150f1642ae22b8860a1530a5424050a788d60afc38c834504b60e7a852c18705420f8c0ef50a3902207bc20150a18e3e227284fc779029a0dc284ec0f9054a0482125c7690caa1eb43ca42498492098c125508b8c86422c377509b8d02014425c48e19436238284cc7250ead200e03184e28fff200c44087fea12f0c541595095936a28b44825093906a1bba848c023022202f2847c3f706e54236321908b93d628644ee50898d821baa843c49109554216361831b0dd5420e41b8636a1030a5c0ed507f80660aca83ec4a70dde41e64c289ef941227ba08fc233023e039249bd079126d41ee3dd81930765265e4cb907994322602251c491094541de0e181b704fd41d6331802d095541ce3dd81930b2141c614482610c46246c51689cea0df125c3b081330ab941b608d8a21144623ca47ec9f511f941ae4cb8a1911d141a63ec87e51139419e10a80c2a0cb05e43d081b30faa418e48689d9142941863918756a0bf1c941ab505d903217820b7c669056905a60b7801502d1416e04f80e48fe3184c31947df8fbe1fc444e475b8d121bc61d386ed80be0b6a31bc6f10c6e1bb23aac75511061d6a829c13f027a09fa492c6a520a6249229ec72f0a79412e23a835490d31864397854090cf219c43f8868800f001c001904a925b186429e48dd91ba24b24cac9cd1329416643e87491456415e51689f6931b28644cb48cd919a263282ac98d20a728644f24999943224da4c7c98f1331414641b86ee9407062413f49b193ca280c82648d591aa26c2827c0070002279e33d84b691a323444f3504d8d4a18ec3c4498f91a2263a825c6c109d9412627688d91275411e4cb8a1913d541164518748924f286c493499d9d760ccc765435188ea0d4246cc8d91339410e50c8924a083282449c503f8cfa1a9281ec14302d940ee4ea903993fa23da81bc18d0322007a81ac18f0316007a819c1850306007a246c46f091940c640c81f90bc140be075811aa05b1d5c3328758a057018c16d502988960a6c246502792ca28b450f502588ce11fa811c14106e11e6605c81128f271e64324879298cf319c1e983bb079e2f72633d02318ce0ef45f8502387820f5c5ea4b2da04640941ec83c1165940968118c67077e2d22811c3d307760f4459b502195de2bac2cc8ae6a03f050480ec76f06e1406e132826d048d406614b818703bd405e133826f048d4056443887f06061072809c88710fe07dc20d50119f1e1cf47c6500f9ece1cf47b244a589221292806c29508f9) (ReplayFast.packedGroup 6 0x27fa8ffc725209547f6397904aa3f71c741a251f98d1245628fbc331221547d68f8821ea3e7046c8a0d1410e9147c681c8914a3df23544c351ed88920dca8f5c8070b9547a64db8580a3cf09d40ef51e59086478e50289d0a3c343d48efd03b0235123e237848ea3bb16c48edc2a30fe147663008630a3af262448e51d5807a474e33482b8a3a33df47a08f6d09563ae28e7c071017204728e6c29b2175472e029805504fd472646b891ca38f199435c51c5854242ea8e1c26113b9470608c8747228323ec500512b8032021a87cc66522fd43de3918750a1df12ec2c950e181da046a86ec8a521ab17bc31150c79d923f0c18d8f4ca1631c1c84c50a193f61d1a849c72506a541f60a6877906e541c60089067803605b2832c0af02494136420865f108523de23888f6869f11d41a7504988e64352817c60b20e14036248907c946f196c8264a3588ea44aa519c49121c128c62ce90649363196c4d84a2f914643e2516c02920cd28ae32f90929447119c8584a218a86431a3ccc2850f3112a601384a8943b205c8504a1b8132412250cc46d2281284623390f69413124486e49538d92254a4fec31b21dd279e462875693b3124c4f3411f805e047a240c46709010d0e236834285f70abc17d42f9855e0be24e6c291205d18963058624896b124c25a44b9892612e21cfc46b073d0b3615682cc85970ab416542cf855a0b3a1a2c46d06890cfe236833e89db1254276439b88d60e6a1ccc46b073110062348400868f11b41a3434188da0d021b2c2b106c92716233900c88fb119c23e447b88ce11ea23cc46708f125fe01684a48ab7125c2ad44b7892612da2abc4970aad156624b85588b9318342e445cd8c1a1732297c6110a5d243e4bf890e92fb25fc4be496f92fe25ba4a8c97f12a125164bf8944926b25fc49a48fb92fe23ea130c9d904c1245e4ec8916934b27644d2497193b2271247cc9d911f124364ec890c830325c40c0400f92e2003a477c97111dd239e4b888e691af273446b48ed939a23b24d9c9cd136527ee4fe89fa934727f44d1494d93fa25324a1c9fd128525665088958936f28444db4a05944628824e1ca231385259e511896692af288c4ab493f944624fa490ca2d124124065168900938328b44e049b5945a26d24cfca2d133d2596516896492bb28b44ae49f593ea28124e4c9f5139126fe4fa89be83e328240f849ab941226aa4cdca09133523ae50488ea937b286c4de49a9943626a248fca19123d232e50c88ca935f28644d7487d946621f24f1ca3710f9277e517887c93bb28d443e4923946221f2490ca2b10f9204e50e88128c87277c321491f93ba190a48ec9e30c85098649082609237247c130490f92460982481c91d04c1240648d826083e3243c0f841819206060246dc9010301003e46d800e91af235c00748d391a6003a467c8cf001d232e465800e92270a24305862513a2288c48981e5043a28844048841139e28b44b2838108050ffe23483fe880711a4201440588d210122e5c60d0b9515fe307857e8b03183c2c045838c1e160a296c6110a5914ae308852a8a63184429844eb892a13aa277c49509dd157624b855c8c47182c31146218c1618828cac2952329461e2389186a0bb185482e46338c2618ca8a5c46f2295123e154848ea2c7184c8b151198c2e44628a7c471229d44fe06c913ea2bf127c8af50d98d26436287ac29321e942a645990a8a1470a9487f456f8ef215ba83ac49120e9426e23490a2a0bf124c84d503188ea417a2fec5fd206146fe01e82b286a711d41a9435988ea0d622a0c6190a81177630a85dc89ff127427f453b8c3214ea29cc6190a7114fe30c853e876311cc1d843b588e60ed21dbc473076d159e24f8566883f11c420f441988e2106220bc471082d15a624f85688b2b185c2ca45938c2e164a2c8c6170b210ebe23983ae876711cc1d9502988e240a2263c49b098d15b624f856c8b1b185c2c6458f8c2e163a244c46f0911122e237848a890f11bc243462f8c2618ba2f2c6150bc9178630a85e08bbf18542ef45e38c2a178a316c6130c5918ae309862a8c63184c3185199893646628cbc3e7232d463e2d5918ea2d719b48b55157893e455a8dec67121c943f614d90fca0e7185c839507b88e641ea8ddc6670f2146e6094805b05b146de0d791b593a624265088908a3670a1405c879904ae086a1aac2d505b61a341aa51b192760b6c34484e2a35f1914334880305b146b6113827ea35700b484351a98cce1ae48d3c64f0f2124c65088930937327644dc495f9422257a8d2c7250ea5468e0fb8240a3430b5416b80110c8a0ae2503c989140d24be867892ea33f0a6c246519d854212328cdc05b01fa0b62401c05710050d3e44e834f04fd46660318693098d03f608080fd003d465e23987b1030e0eca8cac60b1166188a8c9cefd1f16084c763501583fe40528c8d1850ea115ae24f856aa31f06248ba518d80220b6a8c5c1e50439462614489db043a24664bf8918a2df0a548b7518790361062313c60b0c4d4616390871f0ca9460e2398187075d46064e98a0f9422283a8bfc6890d7145f60188086a20b19cc882517b9102222442f456b8ef215aa8bcc1f5019609028bbc8b70e0a21828bac6170f6e13042c95173854616c40ed456b829a15aa8b8cc0516b201c4577516f8c16)) (q (ReplayFast.packedGroup 6 0x210266cccc70a8a2bba66ac8af0dce201c2f4884295fb03640924ae395c6343457e854519b12b8e57185490a8e3352571caf90a862b8a9e2c72f020a14fa503c663210e281c3c453c383ea490e07f9242a6eb05fc9ba53c1880a4ef481253bf880a4ef64b38974a777027c9dc5345a68a421a9dcc6d1061d4ede18780a3013e049a97bc45325ed48ae14a922aa4d7204493553b583ee453a9d9c3bb15914ec63b78794a75f0a4488088b1219e25cc24053ada6da080c939841ca5f3248497c52bd8e3203ac4888915219e40e44fd92bca75713fc28e53a981da0a142a293a7a58a40ee81d8118a60707dc981530d915e0a4c986496382fe1ea4130896307394e9608082d106ad4bf697e8118a7470a4c305811b11e240e448089d50336189a9d0c02f01c94e7e481890903554e469c881fd06d94e7602482cca6ef1cbc9bb5391a13e4e441b7539b8db20c429ccc25508094e5e10e825503554e560ac828304394e4e4038842a6bf4d7c10e53918eee17824d1c9a313a944ee071844f22754e3e12280e308bd4e360718240a7170d7484d538986ba100a9c3c14106d94e160c98592a70706242c953818a9233ca9bfc62326fb478c420525d914a49729bdc0fd06ad4de69288f66a6ef04141ab53758f520e729b9c53d227247f29b8c37b21354dbe2d890e2a6db13e410085e2a6d7006c0b2536789e24d9a9b4d20b04354d9e43f888326cb178c9b1c26f12593256404880719294d86514821ea6bf245c4b6526f83ca2024937821ea3cb07340b450a18dce152445290f523ca275443a90a0a6bb1974843535b809219f48e45359806e0392489c5ef12254d5e17f904aa6ab0624877535384de178a9a8c8d10c852366298852f0cf62364277534f83d2100a95cc44925714d3617e91fd820a47f29a5c0bd269323bc4c553479316421a9a2c6a5268723444c15341864e412a99fc70713cd4cf69488480a5cb11c4972533b8062472c00f5339839200c499bd1cb010d4cd68f18622a66724244bb8480a663199c3ca52479032491a997c7050ead4cb64b881e7100e09842ba85caa65712fc29d51f583ce47d2994c18703b5488614a9220a64f191c3288794a64b19c415a5273861e0c2c36d9272a6470acc15a80130c8e0c3a983c303260d4c8633490d2a63f00cc98ec66d05754c6e25f853ea63312ec26e53179386274298ad0252627087c988c91712f54c3e0768118a61b1c5c07691c0a163230c858530b916e1c1484c52b9a5820bf4246826304ce4ae2984c2d1260f0d9c00f5305918a43ca981c2fd22794ade0f292b6a6031c6485989470e8d4bfe0f981f5003d4ade21992b6a1f70a9487d52fda072246a97dc2bd07694be64fb8746a5ef07dc89e52f58c4e46d40da52f38cde1e5296cc71901d6269c4cf88fb12a227dc88092d902314bc6440888910c94bbe37792ed91de27ca975c70310c94ba63d9889ca5cf1c7429752e5903e106c971c77311394b86462848ca5bf1c741a152dd853644ea96dc03d22614b6618d8746a5af00f415d52d591060d5a969c97b13ae189a95dc1f72575236646c891ca5a3038c19c52cf8e32273c4ea90cf13f644043a382ef0dbe0ce2966c8190bee2192965c7690f294b2621f88a720494b1e0758118a58b17bc4528624a58722ec8ce52c185fa21fc441841d04de49e295fc9d513f640e44e790cf01d61c6495ed0b514320b8c08d52bb85fa4ae693c888b08394ade4048404a56b1b441864a038c2e280a959c8c323b14ac645392aca55f23143ac52ada04a210c955ca0512e94aa60b18161003d27764d289dc8c0722e430152a78c020a74952c8c70c614a8e0fc9246a41348243a352a18c4e46d40d951e5915e479487a49ed91a227b294fc4e90a5d4a6605c9298a4ef22c493b529d917217fc907529b86a20d5c3948310a48b17fc45c9244a53303ac1788119252f440486788f0a52b09d40eb529388fa4a4690381b2a51f40d41da528d8bde1c02945c8250bc91c061448549017243d491389d504ae40e408c40d38e021952063c0d3018e007a944c7a9250f05fc2c152858e0e1d52941c54924414a060c383b2a4371c5c90d527f81d649f6812922f023149ee38c9276a4f30bf48255277a46a49d69098746a4e7080c2f1527189fe1462937c84314532464514526d83de204420251f1843e47c408c526b83de1732934c0f92269499e133827503b149960c383b4a4c7015c16c52618e4603ec83081270a1624b292fc2d9076d49768f28624a4b720643dd889ca4b31a2416c5257a45e409292ac1790365180e14e86030c61494e2ff8630a4a319b415a524f83f2178a926c26f0245492e0f385ed2493201c2e6524789e2178a913c289244d49161548630a48713d4056524189e214f28ecc29d23b148fe278923d840620942f1523b897614ea91cc4bb0a7e21be44885928e97036c09347458e9621bc3a252378512189291ac287246722c4812523181f6049a917c8f912f548b68128325128625e2915c8b3204948a601982b8a44f43d4866821ea44b275c4a7522381f247fa910c8b3243a409290fc1dd030e0fb290ed0af0c49486e076852ea43327ec3a4521783ca087a90aca070945484e4be8a00a423232c4c0520f854e18c2906c03323a5482e8658906a41348043135207921a25ea902c7170e91480e312920193ae) (q (ReplayFast.packedGroup 6 0x5041b9554f86564b6aaa6c67100660aeaaa5c31b2a9350e49a490f08a4f0a3c4878526aa8f15cc2919546a7bb167c9ee55478c2e186465f55458222148c56f554382222baa30fc5730a4632fa293c5270c3e278aaa0c0510d0212daa9fc64f21d554f6469899b09d954ee24683f4a30346043ea5539828200f40b55537847a05a2a9ac9b7120554ce0bc828f0b3622948db862294630f8451855318662541aa97c05921d52b86088852315c154b6057826b04e618540a88215048616ec5d4552b839a54a60e484e6aa4f0ccc15d547f863651faa92c361123d548e3098615176233bc2f58cf4aa4346f442f551f8cc240324c4c9f11312129aa8ec33925b5546e30a86192a3302ac36d84feaa2f0504a8ac76f06e5544e42e8606aa2320a4303550f80320392a86c4cd0245542e30986192a132d54078cb4d0a862d5a077c0ef01e2232aa83c67121a5541630b86150add540e0a0816aaa031dbc3cb52df81e64b7aa7fc5b50f2553f614494eb0c4953ee3818752a9f317a466f5107a20e057a4dec9bd130553de30b8619197e151457354f5912e22143a954f391d6238aa78c8b10e2e0a442a394efa4321202a76c8af0a9243d4a75d2010e9153a60248a32a9cf150c65f54e5916211ea90cd21912f1538e14a88b3100e17a421c941b29c34aac4204d4986fa3522a6fc6170c2a53728abc76d22ad53760a185688adf127c2b754db8cda48a26a6c33324a1350e6a691991a85536619994d78cda4b5aa6acbb129a717a45d454d1904a080c20e52ad914e201c95654cf8cc25212a66c4230702426aa65c2a107d242eaa64d1810fa1531e45e8800a49b128c351d3430d452bd6131924c95e72bcc57a54c58d1252caa04c8bd28121fe225cc55b001612e2a61d08d2885530640c85dca97f044406154bd812202f2a5dc497027252e604688ca89db024427654b78cf6012c25b44ed8d8213b24c7c67b131d52d6361831b224d52ce1d082daa963206c43054af8cfa4e72a56c67b0d49233e49388cea9570e841b853d98f764f62a54c4c700b2139aa53c5cf22bd0b16459862485870ab416182c523915296964890112e5528e3f79108a943199c3b687eb0f294c561439314a93f04ec3b3855ca93b19ac3cb549b81120c4aa4cc1a300ed525e36186eea92b1fbc3ca54938fde1e4aa48c8ad0fa21204a47c97d142d52364c484a2a91722b424054638c8e518aa44c8e100ed237646e898aa907520c4f886eea90f1b0c3755485a10e41e43755483931241d2a40c04928e950ee2388473287551fe3618a2a931f012c4c7547d8e7a1a8a827c075228a1a8a4c7c523096d001e2918007131e413aa3dc66d21c951e633d86a2a8df263c2764d5da8de3572a3bc8e1210d51d6013908711c201d2a39c995123951c617280271316260c47388d100ee0f348965435a86a27a2a37c47308ea4682a36c95f120551ae83181aea8d350744a38a18a8cf173c2b35465809601daa31c6510f210fbe0cb83eea8c300ac84393492871517e008801b02d5517642d8796a8b7012c0d08076a8b3023c05e54578db602ac1895351a6a21a92a2ac6c3123d514e36484eca8a3156c4c9c8d513252bce2ce859f15e52bd657a8a7f0b362be2a27c47308de0faaa26c61101e60982a25ca71078e29caa24c6b70ff1511e988821ca88b06a403b44b58cf612d2a21c73d0dd5510604c86c909dd50fe0489090a87b1db43c7543388e211d4a1952b588e211d495a543b8ede0dbaa1cc08f018150de4148796a86b2624843485990b21e4aa19c09f06150fbe3de83eea86319eca17c04b097150b633d912ca85716148a854298ece04ec2ad4d9f828605aa6c4c20708c136162da87fc9abb508c6c2888708e6225423794291b3e0e041bd8d5d1b1243941f583ed0d6a07343fc5429a846361413b826908e611bc8de86711aba0ae41bc80331b120fac1f687ef03b1509e01994258ce20ae2a11c47108e60dbc1b686492843005415c541f80ae0b52a0ec7190e8d4fa62ce93e8a83710e4508541988d22024490538d84ce09bc9c65417885205fc3d4835d07760e74508895d12e55056458927d852249f2a09c5630b294b8e3bb92e2a8231e8c1ae83c10735503e4048842a6af007c07e9356a81b03cc973540b910250264488752a6fb17a440388a505124b14222937ca80f029404d8518a80b036414c8246a8070a8424354018092009c03b88e109494ffe10188250bc14dfe452937ea7fb03d407b801ea7f70a8c929c8b924a51e663cc922fa45e12029fcc1e527ef202420153f588a244f29f9c5ff27e54a9615492a4a7e722e4386845110c94fc645285e90c494fbe15387f0a7db1154246530f8526151498753eb8f5205fc1cf53e982f21e842c053e792be25a29f2c5ef180d478e8f18844a4df10cc93753e393a6275450789fb0faa21e43a053e193f624529efc5ed19e93f963d1839e9fc73f947f187c920153f963e287cb1fc94f762ce8ce0a40b1a7c90253db8dce21129ecc1930b294a8614792a0a7af201c92e53d5851e06ca9e9c7a10fa14f460f98240828f052c0a3827ea79f22ac147859f25414f361468439114e0f4423e53cb88e207dc13f531b82061c8c98d53c983ee10729e3c1f909ee178a816c87f103e208c8168654938f201c45981ef0b9a271c4e0897d12de287c4e2909b06f6) (ReplayFast.packedGroup 6 0x125ca618e2890671964a8d802b1cd636cc41987bd22b6065c0e581cd210e348c6d2898b0f8e0b944738db928ca01dc33887951b56010ca9f4d3d815e34f2735c02b0cb2365684386c30636023c0158d949067196405788331a7a36e26dad343225920ce24886130c2a129c4c389f50f1220a441b8607047a369a416c0411bce1964a8d882d106636d46d4849129be36c4253898713ea39ac3b08e2c9cd7546c8de8db89c5b20d43c44e0587ee12aa419c0411b9e379c02094df1066381432c8ccf0eba46f47318767095637ec1fb95509c0b379c33e867b237a550a667c4910d860abc4ee48338d860abc32c8833092226246cd8e5d0ec227768eb84a690671b0c18d82af0cb238ac6c788331c5920b60208de70cb2546ca6f91bd105a36a47158d8f1c5a38c4157831b0d8620ce24b88350ec2422a416d51b09d2368c015831b1cd63814361831b011e00ac32c86130c12185430c900d1b6e421c419882d0f3a26044c58985133223bc4f794b505f250e4a2c94430dd611a42f685ef01d61cd466789dd25cd38167028e709cd70c6c01594df131239743b08db6931312444c4947e9c0b1b0c3de8659201a36dc414875d221936de36182af0cb212448438981130a247c4f786970dd512e66f38d7d0972196c7024d3d9a32547225cc4b9005634f225ccde7000e12e48438d3d808238ba25cc041130623444c588ef1afa00f468d951b1b6e185430c8e2f09721a943de8d3d1ce619c496d8795062a1944a1c84ff040e38fe00e816c9a7b1ef473587c71cd214a470744b99302537c73084972a3636dc1578d1b0c2a18648de8e730ec2247c35d84ff003200744c588ef130226bc466803d05660ae418a8645287243ac1038e3f02ca12e42b98e690396073469e82e51c1d346e30b86190cfa19ec68d542d839205aa6d6c98b11de5162685cd0b0bd6343a69ac23d039205a2293c14102c9001e2938d651b5a00ac003850d1b9d001e6f38023005634d40038e358056373a003cdd31bb2008c0038d2b099a374269ace4d1c5e34f469a8e569b5b36b471a8deca68f135c28c4e6b8c2e18643e2912d285a19f468d4e3b9b920c5c6d14e35a8f63592712c5232a8138168de8e729b5b149c6b28dad1ba6379c32c8e051c4a38ce01f8673057138966f38659210e373a702c6c1012236563098615131626144778d949b5b38e46b24d9daaa6260a6cac9ef01821bbc10395109a7300c48ae816a9a6f19f402482e3059534d6a6f8e61099a135c71f95471cd1346e71f91991b39346611e86130c2a544a570c6d10621296e14a88b3090242bc8ca49b18e7a33124cac5490a8e330a293c5271ac920c630b86190cfa19ec6af85bda33235ba2aacced19e617ac5d74527a68e02bc13e826b0c32155471294df0a4e16f44ca84c909ae048c69c93470aaa389429385bb0b7a26542cb80af1bce09f444286130c2e09ac30488930c2a18646768ce919be330452d87fb077207345a984d709920a3c0bc8123035e2ba4484854501da274c72c8e351a3634dc48186270966008c03894bb106226c24cad4df110a224c30a87f9132a54343098cf30c3a39424cac6152a1a396a2dec555268e389429394df0b7a184c30b8615132a55147354995815e379c3e28d951cb5203640687c70f8a382a406ce6b0f9638422dec7bd29be02bc6f3827d0c26185c13586150c3216dc0e681cb0992048c2de8e631a7e396472085bb15c116f630a86190f8e381c7028e010b76148c66045279bce393c2de8527132a1f1c3e28e031c8e14a60e6915a8a4f537c7228d19015e09f444286130c2e09ac30488930c2a18643fc87fb039a390c26484d71c6634d4091811115be29dc5758ae915ce14a40bc880d0b7e15e42934995815e09f4309861704d618644ca8e470b6e33cc72181cb024633624cad4df0b2e55522ded4df2aaa537c7228e4f0ec2379c32d84971b2602bc6d6891d132a23947218d19015e09f4309861704d6182430a84d7099234d40918e3300460444573804b296e15ec2bc852900e62bac57485bf0b7a149a6d6c2af1b5a38ec28d4d938c2e186433e867b1b26466471944b98c8218e425c555789a239042918e589c4b02bc28b4d8f8c2e186433e867b1b1e46647124e39862a46fa6ccc6170c3236648cc8e38aa8b398c2dd8ce90b32337aaa1c6170c3236848cc8e40aa1b16ec67654f78c9243922aad3471c92379ca6f8e5d29ee00ac0118e2d1a76135c2aa8e64a9ef39c46f380af0a36537c72e8e49015e09f4135861929ee38b472a85551cca135c26481232a8953dea8694df1cba1d846cd865b1c9212548438981123e1b24a7b550d855e53de6da8e3b8cda0cac96b4d9b8c2e186433e867b1b36466471d5347a37a359230fc02b018223bc9a345559caa024424a86170c3254342aa861f1c75155672a80af04fa185c13586150c3246642668d9b024634ec156804905c653dc011811100ea2ba446f85551195543672a80af04fa184c30b826b19c215cc71d84cd0246550c69d4d958b7609f4309826b0c2a18646608ce91b2a187429185451c7254345744d958c2a185c66f8de70c32394c2b98e35233213346ca8d3705c62ffaaaac0af04fa184c30b826b1c8a391c7248e430c3a33842b98e33099a048caa18d34aa8b34ecaa28e3a9a73394469c95451c6d554e46886a0aaa3)))) (q (q (ReplayFast.packedGroup 6 0x76433e867b03461dbc04a8671033212a601c82b8833310840a8826b04e6296412082131605025633e867b2a0a34cc68b8133008a068c012863d0c7e19d430b861901de46648758d23012a3634021801b11be29644658373011e101c6c040ef912e09f46c88e1507420dc41b7801b080e412c16e40958cfa19eca828d33026601140d180250c7a18fc33a86170c3246648758d231b1a010c00d88df11ce232c1b9898b080e12a46c08d8f013214146c940458d2a0adc33d867d0dd2550c07780411b1e009c68a86790c6a18ec33a86390c120e048438981131626144d788ff11ce27bc04995051a660114099855b02be15740f38d590d32025400882b9056619b418a86eb1a35025687594b31b21011633e867b0dd2550c1c080932a0a34cc0208d8f004e18d48438981135e18ec0aa855d033e19ec33e80411b1e1ba4aa1838902aa011468a81990c1219e431d80270c6a421c4c089af0702024ca828d330ab6160c4dd890f136e260c46886770c7a18fc2df81ed0b8a171c6cd88cb1b26248c283806d0f86346c39d86a88127185c30c8d42808b009c31a9087130219ec33e863d0c7e01144658093012a022c6c98a592a3647dc6d346e98cf619f46cc80ef0a5220c43f780411b1e009c68a86790c6a18ec31c86130c2e18248ab87930b6e34cc41481970266421c4c0898b130a26bc47f88e713de156c2ae815f03ce356434c869b19ee19c415a83150e0a1ba468d4d5980f601dc1428047008a54d42c140ef8d2a0adc33d867d14da019c0a89161034219ec33e8d592a860b946cc80411b1e009c68a86350c7a18fc30986150c32455c8ad8d330f7a04cc8438b55169a2d4c4c0898b130603bc47f88e711a2057c03b86a903ce17ac02388af205d356634a8387056d345e34a82b69a2b185c30c8d17233234526a1cdf92332361a699c6170c32365c8cc8e369a4743ac02180769a43185c30c8d3323323482536c6170c3238048cc8d8a94b3185c30c8d42901b027c18745bd8cd65172294c7ef0a5112e630a8619014213fa15bcd590072509415b8d7f056e20346f3865b1062356425c8897110a142428785131ae235b46be87511ae61254360873d14da185c30c82ad14b2357c29185bc94db523448e480d8c2e18543b087631aea15bc6b342b79ab212e42898de71ab235e401c8897110a184c44986190ea246f43fd82b71c1e395c73987c715c6036c15942b79bce356425c8d951af236a444b88850ea2143c284823b29be00e44468613112618543fd8dab14da36c415b8d230c0e19148888860856f221444987fb1ab212e428780391bce184c30b8619101a1374a54864515c6036c15b4db19ca21d8472c4dab8c2e186433a8d231aab52a426e4d239a46138483390ea94db12446aa8e111cb2393c39e86c11b5634fc536864311a21a84691880c94db18645368a592aae20326d5c2e514124d0ca3e4d559aaa1cf46ec4d558922128c4c0898311a21a843e38e0314c635526d4c897110a1d4428785091bce3654a6f88931c5e363c6ff8e2b1c4e38a439e84970d8236a43fd8e310f8e1d84536891f13ca1a826d4c50f29be38ac24b823b0c26185496d8d190652181c7098da91b5620a48a64d958cb219742878e2e9af312e46ac823b02d2479428795289ab3001c6a34d558d82247a691c1cb22b520b6157865928a912e6446888509723594a908d650972001c442826b105a35548fb848d1a4646f469e4d559aaa356441a91bd1ab535de07181689a7b39cc738883b1c45348e69e8835107235646918e209a7b355473788371c3e348e198823908c9342e1b8841e905b359425c80071bce225c4428753105a46fa667c1af192b481c23e482d8c2618546a38ded1bbe038c4168dd8977f39342dd8e60905b1cf46858bbe8973001c8b58d46800f001c25c85031aca38d430a86190d9e13fc04485030a0e546c6f38dcf26ba262c47794d91c7603046e482191bbd12e60038de7097220b4691882d192a35dc003951b1ac212e46bc8ccf1afe2624a3f8d6d13e2135c4768d7313fa347a667cde7097220b4003951b1ac232546bb80af112e09f4442826b199e35b426b87511ae6347c091873d02222bb2667c6710d860c6c4188659199d348ea8d8d610cb2348a64ac0072a3620b46b08de70972196464a8d238a0235b40158d94992b20b46bc84b9105a3252667c02b199e40343ae9436992b379c44b88850c261d446b9873d0c3a33c248cc5ed106717bc674482d9bce12e432c80072a36010441694df1b62348c6f38007097201044168db11066246432c802b210e260c468898713ea546c69e8db90f8a1e2464a86391b5f1b843504c958cb200ac843898513de00f4a8d8daf212e510a48ccde7097219640158007008220b44199087130a27bc4c588ef130226642488db10b2e179ca8d88850c12224c30a82af011e0c6c3618d3d1b6e52d405e900d28721bac48f87f908d20fdc64a81e508660a1439a873b0cf2087448c89e29b63537c32c951b0c821d746d5802b210e26044cc8db10ec21d9c69e8dfb1b72050484794b49b6319640159087130a27bca8d8db10636510c7284833a9be546c4198dab1b6639ac6d84db3aa361d8469e8e6b1b7136aea6f888d04e638ac3b087671c6237dc68c841d2a2d20cea6f86592a3620cc691cda91b1e38ac157831b0d86) (q (ReplayFast.packedGroup 6 0x31043c18c3ea4f700740725181a302189a061c7a30fa902fe0618003017d30d62a28c348e831d043ea8a0f13f1491e07c8350a39f0d2c39851af853204a2351c6a3210d45c6360951ea2c30034060419987420664a59514d8e5e363a1bac6490c8a0e84a59801b06e943ae32e93448f330a443cc49638c1e258a86fc28f25e9271e21c89c6a05b222c8165049850a473a329c6532091380e3d98e029aeb0a446ba4e2d8cbe38b2868c023297d42ce2f493d6a12f1c64a34508f91464f6a833c547261940be41293aca01b22c493d4f3d852249fa762c673235d244e21689129b1b1a0c6c64d4f8512353a690c2931a4126c62f589b09ce319748d54e6f8056421a735c46d289939a62f593de9ccb113c95d4e6185224b1a72ec4472519396e14992829cb311b48594e158636385272bc8c52175395617194ae9ca71c8c29f4e518f66504a727c43327f1393640d93f29c9311449814e478bf64f1a722c2872591390e14492c49c7717e49234e378bf64a8a253c491094d254e15789529c6b0f2c3d190a6938b22cc4e24e2f8066437a197c32f277517f630a85fc9c57098c13781269c5319ec33e8f3c9c4f117c23281f7083d387e32e8a089c2b023c36182f89c27198c8434e0d807a08f40b64e038ca640dc00f84c30b2537e6829816c9bef13d407f853a9bb300c40e5816a9b6f1eec9c24db38d061a1444e4db185364fb26d5c7a3073936a622782fd29a1366e04f809b2095268e31289a30a6136660fc85e09b2f0a743164d959122222c3bd91849b2320746c84d9384da09941214d9183f2157c2fd85e09b1f1b4c27f4d8d8d96199432a405d80ba09fa6c3c0ed0a8a14b26c0cfab1af33a5c0888ec49aeb11e48688a189ae319f41654d59a5c60dca6a9c61901f609fa6a8c28d035d353e2f586229a930a1c148828d14dd140e2cc85029a872e640ac8b429a770d741c74d3388ae43ea393c7270ca9348e2fa84f126ce18c413182670bc6222c4964d2181d6152481d90f4944722cc5114d1d8dce228c3a34d1b81da151c38b85309a2f0aa4463862e9a0f220c445885e99a322d43fc4ccd83ca10ac45582890bd6188c4e989cf13a2283c4b290cb0fae426c1c0821c977f2304a65474b81f60a943a54a6d8e2e53b24d8c1e70dd11f0e144821c8dd30a2410f4511878e0f145b0450391564f4a077c9db12fa42a2003c5c504d609cc34a80ef14da455c28886e91aa6396c00381510f86090c34a80071cca085444b88850c261864a968bab1742391c2818e530ea2150c5d647c3912e221430c86950a0214347238e690ea226c472946e994da455c2e28897110a186434a86e90f863974280850d1c8a39843a88e511363148c4d847c38d2a025434a85c514da15cc30986170c321f0c2868cbf19c253d467185431bb11f0e34a82b701de1ba4a1382790c2e09ac0ec8d3b03462d42374c5c50a221a5437485730bce184c30b826b04e61f0c5d3824302a2001c670861d1a9d1f0e2b986130c2e345c2f58ce08dd3179c28891570c2609ac13986951aa2001c10a815104861ba4728451194da455c2e2850f19a2141444b88850c2e186434a85110ea21f0c72a8e5d1c9239bc39e85230ae633323e1c897110a1a543a886130c32341c5df8d1b1c8a1f0c7284d1b8c2e15cc2dd8ce30e7a390a683cd17112e221434a87510c2618547308e510e7a18746834d178c2e18542b98cde99a329b4287850522ae03bc2e286150c321a547238e651cb616ec28894f51cd2394c39e852319a134561f181da99a72ff42cc8c0094db03bc2e284b10d2a509c2714a598ede1e42418cbf51802150c60140ef81de01046e74675a9aa2eaa077c0ef0cea20c4172869514b20ada418c67501de1a5415b883114b3509c1c18d2e9063009c2e2865d28ee516a33ac83101de0ee452c89bb0b8a19740228695056e509c0168133210e262c4c188ff11ce2344a2d86a51a3a1ef48848675042a0f640af4831906203be6e187ef01de360c4dd91090942225c13e86150c3219c4a128d4d056a0044009832720960b6432693aa81df296434a8dc3056e04cc3f789bb1b062214135848d01de09ac442848d005a1974843898b11fe0fd40cb815f1b92084c6a44a0b936a282a52cd1571bb526ee33884a890630b944184923998a33c42a28aec9063509c69547c38c3a1cf42918cd28dd318745d5469b8c920ae233bc671292919d67068d3b0c7f0094a2d463d822237622e2cdd10c32185c8cc8d828b7f05040b640ef87420fb204ac151056d024e3229228808b1a5433a867d0cf60114690952f056e19f433d80451a4219d491494270c92550c1c38389070229b40778092808b19ec31a86750d2a01142cb80950d360adc02080250346363c843898b11ce16fc8758dd08b7f019c1358279056e05440ec8025110a224c0088043057201cc33881090ff245c204ac0450cf619f431e863f0cea025404985bf1b2243ac00880431a2e00941c081a306fa04c4aa18d231b1a19c446f82bb2222232c1938a59011e36022dfc0450d2a186430b91990b2e019c02084e2812b01142cb80670cf619f413c888504d6224c34a809514da077c40081a90f962d620ccc01b06e10256022859700ce19ec33e8279110a09ac44986951a2e05440d181d9012a550c3fc87c516b10256022859700ce09ac13c8d1702a2) (ReplayFast.packedGroup 6 0xa441e9941b291e4f4ab10c28d05062a22b0fc2950c4d52fe22b94be907b281441e561d8e1a2192a5fc70d1251460645587a10b3246029aac5ab26a94ece0a6856c98f34ecc63c8adaa7670f4c9d9544ba97e1fc2564c7a3078e510a561cac928960f7c1e68ac295932b6c53f83c51591268e45289a2ac37115c4945619887210dc54a50ab9116220c8555617853a1fc2579c19715e5585685d82650769584ead683b6aae7222c4489572ac230d74acb53f39132225c44883b704fe53d49f953358bde4cd2a7ac899112e0514a7a560f854e48c2b06c0a72c09582e5cd8c81086632e2b04c68b098d320e07d853a97272e4c641842b173932d645588ad1969510e456944285bb017c16e5607852a0a241478b04ac0b1b541895603803a0dcaafcc8af2b394b4e13292d29f971914afc4fc986fa3f2a785cfd91e160e047e456018f062d6a436d59110d92e56211843708722e52ad7c2652b5d57fe5a28283173557f606d8124844710dcae29311044557ee19c841b062557e63238730abef0a1c21b95c52622086a989c287086e4c4cae24b93886e108c5c942dd9132222c44b888305b957d620f8460abe71dbc88655f1813a026c13f55ef8022004c08355ed829210241b655eb86ba4dd2af4c4e109ce16ac26355e78b564e0a16ed15505b947a64e9855323d157962d590c8abc716645a855e186e60edaaefc1932b1a0edaaeec01d02cd576e2cf8ca6ab5b0994ad655d98cba51d2514c8070bda079c51455d792aa0e32abcc783115655e2aeac59f2b61574e36a830c937326e44bd546b8f4205e4a3587d4aba305645c355cf8f062bc282dc03920b55736057909cab970fc485d55c98eaa353498255c7857e4faaae2c287086e11f2ae1c5ab223157062af877aab7f0a4c2a28626ab7b193c3288730ab77281489b547f82b210dc141947f08f956e62fa85e0a8ff25dc4bd8909122e51fa514c21d145244daadbc437138956d61d983b1031e0b62ad9c1ff061d56c645281590bde5672ad7c275025156b613a8126ab5710dc61355a984c6123261fcc3f1875569e3818754ab4b2284144959aab4716bc9f751b5a36a188aad0c29901f6567e06c8126ab371114acd559d8506188c4e989d11212432ca3fd47f035d566e2f787832af355e43115599a83220242198a1f10811a0e34186b8ab2f393c21981e526bd1c9e3958726999f0f446674b7d888a2df2667c28d199d4bd60bb828f077e4bd2667c159086e333aacac03702cd564e2cd8c36ab23127c24d858cab1f150c618558d893e1de432a4c3f987e2c82ac5c81103de172aaabd557164121b681b85928faf16bc87147d38fae21b43e9557d854655f2ac4c1f90ad9561e1e7941aab0b07e4121558382823832ac0c289151128362fc85e292af0d743d1838d12ae255412a958092af0e344aa895712ca2834201886b0f9d56064ae8daaaaff1e0c603557d8b6218caabdca1f226d55e64e989d1141e28143e88873226d554eaa98620aaef154c2f2552f8b2654bc2c6557581460c3aab9c5e504da165284ad09527a955c63c18c58aadf2024200556d80ce12c42705335a66a503aab5c15916e14a8645292a0aad31accaae51b9a4c646e2ab3c1f90bf6178aab2c8ab0c4d558e00e801b020d5586154955f8b4e18caaaec6ff0ea9556e0c983b6a3c722ac3c191e28b0305fc2c051e38bde390c22291e2aab305645d6555782b22dfa8c4d1890c492ace2a4854315655556147828b154d554e86686e8919f0244467536983ca4da2aa3c0590a7555162fa862aaa8742540d9553f8bde10fc96255358b4e36da3a0c8a90e8154be0c6856caa5b05dc6d55217851210bc90b55298bc617740fe9148a43b22cc90e89c4a6d305649b455218f42160aa8ec8af0c4d4da61419369035d544e27085a9233154462cd8ce2aa1f1e8c1e687d4987f167c61f550d89761cc264ac28d02b210dc64a81b0a9eb052413f54d99332449aa6ac82b1241532e10181fb0ad9418e0d990630fa153260c983b4a98743f43c954bf84ca164aa57c14927e55256143843f1421270e4e18974a91b0a9c09354898532049a127c1e726c24e4a110c159035506d6110824d044506c60da824f036151fe12a821c92272294489547da332436c1a852c9a1fe4b2263cc3c115852f561df8bd494e331e41ec83c114e131e656483bf14fd2d962f3851e966b2d941ec83c116692d9663c83bf16c92aa65548a9f28ef150c55352c9a592049a949c28d25254eb604e93aca8d341f41db4a018bf2217a4a2c94514015176101841ea8b7018c16c54558fde0fd2a26c8e100f5510e23e9437a91e1f52a09ccf716ae167c67853f98f065324313529b8f0633e2469c26f25360d420f8c1f111a54fce2048372a7db1df41c653df91421e0c3e853db80ae01541db53d791560a3c2cf8626a61b0044a874c21a61a30841dd8c2ca78f0f641e98b1ea7770f445e253ad845603928ebc78123ad4eae4038920a70b167492a52bb852a4aea94dc40d014e4a6a9a2c40d06214d0e361951e926f385449b84a6a61b0f041e98c1ea607522484352f582b246de8db86269dcb11341b94ed1817e4d242514ead9dca3ab41c08ed0a5cf414c0b252d384ea0482964c0fb0e614b168ca90af13894aee45992d313894a8e15290baa51b00ac941c67d21d540263e39008a4ff))) (q (ReplayFast.packedGroup 6 0x5cc63348de4ae5f016426e572da10e47bc2ab4e6d9cda355c2848e4a8aaf183430787610aad5caeb7d84a2ae53028400f44b58c22183c25a5727812213aab92c73d0a9558a60a1801e893312642569628ae4718343058ce8ae43230c31556ad8c0a5ab2b8fc8bb091113be36084eea8e319f4024898128e2410c9ce571d8b5a01eab8dc5ef087e396a8b1c8bf22c55c664578624ae2f48a43229262a43b0a5490e5715aba6515c4964935857e24d406157138f161e3439346f788e61ec444e40d38dee034a518c28b00e228c2355c6b10d5619529cdc7b70b25103e207939aae234b8c1b7535f83ca4d7c95b570fa2061c94462970d9a9a1d5ab85c7750ee22272b84c7b3113a1dd42ca57078fda4cc2b82c32702dd5c0e34482daae03228440492b7204e2102b7fc809256e409c89b56fd8aa25bee4d58984adf31dac3b4889cadef1fb488456f5850a111c05c821eade719c43cb56f19036107ab77c2912ddb10f481247518d6e1d428fdc8bd2131382e07991fa9c13382c704827eadd71c7415f8a18add325dc4bd89b713ae5484adf947920aa2762b73c7ad0f561952b72c875107d481e1ed9206adc71c5c2a38746adab0a44b6a56e18f4216743ea56df87ce4992b6ec7af2db712ec87796d984ea14fa835d4bd20d613b2b6bc29100e25b56917811a86bf0d7c1ce520780e24f5490390a8aa4305e42ce9520ada7230495156cf8d5e5b3a40ac819102a22242d48cd10f1a54bc26090c2ada30afc774569d911622ec382969cad8f22bcb6344fd89fa1502b67c6b521855b3645a885ead9712ec9e249478d3e22a407590b5128e39623e6c8a90a925b1c4e989d5141e27ec3e696c990f21d22b63c2930a92189ab62c3df215115963c58cd080f71ebc2c940798aca1792000c07b000201e264ac3d119295b0e45f85af0c551b3e36784fead831a3c44e557faafe3012b5fd11704855af67bc8f7d106a3dfab5dc16302c211d407e827f03ea4aa2b5cc2912cc95ade216843918fd5ad61489024ad67061c0eb4d978c02365a92bd25702390a76300829d2d6316c431653c190124f02b57c547282950dea1b8480ad5b116c3868866ad571154879424f850a111c05c824ead5310e445394e1279958d64bb897312be2594b1a839cad4f222c43f8752ad4b1ab435990c2926b285c49a82e8a8d3064c6db907328b651a2b51c0e304915a8615f8f20ad3f40447c3569dad321d4ab4dc88b10fe1d5ab4cc6b10d56430ab4bc18707e94f0621282f111621c64b4b834304a2095c9e056979292433c4b38973080a09349195695a5be50344d2894ead27001c6f345b3854616ccb45c8bf0fe149d6458927508f553f6332864d0d9a439c35c4ca1915e53f210cc21504323bc263ec49b2d152e5e5cb8c7d08663282b05cb6f17e610cc5f04c999932582ab48c8af114a32eab47c025210d3a2636a8e88ac430a2cb104cb5915232d2a96c3cd2a595a360138e12ab4722fcad154c98f765322a2dc69328b539460c68e509c8f208472353b588a64ed2996c60d26594c062369300ad171a2c32a56899156188ab43d07909455a160158dad9b5a421a3e4d64f0f921f2c7e25649ac9233caac9cb212b2630eab41cf012d033d9cb3fc3811f8d577eaef9072acfb06f413f567b8a86331c2cf8b4cacf312ec6db5511aa2233c2b3bcca7173217ac6524f639f823d8c1c08efcaceb06ccb39d20708f159c602b9662acdf222c448859504da17824f9c8ef13e618da3a0c7a30d3e1d02090c0f9024159b634682d6accf599cb2b5511aa222d5a638c17702f231c2901c8af24061d1ab29d6532cad59ae58b8c050b3e30028e7d3d90b6d3a2634691ce9d033a347bd82e31e3d39ee74482e11d0139d673d82e11ce959a670a8f50accf484cb255665aca648ca5f7cbef17b60f1c6095653a426594aa29c09928a5472602891c8ab1f30f4ac78c3aacc71a3416c56618cc628cab2ec73d1d39554e34f96309f733a5c7dc82e31e553f7e14495529e6b109cb2e4ea19fbe3cd41718ea0965f0f1c5974f478d823d1ab21d03303bd5136504802728993c9602580491e494ece3bc93b2a5df1b0c18d808f25de02f29dbc6d5276d57feb2195fea43322c490c9234acbf433c96f565d83ca4c52b03c3cd18c1576e65595db168557feb0395feac6322b4b188480acb7226444b9639828e15a2288c5112c720f7c599565983ce17ac3e1565791621202b2acec90f8e3b32b29c8b10e8d59469008744ac9f3ddc7dc87c71f7948264579208ac9b0a544598627215e48aab25c8b10e855926672859b16b1591e278853aabc7484c91953dda7ba578c5aa56458962154c2bf55b3a30e56cc8a7457f8f4215fab21d607051a0a1c5844c99993210a421f8b90993332642138bbaac83036c28c563f900e079c2f685caac7b19241b9563b81b6523264dc423193558e62888c74ac6f220c8ee550d8d165432505ca0b27bd4fe645593f8aaef078cabb560d9132225c36a83132c1a028c13f4dab9b5658d612a8402ac6717fc28f5631a91e1f4ab17d48f27bd2b762228adcac5b41f49ec42cd80a20b32b15c45b1116220c302961ca1ab22842cf90d4abab0f64aea5629a2ea19525cfc42b085a2e7a642c439085a3212627c0ed01d6313ab13c94d12c128a62228a28ac4b111464c422382b2088ab11c7831142) (q (ReplayFast.packedGroup 6 0x4d2405d46cf8a2e1b3c28f500b8cc21974331900aa107193432386b8a0c741cc49d4e6d9b6e516ca644e67a5fe090271ec029042603026f5d053006237e40b5822920ed36ae146829114f534262cf8977141e26dc48483df052a2354455952102f25b84281920727aa196c02596e88433086475582171d7512e625c85149a0300ac2524cff855e33f604788ca99670ab48e44cafa6962822639c8a70dce5b9493a4b5f8ec2157250bc3c106ba20243c195d712ba25946d548d5ad8e42bcb2b487b8f5e163225ac4750e5a2272129c4b510f6094c308860f0b4e32fa25ac87b096a235463985f516be19bc316862b04c622fca1e8a1698e7094c71e4c098eda446246ac2530c22183446a8cc096bb06248b948d590f612d45ae864b0cd6199c639826304ca32bc3158a17110221fc2f18c090ac2164c28f84e709862352657c5f510f531ce43d85f50c593026129908296bb094c308860f16ba32fc25a87690eda1dac43d859104da56e25aec87b16ba2d7e45c85f70c552d7625a887b0f1e22fcaa24a178bc221fc315420184025cf246ac02f2e5121ee129973690ef115497048718312097e14b81d884b34d84420425384a60964b6d825f2bb9162e45e88b70f1d094e1298259096a1f9c9b388510f2513ee2c585b684bf348c129c25904be231c12988d509f6169c2d88b5c89f7096412f88c704a62354306860f2db632bc1ee8c08893b0a94243425f84b22354129860d0c16183c67e83b91106220425d9355093a2d7c9d98c7284a723543de84fb04b212d43be887b0c1a094c12f88710c1e182c43b8cfd09765b6c2cb87d120c6285c3c7897d090222ec659487791aa183c12c88c30c1a21dc67f88c7195e340425a8d090cd637aa684c259117223543de84fb0f1e12d2680c4b50efa21ec12988710e7a523a46ac25911aa1834307860b19fa22fc68048d590ee096444184b50c1a182c68487e72db921de12c85a72db51826153862c89f713ec46a8259096a1db444188810b1712ec24e44fb896a1db412c888310fe127e278849e898b4aac812449f8a725cb4496449da6a614fa12cc4b52e9609643b6849d09764d8a24ed7490c1a182c2788ce884b35d2cb91849d093e096439384f11cd909663059749096a5d3cb91866b0cce43dc67884f1096a19ac33785e70efa21dc12c82530c1617ec2fc8519175633d405784452e8d127eba584b5093e19bc3339318893f5d2cb91849d0c12131224ec49f093a126c73344c58e4e1314b9a88210caa13ec496827b0b162272b91d7492e455d3e306860b2e9233a4ba5974d89e212ec945574babba5d26ba485a70fe209941339238ae93348c46a4b5d8c1a183c65783df16b95cee1018e4b0ad65ceaba3d361223944d6a94876d22695d16230974389e2392ab9fc2032e77209420d56d987d20a842455591904a38da111c3d1044555ce3d785a921dd418e3be866f0cce137427085970b56019c5af83d920c5523e240948f0f9d162e444858b2e5945d625d972a94c31274ab944b594c25b64b9f95452e865cfcb6c8a61096a220443f95912e8a18b413182650bc617848ba855f2e755d16b6c85f52e7d5b6e44188812db5131632784c52e695d0e308860f197e5cfc69196d8ae7f5cdc307860b2e865cfcb9b8a610c1e182cba2573fae6e5b6453084b50c1e182c24f973f2e6e183c3059742ae7f5cfc6705745ae563382ba1c4bb19c15d0625d9355112214e2b9fc55f2e695cf60fe801eae7713dc32a573989ee17e437c8514ae6f18443058cc2ae6b1c9c29c853f09f609d49cd8654ae6313c4496572d84de14d42f2572b8b1e163413a88910a7d5c9e14c81e0adb3235453097230c221834b6c84bb19815c9645c85ff0c555b66308860d2db209941338593112214fc66056d98fe2220444185932db238f2ab9c4f30ca94d8e29c853b11224d4e13a8594a51714e429d888b26a544d62ee85df11164d8a725c2032515298689a8e4b096a5c94308860d0c16330c6748a61097639b4ab9855f0e4d5c9689a95dd8c1e182c67051358b4e23542d38d23210718443078cbe9cdb14e44968585098a09bc41085e49ccf55cc29c4821903a208432a4e4b9c9613c43078e670c2232fa733ce4b09e2184430585a71985392e72588d49cbf03ec29f4e4b8c1a182c2d38ce898e70f3483d8c729c7b18443068cc09b9b26ac44e4d7b81f644d26abc0132bb926ae34287b30ca92356306860f19bd168645f862a8aaf22e49f7454b917a1ebc3fc44b5895a12d46e644eb863a420a25acdf30c92195cb9884eb0cda16842518981096a26bc2ab44b59302260c46689a9096a152c72f8e3d1cce16142b386110c1e14542788cbe8a971844305972489d75cc46f986490cae184430584eb00561684b9690871302260c466898d135212d4b93854b0e7a19b472f8e3d1c96399c2e785850acd13ae6f9865709d6155c46a8987094513aeb988d570a2637ccb9885e70c92195c308860f0c1613ac25a85a1135641d44c189a90a961cf472f8e671c7a16142b385f519c11686307860b0f8a128c4de85a09357192432b86110c16128c4c189a91af513ae32b86110c1a182c4c888cd1356266c4c0854b210e1cf400184eb1cd935ee2a5873d1cbe35ec733942b1c79355e32b86110c1619b46ab873d2e56152ab99c5a721c55c9e308860d2e4d) (ReplayFast.packedGroup 6 0x2d320f0c6e7144a287c5138931219e250c1738e0b064a019c5a680af03c10406080824da0fe442c0924101867e10841268b5b068e040415280d7160e112485e8b392dfe2d6219fc24d16b6040415280d7160e42f45ac87930f060bde2228f90849b34cc12682f5a0fe442c84e424d82020a9485e824c85db4b7c5a6424d962e2d6412686950d3e57245ab424d9a6609341768b57260a1134ae9816f1e990bb608088bb162e34cc590824d16b20f5c06b8b070882222c38888910e6622a417a86df253a2d541768543169a0bdc19f85f916a64c94430844d167233342cb946927b90cfe445846f1252341c22695d31eaa4d8c7a942f7a53a2d5444585e70bd6341c5a984f1226a12ec64142ed81ae2c1c14488a9162e0f5c3a48ca1230227fc2f38b5113ae24a4a8e844d0b2e51a2126cb59162e2ca406b8b07049a2d5c38c869f05da1854309950b16a62d542f58ca085db2d6408088bb162e09345ab869f11522ca438c8d3316420a9406b8b0708de0cfc8a5844105ea1b7c176881b113a21843da83a50f2a191cad942ed9a662c8458b8b290e3222a434f80d7160e0a9422082f5253a2d5436f8b3903ca0bb418f80af05ee1d2465089f70bce2594494880508090cfe08088bb162e1a7c59487191a662c8415280d7160e11bc21083d7253a2d5414482ed063e02bc17b8ca1230217ac5a8925b16a50bde152854324622d32176cb1707ae1a7c5948941127a24c486782ed25be019c5a6910b03c10bd619089450e85093645d970d2609040606b8b07166209345ad88bb02022d5c98292a3084211341dc8b3903ca0d7417b83fe820309345ad8d33164222ec59880d7160e11bc4ae8b1708820ef417a81010f3621e43d48b51067e234c59490fb089a2ce40f283ff12d225ac498894305da0c7c03395cc91a70afc1a0892f05d10cfe30b8a3f0d2a16a440a889d0ff21594b89877d0f1a2d341c6912912aa597c59442f591760a941ae82f5167104061268b5b01ae2c1c08081e5067e2ce2080c24d16b634cc5908b1716620a941de80d7160e11042378cb3165203e487d844d16720ffc4b4895f073a0e6c08082bd11a532ce38c82bf29d60d024aec2a5049a2d6c45d95ca867f22ec15282f5889a1232126c0d7160e111419f8b2116620a9406b8b07049a230487990bb162e11241dc8b39256e0d744b4896b12be253417a80db21462ca2126c24d16ae0cfc5908b3116b2257450b8b3892bb2d641a382a501ae2c1c224848722060ee45aa82892af211248818b5516b2035c583895d139e32cc721495da5722ca459890cf12ba38d458b4cb38e9659ea1a3c0d7160e17bc1a388c716a90cfe598824d16ae2c5c37380d7160e111c45183bd0642250449e894312b2257c8678a27067e23041a3884310e6429c59490c108030c5483f43478bce17bc9078b54867f2d64373844710520f043c183910f26423c7e3821522d63b32126cb17067e23149828b31054a093459482bf068e3c649db970c868f59b48a18758867f231495183b9260a2cc406b8b0708922ce495b835d05ef25a44b5895f129a2c5c17a824d16510bd615f83990736096c43c8346849b1c9407c8357118a1d648fc90c0820305c40bf939904fd035e87e8b5b01ae2d6414d8b17118236c459090bb077242f459890291672467c210835d067e2ca4404846f08020bbc17a82f723fa2d3487f84032716095c12a824d03c607a45a9861523f629dc6598b570e4a412c1a9810105b6191415a4cb38c220d7451e88a30dce1c5c80996e3238227e44ff89f7016e25644af89a528320e341cc8d1b0f4a1e9c3c38cb2a3f703e4923904b04fe1cb437650ffa1fa2d6c06b8b5905362c5c4608db1164242ec1dc90bd166240a459c919f08420d7419f8b2908020bbc8fe8b4d12d6250c4fd91fb16ae228c37396e3064a29dc05790fea3f7035c5ac88c120522ce414d90bd16620d7485d83b912d2257c9ba8b5112da275c87e8b5b162e36c4590919f08420cfc59491fd169a1c94b87922320960d4c5aa8a7704ea24ec45295bf0b2e01ea200d0fd16b6035c5ac829b162e23046d88b2121760ee485e8b3120522ce48cf842106ba0cfc5948809080225ac4a183210dbe1b9c8fd8b56867f202415f82f1067e100443c896b129a0d02aeec6450c9e1e5aadcd06724822d3280ac5492ca243d2809c54923b22d5206bc0d721fa2d6c3c187bd0f262c5c1eb8f7e81af035c59090fd16b6110c3c187bd0f263e44225848520262d5c6a6816f0566442c7e391a500263b3418d830b1ea1404e3738d4d1f8d035e22a910305361154adc8a77090e43cc87e846f110a035c3de8b5b147e1e4c3c183f11f2210b459c81f7202640541208367267657f2adcc4550f7a43f45ad95b925722ce43c98783085a3e42aebc42d142d56e614d845525c22d5c594871916aa36c44408549162e1a7c4a394ed26a62cc42f3859727ba44eca3453998c2e2d4219fc43110120bc419f825704b610149f3839e867f10c41788809067e252c4a4895f12ce4e641cf54ebac4e0e6aa47c59f0bce390c2f58b5b16a61c0c40c961b02de1d52a1ec59f14ee2cc458b8b290a92251a9b1c88b112e220c6d990b8a6c30f943d88800a6a71c6445796c70a9253aa94cc28525314d2e2e88566a6674ecc9ec531983624aae1469332a4eb2244b3883b4a393))))) (q (q (q (ReplayFast.packedGroup 6 0xbd458b433785da1f5c5ac42f58552031c53b82f1165203ac06b8b0701720bb45ac8285217a440c2478b3108420ee472c82bf1296253c4a4893111f224fc17492c70e7a0c92178c0c714ee035c58382ed16b223041788b5b1cba2d5415485af0fe10bc617882ed16b2230406b8b0708de28fc17a85e70bd62d4c30a8819066e217c3c6878b225222743d796e709ee54a219bc0d7160e0bd42f58b53103218540638a7701720bb45ac88c108de28fc36f86f90e12419cb738b4d0e5e227217ac0c714ee035c58384410e010bb60638a7701ae2c1c1768b21066e2d5c1ff8b551cba2d6c45d82f5162e1a7c390870114da4054210842f169a1b7c59c881b10c25b2c3be93dd0f991c8619b8b5705ea2c5c34f80c714ee0bb459080d7160e0ffc5aa8e5d16b622ec05c85e70bd62d4cadc88190dbe217c432877d084211343e68b390b2e4f741eb8957166236dc25884bb169a03b451042f5818e29dc19b8b5705da2c8406b8b0707fe2d5472e8b5b05ea02e459492991a42127e59c85e70bd611348178b5287ff0aa419b8b5711520bb459080c714ee035c58392a524a6179c2fa8b5b16a61b9c127433785ea031c53b80d7160e0bb459080b9050a127c5a680ed02320bd41768b2101ae2c1c0638a77050a23cc81c90cb13aa0cdc1ff8b54866f031c53b80d7160e0aa495292530bce17d419b8b5a893f0bd40638a7701ae2c1c1768b2101720a1424f82a9254a494cb878d230bce2d6c5948b53088e47d4963449f918a0bd40638a7701ae2c1c1768b2101720a145aa88ab07fe275481c92c7165249048308b530dbe1c0c734824f16b50ffe4558627291e189219bcb5303ce5bd217ac0c714ee035c58382ed164202e4142846f147e0cdc5ad88a105ea2d5c46283ff16aa17bc2a28b4d0c321c8c83095690eb21b7c37a86ad24de093c32a8b3916a6207cb85849e87ff4a941ff85f516a50ffe95285e701ae2c1c1768b21088e22840638a7701720a140f388070f06096217ac0c714ee035c58386e70a92151c5aa8b4d1a460bd41278b52866f031c53b833716ae1524178433791760cdc5a6870320c10cde0638a770a8a0bc69228b5485db031c53b833705e22d6c45d83ff16ae1c148818b5505da15148308b4c85db035c583833705e22d6c45d83ff16ae440c5aa840511560e6c1dc92e104d6099c38280c714ee0a142378a3f0c4a273c4ea90cf20720bb459491a50d2a46043908b5085db035c58380c714ee0a140758119015e0ce4177906105d91c863828725234a412c18096a50d6637321ffc2f116b622ec19b8b1701ae2c1c0638a77050a1a7c8818b550a920ffc24483b923022d442028a6d2d962d32202c5e70bd62d4c40c961c87ff031c53b8b550a922c5c34f88a916524d4c85a859727ba50f44ff87bb032636dc4d290ef0962346c5a6439b918a1222178c8a110520cdc58b87bd01ae2c1c0638a77050a0f5cb0084450f263f641f8839b16aa17bcacd82f10b2e4f7459c87bb032643bc6db92b9169a12c459480ed0a8a1c744d1439b866e440a1a3c7a127550cde58b845708922d6c59c878307ae20241788b55091e108458b848307ae228417a9137144a283c19b859721c50cde3e993d30d3e2d44aaf8b5685eb179c95242f1abae2cc445080d7160e031c53b82850c36566c489859727ba15143dd819321de2d320f0c81b1251057606b8b0722062d540638a770e1a05742f385eb125220645a9415d83ca43d491389cf015e259419c82ef07fd040622b971e818f031c0ae8b5903c22c846998b5b11420d1c15280d7160e04045ab88c5260a4a8c210844907721e0c1f88b39101244dc5128a1f141e2594727835b05e21a543ac875511221c8419b91b92c250bc63e787d30f361e842cb946916a1040658b815d16b21a7c1788b550202123a178c0c716521c640f08b211a662d6c1a380d7160e32842a1874b169904061dc8b17018e2ca40ae8b590d3e1c640f08b211a662d6c450834701ae2c1cb0084450f260fc47c88df308922ce44049599226e1e6c3d08a2516a2283ca3485970fa5031e0ae8b5903c22c846998b5b11420d1c08082ef054a035c583846f147e03e48fe9223248e412c95c8783169a2d5c3888883112e2ce422286112176202450b9599077244dc59887a1162e28941688b510d3e283c3e9859720e6051c06390a283c30c54126415d82ba2d6c69982f502ba2d6c6998b2102020bbc1528b2905e22ce4226913d230e452c0fd83e506e2192415a415d91820a940f08b2121e6112485e90bb16720ee4598835d01ae2c1c22281e51012100c4b4895f26ea259450f895912de11a459083470202042451e8a3b0e96036c5a6861107362d5c451911d0e2e503c826878113c61b843d3891f123a0104474898113660e2c83a815d02ae51642ad8ecf213e3b7a1cdc0db0e0e42dc19fd20d0ea9078658b88c102020bbc152831503c22d5c9519223217a0ee45948b31057e0cfc5a68e0b129624c417486952aba0ad219fc2a524c1078658b80d7160e111408082ef054a11bc37396d307720f94598833f144e250c19280af03c22ca407c9247213a015c1aa41e1857e078219fcb3107722c5c37388a301ae2c1c222834702020bbc152846f281e210c9c98b3910e620145a986150406107c1ad909f23f6392c59482bf073625844a68e0b09e2) (ReplayFast.packedGroup 6 0xf74a9f55cb8d3e5b828c5c433231520f641e89d0ab8f0ef4ae347d38e2e1f4aae4c5a5137a1292adcc8b10e9156ce21f939526224f32ad4c8c1233d567e4b99656a88f511cb5a532d88ce4cb44bd8e44ab37079c9ca421d850e079c10e5585900e229c420556981724c52ab2c2731139557e3d883b0932f148c737899709d9557646090f2aab7438c30348f791ee152495f55439182122283cc66106361bac83c8a08aa4f222443f87fcaa3b11544b042cd8d020b32a85c88910c153ee1498549240553ae1f1925b080e121aa58c29901f2567aa47c28b00e2046a8f9c8a901da151c38b869f23e551fe1d482daa4b70a841f1818724b60ecaa36c5af1a2d192e14d84592295005e32580170571511643f848ca87b1c5c904542d91761134ad4914ea7cf232c46f8076a7a706242c74751917a1d429dfc1890b56163a9dec5af2e494ede219940ea7571c8c29c4869820a21a29d4d3bd21354176a8a907d029241729ccc3e509114d861f287b10766099485e454b8d6e16a42a5532987ce4ca29afc93b26ed4d0e2fd8242a62f0a8446283e321754c1614b9584a5a722742ec92d2a5d7141c49652e9adf6153a969d70b0ad94b3e22791a2a58f41dc12152c396da2decaeb8b6aa3130a242f59188a56f17bc144925ca53f02a427f5299854e5a2a5eac3d117a91b3636586cd11394a4e2cf8177079a4f52943c4452ba949be1b383f08ac7158c24652618982250e3dd95de8e1719ac4a146fb8e161bec32a46cf8c0e1b3a92dc88121752d9e5d68ca919e254fc67c4b3d97262cf45b35257a5fe0a6413f8127018a40d2926c8b5100130d62e7860695772aec61a8c42a48f103c242889c97f32fe42a28c10a4631ea40bc9543250d489e6e6814d20e5488e1338883209547ee2fc905ca3eb00740b55009900222d43cb50079122220c4004d058f161e3432a4cbb88aa44ca64bd009200d324e2a48912988f23049b04bb5877e311a5cec2972d76076a5b3cbb716162e745da81790b364a4a59ecb3d197634146878b670b3651fa59ed35f1926325c59e859b2b6146e63d787bb07e146b629a8518a30f22eca58513d864e41fa347c68f0f5e131a89ac65d0cfa493287fd2db0ffd43ee22b92c2a183131c32684fea16f00c4a1650adad0e18da570c7af0b211b463688ae08ac7099c1ab449b893613040c685910ac61952853c02b213b197433e86a2a12b22dc3ac5067865220325a1c0c71685418e44088910eb12b86570830d01460d5a82bd45b127647f483d9198a05f41f483d50138b3a05e4aa195209fb316641f08179212a54827aac7232c113d4e41b93429dcb03e41ab4edf83121ebc2d685909d9f166c3134ead851217ac3124e598526559271ac8b7234937ce0c386ec9b9b1eecaad4db59b6a387a666c5cf276532ce25d8e5e99433f1c766831b1ea1320e216835d27164f9c9ba4b8d8352519251fc049144d28f683191989477175c1024a2785be5112358c6b12dcd2896076861112ee25ec48488f904c206ac510c2090225285e3d896de93670a4421d80b924ad268e0bb946d2a5925ae82b9100908b11143c1884492d3109c91a496191825b624aed62d20f50c2e18580ff2e29255e32386510f2d2556414845e9293084c4a2cb95173e2e324a1c76d0f2d250642e96f2927b19442b6492f92f626942a3871701da4a7c076854712f625e447c89fb02325b8c05786df0a35247630b92e891a7115c970487791861c1c3ab47d38a8e59923e6c0f92c751d2e14d88768e43414c0b5816d037646b237ed3b50836207c3cb45cd81f648e425d92d309be1414641449f8cd6549a08ec0312c51045e08b825102391016454897712f2283c4fd96c90fa90ffe2358177121d0cde134827703b10bd645381e70bda4c52178c0ed2d5d0bb63da83f50769057631293170b99035e213923503ca4efa063c2ed16b223040ae8b5705ea10140638b290e4a53ea063c0c7080a0ffc19b8b5502ba2d5c1768b591182035c58385e70bd62d4c40c92ea818f0bd40638a77162e0bc459080d7160e02e419b8b5505da2d644608285093e2d342a2930f11e240e486789d52dd61884598859726c1127e20282f502ba2d5c1768b5911821c0c87b440585ea031c53b82f11642035c58380b9066e2d540ae8b5705da2d644608b5b27522d34391875887ff0bd40638a77162e0bc459080d7160e02e40ae8b5705da2d640b4840507fe442c15a82b30c921bf433880151dca3ab417282e311823ae475791a507ca4682202c2f120fd0ffe1788b2101ae031c53b8b070172442c73b42f582ba2d5c17686b716b10bc60ae8b5705da2d6435b82ed16b205745ab833716aa031c53b88c10e0e41845a68545080a0e6c1f28b31162e035c5838a3f05e246943a98b5b165259b422296a085e32304b4e8705215a45dc3c6919082bb057419b8b5482bb0bc459080d7160e031c53b82850a9222bc20282f507fe5c6405792cf16524ae459c80d7160e031c53b854912262d6c21582f1164210141768b59118212240ae83e506ba2cc2202c0d7160e115c2248b5b12262ce21ffc0c714ee15241788b2101ae2c1c14282f52e3234844e88b2921964ae459c81e508561ba217ac2ed16b2230406b8b070bde10145ad42f1818e29dc06b8b07062a02e41788b2905ea2d5472e85491a422d6c94c849e85eb)) (q (ReplayFast.packedGroup 6 0x9ac13985e9187634f60718243012b475404a47518bce09ac1398615048e038cb1a8d3d0ea231042f48c388ea309acb1a87511a7a38644428e170bd210d42468cac9c2f18542218cee9a7b1d4413985e704d6091c0718e171a7a386270bc613187534f6b1a84432efd1d46b1a85e704d609cc12294df048e038ca0286132efa1d4470d8c3b088633d23a8c2730bce5014b1a977d0c261864661963504e6179ca02977d2efe09ac12380cd0c2618546748aeb0b765dbc69e850b0ea220d441c8e209a7b184c13985e704d6091c0718c3b0886385a3a8c5e7112e185430c850b09fe1d44a318d3caeff184c67a577d8c325df42f48cc90a8a2bc2bbec6150c322ba42a28cc0ac6b179c1358273048a091c071888d110a4b6c431447d8f520eec1ae963508f94b5e96b866901295dee135827302de442c04a8242aef30a54b3257778092012c2e25775982a1e0c609577387ce1ec450b88010d12498c16c81dd203241c2997c8b7265d17de2fb920ea4270f7434f92129087228c22386e7108516063d48580aee31bd437f8654a9cf166ca73567d802600640538087039e59f2bb7c5450a8e33c2bb6c02f266d4e5e14781590bde4e5abb5cb290b3e3162bb4c46f118a5c2abb3d45b1b6d5d96099855aae8f5d1c0c6858eaec7199c3f68a58aec3427c7255047a09a411abafc1e3100a107a9d3c0b9274d5a5eb4b83b6a08f13b4823908894032064500574991d250e2b8ec7af0ff94b660f3971c93e322c4b6a49a7917e47624cfc4f10a350466149811891f722bc3a448ed8bda5d221ffc29301d622bc3058719134e267c96c895111f627dc880834502360464a0e87490092008c361865905c61bbc4f589f11332410c47288ed296a395403b943903ca0ffaa20d497208e5102baec59d0f420f649ef575ba1965bd2bacd03303b15d5e3338796ac934f74b24405d80c20172baac6b50d5e1952127c5ed049d48de4579236aea702e493e575181561b6c187574f852e459c120574b857a45543449692a997040c00f514f90ba1db4a65914eae93079c8f589c3292947862a4829323c151de2a39476ae8f16346db87b306e151ce39e8f86896f51cc25b573da7fe142472556c19122220c3fd437586ea0ae2b17c0c90245526e01f8d9e8d5319c4a1095148d4f1aa431a86a6a9330094a4c468b8d165b026b8d0431ae2232c19d949a973b0f4cb17941a802f005c5ce5257802e495a682c0171a091bee00b86faa6f7005c9bd46b1802e1ac208ec0170239208600b88209357005c4d54201802e0802733c0171ccd4bfe00b92fead9f005cb674815802e2052b4cc0172d315b9e00b96e6ad77005cb5d528f802e4a3ab89c0172e255a9600b96a481a7005c0695643802e590a983c017260d1c9e00b87269b2b005c6ca4d8d802e36329abc01726ad4ff600b93fca553005c9545129802e44a2816c01720594c2600b9308a677005c99d519b802e466a8c2c017230928d600b8a34a1db005c876424b802e092a861c017218540d600b9034a067005c8195037802e40da00fc017003d195600b8654ad630a8cb585737906a18da8e4c02b2392421a87bc8bd21ed5cd62488e6f00564842b3ac28d2ce95cb6b968518a98f1adc3d785a9298d5ba64458758aacb09c4ab2533585124cd2b71c8a72dd15b7621f96e2adb30f74b6c55b98e3256e24cbc661132d53ae15094ea85eb10fc17a536391324d8aa38c2df28e1235614a88d486bf05ec1af561f8b525b729ccc8b32c3d4d2e46093988eeb1dd49a54a0d903228326d5c8c521311eae14a8daa83fb0a44b2b407983fa01e22b2c7ab0ac95a4645996909baf094c6eb40fd802e03f299ac8a526691f261dc87c884470a3411155b1888a56c24b1c46b12c5271e2f489c68ca71ed432950d5850643525cfc423173d58ce3819632a8fb47f4a3e572d8a3e17ec27f572981f624b2b91c2bf1d054b3645c92ccae3b17b49ca571593f65072b87c6e1123d40ee81d8624ae1b1e8449056ff8f42510ab7dc02b28715bc62fa92a4a3bf1a7c3a451b7851601c445791dea2830624b8e450386a2220c13390ba87f722bc38b9141261d0e5e9eb89d3141e167c2818179070246da1cac3fb072a0e5c8e156efade21172b75c8a72ddd539607696d4a427592c90994e48fa70a443e956e988525ad2b6bc3db2dad5b960ac8071036143de35b90f6adc717b4ac2483f91461b9c41f41ab851601c40d55445882e098ca228418adbf0fa43c956d98d3e5a82b69c59f2af15b2645580c2ad5f2aac5518599154d5a8614a85432ba71c5ca775191802e22f435b91908fcf166cae947db8fb61f9c44e4daf855a19f46d7891ea20f00b4883569d9122220c3fc54e1805a04cc883d107210d464e45394e108f51aae00b881f10461aaa10cc21923252b661448287050a2b62421c5ef10855a2e00b827501fe040c0ef811d03b5597e21c8437176159666008b7117da54fc60356518342069474b563b9a9211e2a77c8b129dd512645e944881df22cc07751df81da15148ef95bea94b119c0f394a4ac5b1ec41da5629914a188a981c027260553cea798072aaa70f74aa954438d3e510ab13c3df2c3b0a34b2b5055a0aa52b23a3c5490e8d584e0ac965881df03bcb0f51b7851e46dab00c2a11176115c24555df9156353aaeac8bb2545574e0bc8d50ab9b) (q (ReplayFast.packedGroup 6 0x2241874529893e14a42688dd08a53127c29484c91ba114a62948de71bda373c32c85c504e60cc46a38d2b2eee0b8c31e94748a53133c6e8449f893e14a46f387f709aa19a415c801304e605bc1988333112e221430a86190eae420c9384529896209cc34a852906662162294c695096214a442cd07f220a1382294c27d04d609cc19881270a521a54258804109c114a61398331093e185430c803303aa48a402080870c8e0064938450d847a47920f6c1ed12c50ade13984b91bbe217415b83758ede5bca139c0070a5209cc8ab95051bf509ce00382731b7d0ade0038dbe84e714a404a888d04e6372442c841d056e4834334804102de0ae469883150022005401c95232a2a39046bf8e631ab636e469f8e310926012c099821319fe23a4b7d42b7911a09cc42c841d1b9214a425c8ddf06ea02bc15b850d22090ade15b80290426233c6f386a91cc636e469f8e31092e04cc157808f2eee484470f48cfa84e010483f94db1b7238c418a95491ce50dd62948cfd111a09cc42c841d0a5212e46ef8375220a143c286c50d06710dd66f38045093e1aa47318d5b1b7234fc7188497007245ac70f83751ce626046d09043105a0b8c9ce875d11370e4c1b748598a5202543a888591bea1dbca1386712d260ab415b8de72a36010415c8d31002a0dc41c98d2b1bb6351c6e997771caa125c09988ce90b314a46fa849f0ede5c1a3a8c329221514a658a83891b91127e44d8dc2800f226c003837f06fa14a424f91bd1ad114a604a8d7e893f12e46ef82b70fda199c24f84db0a52133c8ad8d1f10b235bc0cb84d51afa012c6b68d730572198401c8a330222350224fc2b70fda108413c888504d64754a13849e800f0d6c158889b111a09e41358273162a05440988381000e37f420d8e2322ae509c70d8d2f0ece00944708de72d260114171804912321d440ec807711be410c9ce835d16712466a138d2f00920b8c02284b91bbe455c70d84970fde456c33b8859032e1944710807711be20b46b88da691c312e46ef867102a2185430c87ed00820ae4009803911c219dc42c865124e12386a138279110a09ac24fc1d92a75001e58a838102a20d6c44d827d04f209ac139889311c20ecc7088671000e379c70b8e091232362c24f97029233226c8ab8e071a3224647004d198ce2548c24fc0110571001e44d83811c22455c703827d04f209ac13980071a32380424f89191c11127e003889b2a62352c01484b91bbe19c442e86130c2a442430387bd040e34b401984d70576127c6ff8315064e383caa48da49a5b011444d8d2d05c636d40208dfe9a33001c022889b0972377c68c910909a21ef469682e3099236d46ff4d198d2a12e46ef88851126200488448e1962a0e044708cfda84e37d2470cb1519fa379c25c8ddf1a32528cb4980411a560b8c6f38d2b1b9e3774024865d2d1e2384a4c4d19870237d267ec38102a20d6c44b827d241a19a4b8282b9209600446fa84b91bbe09e413594a303b212e46ef8279112621743f6879107e2193c92f4a7994f629e42cc8a7e962b02546b24a2780224daa44dc4b91bbe2c548ab977d0cd2483444d8897111a09f44428d2b1bb6125c68c8dbf0ede46f46b28383004a04cc6b08dc91a8e2174af987eb1bba289cba597810569289e1dc827911260ed46c1836f055a0124513840711be33f46d14d19962a12e46ef837906ee359468c8dc89ac35df46afc66909512c56bbe866921ca0ee444982791abe0af41da977d241a221413581d71ac234fcac382df16220eec85d8b149ac35df433482b90072005402093410772224c13c8d5f057a0ed41c3837b070a35b46b38d411ad60db4193833307ee35842558d7ca68305bcbbe4d5faefa05bcbbe9341070e0e148ea8669112e09f46af8d6b0d125e0619382b920965dfe00882d8a6835df4334889704fa36848ea86891afe0ae41c180111c464d0416c577d856e0e1cbbe96931be95df6bbe8893077222143fd8279057a0ed413590bb18cd5df615b8379057a0ee46df8671112609e41da876f28420dc2bbdc80305b5561e70895871afd58d603880beab0f068469f4d319a6200b40138d1e9a6335b40128d30aa47185c30c89938d0e131a48cc5731232264ca1450c58062059270ec64d24c524662b9905e90c7044465747519a5e068c70e44b990c6509c25c88632d26379c86282e31a5512e686288630cce12e43a888850c2609ac30a90bb2cee0f3c6e144b98fda1e5443180411232179c327865121721c0c25c54d382b22eaa862c7510c26185486252d7aede330a669ccd3180947065d58ba70b322eba862cb71180217ac5ff44b98972147a431c885111a179c48c886310bd24663a889192a45218e3a889192a46223444285e71a9a218a48cc7510c26185448c94d317552466309861512311d1e38b8543115e486c86287469a7b151464e47518bce09cc1358d3d048647dc3a84e1981da1c5c37391c09c2f09e413587eb22b6136c0eb4d8580fe007a69ecd3d062a4b5a69ec7510bce2214309861704d609cc44986151a7a33a461c8cdf01c644ec22a845b0486322c6528cef02a20a54a0b8c6b17fe0f3cac3897712121f9c5a98b9d19da0f9c8cb95171b092e7614a85990f422e7269ec5e704d609cc70b8e191a7a3102a6fc59919f538663a8845b0bce5dea70bc5e70c26) (ReplayFast.packedGroup 6 0x5cf67c883811de12cceaeb8b32ae23197432c8f96ae173d047be831b1d715c261458a8eadf72bcc1d9534595e64a0208fc02f2256047a6b3c75b03b1029e0539344823f047c6b356f9986a147a938c5f524e15ba628c851f0bea5462701caf3076d2ed62fd930496570a6c72b4b27964e0f645da4b27964e2caa36ec6dd0ca9075e134827703ad126e701849b1ca1208e411881f2ea91c3e332870ead77287485c569397ca202460a568f91521f52b3ec8ab1142343a973c41f103e4b9ab1cc66719fa1e42b04c89111061ff2888c669222147be68388589fc3225413b85929fbb1b744d54fdb903e107a786cf0d1fba3f847ed907523de368aaf9c85b0cd61c3e366870e964f0f04593545d904a5172413c6cd104d4eb628c851f09ee181a3a9c8b70ea5359e01793ad1acd35b64608d6c9453056451455f19a324522ae0c4f51259561e14796d2aa9321fcb745547aab22d5a898d515002a44c2817d02f20e554fe1b496f2983316dc2724b77982e2ddcad28c18aa77007408355239b660b52a8dc29904855416444840b076d53f6a948566a933441428e548995e618f2a3fc05b05b54f2e43f841e806b021c01a84dca73b16ac4384d478906351a068c0d121d94dae27084e70b5258229a0c8b50ded472e15982b50022472a704c0d9291132de44682da9697427cba3491d969632e23dbc91d0f6e1952658ce09196d2d2e5a5859b19614cee5a18ca30b36329a632ca8b15ae2baca9f8af0879b31941e68cb6a6732bc45778ac52bae2b3299bc8c30eb14b9e4118654a5cb05a41508b14a5c72b7c2a18aea992f3f8c64b52d590425702969c5190bf65462963c5cf2a314a560a391488c5308dc31482aa986b30d428c4af38f721ed432a440d88ea0c24206903304fd29e65798a78a5232084100c2010bc51fa636b863c8fbb1f743f4863c81ab035400f4d59852e356292fd559018d2d163f187f50c790f361e68b44a4af028c083524d852e09020e3c1bb038e09fa923c4870912099c96a40e5813a0392908c8b72d4a21828e5c64505b54626348947ea2b716d43ff5157a0d21c3a8aac8b510c144e618a910aa24b45ac09250ed85b64bfc81a827ea1cf22cc11150af8cc24ba4504508d84de099c1224235911221fc3fd422d846a08b413f5081a10210f421d8bb0a10332b42238b98a0ef068cb4791071316002c4739498813f027c36d91392e7a13fa835c8c5233941a6b7388588ac722ec2b15053909e33f2351c65d0d45413e0e781bd1a3d40fe0e781bd04fd049e15281269ce7012433e904e9b1b56f46c641d1837e074413f4e63916e1e4a720d2ff04fd38c60a0801e9c4720d441d8f9084b3079c40382589c43014caa34e1b94ee05645454e17a24a5162708c8211bf1383e81990809c130f046324e078402178213dc26904f6049a700c88111221d5a102c20504fd06560a28194878b327c1e28c689bff09bc818455d8c821aec2ae85b909fd37f605480a51465025638f809491d3516467f88e89bf7258c1b84df98dae13fa6fac83b0c6d37b636084950cbe1d8484690889bd711c4355863c9bcf148c8354ddf840213e40564ddd824e38ac0a793fc9bb707fc0fd801e9ba7099c94a4dd188e6061c13f4dcfa7ae42bcb624dc987ce1ec42da88b5249a1ff435786b51a0a216439497729b8701c414583db252207f26dfc40720f936e645c85ff0c5d36ce02f805b04fd369e2a18a7a9b4b05343bc94aa9b471d84bb24863804e218a6d0c2e50c7d362e32d903e9b07164488c818d02d535fe1dd89c49afb04147294d4788de0ea41d38d471ae7029c13f4d71850e0f441104d6f853607dc22582409ab709fc97f8d5a9adb1ebc2d488009ad71eec0c99469244e007c9fe81ff04fd001e003976880bb001c02e4d69800e4cda6b3c0072ed91a2e003868a9acb001cb3e47db800e1f6a6b0c0072e21356e00392e69ab3001c96346cd800e1b326a5c00725a5351e0039246802f001c00b4d41800e495a390c0070e411f7e00387de896b001c25a4d3f800e37aa698c0072c7134be00397089a5b001c6ac4d2b800e5aea68fc0072be13466003970a99fb001cb7c4bf7800e53f237bc0070ded2c560038df89467001c83b4a1d800e36ca4b1c00725c5246600393ca828f001c0a348e1800e4cea467c0072671227600392e4912f001c8e5434f800e0d3a449c007143922360039154910b001c8734859800e43b2406c00720d11dc600390528c7b001c44e427f800e09fa30cc1e51012096230bcb171802166c5fe4005801a001405e46158c9e1dc493183b68c271cf484245c580ae49622b7c43f243914a62a48bf689731a0448f449f8fd61e4a15bc111146509f60f3918884f3137c34386b884e7192435c426b8652203432390d281e31d8441640958dea1d5a022c64f0f29001e13980951aca0adc00386170c2a37d46df856f1bb6125c3b080f11a56483489e80411a9a379c0228dec81e3185c13e8ddd04e6108404a8d65056e12e413c861304d6224c30c806703460764b248b4316aa4884a2480f084fb09cc6a6827c808b127c022882d1b45127e4c08e711b9d09f624f80951aca0adc003889704fa185c30a852902de41fc8828de71a6201142e282bd055a0d5c6fa8dbf1bda34ac6e7865b0ade5ddc70f84911bb626040998761123e20b446586bb1b46)))) (q (q (ReplayFast.packedGroup 6 0x13c46aa45d98bb200b40158eaa9c2f46d48438ebd1f2e3d143618e16a36b262c4c288ef13de02f47648ecb1d6a1cf4a4350c1853256846b594a88d170fd41f587b1284e3344b4e907f29b656b471580592e2e43649ab92692fa6053a2eac4dd218235542ea868aa1e70ce4879831310fe106caae926e961f4eec58741b183620a3c8da4da7a9b64d1c6d357dfacea20c2beec4b50de20d3abedc04109b9590637b8cb69b4f5cbc83f94db0082590253ec8c11b6129d653e8da714e9583629d8539278a099c13a960cae0323043d89700ae5f00cc8e980412e5d5f6648481aaaceb0f3c1ea8b429fd33fa455a46cd88e61ec4366486f90de59d2a44c47329114d7e9af93c4afaf3f141bf8f8c99335f5c7e283871dfd09ee13d851f0a32397c31e85d509fd2e5e8088b9719315df67be8eb91eda3dcc7bd8f6f0cc21cf4bbe4ccd8f72498a4cbc5b720f633349ec46c99efa3ae47b68f731ef6265c01590f10cc21cf44c28e6f0d9227bc30d85210c263d0436d95190156147cb9685f916cd5f5e1708ee9070e3ccabd9d7b30671523628f948d01ea49c2beacf7d1ee61cf47bd572fae5e021abe9d2992df15f462b485cf0a315f1e444887f0ff13fa661d854918793c56be394569dc33c5477082131fd15f3e9fe8126af9b3f1477f97cb87123e32be4c89111161dec39357c7ae7e5462963c519258e147abe2d2710a3d09ce3278272a39f173c8e74bef84de412a5eacbd517de318c1e48b42af872fb4603843f16e12e5e2a18b96ac9f2eac5d3859b160d2fe6491899517472b5c52d8aea8f931f24b278f7b0f8a3dfa554cba3152215145db452995522fe455494770a515f06393853e8bb33af40148ef28ba317642e88516af7f1a7c7bd57bd9e3a3ba41c08f32af7737342db5767a7665d9a04ccf9d1e5e02647d7573dae7a3d6204ccf4d01323e928aec01522b95ee6a2d869328f95d4e7e28eff07023d92b05cf891f7a0e2477d48cfac16089c467570187ca5852b5fc265048137ae45e8dea9b9311cc6e446138cb2184ab45c43b2ea557860c395e087f7150c1fd439791560e5aa52c2672d15420614394a49a570a5c6954b7da1022df26c6c74d1b1918563bc861487ff15241ff562f81ea58ba40ad6cf1029552e015954a8d3700f434d5335a66a370282dc32920b559f6454967ca1bb0a2486e45f7917217da90dc547243501e640e8078ac07101c32483270c8e580c188488d857a22326d7c6591b5d28961458a24a88f0a14a23532d8bda4cb2657c027195d24d61e58934872f0f641cb54a58c1a52929f1c8a927c541e63619078934711ac4d146fd83ee1bf2639c43d18e54b265f092c8a40b22a49025569887655a2930d2611b6d3b4632e8ed0908b228442254698f7651a298fc4332e012fde14b96be8d971b2c5fb433f867e4c7cbdbc707067d582e862813f119d2d265a4960aa257004c89556878d865a1a4cbceb91ee63db47b78f7d132e3dc28e2c8c5238935960518d64af6b59247bb57b3a8ae14622ebc5d70a3152f646191da94530a0c514539583ca4e5265cccb9087252f2bd8d03507655db6954924c8d371a6caa84a3d899e28f2b05cc0517da0f7c58b55f589a228f2a5ec445173532e65dd843719714546656844517312d8e8a885e496670c9cafa451196c22cec5998b62879b14441e653c7829209fa99acd5d05be349a5f0cbe1278d2f565ea8b169a1752f49769088985f04ec4744bef87b60f0c5984be1a41a30ba5b7c01d03fe342a1e3d60b2eda2dbc5f79335078d2f4e79082e11f190f1e5f08bd3078e2f9abd7d7af086e10ac64057af9736108c5c857ad97b6305460995d717c94c4698881b4af5733d46468429194d5ea645087830f9d5e9e60a844516e91b768c286dcac172e54b0553c7abfa0932617d28504992f2e1e98bca985b0eec5e04b81a28206242d684d303bd2c969e38b2507a230b23dbc7b70c792df65c08b7d185d5e962199334a9eb53d41b657a3916e2192bd0c4730e9e1bd4bb88af312c60edabcfc7252cd95e761eb83cf18595e6e6d982d8af331acc32a440b881634b2413c1f9104d5e5e99287f8af2b11947b5578b8d6e5e2abc9ccfd266155961ed80eea67b222c4324f39a76618542b64ea582f24cf2413c2712aca07dc4134b81887210dc5c04e859d0a3a9416f8f389d0b0b941708e8488f722b423d4fdd91123f726b5c4731ad55bbeb778464ad0f1984b4386eaaf234ffc2b5945caf1f0af416b888d9aba22328c8d4090f1a4642bb3d7671b993e167a18f871e423e0c04c8f84a613106c1849308a7cb4f945b8551ba56616da0fdc41d03f637ec20c4af581b22bd4a8d578d8cba50d4350578b917a418c400578996a62d542f48b5aaf0f0dc471357858ff6075466856759a5e4e6c32a4d9d8cba36742514b4987aa0f3c1eb8b4897d705e4b3a4bd797ae0f1c5f557839f663bdc1c08f5eaf0311c413f577f9e823dcc78f8f7101323dbab7ecd0510c12dbe5bc8b6b078e2dba030c0610312131a737d6fd1cdd5df6737867b1b3939ce1718e72a5d30ad415986452efd469e32291a68baf13fc2eb851e8d934ba487840998d920264291946f1c495dde819801f0ee2076abb9c4730caa2bcc4b195b497e73054b268bf2aedb2f7c5f983c718355da67c68e8f05c63c82ba5d07b16595d1e764831d1f85) (q (ReplayFast.packedGroup 6 0x3ec4b888081a84e3ecc01590871316261c4c288ef13ea27bca2c8f49227a3e1c82888370c821e22021c04316920ee40199165010e0154b168bd4808701f47b983f507d601f4021920d1f5d010e3d8839322ba44ac03e8ec31f2600ac6d384e90cba421c4c08999119a410c4d7803320fe48a4b979165010e40d418a864909a216a479383b7008645247cd8e29216e55041b98fa9059e3bdc29083f702661574893969480fb010404084db00fa053c2478081067e1294314915d09a24f1413d803320fe48a48b28087020232ec338805500a6431429f888324ea5b042448b3514e2112464c85492f5909ee314852104f512960a784a500fa123c19f97de894b053c03e8da71eda3ae47bd802b0cba421c4c588ef094a0424851849d0baa3d042009458894b01f47b68f7b0cba3ae40159087130a27bc040814f1b4e0cfc895915d1bb23bbca6d8f7d0e7a42147a086db2e5a497a0a7c14f0212020403e833f0b7a536c91484a50ce22d24b6084d11cbd16f60a78109010201f419f94db094a2d2419f85af2fbd12962cb84d10d91053e040807d09a2053c29084a5006648a4043867100a65b0429f44a5969209ee7b68eb91ef63dbc015865d210e2604466954122ca3c7a0a7c08109a201f419f814f0f7a16bc294827b29b65df20a7c08109a201f45a48f6d1d723dec015865d210e26144f7907f29b648a418a977d1efa19c439e86370f063dfa040c4a5010218a4b974081a41a536cb9784a5024e01f4951888121461274aea95ad1c56438c04084dd28b60ed483f922927fa32ec22486450c925be41b78d551b06053a266c27326611296b97808100fa135cb9784cd01f656b491c960f00fa12922acc03309ad1336b97807d0102133426bd1d3245219c43ff44cdae5e01f46d38b491eee3db475c802b29b63df48788981131626bc47784011eda3ae4015810928b200147a086db2a324b1ca4685b91eea59242b88558894b2d24bda427b87aa0f3c5398b470a8e2d0203ecda7094a1a8485184cd11820a94246812701ea11bcad68e2b1aa60cfc03e87e309ae134436b94db24523f2c13d407d81ea01f46d3833f008216f22ead7510892515a2ded5ad1c56354c2de87e10d6a1abc36992c909fe208444245bd89ba1a3c3fc86d309fe1fa42de851f0baa173c57047e9ab7a33f2369c6d30fd11a8625284cd0fae129426688c10f7a369c44b85212e5e1fdc3f784d709a2233c278803320fe536c91480871b62147c32b80430c0e115c350493d975a2a2c2a48baa912f457489584a5099a0f942378da7067e5cbc3fb87ef09ae1b5c6ec89230066536c91480870bae192444b837109065f3439e96828a4f16dc0c985268c2b24f427f44cda41a129430a84cd0c5303ec09344cd894a369c26692a52206231c1548628899b457430a84cd09a20fc46d384f10b6e064c3dd8526919f45742378031218a021c14d8053119e14fc441919e8eeb0e247e24615899a134426b83f1094a11bc6d38615254a440c46382a92a6a34d43ba95ad0102049c07a85070bea49c46fc8d8f0ca218f42b383a51bb91dd625292a522060aa44638da70c534574895846f006641fc6b48db1089228ea30acda70c2a129426683f10b6e049c07a90a3010256b426887bb0b2a5f3c2b0814d09fe38746e64615899a134426b83f11b4e44aca6d92290a3e191c8e784fe899b5f6c6d384cd094a14d4093972e899b1294bed83f100b21334b97808121460a94a2d8d6b012652a2252d20d094a0fd41f587b10772369c03386152b5a01f4040862909ea55cc00f87750b2e134472f93c52ce20edc1b38be317da2c5c5fe842317d51dd6a1386152b5a0fd4314957307720fac25295a12b461ec466886172cb11a2e2b08ae08c530fd430a95a3094a0cfc418461587ea129419f972f0b5e153e6008c030a922a82252d20d094915366fc8d8f0ded149e9e28f390b2912961fa84a50b5e4a64b9744a580820fac23983f51b4e0cfc29384d10b5218a403e80810dae41fca6d92290c8a195c32484a523ca37646bd801d2e59129618a84730dae56b471581090fde1fd42cb87b10772019c2ec851f0bce18543458775003a0d9c13d888b25920a644a2852109e24f14303945710c210842a689ad135223bc4c184a51d7a51647a2454d8a9a153c45792c51686350c0d8494589fe17e45b384612022597c5cb477588e6007c9fe837309f202ac6a093f50c0d1a2e28f85d92b5a38ac0848ddd029e0a6400f808909f202ac8da8607094a20a475e8f9725de3d1230ac4730b9e1dd4a33868b168a185400e914c8daf1b4c36b8b448c530fd429384d10fde165c3de83eb07720cfc8958d390066536c9149165010e40d428f86570c92010c02985e717462fe4bb7853f0d4218a49f946a18bb25f3448e867b13b223344c089e5210e1a8439e8f96923b3bd47d083891f051a2e2e785688a4f0fd41f587b108e60ee46d3833f00ce5cbc71595ad010241fca6d9229284e147c32286492f8e33443fc85e7113e1a2c0a894a720e635546a995a10502149c1db8b33057a5c5c19c92c105ce0bbc59e89332022275c65c8945172a188c222891c8d170fd41f587b1284e3344b4e92290c92195c32294db0a3e41fc18a972f2b5a020408484dd00b2369c34583b71dca43042ec9269003e0dcc04480ab07ee385a934d2270c0e) (ReplayFast.packedGroup 6 0x147c2f38e012c9215c45f0873307820c547be8f6d23a619845f58013210e260c4c289a913de18dc37588290d761e4c554972d0b223c3413291230aa2395c56b961914ee2bbc14a96d29c530f0407091d29c4300749ab4e1d89e2181a70bccd90a8a166465f4df58cd21ae26a0c5130b41069689081a51a813776446979a98fb1ffc96d81dc981306243db886f1122302463e4dd997b20eec5f64dad889a2f0a030c06109c5369e15096429b07099c8f34d7b898601926b5c2e52e8d35a67bb8e9705be3caa6a0cf772ca23bea69ec53f0206496269cd1231ee534d650e86549a1b1cbc082835896cf39d417282df1d6529fe53f8b6716c1336e49d84e299af3e5c7c0831d1d7932e67cc8ef307023d6a0d2c1a9034a39f265ad5b522852fe6013807297d7009c0168e7e97bb516c2724bbdaeaa1b5436c880c8ddb25143764b9fa8b6137a5cbc071051647ca5cac4e90ee1093e37388a3049d2d9e2a28b4e968f0f5cb354b3da20a139a58dc74d2ee21d3c6e08cfd1efd2c462f493f123c2273c12b89c123d50f06882816f09cd09ee13d8b1b07822c4213dc3d904f5216635a87d88ddb24ec376807a8fb31f943ec885919fa5d5a59bd5d319851a4621a916e8b1b41cc49d858d0b1e1a443764b359cda0b54a2d82d703224e6a593c0b913612c760a4841c961f233c1b9408181022c3a245c2a51182122a24ec3d507ae127258cc7270a712c4e5dc8a930a922ef2581d657090232d4686441990461062572d65f22a12b8621c8cf48bc35e242cd85e095535cb4b7c4a71973e2e5463f4a6195ae34f465349499606252457d854719ad25262a1854915c925162d48db6912f19148ac47f98b5201ea204c7f91a325d521d1c3a3081209fa413c8270481221e67a90d719cd1f8e2cd8cde8ee3079c2e446c9897a29822f0d4f919cd144613696be882b08dc117827e80ab225c7bd40438086015401791d282cf00b47a940558a22015204cc8210bc1015608f809912925cbc2d78055008623046d8915d218a5c04bdb942722d60cc41949229091a19241318371082e031c4a2973d147624f42158159191e021e39e8f0080ab2524021802f22ba0154071816680ab0264021802f010e01548ae811f082a58b4a1392290c920dc45ea8204882b2524b9797b7013216bc2cb8043005e021c029805522ba047c1dc87f50fc60fac23983b70d920aac13f91f722d648a43b886450c8e1054b7e8c6516ce221c7c38ef72cbe350a443d0110a9232e23b8c7b1076e58f49144527912a221c3fc4233846608ac13f411f808600bc02b811f010d026602080990a23010c08fc0db12910266021802f01320fc4293811f2f6e040465d848f010e014c02b8059015e019c26e859715c2121c24492470502098c43f88830a7e1dc45548a71166a2c9c075811311e240e486789d522025b1c17797a7083a0f542884aa99ef63dcc554852895c3010c1f88331023f11bc8958043023e44cc9d047b986fa3d5a293cb4901320fc4021802f010e015c7b6894906623dac18a8f7b0cba3c7c02c8f6f1ee6038c5138eef235626044c288cd13de38947b885090a163de47be873d1be90bb699985b68133252402180db129211cc021802f22564574043903500ae0bb404c83af251e22044488489089234b204cd2290c92191c0218751284e536c4a4802f010e44ac8ae82ed0f72038cbdb8a272206016426e809915c22c4c1d2837329a2149a589c05300b24f6c448853f0a525e0a570c05700b238847c285291475026602c84dd144e440c02b8ae1074a0dcca6885271c4202647c2918714762aa6571869f15521114581caff1a1e151466d45278a4e13fa570c05722065eea51dcef713b30e247d947b9a3ee010a176c043005e021c02b912b206a457418a83f516920bb41d7928f1ef63db41b988890f7219741988f6b13b2289c37d8eef23563df44c289ef284e1d447bf8f410d8641424ecc043135b1d449e44949a216010a4a2d7d71ec9233e0a293c6912f1cf47be47719f0e3dac5e985288daf145429f929e8d93038c02146a187ea0fac45f868f8f621fe2314c59b18a1175658c8b031626244c58e45cf9d7247247b645bd8ee205aa2aed4af06e6104419c44d7a03a1dbc252c149028a5e041b7449d877a2cda13dc3d5077e2f72102ceef1efe0e047ab412780a2049a0a7c46f0906112410241278cfa0b3a07ad54b1e8102061ea83cf163d01f645894e480870104021807d1b4e3b0c7c9802b029e04248518081093a17547a494db1f62198418d8dac81034834a6d814f0086049c07a90a31c56042403e8f9309223b0c0158081006641fc91484d12e2e5f3c18a86471f363c9c09690f300a244f44748f4881033ebc7c98fb10cc23b0c7d5907f284e0c547d987c50101053e8ae912b00fa3e4c761802b1b4e536c7d88661210e260446689af2e5e13447cd922922ca509c3238f271f66550429084ff1bb2147c2dc85cf1dee41bc7d440898fda1332021c14f077200cc8e98b49245219c411a96c10c8e191403e8faf29b65c4483f831509ae1ef40218e2b02123b0c7c9802b1b4e13448438f9b1cbe262c4c1867b11de234489680bd017e51641708089040e3d2479384ff02d20c9cb8b91592612147c2fc8ef712923e1a0a7c043021201f47c98ec31ee60fd43de803323a641fca6d8faf062a))) (q (ReplayFast.packedGroup 6 0x2be2714c1111da1389650e91c69c3b4e1c8118777279137fe04788629bd7471c34384de937326e4a904d8dad6e32b42118c909ae74f946004d699dbe41cc1f64c7d994e31f421192f7191931d60c48591110231d2570cae1194d358634f87449aaf1a7c85a4d2f83f2177a696d7bb07e5347e34f93e298fb329c21b8baa98eb222444887b6985f408c1b8818303b117462e893b2955324f455445d1a9a241f2176c5d105d9308667a8af118b633ec67c869f26a52f2e1b795bd1ac12eee3868792967f2eec2168b9095ab222444888950f6d1296252837095931b3c67a4aa9975e2eb45c38b831516251c5b8481d99ce537c67a46cf98da33846468c8319d119366c686cf103a18f2213cad5084e2a4a1e3d79d15910ed6322864d0c9e55449a240d3975602e45754007876a1c1c00380d3078e16d463e46ff904217921dac0d3076a16d400343c78d6e034e0698707185d034e61794d7000e0f1c8a9829701a6459c315824281a730bca6b8bcb01a6001c1e382972d66319a18bd62319c1034e61780d30a260c5a1e3c3c701a6569a1e3c0d3250a001cabe80d3000e1d5437f86f515521b7c06983c10b2e001c8e28c75062e3084a6b931d22ce374c00990312772119459f83c697af2f5c5fd4cb185264e9a1e3d1c52a92418c20e9265078d31d68b58c2f81a61d525e5d1c5000d2d9e7238d910ca92c6e0c48d2e95bb2b741c3837b1e0d2b7678983791fa12b265e58bc49513017413f80a3003d20ee65883bb07a631d20ebcebb1f0e044474740d3800e05bc0eb91c501a6319a0ebc16f0e0e001c6af816f01a61ccc8e991d5002600548b38dd303ae40c441d8a892e9d20eeb4d8e011a72001c8e287331eda3df441d8be11ed621dc4499177203a57ea032d03300c9034e93287b50d0a034c7004aa995e6499254ec0a31ae51b4600a927a8d63147c70e85188c57037c066903283ff347c9ac4007800e18ac0ff85af09cd18ae368862b03fe0c5a315c6b10e0e001c46186b10a2618ac5f092b3261a07fc2d384e11eaa4cda358c75503ff001c54e81ff1592123c3a686f50d622aa2564c6d103ff1ab40038a9d091e1d3446192b30e061c1cbb883c1099e11940ff4aa997aa11ccaaf962d031618ca54ecd5f000e230c3ab871f20c22276be2883d8026474a368c6d11691161e2c38d4a8db746143ab46d1891e001e3688707000d1b469288007800e1d52351c8a5107a58a2340cbc901de2f12003c6b7000d18ce45e8deb1a59173e7c88f8f106a3e2a1cdc2932c51001e0038b490736231400390632c2a09ea2a8ceab02223bda1cdc39b000e2d24356874f0cca1d3485d82652f4209ea285cf011dd60c6c755439b876a001c13d94c90b6d0cbe5538a81155a5e9454d40078736001c8b583179d021ccc34086a2800f0e6c37f86f50e0e15445f086950e9a1d3c35683c12ee2133c0ff8421062e424cbb9916b1a72001c36d8f6d266a3ae4bbf8f41163646fc4b18cfd0a0e023c3318eef1ec608542e74007a2d65dc43a6874f08de258c0038f6d1d1a3c7c75c8f411e4a2c6c7ab8f75055a023c331813b2e690c5e1cd874d0e9e1ab438383c10dfe1bd436892b5205a1edc2db41ff8e0e0cbc0ff8eb91ed63d0418b863283ff1b4444e826f03fe40c49dc432f8e0e142cbbf86d1065e37fc44e439b87361d5236dca9d0f562a745558ac915310e6e1cd816f0e661b6c544cf6d1efa20ee1938e8d1d7241e47a046dba2220e6e41d8d390aa23ddc0b7866906720e6c35684cf1ed62f8428f8519015645b454486db2a3621da36dce510db52a2645b932f0bf241846c746db8a321b6c055851f17c22a2498d96cb1ca613c400f831304ce181c01e92ce95132aa46324877ac322b74544483b8e6605bc18a85511eee133c7b68e8d1e3e3df47b58f731ede009c8788981130a23344f78e250c6e3dc441d85091ef11a067b68f1f214e3dea1cdc755073621dc340844908ae231470096150d661d5c8c290bb04ca099c267806505362d9c3c991d3002a5be41b68d9496cf033c070801f1ca216da340c8c52176099c8188f6d1d1a3c7c01382ad1efa198424886b3099e1d5c7b98f6f230a43c4340875d1302233448f8e250d863dc4ba88f40967f2d9c7428317167d1a8e3518eda97d72ac40778ab896d300aca674b6180562d1e36194ce967f39ec17282df1e351a8e73c8ed5004e3ac433e8edb0d463b52586c81b08b92aa6969851e94f70dfc1c48f0494df2f14b268bc893530a1453d449d85260a24537427b893a09ea2a8c5510b2e1c1c1e046339eda37047468f1f1ee63ae47a084911a32258c013804922463dd46178f568aa3165c1dac7550d6e01042a883c1216221dc2a8848f0c6655f41328e01165a2e7c1da48778d66154446183c110ee3804a5e809520c24acc8c284df1352355cbe280372b2a126c00d8992935315441e0887709be42c48c288c30fe20994700809520c20c54554859113260064be2873320ce26a2554c76d0ef2081253fcbfd162e167460245679a32159a4d4cf7d1eda5a1c7a045518aa21bae8ea81dc8d773f6c196841a8aa31adc2a88f77169223147008dab0d76516c02084de8d772d24b0a8d6904f515461e0855117c22d1c5a4966b02020e6c4628cbb08920f545b48b3f16c22c34489906114fd154602096490d66137c25d8e2921ca) (q (ReplayFast.packedGroup 6 0x543a0d4ab0c9e52ca367c01f1aca2cfa365c1d500851a8e73a853e8ccb11c41b6464d85fe2cfa318c01f1cea57020d7d4db035d174669f82408b0b099c3f84419a3c232a21f9c08500850cbe45c920e83832a6454d95d7155906be0d7832f0fee0704199910306a316c41fa432f865e365c0e0432fabfa0ccc35181c11a8206bc0e0870d0d46440c2d991d515ca075c70d8ef084a3099c31841d393564e0a0e0c3352bfa070438681af0cca1b7c1dc81d30b2e1fdc26790f9238e1a0c13991a723aa0cac1998a3523a600541f983e30b5646741b8889f288a0cbc72f825103f20d44610933915ee1b3c2a4892286a314a457b432f8b2e0cbc5548c21136a4ce2197c5972f5a0d4419743f38ba20fc21aad76106dd0d465bb85490b09074e0d781c108de1b2c38683b90d461fcc3f083e52eaa36c4195833323a61234008801304ce0d541a8848d04ca2efc237864d21de074c0b480c7110e593c176c1591611074e0b48d8112923b8454541c18e1a06bc20c87f711921994267908321f2471c34182ed039a07040e983ed291254148158bb508c1074e20c81af0cca1fdc38688c9099e420c87c868305da07340e98197238e469c3428273104e2b947478f8103ae3e44792966085db16dc1f98d2d27b20bb4a4446cda8ae583220cc3330d4610641f381af0fda1c3435791d50656474c88b8015249a1bec572973d06da1ddc20e4419abfa0ccc0d7870d07d61a8c3f986cd0fda199436f83b908324754239869524c25d54b058887267654443d584392cce5cf43888962883306bc35183eb0fda1c341d091d5065610646c6973c8d4737ac0d746a18022474a032c065003d06be35081af0666440a283d2c316f10cbe2cb8741065d06be19995fd066a06ba128d38d25d65a8a0d7c6a1035e467444189610e1a09442738597039a1a8c9c696a30a0e24b42948ae31cf6251c49146a38d4206bc12886a30e1a5b7c8ce889f05420f8c4b083b926721d043e881cd27a20db4bc147d199b63ee23a0cc052f5a0a4c31389d3141e55fc3e887a317b11a8ea958d6e84a31a840d7919d1106227c1f189610e1a1b7c1dc825109c2139cb6f84b11276165c2d58741126a0cac76883531cca0f8c3518783088a251c5db46a398ee343c3518c5c926b5dd4bd38f908e831b7c3a0854916ee0cac7688353126a344c2228b12926b3084ad28bac8e831614195835315de1d04ad28a0a8e832b2c57f8ac10d471a7c49a458595022aacad28aac84a31a840d7825105020f8c4b0870d0dbe0ee42c286a30e822ee44dac44503ad1d061dc896107c6467444f86a30e821e0c67889478d3e5b7c7e2474198262f6c60897ad0f464ae49ef8bcf2e2a284a351cc1518ee343c688894715a24ae462e458595f21d0495c8abe84a31a840d783e307720944140c59709cd09468ce889f12c21c3436f825105260a042c28cf72b4a4fe43d18b8a8b0b0a4c31389d513f650742c28d1f241250f443a86a3088a4ada351cb8526be2e922c2c58516f22f44bd292b917cd1616ad293f90f462daa140c2930c4e274c507870d0dbe0a046898c7b0f464a6c3e842818526189c4ea89fb13a6283ca0e82811a3e317ca1e935f19b90a0660d8bdf0f4655fc3e8425185021614128828915262a045428a912bae4c0454392b91505161631386a30b0a2a42351d1e315dd16165498d1f15010a065568b01152a2bfc68f8ac6835f1c3435083b90b0a276427084e70962165c351934b118216a46d8848d0502252453a8a8d16aa056463881af120a26d45678b09888a3bc2567cc772512340a546cb7117122a345d98071246129d62a4893d018e56c467c494995d624f406395b115e11a8e4ec84e70b2e161438686a10dbe0ee417b8db1271a5a8c6b785fb1106179c283892d15c6252473d832b0d463b442168c8d0a92151464446a394ea2bac14795790d4610b44038ace95f701c47ec42f789ce13843c985b70976252473d82f712792a3658485491615282e5428a95151a1e8c505928893b32bec2c286df09ce1fbc4ec4ad19a3e1a7c72c8ad11f1939965dc84451a212cfe07e835095f7161438686df0f2627661958ef713b23b4257bced51e223fbc1c08fcc95a32cfc21596248b0b1c3435084e109ce05a46d8888110fe23043c985b70b0a130437d8edb0ef52b1e1448626957f2bec56395d715a11d0655f8af70e321d02350ce651e0e1a82784c35506a13c1e2d884e6977741c458a953b02d91a865dd8e6507ea16bc3504f05a692387a77ac009195d39961958e648197032c06e829725525d62732c3351cc93b9663f842b17312bce5798e6c9ccb04947324bbb89ce1fbc5dd4edf8a7614e408196629ccb0ccc7324edb839a54e276aced51e120e247e94ed586fa0dfc78b4e6589ce165c18a86df077251ec3868ed115ca092474b85e7174636345708e652d22296c1498cad14a232a45298c4b11ee58a2768c1d71da128ee51d8f8691bb237472a4ed1862a26747c68e8f1e863e04047865d195d3ace73e8e8b07023a7a758ce8b06fe3a7a74bc26f04ce0902742c0fd209539fe222842d16d937fe3318dfe9cf725243c18ae28e631cc431e4e7581fe532a736d69707d9397e0e6924c80f301e41b64e57837209fa114c231045209fa715c01323e917462db8dcd0ba24f62398c88d0e611d065638aa70e82) (ReplayFast.packedGroup 6 0x3c6e12591049e2f1adc1fa4f13aafa0fd2788cbe10e0d3c3e133827503b536261fb8d888da302140b086d08d431a8492c4df9822237e2786c1af24a110ce827912a8183023c82088eb13de52d40608433292d3c2e44088c51cd93c264048433256d3c1e31e87db25953b86330873d215929ee53d8fc91e1d2576a64945b12b9218673a923a8ea721843a947ab8f56120276fcf931f623bdc7d1802d22e137ee440950a9bb3205c18943bd877a376222dc45b01c65ab48de8dfa9a6b21444248cfd1a693b6e14881129dab5a64b53404590ce21940228671218516262c4827e81eb3df475c80f51ed93b463f793b09d8350e497694969a133424b624eb784ae043410f44a587c60a842524eb58062076a695c1b71a550666324864503311bce45b8667108e1bcc3a690531a693ac639e94849d2f427c9ff939081e3125c07848458f0621141e9873d0f9d161674b85848b8f0af49bb43fd87b612020f8c28d0b3a1e841ef94908367010c1e0406f87be22a43d0859d0e3203ac145846d02f2183cb1393af12ee25ec4b98909136e098449081b327d2025c2e3813907fa01a403781f08b0b169c25d96db0b0a14fa751d05528613a5e25d88831122169ca254e7f89e2145c9b2872b095a208273dc085008604924c9c99309cd39cea6181689ccb5b3c8aa4e5f8d860bea72bd5e32b71388e441933c8ac7115c2b14dfb8c0a0922029c053020d310e6fd8c429c3336cc8c44dff8c0a219a6fdd2bb185537ae03a914529591b660428168861f1b641874129854e03ec0944c3f8b2e30fc6f595929bf31cf47394195969606526f5c7af19a116262c492949a9320e47118fc69a833efc41b8fc09a7f0e0479f4d2d8cbe19647e24b339666119268fc6c31e8d344e5008df910bd34463f584cc999b089c72b47e9a3525d5c3f287e890c3220c4458860875f0ebc66692809a1f40243ff4d03aeae21244064cdd9fda3cdc1718ea2810b0d340424cdb9ee63ebc1708f26877b0f3c1de8c6293b33bfc4ec8e7c81ef1b0c62f4085810a03da14fd33320f503de092829f025203dc07d910521a64c8432295e89997174c28a4c97994e32742a18ca8961b217c5868866983f0f3c1de8c1e808b19140224c89903254a263dcc3b2c9a309a63bca930b2931c68058c711ff6197c7fc4c718cb2196c7fe4c5f8cbe520a030c1dd23aa4394322806098bb1174aea84629843196c3e2878898371cd4a6a4c13921226dc92a956d2a41304678e837f1e6526a614189a897cf1adca044b9f8b8a2e7a5ecd6a52d4d2f5628f85150142363a5e9c2e31f892f3e7588e8e969736dc5a54bb59d563b341c08eb6968312ec58c4b2f887a4ac2332c6651bf52c1619b944e959f089c0b24abba3fe51fc1a94a3d8ec2281a0c7c8911b9a0edc0c78f5492733a440888ebc8f730724021476b85c63ca2385ce7705c63aba383c24b24a11a8e008801b0d451bee6a48b048bab2cbc5a044758c16183c3088cca876b498c1da941e865701fcbac427b8fda46a2125c333049506be38381ae84971c345da8acf0cd60caca1383350572439400885d504f611d44ab949d04961dbc37d85111d2e0ecc78446fb86562b3ca4e91150ede1c2c5da94270cd6439402085d504f62aec3c991fd14e21bec3b58f6b17aa557c51e84de8ed7138c803905706a51bee5da832b159e509c33590e50baa09eca4e876b00821e4c15c801123fa11d43ed87eb26d51756a7f81dc84f72b3c33582b900220104872942706562ed438395dd05b21bec3b787b5222a09ec5ea82f79ed61ee4777427baa8632ec49c91a904f63a0417b85d50a0e05647774bb58e0e2ed25dcc291245e044a567c707159d2ed602081ae97670d2492b49939326137a5d2c8bf0b5e200256eccc715de151c67b43c595ba0f12585c8a316152e2e1ec9586957f0b8455f4b898fd64cc235dc81f0d75102e43f840a970b040c9954b79819a4f0a5bbc44b25b92d8e45396ec8dab11348c3468b831a1a2a1a6c3f32bf90a6636a834c81a30a64068439588d20e5247bc8af11ed2cfe4108b628937192424d4b23850a47c258ec445272d12de24984b6962722447ee42598bda0962585c5471c3111f6211847c96130a1c9964b0197a63daa205c88b08152bfe45a978495b711bc97247158772325a389c7130e2a247a491c92315b64b8a57cc72f15e71a8c3184add87be581a351c4bf0d452aee2449223090d2ace55d8ab31572151c61941b1915606c256dc54925ad2b561b88b1d06dd2b462218f90959f0104a3d81af14e92b2e7b68eb91e823a347bf8dff1ee524b673a892c958f2c7c0778b2295834ddcaba853a893b0a3c24e434d869a55d255fc7c71b151ed632787b52b692aa6894904a85a34e941688891251d2a560418d849527220456a405989ba139c02c917c952339fc5f4842b16f509e613c84e6950b0a4cac04a75950a29d2546cadd1e15018603081de950f3dac7bf837f1ead2a165418f0307063e42541c385070e3bc253acf6b1efe0e247774a35919e0db2509d0db23320d62505c8b109025b5c4bb825b2fb11cae25e872b0a7127661718ee8936b084c76649ab83ae31924a9c53d28b63b7a4a4c7271259251e7438eb502223d2249ac2f912a6023c7604427884e2b6a413cf8d0f8a3e423f8c8b923b51f4657983ec8a4f11cc29383ec8eef)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3bec2568ef30f8a18ec6d288352c063bac1ad8ddf1d56176428584ab2a9631f44899597050657226efcefb0f8a47dc31d4da5ac063bac2568ef31df6195c3368f010f8a1e243b08ef920fa0fdc2558ac1a3ee3aaa31dc6570cda3c043be8d631de220dc3c4837f14ea18ec3b08eed1df241f484f814d1b4a0e4c774870f1cfa0fcc01982b3008601fc00f9307086710cc19c4a83a2f6334249bc0332e2e0acca6d833b1e022a0c5608eed06fe3bc489e8331126d2a0e780833b1dde2a0c1988327126f3aac49b8eea98fb19a43368eff1e021cf4b43420f811e198443184910d86083c10480232a3e533c5048caf1146260408589991c2a1c643a489ff04c204bc0238cfe8937194424d43fd851a0ff244ac8951c312ece1f984e68b9b0fcc2e6430f861e49ca588c8c320c10e9644883a483c311340f044fd81fe13f24d4c2891351223e02d8bb28817223c2054aa987e658ba542c2db0c9e191455482d48daf0a5430d95ff010a2a121fcc26f0dad0e561fc839491ef0a4c47b4b03a1522c0a2f0c5491621161e30d85e0829f11540a7455d98fa2b82238c5872be104260848e1683f711c40fd4149829215726e3c0191bbd21be7f0886e8a4f11bc2934d9987aa5b920ffc27103fd26b632789ac96371c8c8c785ab2e8212ec9aa96db1fc213cc58d8a932ee21acca054d9589e25ca26c2cd052d991b7632a84f70db9243e4e790cf13b611b4487834502e24bea6bbc5e72d4535c623588a10f4621f2695c31b1e312d86171870b1e322d8479149939a56264c3aa4d499c02579a604c2b70012218a4c9c99321f605ba4c9d20d1a5623143ab871f2d36418484c906b262e0a842378be123ba1acc8fb82b9056a010400895ef08921d2ca7a89932df236524c9d4ff1812264a6a0c03f207934ae6a6906a94e70a0c142828714e5340e04283ea99070fcc87447b78e12430c3db4c2f851a10dcb398d70982f3a6c0888fae97f72dfc62085ef18752fc638390f697a330c43738cc896df00a4843898b11fe2dbc30f4b77805238f41098b6f801a057a560c19924512aae37e9250946719745194a87801251d2519cef528e91f7e97690848ce71f7c1e043558ce648a203cd09f06aa392c03c49e9822252024d6c7b325a9249613782670485246613a83b328fd22664458d991b1d207e92c80068b9f173c6a48d40819f033c88547e99ed63d641bd8f90819f35dc06781cd23aa1ee426b47d98b2235a4440919c8f2f3d941bf8fc4819f1dcc01b91d3237a456c0678331280646f43cb8329066a02bc3ec8377950e0ddc1c28f688fb33a3c7b58f8d1f220b943e38c1717e22aac80888b11e7a0bc45e891fd17f5033e19481cb019e1f64b8b805723aa01048fe811d2bea13723ecc0cf006e1f6403f8e308fb3072c1989403237a460c2ac8c67150d1e5e19a8755006e474a3b9c03701c616fa3a6c88111122244783427184e2508c8de8df11b7a0dfc6e34271a8460cc4138400393ca27a44cc88e505f6000c03b4271a86609c423782392ddd1c3e17189251ca90d8e4058363269d1bf61a6824a881b00f4a8b86712a0616fc20693b08d57226444188910e9a1c3a29ac3f322490cde2da83370a6919ae7988f191d5e552c7914535a84e135e02084e683e70a5c92693d1152a445a017c297048a092488b809d03e600bc6c2441b9906323a20bc5b5066e105c3ff43378b6a0cdc3f68417a84e077219bc297083616d499480a3082e0cdc51a825f03ba1d6c75991d302de357c01083152f06081c0cb97bd176a012408894f321a1106e2da9267082f020c8e9418381c65cb2051c2970b6a028c0c18417241a076220bc1830146106c0b7440d8306028c14b85b50fda076c20d81dd265247e413a866703ee11c426b93b512ae577437e879725ce1f6426982750d6e020c819840d01562b04ade4183852e028c2da818303b6105c20dc297089e4b3c8bc80dd2065105e2da80a303061ffcaa681dc848314d426e418383060904227907e848316d414b80a303ee090420b97c71359105ea1381838b6a028c20b825f0306499c1f48297265207dc20d463395d6488456b441ba3960ad488593250c924934be3969d08a65e1c1ab9322882f097c0c2829701964b3a051d1bf082e16d405181f7089e18cc9da841b103e5bccbe3463387ce072414b94f7185d105e0b191d28147058c0b085b503ee11c414b80a30ba2006420b8a331a5637f404d8633142e465c3d883690b8a343c3ff866f0cd61472319c47103ee105c51980a3052e16d40b081630ba2026c80b844f16ee39d46fe80191a56246497b8d0309b218cca9386ab0fd118ce2388b6f1c4e193c32886490ede1dccb04863322ae147220bc9190b6a406420b844f0781340e3ff911f22262dba48cc29708e207dc2da816102c61744181816f21fd174647096428147058c0b085b503ee08f47a384171a06106c80f87ff2c12174457980a28ba308ec11e816302c207dc238829701fa0c242e89642814708f420b8163052e028c48c9033060605ba051c0851b06028c0294d0388e2222c88f9527103e340a20bc1f71c3a105a7a3c16302c216d40fb8471052e021450b90191ba236cc07e8e7524ae171488f93c8853314e414c853a9e870e1c7804f3986b6465a567c13f159d199638b85432ef10e9644083a50cc93cde45683dd286d) (ReplayFast.packedGroup 6 0x2ec45d4854705221c644038ba10b0a2e9c3d08b7112420f74acf41358b96477444f85b304a604d46568cf918b633ec67785470ee2204657292348ee333242c28ce70f42079cab4871901d60a144bd897312e2098486789212202204450d8771180e15d434f8f36826b477444f85b3026a33ac6528ced0a8e3914660897712ea16145078a05108b337c3d08844826b172c2d98807026a33dc654843f1c8a236eadd89748b97119c2368c4a826b151c403828523ba227c2d98253026a31646268c4b0b0a10fc72292ad18a225cc39b970c826b2b9407581e7050a04d46638a671956161491a82f5255a511c8408ce512f602d4097817d12e20fbc9244135900e079c14281972af61c640758807219e270448089212202286492485cb0f421e8ca29804f026a266c46d4b4fa7f6021456f8af11a462ba44038b4f0b0a2b9a5a7c08515da2af438c846d27f62bc42d98aef11420a7454582530f4224844b9936f165b391456b4037807e00dc28f47cd97c22eb45d78b710d3e021458383e111522e6414683fd12ee283cb708ba7165a2eac5a787d52a1e21e45c396670b4e0a9c5f08bad0aae18b48398bb10dce2dfc3e685f52ecd2d3e0428b0716e20f845f08bad0d3e22a41fe8977141e5b845d3828d0b2e4fbc2ab96db17622e8438b96670dce0d345bf4b2d975e02145838b7107c22f845d6869f11522e641fe8977141e5b845d3859f0a865b245d083f5170e12ec07d9647053d1c3e33e870e81b7036c88547e981b64b6a1bbc3770fd129ce7b98fb3070e3bda37dcfaf0cf63e6a2eacf431f8d12de02884b68a4f4bcc270447381d60462237d2ab1aa10fbe24a80912a790f161e285d5169d09c653996210df509a602083ef1b8209a4a118d451b7a09c4237426984d237c48de83ef1b8209a46f8943b1b7a11be1bc8d6284d3372c01583ef1b8209a432e8d5d286a2afa1f7c2690d2a149c6ae82690cfa372c32e847308de349c02482e31b6a0fbc98145278d96509c2934269965a358c6f18c79287637c41c382691b8131e66de8d6304d20de46e04b2da3aa378a13bcb2d010a31e2134c27704d211cc23791d5241a0fac1f687f703b1377e3b6942a9bb35144a174cb58d1232d26d8d1850e4a1ed4bcf4d35a8b202f40458342960b16a427247918e061d4a2b1c4a90671063e0e687ef1ce60fd20abc0411f2e483474e8669031e1fdc2b193b11abe3b2c0b783150f225c147e3866302ae51847a747919f1e26741c48fc68ac7063c3fb91d3002205bc33485630f2249648bf8725265e279ca7f83f48f23158c0c7899d1abe1e44494cecb02223ec23c8c7f702de357c6888e7b1e1638047368db11326386a2b1d1d52d05063e8ea8d351bbe5a0c8ea920d160a05bc3f68563031e115c429884b1cda3804b5d45638fda19a42b193270fa1158e3f691d5241a2c14334816f23a6004c6af83390ac61e44785919d091a0fc413293271c05158e3c98e2325e239b44948563285a37626efcddf133a05bc8e980151bd60c547e38fbb1c4e068c7c78d01131623fc4778b769bd7377c4ce815702de0c543318fbb03462dba6efcd5f1d9534d64ce91d3002205bc6af91d5241a1a24a6292591a6a3b4c1c08ee70fda42e4392837d1dba5c140c7904b08ae499c1fa4d3582de474c0108157133a0c547dd81a312fe262c47f88ef22c2057a4ced1d51e011e4633487ed1a69055e8ea81571e011d061bf8f0284f70bbc19c415782ae1fdc13d879108423f1c884816f1abe267410a8fbe84f705bc6af827b064e1d0213dc27b02de0c546af80411f2e3b2c7a78663011e218c7d8427ba41a3a720abc157070209ec3c84d35a3524d8c8418d348f23357c3a0c7411f1d09ee0b78d5f084226740ab835b042a3f1c0c7885d1f7d063e3f697050cd247549068b0500821e4413d94630eda137c2c68f0b0fa258e44c9818f07e116362c697b882af357c0ab8deb1ed23b4c6ef82152dee3f526f5d1d5241a2c148e9801502de357c3348deb1f8e389ea8a84512ec537ae6f58e271fe6084c7734e27874a1dbcbb18851109218f48c296ba82af357c0ab874184263b2a0abcf8f1ece483474e91d3002200543a0970502de00846af8041133a3e5c7a78f3120ea1244024898102ae33fa70ec2e31b1538662cc96889c2f3ecc0888ecc93e71cf44f990d09bd737ac10b82131dc537ae76e82151fe1377e7e782131da5086612482190b9e2ec26d7c65f0cc63f9a6d2ce8f03463e2259bca23166d354e5ab8b4d16865a845aa4c818f8a3cba413c82719ed31f60258dea84f33c4413c4c5d8222008c47388ef00e6002484844b9892612e25e5cef106323baa59dc2790cd2139a36cc54327ad122e0b79796828b2f841b695ed179605146a943c9862a1b6462e808516761b641e4848b19020f447b54b918e320d1236cc08516762e4463e83c9062a056422e86d91de131f65c8808516760f945f2815900860c540b791bf239627621e4c44117210bae1e482bf05d5308645491de926f01c498c46f187760d741c5463b85be3ba220ac4ad1de6195c90a8efb0cda3c043e2877d0c7631f47768763184238b41bd82051dfa2b04414866d1e023bec3e284ad1de6124434a86451ac6129c4c08983133223446d78ee9126e200c3788ec523620cec70a8eeb064e0d241a584151a8e119263ec66d1e02)) (q (ReplayFast.packedGroup 6 0x399a005c3ed13260fc2002c08d0082446c00580051d9245ac8fb87510072442c7e197691e9a509418a86c309da1e5c41b877318be2762002c00b011a06bc7408041000a3c347e14005801a5da4046800b1e5e01246f08de50082446c0138661063a129c4c0898b130e261482188ff11de27d44f780c100da276401e90e5237a1924276883720a218dc1bf86390c821af435f8f650f12408c0a088a907260b3c002811112d5001647780bf000a34d405e8207041608444a7894d01160594130887d032e1e840c0406d96ee084cb1a400d815e002c6f08de51e5e0234020911b1a9a3f0c00691bf13b202ec7a690c700d902ee15a91bf264a002cb01975280db083caa5400d894e26144f7898b11de26044cc866100920ab46f08de5004e124418a83271e9a27f425586c31c2a2d1ca4b8cff07ee202419e82c1114604b482c891f0eca1d741b98f6480170234020911b05c6197470f89811316261c4c2899911de27d44f7800b13b246fca3d91bd062a3cc4276800d0e1601b4bb483270ab63c643358b61000a26244fe84ab1c2a525c39d810f257a462a036c83720a218dc320869f0f11003600589d9237a02348df82e323ee1dcc60897688017023417182e109da002c75791f70af9002e17084ed011a010488d8e1f131623bc47389810cba0b8c1c497691a9a3cc4005806b07023c74006813302ce36fc83e8e051e31003601384910ab633fc00682b480173534798800b0ab60ad4036838117f23c7400496031a5632ba036c027092201b41c08cff1e3a0036b018f188017009c006800b0176054c5fc42e1811a010488d8e1f131623bc4c0865d05c619c499284a9062a1c2c1708f290266156cbb482132c6a441a2adc315004e12441938f1919fe01aca2c42e1811a06bc740867109521c2c99283150082446c70f898b11de23fc32e82e30eda03c47dc81a305c23cb44a08b772ed10b8610a8b6e835f0b9416f8f2e82cf1dac7da40f18eda19da046ce9b1d060b8474080f11d3e4c94020808d035e3a72046ce9b1d060b8474080f11d3e509401c870b264a0c5401091bd13b20104748865d094e26044c58985133223bc4f7808d2ed20c9c743954b09562d1c70a9459292e184c142821510124474075906c811b010474884a7131623bc47f8981208626149928315284a00e401080150cba19f46948d25042603045bb8e3d017e0a2c004808b011a0df4745876f203a0e4c16781670d7a0d0c4a788f904c2046c0cd8d791dc21fbc414910c82cf19745b48eb1252e523a078ce9b00823a443be855b13b203c400a80390e162aac74e84a702ce2614320875d0ec61d844f78e8b1d2a0dcc1fb84ab1d0e36fcbb4866d863a41420b3ce9b0efa156c4ec80f100721c2c74180411d22124433e84a7130220b4743871d056a0e0474596030af903c60208e9105720acc33683151d3a03c473b832906623a1c0b3976881e33a0c74d82b90cda3a7415980411d22124433e84a7130203c44168e870e3b0c9c2bec3892ed103c615982b90cda3a740208e91094e26044c389f5130a27bc0788e95062a19043b190511d165da483e832707ee12ac743455b9d063a6c1708e8100823a4427691bf007a51ec18a8e9d0ab61c2c2538981130e26144fa89ef01e23a540a185250afa19048288a2b2ed2383474c40f1862a3a6c32d8e830cfa1d840788e87064e5da441b87890d3e18da2bece831d360104748802b0922196c33e82ad1f721f146808d9d140e5c3c4c0455ba37e0cc43b98bce8a4b07346cf44ed9d3e2f4c799449583320ae206dc0db019d0a669e2975105310fbe39193c51a790d163e28f02849f39ec125421d8e0a1d4a0bece4512ea28144bd8971122e25cc453828708ce18349568807043a492cb1f96dd209a00a424a809121121d840998d0b13d626344d784ed0ab603b4840857d02fa2484465871d149904d610383d102b24c44b1d412faafa4dbc09a812f0b664fec14e824f175e2eb45cc8bb11142151c1488ba12d625b2c69185e7174e2ea43d0834509020f745b843459762201c5cc846704a625cc490873715ca4ac2127c135025e4fec14e824f195a33e4458854719925ac4691853d020a1cbc2f38cef09d2079cab48c41068a25ec4b8926b24f232421a2c8111959093e1a2824f1c8a32a2127c345026a151c7228c9d026a0d1472291dd07de093c61385b3195617b4403812f27f60a7429e84e92496270450f913708424b0453843ef868a04d41f785470a4a348c7228ca4868b04d409785b312ee25d45078a05068a0fbc45185470a4a348c6528ced2d625b2c2f388448a4b1dc466043ef8ee233aa1a2c975140a25ec4b8891712e616cc042825303ce201c2f692492c7e5bd4274853d15ba22841a28a6319523314233843f2dba14949c989210f3e37b21a2c5530bda0a142a38a55193a16c48ee843f043a220417a92ad1d6e00a4099911921020fbc0be8cbe826b16cc9fd829d010a2a2c5778af10ee22ba49b78877026a0214578834515151dc62fa96b0868b021459641358bda201c46d412fa7f60a74042813515162bc45768a39157a2d3c38c80f326de5ac456b88770bce17d41438e4515d225ec4b9908105ea4ab448b90cf0dce08741a18345005204bc02788e8826b16cc9fd829d04a64dbcb5891dd0bce17d444f85cb026a2ebc5d68b991706) (q (ReplayFast.packedGroup 6 0x25ec4b98909136e257c50790cf1c160d0c1ca8b8710d216743d081f102f25b849f48d5124aa248432d875f1cd604e401286c7012e4d6a1cac2ef01e618440bb87a32a5a39ac490835b072a078c402841f171d21a65d382bd29920ee45d78b992c3a25e44fd8b710f9a355a339c7af0e5e43bc25d8869031a19cc43d489f99b233ca44dca8b174215145d54893899a22dc406425184a25f02442c15903ce02e4afb4731a9121cc43468e8922520da4973487da136100c0f28ba88f6f05a4778426984d21eda0a2c26902891d36134874c8b7b09a42de45d184d2174243bc2691bf921661348a9c8de709a437943a384d20e8a422c269199920ce13491ee905b09a451a482784d23892398c2690e6108a61348228903f09a463a481184d22eea238c26908e1159e1348566901b09a4bc9422d84d208b23f8c26915111f761348ddc8fb709a442c47d984d22c3a3cbc269119d08ce13482328da709a4369477384d25902204c26908111dc613495f281a309a406841c784d2071a3b5c269196d1d9613487dc8ea709a45a2474184d2548a39bc26920d11c861348db28e3b09a4876470b84d2356a02ec26900b91b3e1348d648d9309a43ed467584d23562339c2691a95195e13487208c9b09a4698463d84d2346231dc26919f918b61348b148c2709a4501458984d228722bfc26912c5051e13481468afb09a4470456f84d2224a2adc269110913b6134880c894b09a431e427f84d209fa251c5492c9910ce1348588884f474c0208011103d10766758cf919520bd45d6441984d22ef220ac6751cd220cc67744138f7e306a208c269153a0c4a19ed3250b6a3342170c0131c7d0b3e6e482e1232e44c416782e187ce05bc8ad42cfaa7e465a160c0310b7d0876051845e843316d40ee41d19fd231ea0dfc63b1cf906f61be8740835f09a43394165802605920b3c269052e39020b2c01d0c99049e258857e820f17bc2b740bb82b2333c64a825500ce4194afb408d89fa007a045ccff2e9101b60bc88b30b36333a002c005008600cc029833b26ee01b483f807f011a041c1a9875105fa44f43dc804303aa509c9148153025a19243228041011606f40cb80bb029a1f64263889b024d041e002806d284e010c0ea969d020d054e0b28efe824f17640a9815f123a059c84389812086049c1c489b4824f3e340938f2082cf3af41098f8082a723f44c390871f320e247c04107800a01b4029804320fe0c5491486490082509c04594db0f720754441810707c64ae48ce836f23ee44f4ba9816702c9041e029800500da00cc021807f011a48a4322804103aa4ddc1f692271aa901b6002804300fe041c029872500da4ddc042892319b5041e002907f284e536c036805300860214033835306ae1d4419382fd05fe039c1378b0128065db453897af043a219c6fd8b930bce499457f91e118ce5efc213406d80a600140198043284e41fc03f963706a60c9c17f8a751c620dda029c041000a41fc10c8333064e0cc418a806d02a6041c0028043010a336c02985d9035e06fc8b985b503020f5c7bd8f6d1efa3d0434f8b46835f010c3ff87c9010a04bc0c0caef270233da029c053020e08641998331000a00cc02182690386072c03f8519035e37f4bbb405384d2041c66d821900da054c00280330086021402981cb03861ffc3e48ae30c5a08f45dd4053820e336c10c8333066201b40a980050066010c042818105721914324814900a61ffc3e48ae316ba3552029c269010a0744a038052843301b408380050432010c04280cf14e9086600280430432021412597b28433041c002806d05820ddc10c8a748583041c03680050086072c53a421984d2010c0e180330282536c19c841106061742108c6c91291060664c820482a70cfc0024107800a536c3aa8005008641fc18a92290cae07543dc8041284e536c083975302ca060405dc7b900860754a13922901765d4a083c269000a48a432480430082536c0a994af207e501c083420b9e9212ac7d8410784d2010c9148649295e40fc8fb807f03aa0104a6d8085020e06be8d684dc82a709a4002804300fe41fca6d81cf006606bc00f8153119d06be1348043010a3594219415381ce054c00280430f72509ca6d83b9010a019c0d785cf211a219c67c8cad15e22b9445890112da906be002804303aa054c019807f003e05346b48041284e039c83f83152452192432394db0f720ee42f381af015e1d449c6850904165f1c50b8ad484170014021806704162b947c4969f104d082e04288290fe23b7c49e960b15b24084089903912f22c0c20c8ca6835f07cc2ec83390626104c98383ed0f7a45545728f8d1e423e0433e969f2f19054e002804300fe48a4324907f29b6509c0e781d50f7200cc04283e321f6054c84f836f06e212942248ddb003a041c246887f083a1d440f982192e86556a0a9c005284e1ee4ba981af000a1ee4a139753000a1ee402181d5284e48a405dc16502a602ea0d7c7b900860754a13922902ca41fc18a86570082536c0c0d1f7227a059e0b397bd07020ab433e8f5b1e7e3d9c24884a30d86475c07b41679f323ccc7e38f691d9a3d4424884a3055a19f436184ab2a4a26020a9d42702a5059620a8f0282a70e241be8f688177509c3dc973c811b09a402180850d9d022e32b922880db509c002400d852e) (ReplayFast.packedGroup 6 0x1cbc25e84f31a0a1cdc38484ad161a2ecc2f385970d210a9e65f8ba100da2d32152c2a50c21048e06185a90f5e4c9466840d781860fcc09180c307e60cbc06b96cf035d035e19282a700a6184405d80d905a6330c38b80d685a71b7c02980c3079e03bc51185970bce4c9454140d7865e014c30880bb01b20c9423a8085052a030c1e7965712e603cc45a88b107e6119c62a8bab19c203e421d84050f5a12d4402881b12420f243d480d718da0bbc1698358880b44146aa84e12332131c5098ea119ba00642078752865f184405d82a70dbe021402980d901860f3c07988b5052a22c44488711111653bc34a832f18aa2d545d58ce1096a1ca40bc8d05199e165cb4e432f9116224445a861100a60a9451184b50e52179c6c243258c2202ec1538053010a036414a80c3079e03cc458832529de1a54197872f054a3152197c0fb07e60214b94853f09e612f439b84ad09ce165c0778b55175633840bc8cce864b03ec45a87bd10520fcc38887352e5214fc6ca84f3097a159c68287370d6a12b475390031ffe0cbc7fa42a780a602ec042861101b20a5406183cf2cae25e44fd88b50f7a20a41f984772ca61d1415387110d2a03ecb94853f097a0c942b384f31a0a1cdc38484ad1d5240048028ff7065f009c51e43258d4622d41f988190dee1dcc6818ea0854f0a5445896572ca625ec38b89d7197e330c7678b4c824716a41e040f387e62bf2061c3f315fa0fcc260808500a62f8430883f30176036423b8b49052a2c0c4bb8a0f12f227ec09182a70d3e03cc4bd89d7126222c4aa984052d1e030c3be87cd10f21e743cf87430dbe1b943718d071966354c1928a5f0db2295a192c3250c86249c64a912f05d10c9615682e8824703cc0298477010a2d2430880bb01b20fcc62c8123054f16dc1e0412399e60fccb658cc72d42150c34a80ef1446165c2aa84e709ca206425784c326da1d7a079ce7b0bce014c23b808516922f8430880bb01b20a545818977141e02bc153869f01e6099c19281230a1248ea192c69f0bce11dc0428b49052a22c45f08d53166e1f342fc843b262a079c674859f14b50a9e458808516b2088c5d740f3815e179c1f980f30781048e9ee8a5b2d1e1e8467040f381761a7c0298477010a2d245f0861101b20a545818977141e22c42cb85b714b6030c62a8bab18da03e421d931503260a9a06cc8b107e611dc04295a3024a2d2405780d90aae180c19785f70b4e03cc2f3843b246a4c544bb81e7141e33b45a995cb19bd03661f98477024a02bc04295a3169203640798b7d050e0f042cb85a702462d44b7f8b58824748d44ba893f12ee283c143812319f61b9c192412391621a7cb708122854f078c13f41238b2e169ca218ce710f21b9c90940bb87e618445f0805308ee02145ab8c57051a0f6c07c80bb054e568c396812319ee25dc05788ad136e283c94e8e09083a17d4907860910fe165c2d38ce32dc24fa434a8553182614142ee40bb8c22014c5f08c57017633e421e80f9010a2d5c23b8e0908ca11beaac87b6831b0fcc2c984df04ca06440c684af1552007a05dcbe119e203e41f980bb18de382423784c18b2e0f02237c08517c22d5c0bb83db1166556423740bb810a2f845ab83db19e242a44bb8a0f136e22cc1f980bb0f361ec43dd964919ee338c2db87d52a421a5425884e4817702145f08b5707b633c48548977126202ec2cb94132a2236dc9928cd1102a4d0426086950d6a1ca44a182bd05d102ee0428be116ae0f6c67888b301f2382405d8bac8ebf007c2b08e06852b0a541468b548e5b11e45b1843b19f2180c5d6461180a630749928bc719062f8461e88b1010a2c841fe897712120f6c07c8477187618447048b7d17f6296c90e95932d96563a308c08517c2184461d8c3d2b1e30c407796a10d2a30fa308cc3b01f2021459096cb186e1f9c70495568b9b0f441dd8b308a5710d421c8c40883f10dc21a8b7e854b0214594805307a20fcc0298be118ae22c40428b29051a12044bb8909054a31440bc859b0fce296c0a885e715ea333c5c142a580a62f8462b88b1010a2ca4146848112f227ec4bd89a513ae0fcc2d48b051766173425884c3095e313438b85430a623474511852b01ce316c2f384e91c1220541008b831d5a314a0a2c5e70bea4ab46294053828a014c1a6816e828b107c0a28c5917c2315c094c69f1799014e20f814518b204a45e6805325d234cc3c98c5b0f063f120a2c41f025223045f08c57054a1844b558c1d217a123487e9029188a051462d8c4906ba1b9c9bc46118c2202bc73d4611883e02145a18b8302b205a409488c1054a2b04246441f82520a941f990be877f4a6c67b412998960efc09480f91c120c540428b49173205a46a184411de2119422e929d010a2d0c5cc8be1195232ac45495db194e5674b3b82031c76325c77b43bf81f22f84654808516860d3461394b1173205a46a184411de2119422e881b253a329c20f8c970e5e5b2c9a0933b2e62318cb3b83bf2bf1107e5f08ca9194e22bc40d88b5088202145a1827d194a107c25293410f5e318c99d92f4883f22d439687291a0a14d4500439588564e5209cc6e7240504a61a68c2681e7568c1f982a701e604a45d040f381e642fc5c140f397c22eb438b8611010a2c1c5cc828d175e22b41ef8467148e2914079961d12ee)))) (q (q (ReplayFast.packedGroup 6 0x179c34a8759212a4d9c62d85e918a5032604680c500a642a44bd89a511f225dc5078c59115a1ccc55e8a2301de179c2cb859918a22c6c62680ed29ca4c3c03380af01920c54125851f0a3612b4274852f0a5a21e438d84b1285e4e0c9e984e503a626443d9869509ee27bc3e7915f2e6e055c0ee40c980a62af406290a912f6023462c80ef0b32314458d8c4d115a539403380ed0b2e288c4d28c1d2d162e0c0b7918f011a014c55e8b1b09ce139462684ad096203b45b3853118a61c442f4909518b5031606480c5165103261ec8c58818b023406489931895023662c808d18960f4c07c8c57018a2ca40298abd011a312c0c68c5502061a5406c8c1d03fa25d450289770522051c62d957118e503e60628b2900a62af462b808d1896063462a81030d2a07f44b989770522172c62c88a904a6151c39c8c4d028e16146918c5b18a20d1c62940c581b23074029808d1896315c55e80c518aa152462b808d1896014c62c8abd03fa25e44fd80f91ac22f3207ccc5701b2307462c86df0dce316c09480fa818b014c55e82910546031492996b118b61b9c0a240d9811a312c06481f1189a03640718053157a315c0918c550a9203e4594824b011a312c62c88d5144616642f38c510a3e146c9aa84ad09e62a4a0f8cc57024631540468c4b18b25b645e6412381f22ca414e80d881f303640298abd18ae0234625819718b20f7c0c68c550c06316c6cb85a718a255c40f840d9811a312c62b8053157a036407c8197024631540c6d76b11a9048e5c180d901f2048c62d8c57011a312c0298abd03fa25dc14881030d2a051e62c80412e4a165c2d38c1318a1048e62b808d1896014c55e81fd12ea28144b982910b963164454971b087e31540818123125e31342c28d2318a2314c30787a103e217b460d92ac8247014c55e971b18aa10fc14888a90bea0514629860d08265b72081cc57011a312c0298abd03fa25dc5078c59115253c4b708c4d0b0a314207ccc57011a312c0298abd01b207f44ba8a051706092c62c8b29179a1a7c07d80f918b503ee0298abd18ae023462581fd12f6275c07d85e721ea4fec62a40fb80a62af462b808d189653c462681fd12f227ec4bb8a0f05223164454916918aa152447d918110f231443e793550efa45ea07cc08d1896315c0298abd2e3655c462a96dd2d6217d462940d9811a312c064c3d318b1023662b8c59011a2ca41ec8b29019231540298abd2ed65b1c4ea89fb13a6283c2a48c59179a1a7c61088792d1d03260298abd18b203246268b97179903264638c59248a348c8ec8c5b18a628a45c1408da6de315c62c8a4d149e014c55e8c55052615245e6869f01920ee41f19181188a314406c8c4d26aa224404640d98f4611ac34f85490526182c454871707f648148f98a6d20b2008c4fc89ff00d6257c50789a506be1f3cbd4921b0f0a1dfc04885c10d8a0b0c46b9411102502361f1918f05ae0624046810300fe35ea046c5ab09764f4c3d9818918aa0a8462b80d903b2019c04180f9011a15b207cc55300a62af414981470ac2039c62991e10bd617842f38b8318b6116484640d98392457c0a184fd003e00fc26f40c998b2315c5e6869f00a62af42a4829305420f5c8c08c51031257942d581db00ce01fc8f98c4d26aa12ec44893d30192035e43b811c81a3324c62440c98312163ca528540818b10f421d8c5b0c062e0a061c695000902eea698b5480a70d34029861101762f3406180c5180e032421d842516e244fc5f140c997c2300c0428b1718020a34919897b13ae0fcc45880c91062130431340c981f238245b88c01010a5b2c92086171a9e2ffa062cc01010a2c5c1468be1180622c4414843d16c61b9c332812317e9030e05d8c83179902ee3088053010a0fcc05d88b101b2030c0648c5516aa33d41ed961d087a1b9c4bc89fb018a330c38b964b24261a5467980d119c216a459e40d181f238245d5808516aa0fcc06b40c5810a2d541ed961d12ea24fc67a86e7087a03e41f993c50a7a1cbc25e84bf09d203ec5d59727015e0314068832305de0d6207dc08516aa0f6cb0e897b12e233d49258d9519d10326061808500a6184405d80d9052a22c41f9832512f6275c07d843b0192048c5948c5b21aa56bc86e8c592ae618a2091c975140a0214b6582d3110e335492087e316a5032602980bb01f6184404280c3064a25e44fd8975140a25ec4eb80d9052a22c41f982a70192390c3138b5b1992165c1ed96a10d2a2cf2064c0f9087622c41f980850a862f446648b4d1086437466a85ef276e21d42cb967b29ce3304643964b0d161ebc0c686950986139c257801f01920c246e340fb8186014c30880bb01b203ec15380f902460a92153cc5b189a10f4373866481f7030c05d83f30c22014c07d82a7235e2e0a153c085064a036414a88b12d960a9c169432591620ff423f8b5a85a725ec4eb862301f238249208414854f0214079964e854b03e415382d3010a0a94b658325087a4884b268d950b0d0c965ad88872ac90a96152866501e62e82169c0f90e221cbc09182a52ef20a9e3738e0917610a9623b80f316f9048e2a18e091741030e0b780f300a6184405d80d911620fcc042812301862d545d58ce101af05e45aa84c1199d030e09180d701e6030c45a808500a6184405d84770a860a9415393c50a7a) (q (ReplayFast.packedGroup 6 0x14c55e80d116520a2c01a862513a22814059842108aa112c22c8c1d1892316c8508809281e315c42086df0d6e1df4a0440b3806a01b4ad48c4a811b00d445788a518ae316c381808c80f701b462587d7006901b601a806d00a62af40688b290516048c23c897b00f6179cb61407b81a22ca403d8b83006a16bc48b85a10bea566c629407b934e00d2036c0d11652014c55e8c550516048c23c897913f604a460e806d0dbe051c628807b189a19947888c5680f701ec01a87af00a62af4ab984bb04ea394c62b80b32d72316c38888b5102a129203dc03500a62af42a4854518ae3134391961e80db03445948053157a0a2c091847912f6275c0be93990c52014c55e80d116520a2c091847912f6275c0be9399031a179c60e897913f6269447c8973006a1ebc036807b21ee315c0598c5b116a206c42f9713094902ce01a8d1d0e22587a03dc0350b5205f42f388b30c16119c0298abd01a22ca41458c4d01da4c3c870968b015e06745c189010166051403d8c530962170c6c340b380a62af40be88b3189a03b4b458b8301a2099413a8d93006e16f2036c053157a0344594828b024611e44bd89d702fa4e640c685e7183a182c4d288f9122e25dc4ac897308ce11dc5268a4f189201b410381af189a03b498790e1015e02cc05b8069033a24040f481ef001e314c4e581450be2255480d41af806a16a43d78c1d00a62af40688b290516048c23c897712be2934290967921ee43bc25d8c4518ae05c45a5835d1ece0e741cc8f5d0dca1b8c3d387a5096d05f601a8053157a15240be418d80a62af409180351446396c0bec54518ae43dc626412981a22ca40298abd18aa0a2c091847912f6269448b897712b200d41258129189201b40a38c510f5e05f462d88b5102a58ac252417d81a22ca40298abd006a051c62885a90f5e092c145812308f225ec4d2897712b22024071817d1cb65aa462b877d289105f62f385e918a605140c98d93188a0544378414780a603445948abd02f2166c9038bcc828b391c01a8053157a16a46c8807b2ae612642588c4d0a3a13a46c3406d989211dc0688b29006a014c55e8b8302d201b40ac9613072a31447788c530bce1ebc2308819116a5b34252877d0f161e34b898d3b230a31346228c571a3612c44a2412998aa014c55e80d116520a2c091847912f6245c4bb890902522e0c0b481591de2114462d81070bde2c7408890e68253014c0688b29157a3154125828b024611e44bd89a513ae25dc4ac8909006a113c22d8c5b01c604a43be81450bce396c1cd8c570b2e2f9a0a2c0d1165200d40298abd0492406c0a887e718a2152c2d4807b2ae6315c2588d1b189904a6a718c532e7e17ec1ad824902a20e3a091c435086e10e460e8b8308b6316a07dc189052e059c75a90c881a3014c091824b01f6315c01a85b5157a16cc62a854902521abc35a80d1189605143758fb1006a0ee43f687e114463ecc2f388351066316a068c12301f6315c01a8053157a0fa44b0951d2c0211245c180d118b5051601a81290d6a48a2094c0350b6a2f34094807f000a507c16c83e70f6219143278d0e825316d4272945b0009048e0a28891111200d40918e2f035d048e01a8145111204a445a82cf02450516094803502de0cf2094c053157a03ec62b80350b6631542a48293183a16d462d8e5d0dce2e0c0518c49086242cc8508c530bce391c186812926ce38dc2788b791112222c6978b8525520cdc204412980a62af401a85b318aa0a4c60e8c5b01f6315c72e8b83014631242188549101242842f386e7115e182c1678c4508d616d462682a70e2e2c2c3a38c4b25f202bc27483e912c223043cd851b0ee21ff2091cbcd2f1e001207dc03501b31adc064cf110ea9023635b8565232100d60298abd011a00d41458293165255f462a40358192312c046803513262ca2062c4cf09aa0fbc26d8006806b032462580c5011a31640298abd01b2314401a8c5505522f3403880fb270a242c4869039142a048c62d860311a62e0c8248c1c82475d7462c40fb811a00d462a80d918a2031462c8053157a01c48099385120a270407d8c4d0e0e2c4207dc08d0192312c9528523248a4acc2fa8c5b1706492c629403581b231440cb808d18b2014c55e861b115616dc07d8545189a4c6c5e68a3115f61a542588035183103ee06c8c5102f231640628053157a040c9e740d980a62af407d89d312120364081c071179903ee62c808d0192312cab08c550b3e22ac0298abd2b7e5a2462685e70e4612ec29c84f118a6353c2f48b8318b6116438180f997b25e8a06cc08d0192312cab08c5501b2031462c8053157a22ac2cf93d521be096c12a825d274503660cb808d0192312c46280c518b2014c55e973318aa167c9ea92930a8a05c46228c4d2cf21eec39184bb09f64eac238814d076e0fbc95740c9818a02343998c5900a62af414888ad01923154abe88c316522f34240807112ee25ec48488f9270a31442c285a7189a5c84b0b80ed0bce2e0c08987992e4a17d462d8c53087e05f2064c0c92ed62ca462c88ad00a62af414880c5011a2f348548dcf1a12296c9038071126e25ec2a28c510bce096c0a888f9189a044c25d80af042a394c4928b828193031402990a912f6275c5e68abd0522023462c80c90a8a31343918b1b18a21e842cc8e191e6e) (ReplayFast.packedGroup 6 0x4842b381471106222c39286830e520d2c39790bb0e62092c219833908c2081c07a45678cd201046af816f14f62a3419983272096222c894877b2fa2147a0a3c6890fb6051a2b2c4f12e8110162028ec28ac33dcc1c38fb287470e8c3ec414b829656222abc547199115569e286cc80d701ac67f454b8d6648a22a1d20d0dd6152c2a188c50a8215365a48f768a97150c46288c3110215043928be10a96132c2a684af00860f042aa80191c411556021886d0aa915362a185410a96132c46188810e4a366c01d886d2c91152e02183c10a862314461888117c2001c26f893b00c6152c17f82fd0692153407180e105565ec432987d88a9b010c003854b0a82150c46184df127623145f0854d0aab29e45a48d388a9b0f0417e902e8a97150c02180070d12137c43f8f110b1a415c35987790dba4eca2a1cf112131150635b88bd1e224692046cbbf00850036046800c8a4725441914507a8de52da27ed58d2df5051614d814488cb05a4781421d843a1192263c16f098d13ee7889060898f472c00244c19f8e1f1c7e143c58a8a0f1225fc0f30f2511c635b83b916562d221dac84910a21292161c9071216432c81c91b2858301c4141897712f6242447c8261144206aa0dbc723267d026e2cc96c681271b9c597403185420fa45c08d6c802f01b415081c90062005c04d84bf217616fc44080931231026e0e4823d2805005e02b8031039607240db82a105820b0c00b819d25fe0ed404d844b048d0b06160925b08e112fe0188ada896f0a840c38d14896b3ebc1728e9288d700f4b7980f302d90db637e92da86cf46ec33388b70de61b6a036c06d06ce11d49af836c80db010c15090bb110201b4b8b926480db41fc021940319761124036436d8086264c042848f0a5211ac021436780860a8485d888124ca5c5c1b68043054242ec440928111060d9ca7580831d090db60218993054242ec44092652e2e0214247846b1246010c15090bb11024a0408293730f2e0db2036c2a1217622ec5df848f132602140368475a41a48a444b800480db141c603854f00d911c644b922888d70a8485d88bb177e1e4c539436d854242ec441888106e60db4327926524c6015c041935680db01b45f1445990f61db4a9744538ff608d43d8978e8877079c13044398bb6332a219c78d0f1644a49a0442fa766453a212c159086e3bc21fdc01d06ce0c4a1b7d325008219c43b7845106e6007442e905d06de216c3ca83fb2a621472209c4f31631101610a8ef687fb223416c43fb90a6212c37b97130a990f66423884f0de6209a079c45b264a03ca1e4cdd71ae10f1e6eb890e841f375c107439d9bae470a1cccdd725f10e3e6eb89a286bf375c82c43599bae4e7a1a7cdd72b310d1e6eb9418867b375c97e432f9bae240a195cdd7123509866eb8260864b375c48043239bae278a188cdd713bd0c3e6eb8920861b214c42584a4861313b440642c382c6059a040c081078e0b3c60f8c2d17890aa61a787dc81e7116c8df80f2854f47e46b340f381e60a9c229845b21fa0aa44408883116a215442b82c285a70d2438e42c3a3ee0acc15a8013002a191c324831106e6142c65083872e160fd4736829725d22fbc12142a9854e116c92882a9109a442c882851e8553116c928860510bd074639082da81e70a9c229842108b603cc87e8603040e074445a82a923ee494415982b502de004400986450c8e0c441618c2915622f1400292e905b638d48fe82cf0d1e30ac6128b1f0b2e46da161c2b50c8e0acc009831102de5d4c5da910520fe22d43de82c317862a5c169816f2ea6441483f91cb17825ef41ae867d1eb636d474542d38d1e165c5378eb31c5224e2161c2b50c8a0acc008816f24a222d41e78005040a4ba416d83a9091638d48fe82cf0b2e2acc5f580ef158e310c619807100f90aa622d90fd184e180c87e80f308b60a9c210845306b641f42fe82c305220b4c4b9896505510b4e23c922b079e2f22161cab115722abc55b93a92455074622d8603187643f422d8c2721fa116c1e382a7084203cc301922b12e625945e382a9040a41fc928816f000a0fd408192e90b2e38d40e842a988a6308c210835b20fa426c2fe8c38854f116c9288dfe854b05a4301864b2e9616da14ac7250f6a59b4003425f9bae05fc23589d3139e26dc48095770b01097648c904b1969094e333863b0ca907f602e92a883e31fa406741e98396010a0d7c5d308650676041807f2552383a0c6c6670fd61ae20bec4ed028f224c3c9414583ee112c1224129acb6558c2b4412385223cda081d21f04bd03460088019065502de14b91792eb102ce92681f503e502360b181b702cd01ee301879280db244c6004053959a2b145788aeb0bde584201ac03501a259d45e6403580a62af401a807b18aa01b42a4854518ae2fc4626406d80f6315401a806d1896014c55e80d116520a2c04685970b523144059862113a6242408192548167165c0598b8301a22ca4628817900a62af487e8c5b02064a82059c5e701a22ca4628817900a62af42f785eb18b6314c40c94bf26da307418780b92f2231242179368811b02345c180d1165205a40ac8ef6811b00d40368c4b1182467c04685e700da312c14d807b18aa112c22c8c4918b617a4629806d189600d485e8c451d2e0d747af408d80f63154046806d1896))) (q (ReplayFast.packedGroup 6 0x7240e680f3237a010428e8c070b9e089c0e284e3014a07f207ec23d04520ce407e841080bb46fc0b08163052e02140fb844f00ba07340e481b900824754067947b0af60ce202ed1bf197646fc042824b237e113c042805d019e0ce202ec0a301e61e4c8df81f702c20a5c18192a90afa017439084052afe0b322c4c041000d10168ea8004859b065c7bf8e9f1e663e8463382df07263014166892b11ca01048ea875128ca3e6401584048af71fc4271431980460c622bcccf1198653c4653457189ea14622b0cfe30e2a3dda29fcda1228a51e224bc3db092d11ae44a846a831f10ac0c74527888a4b62292c7230c610b4600882d088e7152423944b9855a12e224dc7b30935141e1b78a58898b19a48bf44b58c9226b218dc0412c650186020806084d31be4134431986363b02060c3190181125e1468a0a88d75f743ee446587a230ba20cc2851d6d0ebe0c383ae879b1c9455d41c5838a21121e2cac3078a0f32206c4f112a51016b2a8eb8873b32c472182572eb627421cbc8c509f504e622382890bde1b9c09c8875256d049689c8124870b0bbca2e436d887a48b21a7cd5f0ea9033607180cd1c1e0a5c11286d10ba10ca60798168854b1ab4bcc42798d82141a127d0372ae508c63b694fc8153501c054827e842f19a42c486b88417555c23241f1914e1314ac241ed90120d74216840283d3193c32482d91c05069e210844522062eda0c7c1e5271105aea2d966d0a7d02b61f3804280af00cc01e81dc807f010401f80ad03d900fe01f84e7007e02b47d980571ebe1dbc6af932523a60054a8a83f702d63b0c7c980ad1f66093c20c820a82d70d9c59d40579f2600fc6af8ec3015a3ecc33386951f56015c77b8e9303463754098816b1ee61fb40b78279062a3ec4330910706fa083c7c397051e9105ae02b83791ded02b602080571dee00fc7d58f93005a02b4019920d1f5e1f149ae838113063d7c46885a1092a3c9c0028d8a815b3e4c02b8ef70efa375474980ad1f5e474c0b78039062a3b0c51d970506663d240908fb080af38cc02b80ad23aa3eba02bd1bd0f723dcc9068faf1f660dec7af804100ad052601e8524828f050c3b6846a807f051c01f91d51ded00fe01f81490eda19c402087950fd6085a0a4c1e91d2600947d980410292260446680ad1f5e00fc26783811f363d7c0a687790ac252ac793905f0ae215aa0a4ce131f2500fe0f4803f1dee00f40a480ad23a63eba0a4c03f1c663bda01fc03f028e13542de414783d23ebc02080ac807f00fc0c78ef70ce212a42e1403f807e07a47498f73096a0b7c3f58f27028e1dbc99841478ce245fc6d88146807f3ea40b58ef703d23a4c11884c91f36012c26a86fb1f5e19bc01f818f1ee6125c6ea840d25b60db40f8874d1ebe05247d88ec3056204ec3b3801d0cb2008c6ec97b10af615e415287bd0b6a2e948a394ad26a231f40b485cd034e279435f86bd021603cc65d8ca729760e744528cac854b1e4c0808c668463085c3f5818f1ee62e243b4876f0f260a949408c6702024b6a10bc1e9015a3eba0b5cfa902d61fac26a93310ede3d7c1bc837d1ee63e1ca9896f70ba505ae24b81e91f5e02b47d781e91d260094337910509920d341258f9b0df63ec432c816b1ee606842cf91470ede1ef4293416b862a1fbca4993b10cee20a47af875d05620df48458f870d8605aa0f4c6cb03d207b6a138fb283d307a42d08ef682d70c9c7a440f18cf20d3a056cf931d261a5427384e11c3e02b44c089af02d63bdc078877d2f06387c4c588e7130226bc82183b9004e1a54248835b21b2085c79380051f520ab42e580491a6e04cc8378da32bb2232c03b80eb051607b210bd09f21b20e4c72a8f2681e33e4c7d980f11f5219c432e86771da21d747af97650ae2085ca5185c0842f03c47d48fad0462065ca708217080a54c47c342318fde16dc0e3d2a528a905ae056869509ce05ac0c78fb282d702b434a84e72a563e4c7498e1f130e27244c089af007a14947d487611f263a4c01381692a06081c0798f5f285205ac7d6858f16b6281c1cb85f282d714341bf8f86815b3dcc0568ef70b3e0e1c1c18fb31f0e1dbc1b796f2815b1a542708f731d263e4c70f94711e4e1a4c031898311a2261c4fa8981135e12d4273803d015a3ecc96d8ddf1f5210347af94290ae246640a4813f027a0b64082947d038e1c2caa7832902d208c428f414982da05ac08fc0f329fd02b601e87c7146e0dec1c2858f1ebe3e1cac18fac80af3dcc7c9865d0066168477b814107e6033c761802b210e260c4688abf1e4e015c08f9717237e4394a3d869b1c6203f4324814905fa21dc05645cb91ba387a2e1c5c30b9601042e9cd4d0a3d172e3388f871da20df47af45c38ce23b44a518f5f0b830df47c344059d86054420282131f5a528c7c345bd9f523ecc09984db1d263e4c016849102de19a426784a91f363b0c83a804b130233fc7a48389064e3e1a2d0c3871ee5167e1bc8f5e8b1f20e441a8f871f620ccc98e458daf9224b22c3c0b906791606457862324021d0a2b6c1691a863bba2b4c6d715b22e6a2b3c1691ddd0eb65be97948757008c32c8df884eb150c92c401b80365c0a0c5c4d909aa0f02090c20f2a95017e8ea86891be6010c02f82db07560eb40c5819324b21d6c13a826504da19a40b78d5f0082) (q (ReplayFast.packedGroup 6 0x165c2cc8ce30312463c91c84bb03ee43bcb6d886f0a6e137444482690cce217a08fccf71156274c4d0861b024a2bb440c85f926da047c27484f109ee331449180ed2b7e361c297859728261664258871119c64e0c0c4918f03ee2a4c44087091a26094c271807f0403020c3af411f8bf233dc4e9812515da0a4c30d811f16ae4f5c491853d2e9a00d467180eb02f20cba08fca0d0bf2530440c956719ee22ac4e9812515da098cadf8cc50aca4d9c5c28231040228042578083080a1c3408f851684c7283413682630bf220649b68cf711ea049457682930c36165c2cc8ce30aca331449180ed022a130c3af8083007a076208ac5f92982157c8c78a0d04da20642c98881112209a442f830925e6147427180af00ce0452197c5f9141a48f40f18c8f08d20cba12dc8b5024a2bb4076825b0a621c449a084a518de1ebc175c17f19c5096e25885772282338a086c10d0649066e0b495471ddd04961f98125069a30f20bac1f119d505ce576807107b60a4412d8cf1215225dc4bd893111f215840b98bad0336481c0ba82dd81e633e20cdcaed00e2065c2cb94132a22587cab996792d960b74637803501860baa0bac3db15da096c148807119e242a44bd88f90ac205d4057819702e205e467195732826296c0218e8d0bce17a4202899f19d505ce576825b02ea11dc1ed8cf1215225ec01f810d122e275c2338173058210fc86e85ef04aa066c3e1425b89022eb424c825a89032bb41ed82910c0633e4453848112ee242403889a719ee365c9c285a719c5126605783db15da0a4423b80b902e630f4453843f292a25ec4ba8971140a1bf424c8cc51a4633ac0b085ed100e411c288449987b652540388467144a05c40bb817918de338c3dd849884b70f6c576829104b640e44bc843708f1096e57680711db6096c232417580e20f6c0cb8cf111662ee412d80eb01da481c01a8cc528265444397961e82e72bb40388ca907b6065c67c846714c6299405c80b5016230f4386854b19e242a401f810d058205cc0ba88cb13d618dc0218e9c8ac32bb4662892321c1152e05c8c3d0e1a02bc2ff80410a3d12662d385910aa623b467585f50abe146c28f84f7093115060798bac8a6b01748a9452990d621d43a4451182c258fc2dd92ac88bb48f4927845c893b526c02e8d40893755fc0b38f02892b2a0455385ef15590fae45a85a90f5e59e440a9355094a5c4cb8e90ab07d5123e4d4849d2e1112360b48e1b1ddd106e2d98922882f151c870441180ba2fda006c07f0106003216acf110ead05ae0b48e7c80b70b5402d816a880b1014786420ba4fe082a202c5351e350ff691480ad112d0e7673e8e8b07024c9474f439b8bd20e6a1b4c44912c10d9e02e8416866f17bc1ce42c5851a26e4a454287850e17ac162432bacba3a6a189ccf307ba3002180cbf507ba331a17dcaef15ae0f7455042c380e211046cc815905850b4681c832a859b497478486c705f50a3e01e827f8b7e0174a8142478d6e031483088c507e9089e113823b8306474c33486a11abe004c00a816f1e220ce435b8e010476264c1f68e6d048e0a9418295e0848f19441b4831284775a6c19c83f507e2231424689e704c61c7cb02918506d257ea0c1c541044a05bc5f082291e22152c84c92c123aa474c02083f5069e004c19c82ef060208ec2678d7d03060fd4177823b0b2e0ee453889aa8477040c53881d715e22bbc5b28acd2b9e4c7c5454239844a15043c9422582de1c149088d5f044a0ce2059c05d016508a67888daa844f440c7894225a3a6004c008816f116e199c3f68e012d364cbc98583670ade0ff4b02876f285a1f420e5c08300fe40cc08e81da8283017419b406d8282010c0e581d500d905067e3920d0282010c914804108ea01fc32282db1f8a3ccc7cc913504231cf401f41ff8f9230120a0d07f008648a415083e324b612dc3248487028247b20fec5610ffe30120fbc4af093612620fac7192cc903560c895ad155203520f9caeb151617ac57441c5892a00443bb41bd851e188c866839483770844be041b992ae19c4b73880082cf55ac063416387c6123a0b0ce451386492a0a5d5c3277e132ca05411f810a098c13681ff22cd03f614e8ca6819f321464d8cbc814b08e411d8225280a033a030c455014a509c08f806081bb0e2477640b7837a5cf2052ccbb07c60ee402e829708aa45e4970951d053a0214b51938d0bf6038c30291a303e620b42d580a526722b242a48ceb19c633e420d8c6e814b115457b406180ba0a5c0ec80b701ba144202ec05d237e05840b1829d052e02148ea82b9019e51ec8de86450c8e029465d806101fa06ec0c38df303121ffc0028cd318ce3dda030d1bf02c60ae4324864728f60214067804100ba05840b38061044e07d40a5833906264dec9bb88990a390186052816328f60214067804102c20a5c12381b90ba2147427a887700c106e60b0804123aa51ec8de8163014a46fc65d805d0d36059c8c183bd08420014079829d052e02142cb81cb0cae001c73a85292d7a2fca0b3d1bf014a32ec07981630572191c322947b010a033c02e8161052e37cc8cd827f02ce089c0fa833906260b441de8d8d1ed502960b182b90c8a47540208161039a06e4052919b1006059a052d1d5000a0a5c0b18161237e017404280cf28f60ae432381b901fa) (ReplayFast.packedGroup 6 0x12bc83f975881ff004c00e80ff0ae2490c0558af910c212b418584070c9a163206fc29d19e203cc67c88a5005e17ec67585e7024a2bb4149805d040e065c057851301be18ac116850f01c608fc0738c3d028a0f6c4918ca91cea04b421e8ef103e236bc8838f80828b0a4c81d402f834e0a74678802f195203cc67c88a500ba0514647880900c230f421883db024a2bb41498297260a090c67581e30bd242cc0ae86df09d252620d3c02f19520184885402f853a33c4459805d052e049457680f3005e069c1008ceb198a07e498280ed048a02bc210927c805f03cc67c829d19e222cc0928aed05260a5c4918223005e33ac2f48231191e44ec29583bf03e108c62f48cf7024a2bb4149842903de04644bd83091421088e079847700ba0a5c91f81f9271e4c12100c0f319f20a7467888b300ba0a5c0928aed034e33ac91f81f9260a323c12280af0c5608cc2148f3d020a00d20d3ccf908ee0494576829327e217a44e789d113b62594502897d08fe30f489d8d8d191e506c9b8958482d722cc0928aed052600d407596b522de25ec2cc826119ee05fc111405b82d61f5c601812515da2efc5ab8071011a248c0d38e8d07ca31bc9af803500b65c8a0d3c1a719ee2efcb3a8c02834f1ef40b5c16b04622d5c0928aed034e03ccaa381691806010c0388e7c834f33dc67c88a1024a2bb41188b5705160efc3c982010c364a9495381a70bea2eb412c8cea840308c45ab8cf7024a33c4a098923250e2eb412a8c3d08862b447668fbd171608fc2db85e9040109560718ecc846333dc0928aed07b604bc87d806119e2248cb3e8cf9077e2eb414984450bde08c412c861919d6323c1cd84f108925cea118c12515da0f6c87d80af022208c412a416b824a2bb408880af0462095408b80f32a8e05aa12ac793077e3a7a118c12500860f6c9b781170496018449180410d610806ba68cea83b333e421f85ef040e22940928aed0c36248c149820116ae062467181d90c0e490401a96b512ee257c601840d2b8e088e50b8c6e84034f34ad9822307a225dc12a8111121208820ecc43f114a0494576861b12460764637919706b608c44bd8973040225946758e4f247e323a118c1252d6a2bb2100c43f13ae245c8ca84191611076621f8467024a2bb430d8923052635fca0b817f12f6323c48b923f083210ec6754189831255ca017ccf90b6a0a5c02e80a306ce4ca40178c8f07d231bc22f88091952038c23e8d93024f55cc671411f8b6a049430d8923023e33e42f485ef19d62eb40fc8e471c6e4d9c27881410bbe22244458408823f16d4092861b124603cc45a8bad0bd633ac40c839b09e253049b2823114021014b044117821a4fec67880f3175a045c30e85eb04d1045e67b812527f6248c0868cf101e62eb40188ca915da0a1408b897b13ae465470c82632e82338a08bccf701e62eb40188ca927f633c41e995b6821b03cc5d6803119524fec678812515da0a142f385f919d6079c08b8923021a33dc08c897b061242a208cc9d712e2465470c859719c612ecba093d309d2154c2e4410d824a4fec08b892301e62eb45768031195233c445985e70bf233ac0f39569187a1c3423382851b920fac21b8c6f19c635fc1dd817f12e60434989411781e62eb40928aed006232a49fd8cf11166179c142862513b625f408b8dc9086e35fc6374117824a2bb40798bad050a00c465493fb19e222cc2f3862513b625f418495c4822b0454197851c8063120401890fb022d00c60928aed006202e487d8c3c806312041508499191e0494576811f198a03b40188cf703ca11a4215924519e20a1419e8b23023205c42f588f3207233ac86589d51032086c72c936d02a2165c2cc81d901a20804671403183ca11a40928aed050a0fa46e480312c0231bc6718c3d02fe161a08fc11f177e33da08fc2a10932323c2158481248a33c43de88ab098633ac40c856509e2047c2ee8ce3251626dc2a98599024d130e0928aed0bd63ab44e890cb164e3fac22b8c3c8933078422684052295120687d83db87b62eb407983db175a120402e812515da04bc6788923177e33dc61e829319f2130c2fd8ceb100e0efc221937f093216646478ce31ade1424ba044c399f212041ed8bad00ba04bc6788bbf19ee30f40a28c8f0862126667c8809024a2bb4149929b2bae4dfc6378597096d12061ed8bad00ba04bc67885e701e633e42f48ceb260a037c15943db825e33c45df83db0bce18742f785eb19f209a61348cea87b730f4220812f19e22efc67b83db07e7049457680b919e2485c6478923050a1ba4593825503c633ac412839b09e2338c2f287a11c3216648f443dba196274448889c1024a2bb4142861b12462efc67b96891c32165c67184bb2e560e6cba08553172a33aa08bcc3d08824914678812515da02e42fc8ceb1362245481c81e70bce3f7c08b859700ce0f021cdc1250aca248a197c12515da159466280ed09d214b4258832f0106137a197c1890b26222427c875f00fe137a08ac12515da159466280ed231e062425784ad16ce20845d6936d0ebe17bc0fb84c319f213dc08a403b99e204949cc892304960cbc67584f1170a1cac28a851b007612b4948432f824a2bb41cd95df0a8233e2184c3d319ed09a6092861b124633dc08f856509e24a2c4db8ce32c8a5302131c4f309ea))))) (q (q (q (ReplayFast.packedGroup 6 0x48cc4bd89a511f225dc4af895911621ef4b45927d023630ec05a803b18da0eec9a6857919861f4c68d86590962451c8a082e327d6338201dc067086e2d542da919707ce0d6c0ee8c0102a20f3c1c5400396aa028c5d583f7194e22c457582910f7a1c64075968b086e40349198e5712f625cc32c88f9219e000c4e6870f1431000e1488e570cb203ac38c88b107764ebcb6a8d750d860b8c16482c700061a92018cbbf0fae016c018810702d211dc5a18bab02b2043460040318fae11dc5df8b4300b6123c3de802f15d62a2c45780df15e217bc0b48e1b00623bc408a8ae7007611245668053037a0f942cb902e807700bc3de8bbf0fae11dc5a1805b091e2bac54580df15e2386c01881691de204545738ab5007604e40c99573124504562f788af08ee2d0c0bc859b2a6606f486e9675159a274c4e88449121226dc8658a05156a06b40da8843211e1b9c011887310ea1e1c2c08c7d0b05037e06f881b089a016c5458bbf118205a470d8ef108822ad495c8aa1006a59d424683e5158a5e3cb6840df80b62a2c5df8acd02d2386c2158ef108ae00ec1f28aa12cea123202dca7d0536016c06f8107805e03be2a4803e81bf29f43eb8c01118247341f284c680b742f401dc4c7154100c62228a8a805f00c40178bbf007500be01d803118060494576802f022900c606f803b180600bc0928aed19ee0f5c0188b57020e551c0cd80711032101402d84572c364b342f38cf1282606c202dc031020e045c5ab403199ee00ec02d803119f24dbc093405b99ee00ec0178bad01de33e41df879302324ae402d8c8f1226575c678816318dd046601d82a118060f5c08c83e31efd046601a802f175a111406f803b180631bcaeb82bf191e112410187411e7503be87d803a81bf00ec06f8031180603bc67b83d70076037c45d802f175a33ac0f3812515da0a145ab9547033601c420283f10232115c237842b191e206c36a92b903c24c9c217803508da03ac1ac817919c646e49ec950d094904665ab80ef01be045e01d8c03005e2eb40928aed187a4914a0982c281df037c017803b1806049457680ef022b2d5caa38169021b01c40468e7c81df00c401d40df99d600ec0178bad024a2bb467c844501be33c445280ef021a0cdc489827d187a323c1b49546821b016c01d40ff82d20bb2077c02f175a33e401d83bf00b64df206fc03b005e037c9b7810681bf16bcaad946c807700ec0928aed005e2eb41428ca9086e300c1e7847912f623e448b89d712e605cc5ab846701de33c42b080df19f203fc67582870bd6079c08b84191b92062419282eb18dd03fe07780df19f20494576802f175a0a1401d8ca9086e300c1e7847912f623e42b08cf102e62d5c2338565081a38ec9208ce303c600d40b5811f1399037e678812515da00bc5d68285195210dc60183cf08f225ec4eb817316ae20a407f8cf7173a037c671811919d503be0928aed005e2eb41428ca9086e300c0b98b57054616c46dc8cf90282051201dc1251952300c0b98b5702ba33e49fd815d19f2300c0928aed005e2eb41428ca9086e0f3c23c897b134a25cc0b98b5708ce33c408685e70bd633ac40c811f01de05d405780b9041a042c61e83250e1a00ec12d96cd198a5c4c73f403b805e2eb40928aed19e217ac6758175017230f40578c0319520f3c07785970bce0a1421b847912f6269447c89d702e62d5c67b803b022a338a0bac12515da00bc5d68285195210dc60183cf08f225ec47c930f1cc233149208034823f179c08f8116821b32a467888b302ba33e4601812515da00bc5d68285086e0f3c23c897b122e05cc5ab8a231246044479a89b1021a323c91f8cea82bb04946018ca902e62d5c1e7802f15da20a40a0815d19e203fc5118cf702222e7420e839b19c505760928c03195205cc5ab814110522bb40178bad050a10dc0a2d1dd2d6222fc2fa83bf02e905060178bad0bce17bcb588cf0806300bc0188bac824f00bc5d68c3d088e04945768cf10bde0cdc1ed83f31952432c4ba96ea823300bc5d68cf10736390a01dc12515da00bc5d6828519e2166470c85e70075041e01783bf0f2605a4aa38f0281ff33e40178bad03b2041a06fccf113ae0494576802f175a0a1414385eb03ce0464491402f807e049402d8ca9005e049c5ab402f824a050467880ff1246016c65480f319f20a5c02e802f01be17ec8d180b319d6323c2da8230828303cc67c805b19520494576829d16ae269c67b814119c61674b1141418b4e365a07fc2dd024a186c491805b195205745ab802f01be17ec0a28ceb187a113c64782310b6a050407f415d80b632a4092812782e6300a07fc42119d60494576861b12460a4c2f38605046e08f467c88a501fe30f422a92cf1952323c23381ef138e13a429e803501d65ad40f8916f12f60efc4b882612b1605c42ba812681ff049438381250c0a33e40a28315114a08f411b822f0bce108430d892302ba03fc25781a72826093ca8841a7884245bc02d8ca882bb33ac28c84e902ba049457682930c4645bc4e78ca9138235bc9358c8e82bb0c54092861b1246504ca8887af2db6122a0a2c12515da17ec6758807062a186c49188290526179c1ed8297195211fc21e92b112f607c48b786df12e21df42cb80b3045e03fc0a2851909d249ac64780a3077d051602e8297062a) (q (ReplayFast.packedGroup 6 0x1a40c6868304e6420c342830d012501a63f583d909b638042b782a50eae1dbca2a829480b71fac1ec805b0d0a38040c6405b80b61fac1ec80a50bf214542788069124600fa034c05b0fd60f642fc851509e25ce407984cf09b6165c333877d0d2a22dc07c82a5101a141c3b6966f00d216dc1dc8993007e226c44f809114c102963f583d909b6199c68886ad2d3622dc2b7817d09f619543b78069044a528c5ea4093a59a22e412884fe81232b64b18408b94c21514189408586023272034c64f000e0a54700825c80b7127c94e84cf010a1fac3338795264e16dc3b68e5118ee099406a4053800e424c196823880771a246f9847100bd00de02f83b28007000c079803a800700c46538aeb0006323467a96e312e62594bd5803b006e0a5c02e805300b631b40f6938b03c64d0c674405b87ce0d9a029c03b000632340188aeb194e02bc0298c6d01c60b3a029c05d2dc625cc4b2897b11f20a440f6941704ae338408985ad00ce21c201bc03b16aa014c0528b5500a600c46538aeb0006323467a96e312ea28144b9896510125eac01d802f11620a4401b85e70bf608f4049940f19d230ec36f827b24d900de5aa80531c56517c0188ca700065eac67a8c8d15d600bc01b8c3b27821b9c01a87d326e6330a01bc15107a25b8c4bb890900b6265437e8037003e04f4ab98ce102f2024202dc151092e3002029c031194e2bac0018c8d19ea5b8c4b9896512f623e4bd5803b040e0a4452f802f00a6117c18a80e30186056c0aa805b299a0e0467493f72ade17ec12b86fd01a6505408d80690115034e4cf899480b70f44b718975140a25dc4ac8931101222c442085e71b26016c1c640c387a25b8c4bb8959126224241c5805b02e202460d58c0080b70d6c1ae8c6d0f620edc60082bd00e20b9a029d6e312ea28144b9896510120a447788053299a33a445885fb2d46092461d80af0dce0db2029c8b1107e21046bb8c3a8077000c6468031194e00bc5d5896912e625940298cf508c200ec07f8b5480a700bc5758031194e000c6468bab2f5e25a44bb895912f625cc4b2805301a630ec02d8c6d015e245c48488b10e1a02441ad919716aa0f441ca81590bce300449b84970356165c4ca817102f2146c28f8ce109ea13cc0fb409197562bac017803100063234bd7805301a630ec38688b5194e25a44bb895912f625cc4b2897913f6016c63680b1134a079452e8a5f0806426c40288751016203c67486f714025c4c21989231986313c93b85290cb2236202dc1e5077607b41ae938b19ea33a445a870d27da2802029cca712d225cc4b2897b122e25dc4af81e515d60a44178821f0436330c2f3815916aa00ec67a805b18da0eec1ae938b00a633a42028e971ead016e4b4897312ca25ec48b81e50522086c0ac8b550076372467a4053916a0eec0c795eb100a3384432885f0f5e5c4c186403b83ca393c0f6835b232e31b2001c003032e00bc0188ca711622bac1488a5d14be1ef41e887ab12e625d44bc90cf140a27ec02980350e3203ac50c9101057a0bbc2ae805b18760bcc01d80f319ea28bc37389952cce19f4061959119d2201c41f865b0f024d4201dc19711622bac5d580d32d1600ec09a899519d2179c91f405b806200bc5758ca71162000c0cb83d10f5625cc8678053006a4404177855d01d625ec48b846700b62eac0b481591de2114467a852719d25174048810702f20b04600409186b62eac0178031194e22c40cb83d10f5625ec48b8cf50a4e33a40b481591de225dc4af8c6d213e4dd4ba280de80b7092c0178aeb0062329c4588003032e0f443d58973219e014c01a910105de113c96840538062329c0298435086e2b8461d8e491755014e02d802f0062329c4588aeb0006065c1e887ab12f626944b9829108ce297452f87bd020e05e402989230af2330c38b87d305e203b4a728d1b0a5e12cc32c809100465b5c19294ad13ca263446581eb09dd014e0018031194e0f4402d810702f200bc57580530b2e370c60040538e5e47f402d87b1005e00c465388b10006065c1e887ab12ea24fc17e8053094a208c99297c680a70bf461d82ef005e22d40298cf4820f000c67080df0b5259e202dc031194e000c1e8805b19c2041c17e8c3b086a5b2c06f410780b633842d480030062329c1e881970aba037cab98673097609b40c881952795037e0178031194e22c457581970f5625ec4d287bd124615e466187d301da539468d86592dae3a8a02dc00318da05dc0178031194e22c4575819707a21eac4ba893f12ee257c4b987a926ea4fac15e805b175611940388c0080b70d6c65388b108ce4ed467a8ae101be33a46d4805b28b9037e403830f0e2e330c686934d00b70bbc61d80538dce0c8201dc3d11109000e5758031194e00bc5aa80a30b6a2eac001841b0312338401d8035278a14f43979241097a13a42798ce902c233d46e48737095a1ad4bbd937680770a440518bab086e48cc4b990cf12ee257c4bd88b108ce1c640758a1922020af41778a1718da0eec0bf87a926ea0984187835b2ebd000e017803115d6000c01a8b5501462eac65388b100a603b4661803b13664d3461d403b96aa2bac018802f000600d402980ed198606246708ca70522028c5d58437246625dc4af8959007631b41dd85c727d5014e6538291005e2d540518bab086e) (ReplayFast.packedGroup 6 0x108c21b8b8e82af0f7c162414f95563992094cf111da9047e2028f96821b10140ab41039e223802076c2d305b103465558c3481971674a3540b385060882051cd5f01da16d407980b3043a00fc2da80b300ba016c35b829700820f9c15380d101461a5414e8aab040e065c0819377241a499c065882d0bce5a0c75997050cd600d4001802f19721c64a76866129d1040e35b823881db03cc1dc829d15560a5c02e920d0082357c0b78157273a040c2ec83150b2e00fc086851f0bce07bc0eb89392e0a251c5a386c30e6603642a4951f062e0602072c1e10dae05cc11740e18062309a06cc17f0a92329a06bc829040e118a062c4d12789021e0438efe81531ebc3fc88150b5209b4b6685e308b102760a0831a80bf4f14418401b81b200c200cc0a909aa136c00386ad013a031406b82db00323c4416b8dab28fe006c02f85a7099e1acc0348e01079a16540708b670c2a145411692c681c3071c0e884390c0e10547bc40d789aa136c00385a7099e3c4435986ad00d241ec14f93d92b1a1de4410871f0eae231427b86dd16ce145410281c7035d031605484d509b6001c2d384cf1e22027435986ad298e01a4062907b27b2563438f8757118a2d22062c03f1e220b5c6d58230815302a42a18b350b1102a6021809d8d663c442d580a90a862cd404e80c5000e12740a540c58b5601fc26981c3277e579c0e981cb01ae0c1c589409d8b563c4404e81dc815316ac78883c1013b134c6a44069819205bc064833f00d2027405480c503b902a60348b1b1e2243dc05483ef2f720c9c11340a981520ee419f80ed0ca21acc03481b71e220c54abe809d21ee1c8c01f87330fa203942bf8af3116e00840708227064e055c358851f0206179c2cb81ef12722d1c4a340ed8d6601a404e82a50376104c267926681cb0fb41b587d0815302a426c80c88153047c034809d24ce02a4729406981923c4487b8069072e0fd2034cf110e46279c07280ed2e421acc78890f70e4604a4b2491752db618f403482a48253039478890f70a9903b607684cb0a024eaa076c6b301ca3c4487b87230d46010c076800681cb3c4412380c88153132c064409d9e2247543aa400b8d661ab411e87f707ea231411f82d50e3e56348c290612d3638042418dab0016014c26a84cf025237340c984b51ca21f7492c80a904de02741158011029e0392094c5b72de204a211fc7f7044d08f63fb84d5099e002c9ec85b707ea231416a871f20c2357c44e4095812a0a92054c5190da602a470885d70551021e043803e82e70a440b9423b9a863b9477841159dfe0d1477d40fb81f60452042c0fb0109000e07d8002847303ec20d423781f61252119c0fb091900c607d8030846303ec1e241f381f607ca117c0fb0ad104a607d8128844b03ec44f422381f6226a0c0c0fb0301087e07d8270843703ec319420d81f63fa202cc0fb00b1081607d888e838303ec0e0420181f620420ffc0fb17d507e607d8a6083ef03ec2a741f181f6248a0f7c0fb174507b607d905a83d703ec63240e581f603920f4c0fb1c35079e07d86ce83c703eca3b41e181f62b620edc0fb2d5d076607d9554838f03ec15541bd81f629da0dac0fb154506c607d8a98835b03ec54041ab81f62ad20d3c0fb15a5067607d8a9a833703ec54f419581f62b7a0c8c0fb1515063607d8aa0831303ec578418381f62bba0bfc0fb15ad05f607d902082eb03ec556417381f62a3a0b8c0fb154905ae7c682e51d1d058e2db97b482bb00b40af88fd130e39c48788fc2827b0c9c09e415b892227720aacf1117b10516064814508ae05ba0a2c2252e3d0506788834e82730f3c1e98c04822f4c947e340fd870e3f1a07dc34d0499033639e909c803b5a7c017400d8086003400e8139008616d4bc5401d80860a5c02e8187022e076a006c043052e01740938be100fe020c07d92ff007e045c787819d1eee0334bc58dd1001a19d400e84210bce18142fd85252042042467a8ce919e62b2440387830896464c07e40fb8b56017403f80fa81132f5c04483cb07ba318209ed603057504e64c98c66826b22dc5004127aafa010a092c543173d047e26a80c882334834213411789b6032207dcf0f01f504566008bf50a8a2a82089cf9f2a823cc2065c0cb082104362108d8d23462b92083c16901763bba07fc4a7141239e207ccf05017d03b634482750d71037e82293e1231503568a18b350f6a4522069c03d1c61030e3ff800503fd00de01b83b0815f03ac8f040a5840a02861c3837b1dd9027eb3a8b1707a22fb2049c4cf053102460b4849a8117140c1a9408998d20f0c64f408585f6022c042405b8112016c3f6809107da061ca1280110f2622dcb8386510ede18ec39281e88123016c3f689930999016e3f6805300b6438c1fa405b80b61fb411d84cc80d319442798b4080b705bc3f683f508ae1e4a029d4a11a221fac356805307b21bf4355874f0dea094a029c6ad09aa136c3f580690ca21dbc02982951cc6094a029c7eb0122133c02983ef00d21dbc26a805b0a2a147c050809f065a060c78a405380d219443b784cf09aa016c26d80930a2a147c02984f10aaa0a6439183f90d75014e04f832d00a63c52050c5b1038d024e3f58091adee089a034c667230a162c3ab405b8fd6199c267849f07b2016c2d89245117217fc28a851f0142))) (q (ReplayFast.packedGroup 6 0x4eb2003c041000e016c00c8135003e19440058993077255f435b86b30d2a003401f806902823c4428f80d1103e07e4111822502462074a4a817d021225dc6708a0f0f425ea200fc00d001655f4003899307721adc34a803f00d2165c2d58122803319440348019107a13fa00cc1411e22010428c400780160034034800709aa13640ee8019003e014432882e109fd014600c8069003e5464003850109b2002cabe86b70d66003401f81411e221ccc8c28051082a1e3c7a58ec71f7e3a640c78fc080a3001c997818a8033001c26584d50016264c00c80891b6e061c2a184d9221e0774257957d0d5a1acc00681411e22146c0288607116e025413f87b480a31bfc59f865109f90066005800709aa13640ee84cb2afa1adc0a08f111eee019428d809900a217e400c80848133001c26c84d51eee002cabe86b702823c440a580859a7205f2032c03f000e136474684d51eee002c0ee84cb2afa1adc03481411e22007c028814b02fa04240888ed7029e3b62028d4dd22be1eccaf3401f800e140426a8543001613648878d8303ba132c25786ad0d66026427c84f70286563406a8064800f001c26d859701463c440a0851f0bce002cabe86b7007e01a4042912303dd001e0518f1102821464005957d0d6e003439981030a862e7c003926509a601fc041808927063ddc7be8eb91ede3db478f817d2382129c01580b10926014415680b913022d1c4658f41025a02ac00f40a39326002a044c00b2afa1adc01f8069107609dc2a280888017002c0b7403b80a606ca005c03b008608a435b800d02823c4405183f10016089c8718169089251a4b248d8103d23bea051c03b0452046201dc6b707ea010401d86b70146058c45b81552616010c78881410a3e146400381252f1e516c4cb40a39e22050418a8069024e5ba4003812500a62b2a01dc6b71691003602080c9001a1d2c0b7400d8076032478b800c80770324006899301450036064800d000e04940c080f3003200ec29a951a831f197c0b941359e2204d20c0c0690d6e544a092c12509cd05ee59283c10b2e3a3434081ff00e22b1a074c0e90235048e11280fb044607e40f581230f42339cae68ce082c700640b141738fbe27f20a7c57319c10516b0182b4808f011c0248fe4823f047c70f8fc282531f14b4689bd0b49039600e87fe81c3012405440c182f64f9a054c6c3011e008c03b93e711be238c4cc891f01820d8c72f409d805e128c00140579d3e0e2473e4037803a053c5559155046a0ee443385e710361e4401b85b50b5e165c07981450006296c0e34037803a2aac8aa96cf2f8d00763c680f3116a051400e803701c2217402b80a917323b94220809d2b55015e07085e7277a1e3400e88b5006e051436484ed0eca1bdc07983bd00ae15b408382331cb60602070c01d116a00dc0a286f7077a03cc0a2801d116a00dc37b8765094a1ebc9de86c9155621941b78f7701c21e3402bc0570571038621081690ada041c119964f1dde27140ac81bb12ee25ec4ba8b5112be245c49f95eb035e11445908b2701722d4c1c2831e815305cc04e841e806f4ef43c6878b0e4e2aac00e88b5006e179c4328421028a44a48c2802f006a1c4444880f30efa20a407281f1000622bc05480e1204a07d472b819112f625cc32c80eb282a23e4867811b06320d0a070c4212c9a165c2f385eb246a4864806897b12e61a5432c89a5219e343c07081f3032a503496f84e928820c5422e40e1877248d44bb895901d6505410a839081531e2c3c69185005e000c01b85e7028a44a401a8727155603cc414817f2cee32741ff921b1a3613a425880a9191100de0a2878b0f1a44a48c2802f006a1c9c38880f30f7a20a401b80e1277a03940f880032442086c1ff88af29da48dc9018701193a486c68d8659257e1b04a5689ed0ddd038601b81450f161e348c2802f01e606445cc8e5b277a2eaa01bc78b0f1a46140179129006a1c9c0a280f3084200dc0c88a45148e2e645d0829102e622c421a841f0a8e02b47268baa815b23dc3124037884205143c5878d2252461401780350e4e03cc21b844114a23b94529817f193a03842a38e4d006e000a04ec6f7094a07ec18296e6806f23dc91b401d90360514079801d02e63b9200ec14501e600dc072801d12ca25cc4b689d7103204a40178003246605fcb3b90f4806f00744b289731036212c424814501e6458c04e821f038e00bc0b99232803b1e3486188171032206c4258849100a22240a280f3116a00740db916302d2071c0b98ef1035e063c43e835b06f206ec056805b006d02b67b587ef0c5e09940568e030d2613920a2c1450061007640c881b10962014079819302d2071c0b98ef103d206bc43e8379003a3f5c2a48129005d0076079881b1096064c0e38173108e222c02d90950039071e0b4823a8377574459841af967205645c741939032206c40280f3037606bc0c941bb9dca31fc652818f21363ce463141b7994e33a464697af17564e2c84d8c6d06b6465c0b4842516a906be23b80f31092458c0728819108e206c42588050772016c1f38129005e000cb2b897b12e6275c4b2847701ca05cc4578f8d035e189439e8ff0835f22bc0f98549035e063c63585eb170d06be5c78ead1915063e0c7938b1751064e3c690c3111222d42da86af1001060684a802e82e7) (q (ReplayFast.packedGroup 6 0x5c14248866302de04342ec8bb5062a129c4c0898b130a266447789ef009639f47768eeb20f20ac43b189892d0a52d4a1c949713fa1c4c08780de80970e047458dbb02423cfa016c0411f32012c7e28f03005a013c0328a75004a10140e280011e66033401f406580ca2aac000406581060d6c032842100823e640258fc50cba3c0c8fb8f510d861b7c7cc802d1d9a3284035808f2a3e533c30f8809042a393c813911c810701947a882af00823e640258fc50cba3c0c0168f6906f23dfc20280010d86020c18a80191d9a01ac047951f299e0d8430f88a30e6a056c10a80f0810701947a88f031ed20de47bf840500021b0c0208f9900963f1432e802d22163b34650806b011e547c1fb80d70c3d01ae7cc84ab1d99019678180691ed20de40328f7e80d30c9c0a24065800e1014000804f00963f141088c02809f01047cc804b1f8a1974781802d000a013c0128f6923ee35341bc81311d9a00047bf84a7130226640328e9f00d20c9c99182b3056a472c1a4834b0026191c1d48d47081e029c252806b02ba065c0d183f50fea3ef2035c0251e06081c10a8b3310ae3d8a034c0011d9a129c4c0849119423d440359684809f012c0028fc500823e640e28a751efe47dc6a682e51d9a000474f84a700665c5c4c0813d06762664b34404b82de012c026c001021a0ccc53a404b808219a4906816f062a12a47668e9f0d2a3e646f78f03094e04844c58f5111de0c9c7c8821321a200fa007c04b000a045455580011a5a5d4c0348041004a47dc65c8f6902622ed40168fbd26ba262c47f8aab000203346f7804d001e0632026c02d02be41dc0cb80431d3d003e0168491055a0564142820901625004007804d01d2013c168406987021f147b04065838a5c5c89e833b1c2a34fc7a8405f89ba001c01787c9080a000408a80630d2652cc01f900f0e7a01461c08fc480973cac6408f328073001c0338005011a00bc0c689f117d90096b9e80b701ba3da200cc9bb0031007e097803e80330cd4198803901b600fc003802f23a60036000873d20221dd4043400b800e00ba000c00b1d3a00043dc8f7d237a3f1c1bd801e801700048de80251ece00643de8001007a00347e18fc709821f143b18f7d1f7607340a48fb70276010408f800b130246fc87283f5025626bc1f88b5f072616e41b2837f07ee3e3c5678457090a120c4f0846a804b0a3c000400b801a0014798800101b63b2c7e18f972e22002ca4040198002006400fc28f1ecd006600f8fc700320dec7be401f801a3f0c0208f9700323df4172800101b63b2c96d8315125228ca00cc001003246f47e34019808200347e18f971c3e260c468898713ea262c4778981135e5c4400080db1d96008c70e8f31237e071418a8f670ec600647dd81491f6e527c3c4837f1f1e0c9c2868f4f1f7e17b4a1c40198ec60c540068fc300823e5c70f898311a238744c389f5131623bc4c089992e22000406d8ecb00461e241bf8f8f064e3d3cb42808f28720444087801900e204a42f782cc803343ac35386391146425c17c400da3aa0006000800d021a3f0a006c01900825c4402586951f2e12440008f011d3a00948d589812086007c7b381c51e62001415680492506395469b800b28020e4c19d80eb1d96067c006826b071e232c04b8f4e803f3c04b3f804b00323a744dd8928803300047808019038a3d9c00f8ecb23ee0df47c7401f8002012c74e8041003207147b397111f2e3c048d5898b11de007c0478f4f0702045c18a832701f2084c7c7401f9e02012c74e8025017a0c541c0811680330104b88804b0d2a3e5c74e8f31000a5202006c13302623edc84f8f6680033c040258e9d1efa00347dd800105ca3f0c02980fc800300347dd8f7d00324414780804b1d3a068400f898b11ce00041c38fc70ce2434c4944019801a3eec780804b1d3a3df40d083150032007c4c588e700020e1c7e389292a620e0c7c74019803213547e140199e02012c74e81a1004a13247cf946511be238c46688eb007e263c7d385050a023b2c4948a2d1f7d00360258e9d1e023df4012800d1e6228fc473898b00820062006c0070096165c0ee8f7d001a014426287bd1e02012c74e81a100a200fc34a8f97004a572430e8007037a4054017405180960a02006c00d1f3e132c7be8fc30f96012c74e859703ba3c040d08b590ffe03941ba805e801b001c258804b0b2e3c0474e8f7d034201447e18041003200341bc898705be3d9c4df8f310d1213143de86ed0b4615ac7db405f86f23d9a028c4b10b2e012c34a84e48097010c02580511f76075426d85b51efa3014a1384c080a3001c0258c0306aa3e5c780805109a600fc4bf812f1302078c02f88cd0b8a044a028c04b01060d547cb8f01284a00b47e1935d130623442cb8fc703fa1f141c092291b163d9c0cc8f3080973c04025920d000a509c0e2968080973df4a1385d4803f3e5c780802d20ea3f1c0298fc32e22421a00cc97f1f2d00367cb800d1f8e198c025930303462672006c04b004e016c0298f7d1f7606a45c6930311be239c31a88cd131650bc4bf85731e02051c7db400b8cfa042c0878111004601241568de92e223e5c24890eb1412427498188a91302410c72a82cb02ee50744fc89ff12be0984a9681372971001e0648041000e0a94081856f001655f400681411e22) (ReplayFast.packedGroup 6 0x27ac4cc89351e7e3d041bd8f5080ff51fc06140759666222448c80c280df040492d806d00af11d4abf4017a452191c02e803302da04fc03f82e1023a48340e481c3051e0d54027805723fa13fca2e91fb08c2005c04540578c5a09041004051814a00b2027c04f008616c4035803e809f013c021807f09b600142688df7018a2a5416c86452841013e01f80430b6201ca003ce39000d00a606d851e800f013c18a907f012a0c54003816f0041001e55580071dde3dfc1c08f5714ea47dc02b40079556001c8fb83b914ea001c18a9506800f000404a8075000e023c01480a109a201bc0d0805107063aea028c001012a13440378051063a3e3432c800100de025426481d7289a335a014c00100ea023c0038315016e00a418e97471cee19ec1aa85d919ae00fc39e978d2a9a5952014c0b7062a3aec7c68e8f005219ec1aa8cd72d3e5e343e3954d1f2102de0008051016e3e3432c94730a7d02de02880012e8e1964108853e811f3bc418e8eaa80a3019c6b5816a800f01d4003809500020c5471784cf09aa176466b866100de0284843898b11ce023c2678f25007e01440d0863f056e0b7c75740a19d7e0c747c140758142013c03a40a18a1601a402780a11e0501d60a8838700590146033808f099e06fc2a88f2500e9001e04a80070b6a0142003c01b000202542cb85af062a002c3738189195a14ac003409588020c541e0406f9cee0c747474051955601440798315009e02540f4803f0a9202ec92288b90bfe2c3202bc0692e1501460798169062a4c94028802d14ea02948fb8aab00d2142a028c0f3105210141948001009e01448fb81ed17950146202802d062a012c755850b1de2010c0b7910500d239f4ba98ef31dda387c1588763130e260c4fa88d100163bcc000865f0dc6056c34b8699146d013e18a9324808f011c074402f81c22e42013c9a7254e03cc1038d970b4e00fc013802f001632b45358a69031233ec673815700de12c49e28034805f0a740798b5a804f013c00540218042009c0208e90804f1014000803f004e1cf432c802100a2001402081c509c2516c0158ebd127205cc7a2802f062a0c9c17e8f8100ae10ac21689f2805f01048df9325197100ae00c910a804f00840208f9480431014000803f0cc200840138051016e00bc0158098816f541c06d8eff1f8a47dcbe54051807e1014000873d0131009e20283150032009c04c402f9d363b244f48f2e804f0004330803f0e7a0cac7648c17150e218a010c405000200fc002802121e2262c47780270e7a0cac015831500323b2462e90d1032e081c0ac8169010d00ae0e28405007e403c000873d237e4c940288086804f00840178027237e4c940164027804200bc2028001007e43c44c289ef131623bc33083150032533c31b86391052009ca498fc51d3e5e3470b8c5d21a24a1c73740278032524c7664021804200ac01382b3003239da017c77d000a071415e803f080a00041dc90f11302262c4c289af11de27bc0178e9b05d25d4c7b289330292036c8df89711f6a3b2418a949f287e43449258636805f1014000803f21e226144f7877d094200140e280b7062a46fc885839d176a00bc08890af0a4201aa05bd4cf0c6e18e43c1978c8157059417f8a84814f16cc03940a381322dd42a481ac813b115ca7f4007800e0272001c007000502660038c02812f001c61e4095800e551a047c007098902360038b3a8113001c2664085800e0832041c0072a1101ce00381f680d7001c0f84065800e563a02bc007034d013e2ab8188809b1cf4000404b800210840168a75004a0e240e28eab009a3ba477f804f06aa012c02b404f805a0e242108a75009a3bfc01281c51dd219f400285d900ca04543658001005a009402b8389038a3aac774804d009d01968758ef2809f012c77f404d80820192025c3ab007d00be0038aab007e000400a802f0e7a0034043851f025e1804ba98069218e555a018c04f1dd50056025806b14ea01a48fb920d0d2a05bc6a68315009a00540038219005a01cc23480830062027a041ce8d1dde3db475c8f41041e03d2039d1d1070e3bcc75584ab1dd5005600391d3002a35340b7806923ee09cc2628df506e20dcc342926507ee11245a491d080d7001c0258669080a474c0b7801500d6158c20580730fee09cc10b8373090a11441a888c880e7474c00a84050cd205bc2b1840b074a01cc90684de80e7001c8e980131abe10143438df50fe6156c01f85190da614ccbe281f080d7001c0168065071205bc18a91d3002a012c0e2810d05de0c9c7c08f21092241d44c0898b00d600bc0168781021a20ac41782ad0712357c75d920d1d1e371432f816f062a1a5437087130972247c48e867f099e0d7c6d28c5c80d7001c0169075130a27bc4c389f51302410c466920d07123a3c6e2865f18be18dc31c86410d7e1af43c487bd115209cc6fa83710d0e0e4c48e912f2a82417c96f87a10a450196016810d02de0c548e98021009607146af835b241a3bcc73e8eab1dd2129c02489811316261446688e711de27bc0278eeb064e3bc4275866d106e18e4320855100e602fc141803f0e7e281c003920d1cfa0ee434a87bd019637d4a1786871239013e253898513de262c47789811332197c4c49685296a50e4a4b810f2b2d012e9068695005a009465c80a52222)))) (q (q (ReplayFast.packedGroup 6 0xd2023c33b2341010e1ab803480770d2c01a4037810a31ea00ac05b002900a60018043000a00845ee4027800a000a00bd2b90069000e0c68003013200fc2a48c008007005c8818027002e1f5c001807500f655fca9b802c804f005c68b87d700060024abf87930059005e01480032f86011c0138b170006301c5b88099002e0a3491988bf0b5e55145ff897b122e149a014c027134e011a013c18d008e00a401d802680532dc46028b17002e0264b13897b12e225dc50783df008e0a344588049087e00a45fa8d230b0a2ffc5fe8a7f05ea058428881571d4a5b840588278805325e44fd80991162151c38b8029125e00dc2fa8bfe8093000c603403792ea28144b98467100e01bcb6e4003962e00cc024801707a203cc00183f5009a041a001c01707a2026401981d9006e000cb2b842112f6245c5b888b51556019cb098bfe800700cc001404d962e012400b83d100be03cc04c804d0346056446a81ac809b01240798b17002e0f442b3404980922f8c0038049009a2aac079803701321b5404491bd02ce021a026c4571b590126003804908ae2f1a024c0f302d2059c778842b16e1004602b88c1089242ec002826504ce0c9c024904b0d1a1ca4b608671284a00441ba96fb05b5012646091a108a61aa49b0401f8082007a023c073007d00be0638061062a013401a809900aa01944578079008e06b40518b7b148629045b58293009230140178b6d089235cc056402f8f460a4c38c80eb115e11b4404834707920d7c1cc832311e2253434e869712de11cc017811a80932efc0634047809a031c02a807900ca00d45df8289013222bc38c8061054211b4602804702ea08dc0d887a300a6273c8678347061e0674403844902e2534410182ef06864b7c073819b0c2613c40da81db00d5011e030804701321c6418a80eb0a9201b42f78e43122653ec69080af139e1b8405a804900ee433c46f94d9068501b604c854901d60ab414488af0e3211b45258bdf0f460b24163807f139e27548678965061e40e44fd83430a5211cc08d806d283901fe04c8d7321e9011e14480990e3201fc07585491432252c4a790cf12be275c47c89f72d8e390c239811b11f61f2c3e08a4b14922f7c05880b5073e011c060407f813222bc38c846d02ea08dc0d887a300a6273c8678347061e0d040ce880705de1124a68817080f30f8c032803501321c6403082a1177e500c92d90bb180a11241ad888112ba499415e8079035a2dcc50c9225013501e604c8719051201e40ba8be9181a03ac0f283c7013501e614480990e3217bc02989cf219e259450c8e4f0339019601a80990e3201842368b75182a228c03283e3177e500c92d8c0508920d6c5f2969312ba393c60589670f420c42032cbdb182a0184bd3806508920da4602977500fe201c607973f00f213c43c980fb1fdd01fe3d18099182a228c38c846d061e287c6b9913680cb2efcbd64055a1f6031a029c09900e65c62017c02f220101369b780c6802b01048ea801480771bf40718041007500a638b9044802700348ea802300a606948ea802300261ad4254821900a61abc55580410fb600fc26f85190a66020a009c6b50572004c25487e500a61abc55580412a8a14643ed84df0a66363a011c041002900260048aab008200a2004c03f0012013400540099556036c01f800d23aa008400080071d363b247bd8023182e00247ca84c90a023e746f38fa48013036c764800d1d36001c330886300120adc1ea9474809b2aac026403b8c02147a013c02700fe0fd2013c07f00e2001c02a8aab004e025c30097d500765af202ac1b30086001c04b8aab02f6019402a80930076062c9908aca80ff03cc00384bf24fe017401640718272005e01f80170015007e006808c802f0364005817f003e022c6558bed168601c400b8d230b0a01fc4d38b99194632940bc809f0a4e482c059408b96862fb43de807107c20fd402f4017993a005c01f407f806632b203ec793041501d63eb80330f260242037c7bf061d01b634e80a880d7274c4db9289096214ec29c80e71116097a033c01d1401017e0068e8c80af115c01b404f80320ce201cc3271e8100ce02085ff1556147c00c80410bfe2aac885851e802f151c0bf400f800a3dec78f928d1d710036a13907f009e4834021800d0ab20ff400280a7007d003602192290c8a00cc006920d002e0d540278aab0072015c0e783b92452192400c833908424834033800b00be00146028bed031a11ec148800f005a55fc4bd897306b60e8c22888f912ca039c5f184172136046c5fa8bff1a4601ca02fc00100160ee41aa80672e2e07148fe9753009a1cec02f8cab0306539466340578086013c1aa8017241a00cc91486450072061c006806722e6030cb8b87c902a647f4005806b1956060c663802d070e01f201cc3ed2ef6030a019c0191556003419c801700da115c021804f177e00ca006c017009e2aac193800d00da010c87d8961006712dc02b400d80860c9c906801706aa013c55592290c8a191c0058a750772079c0e78a95004a00343cb81c50066039c01c403387da05343cb83fb1ad204146aa4017851e010c0e48017064e0dda00bc0430392070c02e828f00320c541aa8033009e2aac19c920d02da48a4316855918e204fc322801700de01d4414807f075e0cec0008d1f0dde) (q (ReplayFast.packedGroup 4 0x64007810100020044aa184870912469c132888106ea0ecc8c69424802300640078101003a000c0088792803b02740ee400180321bf400097d50015000637e80310001006600c80290032003c0cb83e3005e011c0024019801e006c00786fd003243ec22b88bb00060fc40278045000a0e841d4803b076a009200cc6fd008200043c98d2d005a55fc00281c500321bf400085d9004a32e45da802d210e0c9c4c089991c2a34fc775400f801e0024020803900b1003e01c80530082003c37e804d003a19c4a80809f007e0bda026c6fd0002014c020800d00620132029c041001a00842734039801e16d400684d6806300641dc8315008200b453a85d9070e0dec1938e7d1d5600c4779400f80e2003a00fd0e500821914bbd400f803e014c01c816908b61e4c00740398dfa014c00c80011ef61964006831500823db407f898513de01343c986710f2a20a43b7949700720bda026cf6d1dde000418a8f7f14ea0c9c0268f41105203da029c01f07e9003e0048019001a1bf402087c91eda138c0078063007e013c1bb8f6b01a60c0c067403f803200fa026c019008229d401fc32701ea36248e8401f803e00640cb86fd062a010402f8f7d1ef63ae47b68659181200fa00fc00d0042007a017c33b005d00a619d8028806b02ac01a4049a6ee) (ReplayFast.packedGroup 3 0x2001c0150003003c0088cbb0002003c008829b08aa1bf453e803d009e002402e800307e201048728005074e1914401885901d900460068001001e004446080570012005c0dc87fe802f002462388c1237a0fa4be38003144e1dac00240118022005c01380010012003c0cb82a11b0642940ef8185007a00146d3802f0069005e0008009002e010402c40178002002400790a5003d0046000816900020ee40048151001e065c1f190fb0022001404c802f2afe301400b804903822a441c8895b134a010427184b11a362fd2008c0010012007a000c00d0032003c0008005004e065c1508dd3005e42ec44180428003))) (q (ReplayFast.packedGroup 2 0x7200cc005001a008200ac01300222aac015804b001a001c00a859700310006000807c803b00041d64019800200da00bc0010101005600083c0802700049924011800246fa007c001035500260008c3a800b00040b740038002441453a805100d247dc07a4001800247540008003000a004c04440058046) (q (ReplayFast.packedGroup 1 0x1c000400b80660026003800f001603bc0038008800b006c00140018c020002001c00d008200142738019002a00cc00880131556001c00b8003040e) (ReplayFast.packedGroup 0 0x12000c9b7800900064a94004800b000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36975 : (runProg 6 (evenMask 217) (s36975,get4 s36975 0) p36975).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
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
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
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
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6397 := (m.poolC false [23, 57] [30] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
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
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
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
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h42 h82 h84 h88 h90 h100 h102 h104 h106
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s36975 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3122,(R Z7821 u104 104),(R u1 Z3 1)⟩,⟨(R u79 Z659 79),Z3832,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1469,(R (R (R Z5294 u42 42) u84 84) u106 106),Z1469,Z1469⟩,⟨(R u102 Z2389 102),Z6460,(R u102 Z2389 102),(R u102 Z2389 102)⟩⟩,⟨⟨(R u100 Z180 100),(R u127 Z3249 127),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z758,(R Z4751 u84 84),Z758,Z758⟩,⟨(R Z1631 u24 24),Z5659,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2610 49),Z6764,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3425,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1053,Z4903,Z1053,Z1053⟩,⟨(R u102 Z1955 102),Z5855,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2792,(R (R Z7093 u24 24) u88 88),Z2792,Z2792⟩⟩,⟨⟨Z536,Z3632,Z536,Z536⟩,⟨(R u26 Z1298 26),Z5087,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2212,Z6236,Z2212,Z2212⟩,⟨(R u26 Z2972 26),(R (R Z7512 u24 24) u88 88),(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩⟩,⟨⟨⟨Z35,(R u127 Z3164 127),Z35,Z35⟩,⟨Z696,Z3874,Z696,Z696⟩,⟨Z1500,Z5350,Z1500,Z1500⟩,⟨Z2476,Z6528,Z2476,Z2476⟩⟩,⟨⟨(R u65 Z227 65),(R u63 Z3265 63),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u79 Z790 79),(R (R (R Z4777 u42 42) u84 84) u106 106),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1712,Z5731,Z1712,Z1712⟩,⟨(R Z2668 u36 36),(R Z6822 u104 104),(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R Z400 u88 88),Z3465,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R (R Z1098 u18 18) u24 24),(R (R Z4945 u42 42) u106 106),(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,⟨Z1977,Z5968,Z1977,Z1977⟩,⟨(R u127 Z2837 127),(R (R Z7309 u24 24) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z579,Z3683,Z579,Z579⟩,⟨Z1369,(R (R Z5165 u42 42) u106 106),Z1369,Z1369⟩,⟨(R (R Z2263 u36 36) u42 42),Z6292,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨(R u63 Z3024 63),(R (R Z7538 u24 24) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3200,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z718,(R Z4121 u84 84),Z718,Z718⟩,⟨(R u26 Z1517 26),(R (R Z5402 u42 42) u106 106),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u49 Z2518 49),Z6600,(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R Z272 u38 38),(R u127 Z3297 127),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z924,Z4812,Z924,Z924⟩,⟨(R u100 Z1799 100),(R (R Z5818 u42 42) u106 106),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2706 49),(R (R Z6951 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3530,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1151 u24 24),Z5004,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2029,Z6032,Z2029,Z2029⟩,⟨Z2880,(R (R Z7399 u24 24) u88 88),Z2880,Z2880⟩⟩,⟨⟨Z601,Z3733,Z601,Z601⟩,⟨(R u26 Z1398 26),(R Z5195 u84 84),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2303,(R (R Z6354 u24 24) u88 88),Z2303,Z2303⟩,⟨Z3079,(R (R Z7563 u24 24) u88 88),Z3079,Z3079⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3225,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u15 Z741 15),(R (R Z4660 u42 42) u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1549 u90 90),Z5600,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2547 49),Z6668,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u102 Z292 102),Z3352,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z979,Z4878,Z979,Z979⟩,⟨(R (R u100 Z1867 100) u104 104),(R (R Z5839 u42 42) u106 106),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨Z2755,(R Z7017 u104 104),Z2755,Z2755⟩⟩,⟨⟨Z486,Z3577,Z486,Z486⟩,⟨(R u26 Z1242 26),Z5052,(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2122,Z6112,Z2122,Z2122⟩,⟨(R u49 Z2920 49),(R (R Z7496 u24 24) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z617,Z3769,Z617,Z617⟩,⟨Z1414,(R Z5247 u84 84),Z1414,Z1414⟩,⟨Z2344,(R (R Z6389 u24 24) u88 88),Z2344,Z2344⟩,⟨Z3106,(R Z7672 u104 104),Z3106,Z3106⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u63 Z3128 63),Z7848,(R u1 Z8 1)⟩,⟨Z676,Z3854,Z676,Z676⟩,⟨Z1479,(R Z5298 u84 84),Z1479,Z1479⟩,⟨Z2401,Z6474,Z2401,Z2401⟩⟩,⟨⟨Z194,(R u127 Z3253 127),Z194,Z194⟩,⟨(R u15 Z762 15),Z4757,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1654 u88 88),Z5684,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2624 113),Z6790,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z353,Z3434,Z353,Z353⟩,⟨Z1063,Z4917,Z1063,Z1063⟩,⟨(R u102 Z1959 102),Z5864,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u102 Z2796 102),(R Z7100 u104 104),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u79 Z545 79),Z3639,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u26 Z1307 26),Z5123,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2219,Z6246,Z2219,Z2219⟩,⟨(R Z2986 u42 42),(R (R Z7517 u24 24) u88 88),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3177,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z704,Z3879,Z704,Z704⟩,⟨Z1504,Z5369,Z1504,Z1504⟩,⟨Z2493,(R Z6544 u104 104),Z2493,Z2493⟩⟩,⟨⟨(R u65 Z238 65),(R u63 Z3269 63),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u79 Z794 79),(R Z4781 u84 84),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z5735 u42 42) u106 106),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R Z2673 u36 36),(R Z6867 u104 104),(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3501,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u82 Z1108 82),(R (R Z4959 u42 42) u106 106),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z1984,(R (R Z5975 u24 24) u88 88),Z1984,Z1984⟩,⟨(R u127 Z2847 127),(R (R Z7314 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z585,Z3690,Z585,Z585⟩,⟨Z1376,(R (R Z5173 u42 42) u106 106),Z1376,Z1376⟩,⟨(R u100 Z2276 100),Z6312,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u63 Z3037 63),(R (R (R Z7546 u24 24) u88 88) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3209,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z722,(R Z4249 u84 84),Z722,Z722⟩,⟨Z1528,(R (R Z5447 u42 42) u106 106),Z1528,Z1528⟩,⟨(R u113 Z2527 113),Z6616,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R u102 Z277 102),Z3316,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z935,Z4836,Z935,Z935⟩,⟨(R u100 Z1846 100),(R (R Z5822 u42 42) u106 106),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u49 Z2719 49),(R (R Z6956 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3538,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1167,Z5010,Z1167,Z1167⟩,⟨Z2050,Z6052,Z2050,Z2050⟩,⟨(R Z2884 u24 24),(R (R (R Z7404 u24 24) u88 88) u104 104),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z605,Z3746,Z605,Z605⟩,⟨Z1402,(R Z5204 u84 84),Z1402,Z1402⟩,⟨Z2317,(R (R Z6360 u24 24) u88 88),Z2317,Z2317⟩,⟨Z3087,Z7567,Z3087,Z3087⟩⟩⟩,⟨⟨⟨Z146,Z3229,Z146,Z146⟩,⟨(R u79 Z745 79),(R (R Z4669 u42 42) u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5630,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6684,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3372,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R (R Z992 u18 18) u24 24),(R (R Z4884 u42 42) u106 106),(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨Z1871,(R (R Z5843 u42 42) u106 106),Z1871,Z1871⟩,⟨Z2775,(R (R Z7054 u24 24) u88 88),Z2775,Z2775⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),Z3593,(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨Z1274,Z5056,Z1274,Z1274⟩,⟨(R Z2131 u106 106),Z6124,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2940 113),(R (R Z7500 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z630 15),Z3799,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1439,(R Z5257 u84 84),Z1439,Z1439⟩,⟨Z2351,(R (R Z6393 u24 24) u88 88),Z2351,Z2351⟩,⟨Z3110,(R Z7713 u104 104),Z3110,Z3110⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u63 Z3140 63),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z685,Z3861,Z685,Z685⟩,⟨Z1490,(R Z5307 u84 84),Z1490,Z1490⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6492,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩⟩,⟨⟨(R u1 Z201 1),(R u127 Z3257 127),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u15 Z766 15),Z4765,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5692 u42 42) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2635 113),(R (R Z6796 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z366,Z3451,Z366,Z366⟩,⟨(R Z1074 u81 81),(R Z4924 u84 84),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R u102 Z1969 102),Z5871,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2806,(R Z7121 u104 104),Z2806,Z2806⟩⟩,⟨⟨(R u79 Z556 79),Z3645,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u26 (R Z1314 u18 18) 26),Z5134,(R u26 (R Z1314 u18 18) 26),(R u26 (R Z1314 u18 18) 26)⟩,⟨Z2238,Z6260,Z2238,Z2238⟩,⟨(R Z3013 u90 90),(R (R Z7521 u24 24) u88 88),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3189,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z710,Z3883,Z710,Z710⟩,⟨Z1509,(R (R Z5390 u42 42) u106 106),Z1509,Z1509⟩,⟨(R Z2504 u104 104),Z6568,(R Z2504 u104 104),(R Z2504 u104 104)⟩⟩,⟨⟨Z249,(R u63 Z3273 63),Z249,Z249⟩,⟨(R u49 (R u1 Z831 1) 49),Z4788,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1765,Z5742,Z1765,Z1765⟩,⟨Z2684,Z6920,Z2684,Z2684⟩⟩,⟨⟨(R u1 Z414 1),Z3510,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u82 Z1119 82),(R (R Z4984 u42 42) u106 106),(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨Z2002,Z5992,Z2002,Z2002⟩,⟨Z2855,(R (R Z7318 u24 24) u88 88),Z2855,Z2855⟩⟩,⟨⟨Z589,Z3703,Z589,Z589⟩,⟨Z1389,(R (R Z5177 u42 42) u106 106),Z1389,Z1389⟩,⟨(R u100 Z2286 100),Z6328,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨(R u127 Z3051 127),(R (R (R Z7550 u24 24) u88 88) u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3215,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u15 Z728 15),(R (R Z4525 u42 42) u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1535,(R (R Z5488 u42 42) u106 106),Z1535,Z1535⟩,⟨(R u113 Z2534 113),(R Z6632 u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨Z284,Z3320,Z284,Z284⟩,⟨Z960,Z4845,Z960,Z960⟩,⟨(R u100 Z1853 100),Z5829,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u113 Z2733 113),Z6968,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z459,Z3543,Z459,Z459⟩,⟨(R Z1176 u88 88),(R (R Z5036 u42 42) u106 106),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R (R Z2056 u36 36) u38 38),Z6080,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R Z2906 u104 104),(R (R Z7410 u24 24) u88 88),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z609,Z3759,Z609,Z609⟩,⟨(R u26 Z1406 26),(R Z5220 u84 84),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨Z2327,(R (R Z6368 u24 24) u88 88),Z2327,Z2327⟩,⟨Z3094,Z7587,Z3094,Z3094⟩⟩⟩,⟨⟨⟨Z158,(R u63 Z3235 63),Z158,Z158⟩,⟨(R u79 Z749 79),Z4738,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5639,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6700,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3392,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1025,(R (R Z4888 u42 42) u106 106),Z1025,Z1025⟩,⟨(R u102 Z1899 102),(R (R Z5847 u42 42) u106 106),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2779 u38 38),(R (R Z7084 u24 24) u88 88),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z512,Z3613,Z512,Z512⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R (R Z5066 u42 42) u84 84) u106 106),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2189,Z6140,Z2189,Z2189⟩,⟨(R u113 Z2952 113),(R (R Z7504 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z643,Z3816,Z643,Z643⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5266 u84 84),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R (R Z2373 u38 38) u42 42),(R (R Z6398 u24 24) u88 88),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3114,Z7728,Z3114,Z3114⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 Z3153 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z691,Z3866,Z691,Z691⟩,⟨Z1495,(R Z5311 u84 84),Z1495,Z1495⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6508 u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩⟩,⟨⟨(R u1 Z213 1),(R u127 Z3261 127),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u79 Z786 79),(R Z4771 u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5704,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2654,(R (R Z6802 u24 24) u88 88),Z2654,Z2654⟩⟩,⟨⟨(R Z377 u24 24),Z3458,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1085,(R Z4933 u84 84),Z1085,Z1085⟩,⟨(R (R u102 Z1973 102) u104 104),Z5922,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u63 Z2815 63),(R (R Z7293 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z567,Z3663,Z567,Z567⟩,⟨Z1362,(R (R Z5141 u42 42) u106 106),Z1362,Z1362⟩,⟨Z2248,Z6276,Z2248,Z2248⟩,⟨(R (R Z3017 u90 90) u106 106),(R (R Z7530 u24 24) u88 88),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3196,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z714,(R (R Z4023 u42 42) u106 106),Z714,Z714⟩,⟨(R u26 Z1513 26),(R (R Z5398 u42 42) u106 106),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u49 Z2514 49),Z6584,(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨Z261,(R u127 Z3293 127),Z261,Z261⟩,⟨(R (R (R u82 (R Z914 u81 81) 82) u84 84) u90 90),Z4795,(R (R (R u82 (R Z914 u81 81) 82) u84 84) u90 90),(R (R (R u82 (R Z914 u81 81) 82) u84 84) u90 90)⟩,⟨(R Z1789 u36 36),Z5749,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2695 u84 84),(R (R Z6947 u24 24) u88 88),(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R u1 Z424 1),Z3521,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1126 u88 88),(R (R Z4995 u42 42) u106 106),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R Z2024 u104 104),Z6008,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2865,Z7350,Z2865,Z2865⟩⟩,⟨⟨Z594,Z3722,Z594,Z594⟩,⟨Z1394,Z5188,Z1394,Z1394⟩,⟨Z2295,Z6348,Z2295,Z2295⟩,⟨(R u127 Z3062 127),(R (R Z7558 u24 24) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3220,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u15 Z734 15),Z4637,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1542,(R (R Z5492 u42 42) u106 106),Z1542,Z1542⟩,⟨(R u49 Z2542 49),(R Z6652 u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R u102 Z288 102),Z3326,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R (R Z966 u81 81) u84 84),Z4855,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R u100 Z1860 100),Z5835,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2744 113),Z6976,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u26 Z471 26),Z3566,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1181,(R (R Z5040 u42 42) u106 106),Z1181,Z1181⟩,⟨(R Z2105 u42 42),Z6096,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R (R Z2910 u88 88) u104 104),(R (R Z7490 u24 24) u88 88),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨Z613,Z3763,Z613,Z613⟩,⟨(R u26 Z1410 26),(R (R (R Z5240 u42 42) u84 84) u106 106),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2338,(R (R (R Z6376 u24 24) u88 88) u104 104),Z2338,Z2338⟩,⟨Z3099,Z7642,Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),(R u63 Z3241 63),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R u79 Z753 79),Z4745,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1627 u24 24),Z5650,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2596 49),Z6719,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3397,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1046,Z4899,Z1046,Z1046⟩,⟨(R u102 Z1906 102),(R (R Z5851 u42 42) u106 106),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u102 Z2787 102),(R (R Z7089 u24 24) u88 88),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u15 Z519 15),Z3617,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u26 Z1291 26),(R Z5071 u84 84),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2203,Z6156,Z2203,Z2203⟩,⟨(R u113 Z2958 113),(R (R Z7508 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z648 79),Z3828,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1464,(R Z5289 u84 84),Z1464,Z1464⟩,⟨(R u102 Z2382 102),Z6416,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3118,Z7766,Z3118,Z3118⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3123,(R Z7831 u104 104),(R u1 Z4 1)⟩,⟨(R u79 Z660 79),Z3842,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1470,(R (R (R Z5295 u42 42) u84 84) u106 106),Z1470,Z1470⟩,⟨Z2390,Z6464,Z2390,Z2390⟩⟩,⟨⟨(R u100 Z182 100),(R u127 Z3250 127),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u15 Z759 15),Z4753,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1644,Z5660,Z1644,Z1644⟩,⟨(R u113 Z2621 113),(R (R Z6765 u24 24) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3430,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1057,(R Z4904 u84 84),Z1057,Z1057⟩,⟨(R u102 Z1956 102),Z5859,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u102 Z2793 102),(R (R Z7094 u24 24) u88 88),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u79 Z539 79),Z3633,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u26 Z1300 26),(R (R Z5095 u42 42) u106 106),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2214,(R (R Z6240 u24 24) u88 88),Z2214,Z2214⟩,⟨(R u26 Z2978 26),(R (R Z7513 u24 24) u88 88),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u127 Z3165 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z697,Z3875,Z697,Z697⟩,⟨(R u26 Z1501 26),(R (R Z5356 u42 42) u106 106),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨Z2477,Z6532,Z2477,Z2477⟩⟩,⟨⟨(R u65 Z232 65),(R u63 Z3266 63),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u79 Z791 79),(R Z4778 u84 84),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R Z5732 u42 42) u106 106),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R Z2670 u36 36),(R Z6832 u104 104),(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R Z401 u104 104),Z3467,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R Z1100 u24 24),Z4948,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z1978,Z5972,Z1978,Z1978⟩,⟨(R u127 Z2840 127),(R (R Z7310 u24 24) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z580,Z3684,Z580,Z580⟩,⟨Z1370,Z5169,Z1370,Z1370⟩,⟨(R (R Z2266 u36 36) u42 42),(R (R Z6296 u24 24) u88 88),(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨(R u63 Z3025 63),(R (R (R Z7539 u24 24) u88 88) u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩⟩,⟨⟨⟨Z88,Z3201,Z88,Z88⟩,⟨Z719,(R Z4123 u84 84),Z719,Z719⟩,⟨(R u26 Z1518 26),Z5412,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u49 Z2524 49),(R Z6604 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z273 u38 38),(R u127 Z3298 127),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z925,Z4827,Z925,Z925⟩,⟨(R u100 Z1800 100),(R (R Z5819 u42 42) u106 106),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u49 Z2707 49),(R (R (R Z6952 u24 24) u88 88) u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3531,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1153 u24 24),(R (R Z5005 u42 42) u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2038,Z6040,Z2038,Z2038⟩,⟨(R Z2881 u24 24),(R (R Z7400 u24 24) u88 88),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z602,Z3735,Z602,Z602⟩,⟨Z1399,(R Z5196 u84 84),Z1399,Z1399⟩,⟨Z2304,(R (R Z6356 u24 24) u88 88),Z2304,Z2304⟩,⟨Z3082,(R (R Z7564 u24 24) u88 88),Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3226,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u79 Z742 79),(R (R Z4661 u42 42) u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1551 u90 90),(R (R Z5601 u42 42) u106 106),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u49 Z2549 49),Z6672,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u102 Z293 102),Z3353,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z980,Z4881,Z980,Z980⟩,⟨(R u100 Z1868 100),(R (R Z5840 u42 42) u106 106),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2757,Z7032,Z2757,Z2757⟩⟩,⟨⟨Z496,Z3578,Z496,Z496⟩,⟨Z1254,Z5053,Z1254,Z1254⟩,⟨Z2125,(R (R Z6114 u24 24) u88 88),Z2125,Z2125⟩,⟨(R u49 Z2921 49),(R (R Z7497 u24 24) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z618,Z3773,Z618,Z618⟩,⟨Z1426,(R (R (R Z5251 u42 42) u84 84) u106 106),Z1426,Z1426⟩,⟨Z2345,(R (R Z6390 u24 24) u88 88),Z2345,Z2345⟩,⟨Z3107,Z7685,Z3107,Z3107⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u63 Z3137 63),Z7852,(R u1 Z9 1)⟩,⟨Z679,Z3858,Z679,Z679⟩,⟨Z1480,(R Z5299 u84 84),Z1480,Z1480⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6476,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩⟩,⟨⟨(R u1 Z195 1),(R u127 Z3254 127),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u15 Z763 15),(R (R Z4761 u42 42) u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1655,(R (R Z5688 u42 42) u106 106),Z1655,Z1655⟩,⟨(R u113 Z2632 113),(R (R Z6793 u24 24) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z354,Z3436,Z354,Z354⟩,⟨(R Z1070 u81 81),Z4918,(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R u102 Z1960 102),Z5867,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u102 Z2798 102),Z7107,(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u79 Z550 79),Z3641,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u26 (R Z1309 u18 18) 26),Z5124,(R u26 (R Z1309 u18 18) 26),(R u26 (R Z1309 u18 18) 26)⟩,⟨Z2229,Z6248,Z2229,Z2229⟩,⟨Z2992,(R (R Z7518 u24 24) u88 88),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3182,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z705,Z3880,Z705,Z705⟩,⟨(R u26 Z1506 26),Z5370,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R Z2501 u104 104),Z6548,(R Z2501 u104 104),(R Z2501 u104 104)⟩⟩,⟨⟨(R u65 Z239 65),(R u63 Z3270 63),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z810,(R Z4782 u84 84),Z810,Z810⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5736 u42 42) u106 106),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2678,(R (R Z6887 u24 24) u88 88),Z2678,Z2678⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z3505,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u82 Z1109 82),Z4964,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1998,(R (R Z5976 u24 24) u88 88),Z1998,Z1998⟩,⟨(R u127 Z2849 127),(R (R Z7315 u24 24) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z586,Z3691,Z586,Z586⟩,⟨Z1381,(R (R Z5174 u42 42) u106 106),Z1381,Z1381⟩,⟨(R u100 Z2277 100),Z6316,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R u127 Z3045 127),(R (R (R Z7547 u24 24) u88 88) u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3210,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z723,(R Z4251 u84 84),Z723,Z723⟩,⟨Z1529,(R (R Z5457 u42 42) u106 106),Z1529,Z1529⟩,⟨(R u113 Z2528 113),Z6623,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨Z281,Z3317,Z281,Z281⟩,⟨Z940,Z4837,Z940,Z940⟩,⟨(R u100 Z1847 100),Z5824,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2727 113),(R (R Z6957 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z450 65),Z3539,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1168,Z5011,Z1168,Z1168⟩,⟨(R (R Z2051 u36 36) u38 38),Z6056,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R Z2885 u24 24),(R (R Z7407 u24 24) u88 88),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨Z606,Z3749,Z606,Z606⟩,⟨Z1403,(R Z5206 u84 84),Z1403,Z1403⟩,⟨Z2318,(R (R Z6362 u24 24) u88 88),Z2318,Z2318⟩,⟨Z3091,Z7577,Z3091,Z3091⟩⟩⟩,⟨⟨⟨Z147,(R u63 Z3232 63),Z147,Z147⟩,⟨(R u79 Z746 79),(R (R Z4671 u42 42) u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5633 u42 42) u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2572 113),Z6688,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3375,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z995 u24 24),(R (R Z4885 u42 42) u106 106),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R Z1893 u38 38),(R (R Z5844 u42 42) u106 106),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2776 u38 38),(R (R Z7068 u24 24) u88 88),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z3594,(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨Z1277,(R Z5060 u84 84),Z1277,Z1277⟩,⟨(R Z2133 u106 106),Z6128,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2943 113),(R (R Z7501 u24 24) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z631 15),Z3810,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z5260 u84 84),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨Z2352,(R (R Z6395 u24 24) u88 88),Z2352,Z2352⟩,⟨Z3111,(R Z7714 u104 104),Z3111,Z3111⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3149,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z688,Z3862,Z688,Z688⟩,⟨Z1491,(R Z5308 u84 84),Z1491,Z1491⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6496,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩⟩,⟨⟨(R u1 Z206 1),(R u127 Z3258 127),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u15 Z767 15),Z4766,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5695,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2636 113),(R (R (R Z6799 u24 24) u88 88) u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R Z374 u24 24),Z3452,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R Z1075 u81 81),(R Z4925 u84 84),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u102 Z1970 102),Z5872,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u63 Z2808 63),Z7127,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u79 Z557 79),Z3647,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1341,Z5135,Z1341,Z1341⟩,⟨Z2240,Z6264,Z2240,Z2240⟩,⟨(R (R Z3014 u90 90) u106 106),(R (R (R Z7524 u24 24) u88 88) u104 104),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3191,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z711,Z3884,Z711,Z711⟩,⟨Z1510,Z5393,Z1510,Z1510⟩,⟨(R Z2505 u104 104),Z6572,(R Z2505 u104 104),(R Z2505 u104 104)⟩⟩,⟨⟨Z250,(R u63 Z3274 63),Z250,Z250⟩,⟨(R (R (R u82 (R Z911 u81 81) 82) u84 84) u90 90),Z4791,(R (R (R u82 (R Z911 u81 81) 82) u84 84) u90 90),(R (R (R u82 (R Z911 u81 81) 82) u84 84) u90 90)⟩,⟨Z1783,Z5743,Z1783,Z1783⟩,⟨(R u100 Z2685 100),Z6929,(R u100 Z2685 100),(R u100 Z2685 100)⟩⟩,⟨⟨(R u1 Z415 1),Z3514,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u82 Z1120 82),Z4987,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z2015,Z5996,Z2015,Z2015⟩,⟨Z2859,(R (R Z7319 u24 24) u88 88),Z2859,Z2859⟩⟩,⟨⟨Z590,Z3704,Z590,Z590⟩,⟨Z1390,Z5179,Z1390,Z1390⟩,⟨Z2287,Z6332,Z2287,Z2287⟩,⟨(R u127 Z3056 127),(R (R (R Z7551 u24 24) u88 88) u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3216,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u15 Z730 15),(R (R Z4527 u42 42) u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1536,(R (R Z5489 u42 42) u106 106),Z1536,Z1536⟩,⟨(R u113 Z2537 113),(R Z6636 u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨Z285,Z3321,Z285,Z285⟩,⟨Z961,Z4846,Z961,Z961⟩,⟨(R u100 Z1854 100),Z5832,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2738 113),Z6969,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z460,Z3553,Z460,Z460⟩,⟨(R Z1177 u88 88),(R (R Z5037 u42 42) u106 106),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2083,Z6084,Z2083,Z2083⟩,⟨(R Z2907 u88 88),Z7430,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z610,Z3760,Z610,Z610⟩,⟨(R u26 Z1407 26),(R Z5235 u84 84),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2328,(R (R Z6372 u24 24) u88 88),Z2328,Z2328⟩,⟨Z3095,(R Z7617 u104 104),Z3095,Z3095⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R u63 Z3237 63),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u79 Z750 79),Z4740,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5643,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6712,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3393,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1027,Z4890,Z1027,Z1027⟩,⟨(R u102 Z1900 102),(R (R Z5848 u42 42) u106 106),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2781,(R (R Z7085 u24 24) u88 88),Z2781,Z2781⟩⟩,⟨⟨(R u15 Z513 15),Z3614,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z5067 u84 84),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2191,(R Z6144 u104 104),Z2191,Z2191⟩,⟨(R u113 Z2953 113),(R (R (R Z7505 u24 24) u88 88) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z645 79),Z3817,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1445 u84 84),(R Z5267 u84 84),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R (R Z2374 u38 38) u42 42),(R (R Z6399 u24 24) u88 88),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨Z3115,Z7732,Z3115,Z3115⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u127 Z3154 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z692,Z3868,Z692,Z692⟩,⟨Z1496,(R Z5312 u84 84),Z1496,Z1496⟩,⟨Z2454,Z6512,Z2454,Z2454⟩⟩,⟨⟨(R u65 Z221 65),(R u127 Z3262 127),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u79 Z787 79),(R Z4772 u84 84),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5707,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2656,(R (R Z6803 u24 24) u88 88),Z2656,Z2656⟩⟩,⟨⟨(R Z378 u24 24),Z3460,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1086,(R Z4935 u84 84),Z1086,Z1086⟩,⟨(R (R u102 Z1974 102) u104 104),(R Z5926 u104 104),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u63 Z2823 63),Z7304,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨Z569,Z3665,Z569,Z569⟩,⟨Z1363,Z5144,Z1363,Z1363⟩,⟨Z2249,Z6280,Z2249,Z2249⟩,⟨Z3018,(R (R (R Z7532 u24 24) u88 88) u104 104),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3197,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z715,(R (R Z4093 u42 42) u106 106),Z715,Z715⟩,⟨Z1514,(R (R Z5399 u42 42) u106 106),Z1514,Z1514⟩,⟨(R u49 Z2515 49),Z6588,(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨(R Z269 u38 38),(R u127 Z3294 127),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R (R u82 (R Z915 u81 81) 82) u90 90),Z4796,(R (R u82 (R Z915 u81 81) 82) u90 90),(R (R u82 (R Z915 u81 81) 82) u90 90)⟩,⟨(R u100 Z1796 100),Z5751,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2700,(R (R Z6948 u24 24) u88 88),Z2700,Z2700⟩⟩,⟨⟨(R u1 Z426 1),Z3524,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1129,Z4998,Z1129,Z1129⟩,⟨(R Z2025 u104 104),Z6016,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2870,Z7352,Z2870,Z2870⟩⟩,⟨⟨Z595,Z3724,Z595,Z595⟩,⟨(R u26 Z1395 26),Z5189,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2300,(R (R Z6349 u24 24) u88 88),Z2300,Z2300⟩,⟨(R u127 Z3063 127),(R (R Z7559 u24 24) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3221,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u15 Z735 15),(R (R Z4653 u42 42) u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1546,(R (R Z5493 u42 42) u106 106),Z1546,Z1546⟩,⟨(R u49 Z2543 49),Z6656,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u102 Z289 102),Z3327,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R (R Z967 u81 81) u84 84),Z4857,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R u100 Z1864 100),Z5836,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u113 Z2745 113),Z6979,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u26 Z473 26),Z3569,(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z1235,(R (R Z5041 u42 42) u106 106),Z1235,Z1235⟩,⟨(R Z2107 u42 42),Z6100,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R (R Z2911 u88 88) u104 104),(R (R Z7491 u24 24) u88 88),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨Z614,Z3764,Z614,Z614⟩,⟨Z1411,(R Z5243 u84 84),Z1411,Z1411⟩,⟨Z2339,(R (R Z6380 u24 24) u88 88),Z2339,Z2339⟩,⟨Z3100,(R Z7645 u104 104),Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),(R u63 Z3242 63),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R u79 Z754 79),Z4747,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1628 u24 24),Z5651,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2597 49),Z6728,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3399,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1048,Z4900,Z1048,Z1048⟩,⟨Z1911,(R (R Z5852 u42 42) u106 106),Z1911,Z1911⟩,⟨(R u102 Z2789 102),(R (R Z7090 u24 24) u88 88),(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R u15 Z524 15),Z3618,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u26 Z1292 26),(R Z5072 u84 84),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2204,Z6163,Z2204,Z2204⟩,⟨Z2961,(R (R Z7509 u24 24) u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z656 79),Z3829,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1465,(R Z5290 u84 84),Z1465,Z1465⟩,⟨(R u102 Z2383 102),Z6448,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3119,Z7767,Z3119,Z3119⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3124,(R Z7832 u104 104),(R u1 Z5 1)⟩,⟨Z669,Z3847,Z669,Z669⟩,⟨Z1471,(R (R (R Z5296 u42 42) u84 84) u106 106),Z1471,Z1471⟩,⟨(R u102 Z2394 102),(R Z6468 u104 104),(R u102 Z2394 102),(R u102 Z2394 102)⟩⟩,⟨⟨(R u100 Z185 100),(R u127 Z3251 127),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u15 Z760 15),Z4755,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1645,Z5661,Z1645,Z1645⟩,⟨(R u113 Z2622 113),Z6768,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3432,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1058,Z4910,Z1058,Z1058⟩,⟨(R u102 Z1957 102),Z5861,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2794,Z7095,Z2794,Z2794⟩⟩,⟨⟨(R u79 Z543 79),Z3635,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u26 Z1301 26),Z5100,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2217,Z6242,Z2217,Z2217⟩,⟨(R u26 Z2980 26),(R (R Z7514 u24 24) u88 88),(R u26 Z2980 26),(R u26 Z2980 26)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u127 Z3166 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z702,Z3876,Z702,Z702⟩,⟨Z1502,Z5365,Z1502,Z1502⟩,⟨Z2478,Z6536,Z2478,Z2478⟩⟩,⟨⟨(R u65 Z233 65),(R u63 Z3267 63),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u79 Z792 79),(R Z4779 u84 84),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R Z5733 u42 42) u106 106),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R Z2671 u36 36),Z6836,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3498,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R (R Z1102 u18 18) u24 24),Z4950,(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨Z1980,(R (R Z5973 u24 24) u88 88),Z1980,Z1980⟩,⟨(R u127 Z2841 127),(R (R Z7311 u24 24) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z581,Z3686,Z581,Z581⟩,⟨Z1371,Z5170,Z1371,Z1371⟩,⟨(R (R Z2268 u36 36) u42 42),Z6304,(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨(R u63 Z3031 63),(R (R Z7543 u24 24) u88 88),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3203,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z720,(R (R Z4161 u42 42) u106 106),Z720,Z720⟩,⟨(R u26 Z1519 26),(R (R Z5436 u42 42) u106 106),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2525 113),Z6608,(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨Z275,(R u127 Z3299 127),Z275,Z275⟩,⟨Z926,(R (R Z4831 u42 42) u106 106),Z926,Z926⟩,⟨Z1808,(R (R Z5820 u42 42) u106 106),Z1808,Z1808⟩,⟨(R u49 Z2717 49),(R (R Z6954 u24 24) u88 88),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3534,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1154 u24 24),Z5008,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2039,(R (R Z6046 u24 24) u88 88),Z2039,Z2039⟩,⟨(R Z2882 u24 24),(R (R Z7401 u24 24) u88 88),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨Z603,Z3739,Z603,Z603⟩,⟨Z1400,(R Z5197 u84 84),Z1400,Z1400⟩,⟨Z2313,(R (R Z6357 u24 24) u88 88),Z2313,Z2313⟩,⟨Z3085,(R (R Z7565 u24 24) u88 88),Z3085,Z3085⟩⟩⟩,⟨⟨⟨Z139,Z3227,Z139,Z139⟩,⟨(R u79 Z743 79),(R (R Z4663 u42 42) u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1552 u90 90),Z5604,(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u113 Z2568 113),Z6676,(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨Z294,Z3357,Z294,Z294⟩,⟨Z990,Z4882,Z990,Z990⟩,⟨(R (R u100 Z1869 100) u104 104),(R (R Z5841 u42 42) u106 106),(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨Z2766,Z7035,Z2766,Z2766⟩⟩,⟨⟨(R Z506 u90 90),Z3589,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1261,Z5054,Z1261,Z1261⟩,⟨Z2128,(R (R Z6116 u24 24) u88 88),Z2128,Z2128⟩,⟨(R u49 Z2927 49),(R (R Z7498 u24 24) u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u15 Z621 15),Z3793,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1427,(R Z5254 u84 84),Z1427,Z1427⟩,⟨Z2347,(R (R Z6391 u24 24) u88 88),Z2347,Z2347⟩,⟨Z3108,Z7687,Z3108,Z3108⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u63 Z3138 63),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z680,Z3859,Z680,Z680⟩,⟨Z1481,(R Z5302 u84 84),Z1481,Z1481⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6480,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩⟩,⟨⟨(R u1 Z199 1),(R u127 Z3255 127),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u15 Z764 15),Z4762,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1656 u88 88),(R (R Z5689 u42 42) u106 106),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2633 113),(R (R Z6794 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z357,Z3437,Z357,Z357⟩,⟨(R Z1071 u81 81),Z4919,(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨(R u102 Z1967 102),Z5869,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u102 Z2799 102),(R Z7111 u104 104),(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u79 Z551 79),Z3642,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u26 (R Z1310 u18 18) 26),Z5127,(R u26 (R Z1310 u18 18) 26),(R u26 (R Z1310 u18 18) 26)⟩,⟨Z2236,Z6252,Z2236,Z2236⟩,⟨Z3002,(R (R Z7519 u24 24) u88 88),Z3002,Z3002⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3185,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z706,Z3881,Z706,Z706⟩,⟨(R u26 Z1507 26),Z5371,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R Z2502 u104 104),Z6556,(R Z2502 u104 104),(R Z2502 u104 104)⟩⟩,⟨⟨Z244,(R u63 Z3271 63),Z244,Z244⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4783 u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 (R u100 Z1750 100) 102),(R (R Z5737 u42 42) u106 106),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u100 Z2679 100),Z6898,(R u100 Z2679 100),(R u100 Z2679 100)⟩⟩,⟨⟨Z406,Z3506,Z406,Z406⟩,⟨Z1110,Z4980,Z1110,Z1110⟩,⟨Z1999,Z5984,Z1999,Z1999⟩,⟨(R u127 Z2850 127),(R (R Z7316 u24 24) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z587,Z3696,Z587,Z587⟩,⟨Z1387,(R (R Z5175 u42 42) u106 106),Z1387,Z1387⟩,⟨Z2278,Z6320,Z2278,Z2278⟩,⟨(R u127 Z3049 127),(R (R (R Z7548 u24 24) u88 88) u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3213,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u15 Z726 15),(R (R Z4341 u42 42) u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1530,(R (R Z5481 u42 42) u106 106),Z1530,Z1530⟩,⟨(R u113 Z2530 113),Z6624,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R u102 Z282 102),Z3318,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z941,(R (R Z4842 u42 42) u106 106),Z941,Z941⟩,⟨(R u100 Z1848 100),Z5825,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2731 113),(R (R Z6958 u24 24) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3540,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1171,(R (R Z5029 u42 42) u106 106),Z1171,Z1171⟩,⟨(R (R Z2052 u36 36) u38 38),Z6068,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z2886,(R (R Z7408 u24 24) u88 88),Z2886,Z2886⟩⟩,⟨⟨Z607,Z3756,Z607,Z607⟩,⟨Z1404,(R (R (R Z5215 u42 42) u84 84) u106 106),Z1404,Z1404⟩,⟨Z2319,(R (R Z6363 u24 24) u88 88),Z2319,Z2319⟩,⟨Z3092,(R Z7581 u104 104),Z3092,Z3092⟩⟩⟩,⟨⟨⟨Z149,(R u63 Z3233 63),Z149,Z149⟩,⟨(R u79 Z747 79),Z4721,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5634 u42 42) u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6695,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3378,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z996 u18 18) u24 24),(R (R Z4886 u42 42) u106 106),(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨(R Z1894 u38 38),(R (R Z5845 u42 42) u106 106),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2777 u38 38),(R (R Z7082 u24 24) u88 88),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z3595,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z5061 u84 84),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R Z2134 u106 106),Z6132,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2946 113),(R (R Z7502 u24 24) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z633 15),Z3811,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R Z5261 u42 42) u84 84) u106 106),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2358,(R (R Z6396 u24 24) u88 88),Z2358,Z2358⟩,⟨Z3112,(R Z7715 u104 104),Z3112,Z3112⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z3151 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z689,Z3863,Z689,Z689⟩,⟨Z1492,(R Z5309 u84 84),Z1492,Z1492⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6500,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩⟩,⟨⟨(R u1 Z207 1),(R u127 Z3259 127),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u15 Z768 15),Z4767,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5700,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2647,(R (R Z6800 u24 24) u88 88),Z2647,Z2647⟩⟩,⟨⟨Z375,Z3455,Z375,Z375⟩,⟨Z1076,(R Z4926 u84 84),Z1076,Z1076⟩,⟨(R (R u102 Z1971 102) u104 104),Z5890,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u63 Z2811 63),(R Z7153 u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z562,Z3649,Z562,Z562⟩,⟨Z1355,Z5137,Z1355,Z1355⟩,⟨Z2241,(R Z6268 u104 104),Z2241,Z2241⟩,⟨(R (R Z3015 u90 90) u106 106),(R (R Z7528 u24 24) u88 88),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3194,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z712,Z3885,Z712,Z712⟩,⟨(R u26 Z1511 26),Z5394,(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R u49 Z2509 49),(R Z6576 u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨Z258,(R u127 Z3291 127),Z258,Z258⟩,⟨(R (R (R u82 (R Z912 u81 81) 82) u84 84) u90 90),(R (R Z4792 u42 42) u106 106),(R (R (R u82 (R Z912 u81 81) 82) u84 84) u90 90),(R (R (R u82 (R Z912 u81 81) 82) u84 84) u90 90)⟩,⟨(R Z1786 u36 36),Z5747,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u100 Z2687 100),(R (R Z6932 u24 24) u88 88),(R u100 Z2687 100),(R u100 Z2687 100)⟩⟩,⟨⟨(R u1 Z421 1),Z3515,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u82 Z1121 82),Z4988,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2016,Z6000,Z2016,Z2016⟩,⟨Z2860,(R Z7336 u104 104),Z2860,Z2860⟩⟩,⟨⟨Z591,Z3716,Z591,Z591⟩,⟨Z1392,Z5180,Z1392,Z1392⟩,⟨(R u100 Z2288 100),Z6336,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨(R u127 Z3057 127),(R (R Z7554 u24 24) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3218,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u15 Z731 15),(R (R Z4621 u42 42) u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1540,(R (R Z5490 u42 42) u106 106),Z1540,Z1540⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z6640 u104 104),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩⟩,⟨⟨(R u102 Z286 102),Z3324,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R (R Z964 u81 81) u84 84),Z4847,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R u100 Z1858 100),Z5833,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u113 Z2739 113),Z6972,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u26 Z462 26),Z3563,(R u26 Z462 26),(R u26 Z462 26)⟩,⟨(R Z1179 u88 88),(R (R Z5038 u42 42) u106 106),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2096,Z6088,Z2096,Z2096⟩,⟨(R (R Z2908 u88 88) u104 104),Z7483,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨Z611,Z3761,Z611,Z611⟩,⟨(R u26 Z1408 26),(R Z5236 u84 84),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨Z2329,(R (R (R Z6373 u24 24) u88 88) u104 104),Z2329,Z2329⟩,⟨Z3096,Z7628,Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R u63 Z3238 63),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u79 Z751 79),Z4743,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5648,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2594,Z6715,Z2594,Z2594⟩⟩,⟨⟨(R u79 Z328 79),Z3394,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1031,Z4892,Z1031,Z1031⟩,⟨(R u102 Z1901 102),(R (R Z5849 u42 42) u106 106),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u102 Z2782 102),(R (R Z7086 u24 24) u88 88),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u15 Z517 15),Z3615,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R Z1287 u81 81),(R Z5069 u84 84),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2193,Z6148,Z2193,Z2193⟩,⟨(R u113 Z2955 113),(R (R Z7506 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z646 79),Z3823,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R (R Z5285 u42 42) u84 84) u106 106),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u102 Z2376 102),(R (R Z6400 u24 24) u88 88),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3116,(R Z7751 u104 104),Z3116,Z3116⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u127 Z3162 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z694,Z3871,Z694,Z694⟩,⟨Z1497,(R (R Z5320 u42 42) u106 106),Z1497,Z1497⟩,⟨Z2465,Z6516,Z2465,Z2465⟩⟩,⟨⟨(R u65 Z225 65),(R u127 Z3263 127),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u79 Z788 79),(R Z4773 u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5725 u42 42) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2658,(R (R Z6804 u24 24) u88 88),Z2658,Z2658⟩⟩,⟨⟨(R Z379 u24 24),Z3463,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1096,(R Z4936 u84 84),Z1096,Z1096⟩,⟨(R u102 Z1975 102),Z5956,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u63 Z2826 63),(R (R Z7307 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z574,Z3668,Z574,Z574⟩,⟨Z1364,Z5145,Z1364,Z1364⟩,⟨Z2252,Z6288,Z2252,Z2252⟩,⟨(R u63 Z3019 63),(R (R Z7536 u24 24) u88 88),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3198,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z716,(R (R Z4095 u42 42) u106 106),Z716,Z716⟩,⟨Z1515,(R (R Z5400 u42 42) u106 106),Z1515,Z1515⟩,⟨(R u49 Z2516 49),Z6595,(R u49 Z2516 49),(R u49 Z2516 49)⟩⟩,⟨⟨(R Z270 u38 38),(R u127 Z3295 127),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z917,(R (R Z4806 u42 42) u106 106),Z917,Z917⟩,⟨(R u100 Z1797 100),Z5752,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u49 Z2701 49),(R (R Z6949 u24 24) u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3527,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1142,Z4999,Z1142,Z1142⟩,⟨(R Z2027 u104 104),Z6024,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2871,(R Z7363 u104 104),Z2871,Z2871⟩⟩,⟨⟨Z599,Z3726,Z599,Z599⟩,⟨(R u26 Z1396 26),Z5190,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2301,(R (R Z6350 u24 24) u88 88),Z2301,Z2301⟩,⟨Z3071,(R (R Z7560 u24 24) u88 88),Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3222,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u15 Z736 15),(R (R Z4657 u42 42) u106 106),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R Z1547 u90 90),Z5505,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u49 Z2544 49),Z6660,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨Z290,Z3328,Z290,Z290⟩,⟨(R Z969 u81 81),Z4858,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R (R u100 Z1865 100) u104 104),Z5837,(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨Z2750,Z6990,Z2750,Z2750⟩⟩,⟨⟨(R u26 Z476 26),Z3572,(R u26 Z476 26),(R u26 Z476 26)⟩,⟨(R u26 Z1236 26),Z5042,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R Z2108 u42 42),Z6106,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z2912,(R (R Z7492 u24 24) u88 88),Z2912,Z2912⟩⟩,⟨⟨Z615,Z3765,Z615,Z615⟩,⟨Z1412,(R Z5245 u84 84),Z1412,Z1412⟩,⟨Z2342,(R (R Z6384 u24 24) u88 88),Z2342,Z2342⟩,⟨Z3101,(R Z7667 u104 104),Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),(R u63 Z3247 63),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R u79 Z755 79),Z4748,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1629,Z5655,Z1629,Z1629⟩,⟨(R u49 Z2598 49),(R (R Z6734 u24 24) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3417,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1051,Z4901,Z1051,Z1051⟩,⟨Z1912,Z5853,Z1912,Z1912⟩,⟨Z2790,(R (R Z7091 u24 24) u88 88),Z2790,Z2790⟩⟩,⟨⟨(R u15 Z530 15),Z3619,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u26 Z1294 26),Z5077,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2205,Z6164,Z2205,Z2205⟩,⟨Z2965,(R (R Z7510 u24 24) u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z657 79),Z3830,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1467,(R (R (R Z5292 u42 42) u84 84) u106 106),Z1467,Z1467⟩,⟨Z2384,Z6452,Z2384,Z2384⟩,⟨Z3120,Z7768,Z3120,Z3120⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u63 Z3127 63),Z7846,(R u1 Z7 1)⟩,⟨Z671,Z3848,Z671,Z671⟩,⟨Z1478,(R (R (R Z5297 u42 42) u84 84) u106 106),Z1478,Z1478⟩,⟨(R Z2397 u106 106),Z6472,(R Z2397 u106 106),(R Z2397 u106 106)⟩⟩,⟨⟨(R Z188 u84 84),(R u127 Z3252 127),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u15 Z761 15),Z4756,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1653 u88 88),(R (R Z5680 u42 42) u106 106),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2623 113),(R (R Z6779 u24 24) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z349,Z3433,Z349,Z349⟩,⟨Z1059,(R (R Z4914 u42 42) u106 106),Z1059,Z1059⟩,⟨(R u102 Z1958 102),Z5863,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u102 Z2795 102),Z7096,(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R u79 Z544 79),Z3637,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u26 Z1304 26),(R (R Z5120 u42 42) u106 106),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2218,Z6244,Z2218,Z2218⟩,⟨(R u26 Z2983 26),(R (R (R Z7515 u24 24) u88 88) u104 104),(R u26 Z2983 26),(R u26 Z2983 26)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3175,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z703,Z3877,Z703,Z703⟩,⟨Z1503,(R (R Z5366 u42 42) u106 106),Z1503,Z1503⟩,⟨Z2479,Z6540,Z2479,Z2479⟩⟩,⟨⟨(R u65 Z237 65),(R u63 Z3268 63),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u79 Z793 79),(R Z4780 u84 84),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5734 u42 42) u106 106),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R Z2672 u36 36),(R Z6866 u104 104),(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3500,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u82 Z1107 82),Z4953,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z1983,(R (R Z5974 u24 24) u88 88),Z1983,Z1983⟩,⟨(R u127 Z2846 127),(R (R (R Z7313 u24 24) u88 88) u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z582,Z3688,Z582,Z582⟩,⟨Z1375,(R (R Z5172 u42 42) u106 106),Z1375,Z1375⟩,⟨(R u100 Z2273 100),Z6308,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u63 Z3036 63),(R (R Z7544 u24 24) u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3208,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z721,(R (R Z4163 u42 42) u106 106),Z721,Z721⟩,⟨Z1520,Z5441,Z1520,Z1520⟩,⟨(R u113 Z2526 113),Z6612,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨Z276,(R u127 Z3300 127),Z276,Z276⟩,⟨Z934,Z4834,Z934,Z934⟩,⟨Z1817,(R (R Z5821 u42 42) u106 106),Z1817,Z1817⟩,⟨(R u49 Z2718 49),(R (R Z6955 u24 24) u88 88),(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3536,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1155,Z5009,Z1155,Z1155⟩,⟨Z2040,(R (R Z6048 u24 24) u88 88),Z2040,Z2040⟩,⟨(R Z2883 u24 24),(R (R Z7403 u24 24) u88 88),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨Z604,Z3741,Z604,Z604⟩,⟨Z1401,(R (R (R Z5201 u42 42) u84 84) u106 106),Z1401,Z1401⟩,⟨Z2314,(R (R Z6358 u24 24) u88 88),Z2314,Z2314⟩,⟨Z3086,(R (R Z7566 u24 24) u88 88),Z3086,Z3086⟩⟩⟩,⟨⟨⟨Z141,Z3228,Z141,Z141⟩,⟨(R u79 Z744 79),(R (R Z4665 u42 42) u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5606,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2569 113),Z6683,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨Z300,Z3359,Z300,Z300⟩,⟨(R (R Z991 u18 18) u24 24),(R (R Z4883 u42 42) u106 106),(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨(R (R u100 Z1870 100) u104 104),(R (R Z5842 u42 42) u106 106),(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨Z2768,Z7036,Z2768,Z2768⟩⟩,⟨⟨(R Z507 u106 106),Z3591,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1273,Z5055,Z1273,Z1273⟩,⟨(R Z2130 u106 106),Z6120,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u49 Z2932 49),(R (R Z7499 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z622 15),Z3794,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1430,(R Z5256 u84 84),Z1430,Z1430⟩,⟨Z2348,(R (R Z6392 u24 24) u88 88),Z2348,Z2348⟩,⟨Z3109,Z7695,Z3109,Z3109⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u63 Z3139 63),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z682,Z3860,Z682,Z682⟩,⟨Z1482,(R Z5303 u84 84),Z1482,Z1482⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6488,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩⟩,⟨⟨(R u1 Z200 1),(R u127 Z3256 127),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u15 Z765 15),Z4764,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1657 u88 88),(R (R Z5690 u42 42) u106 106),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2634 113),(R (R Z6795 u24 24) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z364,Z3445,Z364,Z364⟩,⟨(R Z1072 u81 81),(R Z4921 u84 84),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R u102 Z1968 102),Z5870,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2801,Z7117,Z2801,Z2801⟩⟩,⟨⟨(R u79 Z555 79),Z3644,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u26 Z1311 26),(R (R Z5131 u42 42) u106 106),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2237,Z6256,Z2237,Z2237⟩,⟨(R Z3012 u106 106),(R (R Z7520 u24 24) u88 88),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3188,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z707,Z3882,Z707,Z707⟩,⟨Z1508,Z5372,Z1508,Z1508⟩,⟨Z2503,Z6564,Z2503,Z2503⟩⟩,⟨⟨Z247,(R u63 Z3272 63),Z247,Z247⟩,⟨(R u49 (R u1 Z830 1) 49),Z4787,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 (R u100 Z1751 100) 102),Z5738,(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u100 Z2681 100),(R (R Z6918 u24 24) u88 88),(R u100 Z2681 100),(R u100 Z2681 100)⟩⟩,⟨⟨(R u1 Z408 1),Z3508,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1112,Z4983,Z1112,Z1112⟩,⟨Z2001,Z5988,Z2001,Z2001⟩,⟨(R u127 Z2852 127),(R (R Z7317 u24 24) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z588,Z3697,Z588,Z588⟩,⟨Z1388,(R (R Z5176 u42 42) u106 106),Z1388,Z1388⟩,⟨(R u100 Z2285 100),(R Z6324 u104 104),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R u127 Z3050 127),(R (R (R Z7549 u24 24) u88 88) u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3214,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u15 Z727 15),(R (R Z4343 u42 42) u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1534,Z5484,Z1534,Z1534⟩,⟨(R u113 Z2531 113),Z6628,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u102 Z283 102),Z3319,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z943,Z4844,Z943,Z943⟩,⟨(R u100 Z1852 100),Z5828,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u113 Z2732 113),Z6961,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z455,Z3542,Z455,Z455⟩,⟨Z1174,Z5034,Z1174,Z1174⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z6076 u104 104),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z2896,(R (R Z7409 u24 24) u88 88),Z2896,Z2896⟩⟩,⟨⟨Z608,Z3758,Z608,Z608⟩,⟨(R u26 Z1405 26),(R Z5218 u84 84),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨Z2326,(R (R Z6364 u24 24) u88 88),Z2326,Z2326⟩,⟨Z3093,Z7586,Z3093,Z3093⟩⟩⟩,⟨⟨⟨Z152,(R u63 Z3234 63),Z152,Z152⟩,⟨(R u79 Z748 79),Z4733,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5635 u42 42) u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2575 113),Z6696,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3380,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1023,(R (R Z4887 u42 42) u106 106),Z1023,Z1023⟩,⟨(R Z1896 u38 38),(R (R Z5846 u42 42) u106 106),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2778 u38 38),(R (R Z7083 u24 24) u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),Z3596,(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z5062 u84 84),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2135,Z6136,Z2135,Z2135⟩,⟨(R u113 Z2947 113),(R (R Z7503 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z634 15),Z3813,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1443 u90 90),(R Z5264 u84 84),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨Z2364,(R (R Z6397 u24 24) u88 88),Z2364,Z2364⟩,⟨Z3113,(R Z7717 u104 104),Z3113,Z3113⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u127 Z3152 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z690,Z3864,Z690,Z690⟩,⟨Z1494,(R Z5310 u84 84),Z1494,Z1494⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6504,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩⟩,⟨⟨(R u1 Z211 1),(R u127 Z3260 127),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u79 Z785 79),(R Z4768 u84 84),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5702,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2652,(R (R Z6801 u24 24) u88 88),Z2652,Z2652⟩⟩,⟨⟨(R Z376 u24 24),Z3456,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1084,(R (R (R Z4930 u42 42) u84 84) u106 106),Z1084,Z1084⟩,⟨(R (R u102 Z1972 102) u104 104),Z5918,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u63 Z2814 63),(R Z7157 u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z565,Z3661,Z565,Z565⟩,⟨Z1356,Z5140,Z1356,Z1356⟩,⟨Z2242,Z6272,Z2242,Z2242⟩,⟨(R (R Z3016 u90 90) u106 106),(R (R Z7529 u24 24) u88 88),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3195,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z713,Z3886,Z713,Z713⟩,⟨(R u26 Z1512 26),(R (R Z5397 u42 42) u106 106),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u49 Z2510 49),Z6580,(R u49 Z2510 49),(R u49 Z2510 49)⟩⟩,⟨⟨Z259,(R u127 Z3292 127),Z259,Z259⟩,⟨(R (R u82 (R Z913 u81 81) 82) u84 84),Z4794,(R (R u82 (R Z913 u81 81) 82) u84 84),(R (R u82 (R Z913 u81 81) 82) u84 84)⟩,⟨(R Z1788 u36 36),Z5748,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u100 Z2690 100),(R (R Z6946 u24 24) u88 88),(R u100 Z2690 100),(R u100 Z2690 100)⟩⟩,⟨⟨(R u1 Z423 1),Z3517,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1122,Z4989,Z1122,Z1122⟩,⟨Z2019,(R Z6004 u104 104),Z2019,Z2019⟩,⟨Z2862,(R Z7346 u104 104),Z2862,Z2862⟩⟩,⟨⟨Z593,Z3719,Z593,Z593⟩,⟨Z1393,Z5187,Z1393,Z1393⟩,⟨(R Z2291 u106 106),Z6344,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u127 Z3061 127),(R (R Z7555 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3219,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u15 Z732 15),(R (R Z4623 u42 42) u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1541,(R (R Z5491 u42 42) u106 106),Z1541,Z1541⟩,⟨Z2541,(R Z6648 u104 104),Z2541,Z2541⟩⟩,⟨⟨Z287,Z3325,Z287,Z287⟩,⟨(R (R Z965 u81 81) u84 84),(R (R Z4852 u42 42) u106 106),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨(R u100 Z1859 100),Z5834,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u113 Z2743 113),Z6973,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u26 Z465 26),Z3564,(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R Z1180 u88 88),(R (R Z5039 u42 42) u106 106),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2104 u42 42),Z6095,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R (R Z2909 u88 88) u104 104),(R (R Z7489 u24 24) u88 88),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨Z612,Z3762,Z612,Z612⟩,⟨(R u26 Z1409 26),(R Z5239 u84 84),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2330,(R (R (R Z6375 u24 24) u88 88) u104 104),Z2330,Z2330⟩,⟨Z3097,(R Z7636 u104 104),Z3097,Z3097⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),(R u63 Z3239 63),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u79 Z752 79),(R (R Z4744 u42 42) u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1606,Z5649,Z1606,Z1606⟩,⟨(R u49 Z2595 49),(R (R Z6717 u24 24) u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3395,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1032,Z4898,Z1032,Z1032⟩,⟨(R u102 Z1905 102),(R (R Z5850 u42 42) u106 106),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2783,(R (R (R Z7088 u24 24) u88 88) u104 104),Z2783,Z2783⟩⟩,⟨⟨(R u15 Z518 15),Z3616,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u26 Z1289 26),(R Z5070 u84 84),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2198,Z6152,Z2198,Z2198⟩,⟨(R u113 Z2956 113),(R (R Z7507 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z647 79),Z3826,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1447,(R Z5288 u84 84),Z1447,Z1447⟩,⟨Z2377,Z6412,Z2377,Z2377⟩,⟨Z3117,(R Z7752 u104 104),Z3117,Z3117⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),(R u127 Z3163 127),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z695,Z3873,Z695,Z695⟩,⟨Z1499,Z5341,Z1499,Z1499⟩,⟨Z2468,Z6520,Z2468,Z2468⟩⟩,⟨⟨(R u65 Z226 65),Z3264,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u79 Z789 79),(R Z4776 u84 84),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5730,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2665,(R (R Z6805 u24 24) u88 88),Z2665,Z2665⟩⟩,⟨⟨Z390,Z3464,Z390,Z390⟩,⟨(R (R Z1097 u18 18) u24 24),Z4941,(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨(R (R u102 Z1976 102) u104 104),Z5960,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u127 Z2834 127),(R (R Z7308 u24 24) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z576,Z3680,Z576,Z576⟩,⟨Z1366,Z5147,Z1366,Z1366⟩,⟨Z2261,Z6290,Z2261,Z2261⟩,⟨(R u63 Z3023 63),(R (R Z7537 u24 24) u88 88),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3199,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z717,(R (R Z4096 u42 42) u106 106),Z717,Z717⟩,⟨Z1516,(R (R Z5401 u42 42) u106 106),Z1516,Z1516⟩,⟨(R u49 Z2517 49),Z6596,(R u49 Z2517 49),(R u49 Z2517 49)⟩⟩,⟨⟨(R Z271 u38 38),(R u127 Z3296 127),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z922,Z4809,Z922,Z922⟩,⟨(R u100 Z1798 100),(R (R Z5817 u42 42) u106 106),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u49 Z2705 49),(R (R Z6950 u24 24) u88 88),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3528,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1150 u24 24),Z5000,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2028 u104 104),Z6028,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2873,(R (R Z7398 u24 24) u88 88),Z2873,Z2873⟩⟩,⟨⟨Z600,Z3729,Z600,Z600⟩,⟨(R u26 Z1397 26),Z5191,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2302,(R (R Z6352 u24 24) u88 88),Z2302,Z2302⟩,⟨Z3073,(R (R Z7562 u24 24) u88 88),Z3073,Z3073⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3224,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u15 Z737 15),(R (R Z4659 u42 42) u106 106),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1548 u90 90),Z5508,(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u49 Z2546 49),Z6667,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u102 Z291 102),Z3351,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z978,(R (R Z4876 u42 42) u106 106),Z978,Z978⟩,⟨(R (R u100 Z1866 100) u104 104),(R (R Z5838 u42 42) u106 106),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨Z2753,Z6995,Z2753,Z2753⟩⟩,⟨⟨(R Z481 u42 42),Z3575,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u26 Z1238 26),Z5047,(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨Z2121,Z6108,Z2121,Z2121⟩,⟨(R u49 Z2917 49),(R (R (R Z7494 u24 24) u88 88) u104 104),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z616,Z3767,Z616,Z616⟩,⟨Z1413,(R Z5246 u84 84),Z1413,Z1413⟩,⟨Z2343,(R (R Z6388 u24 24) u88 88),Z2343,Z2343⟩,⟨Z3105,(R Z7670 u104 104),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u100 Z176 100),(R u127 Z3248 127),(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R u79 Z757 79),Z4749,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1630 u24 24),(R (R Z5656 u42 42) u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2609 49),Z6736,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3420,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1052,Z4902,Z1052,Z1052⟩,⟨Z1923,Z5854,Z1923,Z1923⟩,⟨(R u102 Z2791 102),(R (R Z7092 u24 24) u88 88),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u15 Z531 15),Z3620,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u26 Z1295 26),(R (R Z5081 u42 42) u106 106),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2210,Z6168,Z2210,Z2210⟩,⟨(R u26 Z2969 26),(R (R Z7511 u24 24) u88 88),(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨(R u79 Z658 79),Z3831,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1468,(R (R (R Z5293 u42 42) u84 84) u106 106),Z1468,Z1468⟩,⟨(R u102 Z2388 102),Z6456,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3121,(R Z7820 u104 104),Z3121,Z3121⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36975 ok36975)
