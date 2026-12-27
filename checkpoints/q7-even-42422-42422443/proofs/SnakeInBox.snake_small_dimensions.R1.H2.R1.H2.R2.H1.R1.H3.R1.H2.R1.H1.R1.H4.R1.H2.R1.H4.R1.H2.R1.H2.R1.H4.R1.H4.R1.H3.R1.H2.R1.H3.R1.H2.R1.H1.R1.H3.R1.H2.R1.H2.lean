import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s19717 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1116998268757737496) (lf 155653) (lf 155653)) (node (lf 12953444525) (lf 1004400584578973734) (lf 12953444525) (lf 12953444525)) (node (lf 876647) (lf 9002956955159259398182) (lf 876647) (lf 876647)) (lf 3490079)) (node (node (lf 9887652997285959254020) (lf 138550143057966) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 9076653869361651925158) (lf 738665108095467528) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1925291) (lf 14496120900) (lf 1925291) (lf 1925291)) (lf 3473761)) (node (node (lf 10330320810210796666888) (lf 981879282807242796) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 11806208975238779568160) (lf 101160036270092) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 16712130791) (lf 13087637548)) (node (node (lf 4362346513) (lf 1135026961187209306) (lf 4362346513) (lf 4362346513)) (node (lf 64327135158293) (lf 972892978165727252) (lf 64327135158293) (lf 64327135158293)) (lf 1007735) (lf 138551552344160))) (node (node (node (lf 1089541) (lf 117658213859356) (lf 1089541) (lf 1089541)) (node (lf 8929061900174174208146) (lf 122607492431922) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1990891) (lf 972878686527619122) (lf 1990891) (lf 1990891)) (lf 3277107)) (node (node (lf 3422773267) (lf 12214599734) (lf 3422773267) (lf 3422773267)) (node (lf 136901614297269) (lf 9002749773083725561864) (lf 136901614297269) (lf 136901614297269)) (node (lf 16040911023) (lf 118761349414994) (lf 16040911023) (lf 16040911023)) (lf 3506545)) (node (node (lf 14698111123) (lf 981883680853753908) (lf 14698111123) (lf 14698111123)) (node (lf 1459221259480481796) (lf 127557845188620) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 136905775554777) (lf 917571)) (node (node (lf 10773348923200854310916) (lf 122604673794056) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8191327264458147414166) (lf 6789167521225479897124) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 9445859000902036996286) (lf 688144))) (node (node (node (lf 2617319431) (lf 7084387479601361141788) (lf 2617319431) (lf 2617319431)) (node (lf 64325255864357) (lf 14965882940) (lf 64325255864357) (lf 64325255864357)) (node (lf 1876133) (lf 118759604322360) (lf 1876133) (lf 1876133)) (lf 3195205)) (node (node (lf 46732801155093) (lf 688206) (lf 46732801155093) (lf 46732801155093)) (node (lf 1126004372998078634) (lf 1098953083654471688) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 16577880243) (lf 3539325)) (node (node (lf 85837127663780156267462668) (lf 102261024522298) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1908873) (lf 972868788909555732) (lf 1908873) (lf 1908873)) (lf 9445854497302812360888) (lf 107214464090164)) (node (node (lf 1035923583015338118) (lf 122608834625548) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1126021967331868826) (lf 9002812838871671652388) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3187075) (lf 774704900767711256))) (node (node (node (lf 1188963496369373188) (lf 9298140883638609985564) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 134702322458773) (lf 1099000917913403462) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076870068535266164902) (lf 115454224400444) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3424597)) (node (node (lf 5838675991) (lf 14630649946) (lf 5838675991) (lf 5838675991)) (node (lf 35738221912093) (lf 765703198936973324) (lf 35738221912093) (lf 35738221912093)) (lf 136905641320629) (lf 107212852920344)) (node (node (lf 1826977) (lf 119853210615886) (lf 1826977) (lf 1826977)) (node (lf 50033618214931) (lf 828743701471100948) (lf 50033618214931) (lf 50033618214931)) (lf 16846250171) (lf 13087014990)) (node (node (lf 33538124898317) (lf 122610043224084) (lf 33538124898317) (lf 33538124898317)) (node (lf 1826911) (lf 118758262259748) (lf 1826911) (lf 1826911)) (lf 3490065) (lf 16912449560)))) (node (node (node (node (lf 77978150488493595035746308) (lf 138546787287064) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1573036) (lf 122606687174694) (lf 1573036) (lf 1573036)) (node (lf 942187) (lf 972878685990748202) (lf 942187) (lf 942187)) (lf 3260709)) (node (node (lf 5301723143) (lf 12080234548) (lf 5301723143) (lf 5301723143)) (node (lf 1515577) (lf 74771354189832) (lf 1515577) (lf 1515577)) (node (lf 1925293) (lf 1044950569250865220) (lf 1925293) (lf 1925293)) (lf 3162467)) (node (node (lf 10330428900450345582600) (lf 7084369478396991160372) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 11806492703664705568800) (lf 1044936275599491084) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 16577880247) (lf 13087719478)) (node (node (lf 12886220956) (lf 122606552866852) (lf 12886220956) (lf 12886220956)) (node (lf 64327135043605) (lf 1044953870738718740) (lf 64327135043605) (lf 64327135043605)) (lf 2105595) (lf 196624))) (node (node (node (lf 4630585349) (lf 136349911810076) (lf 4630585349) (lf 4630585349)) (node (lf 31339638579237) (lf 122610043469874) (lf 31339638579237) (lf 31339638579237)) (node (lf 8929278100447367282850) (lf 97862709379122) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3424567)) (node (node (lf 10403094675) (lf 105565599039546) (lf 10403094675) (lf 10403094675)) (node (lf 1116998273120780468) (lf 801715506637062152) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1657395039200723048) (lf 9003056058540317540434) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3277173)) (node (node (lf 8043618171440365453450) (lf 981883681256456244) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 47834057990151) (lf 6567779561946705330196) (lf 47834057990151) (lf 47834057990151)) (lf 136905775325369) (lf 981891932693938220)) (node (node (lf 1026919682631049378) (lf 1004418174752014344) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 16711885015) (lf 765702102780821540) (lf 16711885015) (lf 16711885015)) (lf 8658067521) (lf 16643981328))) (node (node (node (lf 4765048839) (lf 9297996768450533867548) (lf 4765048839) (lf 4765048839)) (node (lf 64325524299797) (lf 122608834625604) (lf 64325524299797) (lf 64325524299797)) (node (lf 7986815079) (lf 101161244327992) (lf 7986815079) (lf 7986815079)) (lf 3162439)) (node (node (lf 83418980840614172431630340) (lf 16912449614) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 35738222026797) (lf 81368424022028) (lf 35738222026797) (lf 35738222026797)) (lf 9224480056519836713138) (lf 3473791)) (node (node (lf 87971467575444) (lf 963875879145603136) (lf 87971467575444) (lf 87971467575444)) (node (lf 12175256455500754599946) (lf 765693304540315668) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 9445854496202495295672) (lf 107214598209590)) (node (node (lf 90068884478223274941366282) (lf 127558314950668) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 53332555816989) (lf 9002839860469435924516) (lf 53332555816989) (lf 53332555816989)) (lf 3318163) (lf 1134992876326060056))) (node (node (node (lf 2885787659) (lf 105564659515436) (lf 2885787659) (lf 2885787659)) (node (lf 9002839869819446395028) (lf 127558314950730) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1621361844068098150) (lf 134148203774012) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 3490135)) (node (node (lf 12282159251) (lf 16912449632) (lf 12282159251) (lf 12282159251)) (node (lf 68723570810925) (lf 93463052107788) (lf 68723570810925) (lf 68723570810925)) (lf 136905641205941) (lf 13087506460)) (node (node (lf 1826971) (lf 119853210615892) (lf 1826971) (lf 1826971)) (node (lf 102158438020455122562727954) (lf 891794094777925652) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 68727732084829) (lf 119852807913507)) (node (node (lf 11611234469) (lf 1004393987374891044) (lf 11611234469) (lf 11611234469)) (node (lf 778319) (lf 118758262407204) (lf 778319) (lf 778319)) (lf 3326229) (lf 94565516541976)))) (node (node (node (node (lf 1597573) (lf 94568469331996) (lf 1597573) (lf 1597573)) (node (lf 92487031319405306755432466) (lf 1099000915765919782) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1925349) (lf 93464662868010) (lf 1925349) (lf 1925349)) (lf 3309863)) (node (node (lf 9346855575561) (lf 12080382004) (lf 9346855575561) (lf 9346855575561)) (node (lf 35737953558553) (lf 666607515668217864) (lf 35737953558553) (lf 35737953558553)) (node (lf 2072749) (lf 134154915053636) (lf 2072749) (lf 2072749)) (lf 3211625)) (node (node (lf 3959660571) (lf 837768493180338228) (lf 3959660571) (lf 3959660571)) (node (lf 565315) (lf 6174507020) (lf 565315) (lf 565315)) (lf 9150697582724241866934) (lf 1597518)) (node (node (lf 417827) (lf 14965882943) (lf 417827) (lf 417827)) (node (lf 47834326425623) (lf 6272640672762163413028) (lf 47834326425623) (lf 47834326425623)) (lf 2105535) (lf 6442647568))) (node (node (node (lf 2483200005) (lf 774704904257503260) (lf 2483200005) (lf 2483200005)) (node (lf 64325524299827) (lf 122607895019576) (lf 64325524299827) (lf 64325524299827)) (node (lf 7047258149) (lf 1098976173398458418) (lf 7047258149) (lf 7047258149)) (lf 3350935)) (node (node (lf 14161207443) (lf 138550948364346) (lf 14161207443) (lf 14161207443)) (node (lf 1531963) (lf 74772965195784) (lf 1531963) (lf 1531963)) (lf 7852679219) (lf 3424633)) (node (node (lf 51129505521677) (lf 864791189650931766) (lf 51129505521677) (lf 51129505521677)) (node (lf 14430036103) (lf 7748371182666264117268) (lf 14430036103) (lf 14430036103)) (lf 136905641238745) (lf 963877534318641198)) (node (node (lf 1368103) (lf 1099000913752653832) (lf 1368103) (lf 1368103)) (node (lf 67626206978131) (lf 801730897652367396) (lf 67626206978131) (lf 67626206978131)) (lf 8657969249) (lf 1135006070465789968))) (node (node (node (lf 13355786375) (lf 9298023790048298139676) (lf 13355786375) (lf 13355786375)) (node (lf 101716973740181) (lf 14966030404) (lf 101716973740181) (lf 101716973740181)) (node (lf 16040927463) (lf 972892980581646392) (lf 16040927463) (lf 16040927463)) (lf 3293515)) (node (node (lf 99516339626117) (lf 917588) (lf 99516339626117) (lf 99516339626117)) (node (lf 33539064504349) (lf 828752495148040204) (lf 33539064504349) (lf 33539064504349)) (lf 66528305913909) (lf 107212852920336)) (node (node (lf 270363) (lf 1135012667535818816) (lf 270363) (lf 270363)) (node (lf 43435743043599) (lf 7748434233061047418900) (lf 43435743043599) (lf 43435743043599)) (lf 8255135803) (lf 107214866645050)) (node (node (lf 6862972516324592599178) (lf 828743699524943892) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 68725987057749) (lf 1044925280483246116) (lf 68725987057749) (lf 68725987057749)) (lf 3227913) (lf 12214255640))) (node (node (node (lf 5033385995) (lf 11543642156) (lf 5033385995) (lf 5033385995)) (node (lf 31339772796967) (lf 1044957723190165586) (lf 31339772796967) (lf 31339772796967)) (node (lf 136355080093924) (lf 14496268348) (lf 136355080093924) (lf 136355080093924)) (lf 3440987)) (node (node (lf 14429905047) (lf 810742496161595436) (lf 14429905047) (lf 14429905047)) (node (lf 516155) (lf 1044928579017981964) (lf 516155) (lf 516155)) (lf 1117027414004498612) (lf 878304192388087836)) (node (node (lf 1318945) (lf 7516979284) (lf 1318945) (lf 1318945)) (node (lf 1089988771729391762) (lf 1044916484390223892) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 14020102025499227619388) (lf 136352529055828)) (node (node (lf 11142328850567594819598) (lf 122606552907812) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1585337444088922204) (lf 1098968476817260580) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3490073) (lf 98961684070424)))) (node (node (node (node (lf 1204363) (lf 102265050841116) (lf 1204363) (lf 1204363)) (node (lf 133602945163411) (lf 122606955757610) (lf 133602945163411) (lf 133602945163411)) (node (lf 1925351) (lf 118758665060394) (lf 1925351) (lf 1925351)) (lf 3309867)) (node (node (lf 1204243) (lf 105565330604086) (lf 1204243) (lf 1204243)) (node (lf 66524816023605) (lf 738665109706276872) (lf 66524816023605) (lf 66524816023605)) (node (lf 7584210991) (lf 945864779573641286) (lf 7584210991) (lf 7584210991)) (lf 3285391)) (node (node (lf 10537361547) (lf 9150449850652492824628) (lf 10537361547) (lf 10537361547)) (node (lf 1630403) (lf 14496071692) (lf 1630403) (lf 1630403)) (lf 66528306077753) (lf 1335392)) (node (node (lf 1466531) (lf 122604673400840) (lf 1466531) (lf 1466531)) (node (lf 119311441748167) (lf 972868789983297572) (lf 119311441748167) (lf 119311441748167)) (lf 2056383) (lf 12080021520))) (node (node (node (lf 11074084997) (lf 810733701276532764) (lf 11074084997) (lf 11074084997)) (node (lf 33538930286629) (lf 122610043519032) (lf 33538930286629) (lf 33538930286629)) (node (lf 1908965) (lf 1098976173398655026) (lf 1908965) (lf 1908965)) (lf 3506497)) (node (node (lf 1220629) (lf 12885688384) (lf 1220629) (lf 1220629)) (node (lf 102816351084699) (lf 74772965310472) (lf 102816351084699) (lf 102816351084699)) (lf 16846332147) (lf 3219847)) (node (node (lf 51131384569869) (lf 100063075008566) (lf 51131384569869) (lf 51131384569869)) (node (lf 1630345) (lf 6789149498030877360148) (lf 1630345) (lf 1630345)) (lf 141303956185273) (lf 1116999921649516590)) (node (node (lf 127005875364007) (lf 122607492284428) (lf 127005875364007) (lf 127005875364007)) (node (lf 104576584825608357357961242) (lf 7748434241857140441124) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 17249050817) (lf 136347495596048))) (node (node (node (lf 7305658333200028598407) (lf 85768350105628) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 134702322573461) (lf 1004418178912763974) (lf 134702322573461) (lf 134702322573461)) (node (lf 16040911015) (lf 1098997068683182136) (lf 16040911015) (lf 16040911015)) (lf 3162451)) (node (node (lf 98966046916740) (lf 14362214486) (lf 98966046916740) (lf 98966046916740)) (node (lf 68723570860061) (lf 118758261948428) (lf 68723570860061) (lf 68723570860061)) (lf 112434528969722038816768052) (lf 13086867472)) (node (node (lf 86441664369572614215221262) (lf 117653516222542) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 50033618231379) (lf 828743699323617300) (lf 50033618231379) (lf 50033618231379)) (lf 16980598971) (lf 1116999922454822970)) (node (node (lf 8633913991695749628042) (lf 122605479165972) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12839492374438441861204) (lf 90166128050212) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 3244301) (lf 14630469656))) (node (node (node (lf 15944059559947) (lf 11677581358) (lf 15944059559947) (lf 15944059559947)) (node (lf 101717107859607) (lf 134155385634932) (lf 101717107859607) (lf 101717107859607)) (node (lf 7181262891) (lf 134148203970620) (lf 7181262891) (lf 7181262891)) (lf 3318163)) (node (node (lf 31337759301641) (lf 837764094328520748) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564859) (lf 1098976173398310924) (lf 1564859) (lf 1564859)) (lf 8121147479) (lf 981891931620196380)) (node (node (lf 6509830173) (lf 138546787516500) (lf 6509830173) (lf 6509830173)) (node (lf 64327672045651) (lf 81370035027988) (lf 64327672045651) (lf 64327672045651)) (lf 16980599029) (lf 119859854442586)) (node (node (lf 11745419407) (lf 122610043355172) (lf 11745419407) (lf 11745419407)) (node (lf 1585337444088922144) (lf 118758396362790) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3522845) (lf 864791188308672536))))) (node (node (node (node (node (lf 155655) (lf 5637783576) (lf 155655) (lf 155655)) (node (lf 12886327468) (lf 1004403883113906214) (lf 12886327468) (lf 12886327468)) (node (lf 942183) (lf 1098969576328888358) (lf 942183) (lf 942183)) (lf 3522847)) (node (node (lf 3154255887) (lf 100067638165556) (lf 3154255887) (lf 3154255887)) (node (lf 9076653869361651925142) (lf 765686706262343688) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16846250155) (lf 6174621764) (lf 16846250155) (lf 16846250155)) (lf 3490145)) (node (node (lf 10330428900450345598996) (lf 981879283209945132) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 11806492703664705601592) (lf 945857082320945164) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 16712130775) (lf 13087653934)) (node (node (lf 6509830161) (lf 138546787516512) (lf 6509830161) (lf 6509830161)) (node (lf 64327672045637) (lf 945837291782946836) (lf 64327672045637) (lf 64327672045637)) (lf 1007727) (lf 136352529055856))) (node (node (node (lf 872488965) (lf 119857237147676) (lf 872488965) (lf 872488965)) (node (lf 8929061901273685835922) (lf 1004411580500721714) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1925315) (lf 9002839868166017318962) (lf 1925315) (lf 1925315)) (lf 3309875)) (node (node (lf 5570256915) (lf 12214730806) (lf 5570256915) (lf 5570256915)) (node (lf 136902151184567) (lf 765686707470549000) (lf 136902151184567) (lf 136902151184567)) (node (lf 131407344877742) (lf 1098997070428012626) (lf 131407344877742) (lf 131407344877742)) (lf 3539313)) (node (node (lf 12550627467) (lf 98962489638964) (lf 12550627467) (lf 12550627467)) (node (lf 11953940565910645915652) (lf 127550328897548) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 136905775554745) (lf 1597552)) (node (node (lf 10773348927598900822020) (lf 122604673859592) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 9076798002144061571222) (lf 765702101170208804) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 8658067577) (lf 14362001424))) (node (node (node (lf 4764803079) (lf 837755298235498524) (lf 4764803079) (lf 4764803079)) (node (lf 64325255864341) (lf 122609640030268) (lf 64325255864341) (lf 64325255864341)) (node (lf 16443547813) (lf 101161244262456) (lf 16443547813) (lf 16443547813)) (lf 3260741)) (node (node (lf 46732801187861) (lf 14362001486) (lf 46732801187861) (lf 46732801187861)) (node (lf 1126004372998078618) (lf 738671705165299724) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 16846315731) (lf 3359103)) (node (node (lf 85837127663781805736230924) (lf 1135009369000935482) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 127557845958792) (lf 747678908178284564) (lf 127557845958792) (lf 127557845958792)) (lf 9445854497302812229816) (lf 1135014320561684532)) (node (node (lf 1035927981061849222) (lf 122609640030220) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 137453853434010) (lf 828752495416639524) (lf 137453853434010) (lf 137453853434010)) (lf 3219847) (lf 864776894657298456))) (node (node (node (lf 1188963496839159812) (lf 1134992876326617116) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 828761849185206420) (lf 122609640030282) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1908841) (lf 14496071740) (lf 1908841) (lf 1908841)) (lf 3359063)) (node (node (lf 3691175955) (lf 138553095848026) (lf 3691175955) (lf 3691175955)) (node (lf 68723839311917) (lf 91263491948556) (lf 68723839311917) (lf 68723839311917)) (lf 139104664576181) (lf 1597464)) (node (node (lf 1269911) (lf 981902372551442516) (lf 1269911) (lf 1269911)) (node (lf 63228026183699) (lf 8560117993903508357140) (lf 63228026183699) (lf 63228026183699)) (lf 16846119099) (lf 136352529055822)) (node (node (lf 33538124849165) (lf 122605479362580) (lf 33538124849165) (lf 33538124849165)) (node (lf 794719) (lf 972892979239469092) (lf 794719) (lf 794719)) (lf 3522833) (lf 810742494416699416)))) (node (node (node (node (lf 1106053) (lf 119853210615832) (lf 1106053) (lf 1106053)) (node (lf 1466419) (lf 1004418176765280294) (lf 1466419) (lf 1466419)) (node (lf 876579) (lf 93463052255274) (lf 876579) (lf 876579)) (lf 3309861)) (node (node (lf 5301985295) (lf 12080283700) (lf 5301985295) (lf 5301985295)) (node (lf 35737953558581) (lf 118756382703624) (lf 35737953558581) (lf 35737953558581)) (node (lf 2072805) (lf 1098993765584617540) (lf 2072805) (lf 2072805)) (lf 3260771)) (node (node (lf 1269787) (lf 9150404814656219037748) (lf 1269787) (lf 1269787)) (node (lf 12953526433) (lf 1098979471933243404) (lf 12953526433) (lf 12953526433)) (lf 16577781975) (lf 13087752250)) (node (node (lf 303139) (lf 122606687084582) (lf 303139) (lf 303139)) (node (lf 12544308438262509879316) (lf 1098997066267262996) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 2105591) (lf 94560952975376))) (node (node (node (lf 1409392645) (lf 138548935098396) (lf 1409392645) (lf 1409392645)) (node (lf 64325255864371) (lf 122607492628530) (lf 64325255864371) (lf 64325255864371)) (node (lf 1876069) (lf 1098976173398392882) (lf 1876069) (lf 1876069)) (lf 3506487)) (node (node (lf 12013707411) (lf 12482936890) (lf 12013707411) (lf 12013707411)) (node (lf 136351858475188) (lf 9002812823478508863496) (lf 136351858475188) (lf 136351858475188)) (node (lf 202318730371176) (lf 134154915053660) (lf 202318730371176) (lf 202318730371176)) (lf 3309941)) (node (node (lf 1286173) (lf 9298140896832749518900) (lf 1286173) (lf 1286173)) (node (lf 12027736546106338197510) (lf 6789140490831622602772) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 141303956283625) (lf 878301994572759086)) (node (node (lf 1026915284114751620) (lf 122610043125768) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 16644776150) (lf 8560054952304818077732) (lf 16644776150) (lf 16644776150)) (lf 8658034801) (lf 16912449552))) (node (node (node (lf 9597689991) (lf 864776895999770652) (lf 9597689991) (lf 9597689991)) (node (lf 64324987297813) (lf 14965882948) (lf 64324987297813) (lf 64324987297813)) (node (lf 7047274567) (lf 1098979471933341752) (lf 7047274567) (lf 7047274567)) (lf 3293511)) (node (node (lf 83418980840616371454885892) (lf 14362001492) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 35738222026781) (lf 118757188075532) (lf 35738222026781) (lf 35738222026781)) (lf 2007157) (lf 3506559)) (node (node (lf 10738704538) (lf 981890277923520576) (lf 10738704538) (lf 10738704538)) (node (lf 12175328513094792527882) (lf 972870987932844052) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 8389615707) (lf 981891933365026870)) (node (node (lf 90068884532266470469812234) (lf 134155384815628) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 68725718605909) (lf 90164517371940) (lf 68725718605909) (lf 68725718605909)) (lf 3326211) (lf 11543085080))) (node (node (node (lf 5033271307) (lf 11543363628) (lf 5033271307) (lf 5033271307)) (node (lf 1098977826827436180) (lf 134155384815690) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1621361844068098148) (lf 108857825738812) (lf 1621361844068098148) (lf 1621361844068098148)) (lf 3539287)) (node (node (lf 14429642899) (lf 16643981424) (lf 14429642899) (lf 14429642899)) (node (lf 68723570810909) (lf 945849385739436044) (lf 68723570810909) (lf 68723570810909)) (lf 1135043461982863588) (lf 878297595318222876)) (node (node (lf 1237135) (lf 119854284357716) (lf 1237135) (lf 1237135)) (node (lf 133605361377491) (lf 81368827002900) (lf 133605361377491) (lf 133605361377491)) (lf 70926889558109) (lf 119859854393428)) (node (node (lf 1417381) (lf 1004400584444756004) (lf 1417381) (lf 1417381)) (node (lf 1827035) (lf 1044953871812460580) (lf 1827035) (lf 1827035)) (lf 3375385) (lf 1135001672419213336)))) (node (node (node (node (lf 1138823) (lf 95667980976156) (lf 1138823) (lf 1138823)) (node (lf 102816619602099) (lf 122606955561002) (lf 102816619602099) (lf 102816619602099)) (node (lf 1990885) (lf 1044928579018129450) (lf 1990885) (lf 1990885)) (lf 3326247)) (node (node (lf 18143082815497) (lf 12080513076) (lf 18143082815497) (lf 18143082815497)) (node (lf 66524816023607) (lf 972858892499451912) (lf 66524816023607) (lf 66524816023607)) (node (lf 138554170441900) (lf 127550328897604) (lf 138554170441900) (lf 138554170441900)) (lf 3309929)) (node (node (lf 6107144219) (lf 9297996781644673400884) (lf 6107144219) (lf 6107144219)) (node (lf 581699) (lf 127550328635404) (lf 581699) (lf 581699)) (lf 2039929) (lf 1597524)) (node (node (lf 1351843) (lf 122609640030271) (lf 1351843) (lf 1351843)) (node (lf 12618104422856248672326) (lf 747687702123823140) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 2056439) (lf 10469212176))) (node (node (node (lf 4630683653) (lf 6862999529118679597084) (lf 4630683653) (lf 4630683653)) (node (lf 29140480991253) (lf 122607895085112) (lf 29140480991253) (lf 29140480991253)) (node (lf 7852564549) (lf 9002956961756329164850) (lf 7852564549) (lf 7852564549)) (lf 3375425)) (node (node (lf 12013756563) (lf 12885540928) (lf 12013756563) (lf 12013756563)) (node (lf 33539064487979) (lf 945830694041976840) (lf 33539064487979) (lf 33539064487979)) (lf 8255332403) (lf 3449251)) (node (node (lf 33537050976269) (lf 9150449851752004452406) (lf 33537050976269) (lf 33537050976269)) (node (lf 1035945575395639430) (lf 972867689397911572) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 136905641238713) (lf 981891932828155950)) (node (node (lf 10847144907794593103878) (lf 122605478772748) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 51133398278171) (lf 801730898189238308) (lf 51133398278171) (lf 51133398278171)) (lf 8657969217) (lf 105558753935376))) (node (node (node (lf 11208351879) (lf 85767544750108) (lf 11208351879) (lf 11208351879)) (node (lf 134702591025331) (lf 127558314950724) (lf 134702591025331) (lf 134702591025331)) (node (lf 16577798375) (lf 9002956965054864048184) (lf 16577798375) (lf 16577798375)) (lf 3359055)) (node (node (lf 810733704834072708) (lf 16643981396) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 68723570860085) (lf 90163980304396) (lf 68723570860085) (lf 68723570860085)) (lf 68727329169461) (lf 1335312)) (node (node (lf 270359) (lf 9298140903429819285568) (lf 270359) (lf 270359)) (node (lf 12322920488879339945998) (lf 972875385979420692) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 16980599027) (lf 963877535123947578)) (node (node (lf 8633913991695816810658) (lf 81368088805396) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 53332555767837) (lf 1098968476816998436) (lf 53332555767837) (lf 53332555767837)) (lf 3293449) (lf 12885426200))) (node (node (node (lf 5033517067) (lf 136350985551916) (lf 5033517067) (lf 5033517067)) (node (lf 93696104730989123407855638) (lf 1099000918718709842) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1925227) (lf 127557845188668) (lf 1925227) (lf 1925227)) (lf 3539291)) (node (node (lf 963870385950048390) (lf 810742496564248620) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 516151) (lf 1098971775351734284) (lf 516151) (lf 516151)) (lf 1135041812513980596) (lf 85767544397852)) (node (node (lf 2214830105) (lf 136347495694420) (lf 2214830105) (lf 2214830105)) (node (lf 1089990970752647314) (lf 1098959680723976212) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 114852675792889672658288700) (lf 138551552344148)) (node (node (lf 11745452199) (lf 1004411579561197604) (lf 11745452199) (lf 11745452199)) (node (lf 1585320401457348640) (lf 9003056033251550101540) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3522841) (lf 981883680853491736)))) (node (node (node (node (lf 1597579) (lf 105563585773596) (lf 1597579) (lf 1597579)) (node (lf 6863008549520194945170) (lf 1099000916034355242) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1990887) (lf 1098971775352143914) (lf 1990887) (lf 1990887)) (lf 3359023)) (node (node (lf 3422724115) (lf 12214501430) (lf 3422724115) (lf 3422724115)) (node (lf 66524279119897) (lf 738665110243147784) (lf 66524279119897) (lf 66524279119897)) (node (lf 7449960527) (lf 1098987168514932806) (lf 7449960527) (lf 7449960527)) (lf 3375473)) (node (node (lf 12550643867) (lf 9298023803242437673012) (lf 12550643867) (lf 12550643867)) (node (lf 1728707) (lf 6174572556) (lf 1728707) (lf 1728707)) (lf 13872528070710259515448) (lf 1597536)) (node (node (lf 1351717) (lf 1004384089891045384) (lf 1351717) (lf 1351717)) (node (lf 119311441748119) (lf 747687704271306788) (lf 119311441748119) (lf 119311441748119)) (lf 2023663) (lf 12214255632))) (node (node (node (lf 11074183301) (lf 810733702350274588) (lf 11074183301) (lf 11074183301)) (node (lf 33538930286613) (lf 1044957721445335096) (lf 33538930286613) (lf 33538930286613)) (node (lf 16443580645) (lf 101159633649720) (lf 16443580645) (lf 16443580645)) (lf 3522881)) (node (node (lf 29138736029715) (lf 12885819456) (lf 29138736029715) (lf 29138736029715)) (node (lf 138001260109995) (lf 945830694713180168) (lf 138001260109995) (lf 138001260109995)) (lf 16443662547) (lf 3375485)) (node (node (lf 85837127537679366701088780) (lf 864793388674187322) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 14564253833) (lf 747678906030800916) (lf 14564253833) (lf 14564253833)) (lf 141303956054201) (lf 878301994975412276)) (node (node (lf 127005338427527) (lf 122607894986764) (lf 127005338427527) (lf 127005338427527)) (node (lf 138003407855771) (lf 972875387053162532) (lf 138003407855771) (lf 138003407855771)) (lf 17249018049) (lf 138546787287056))) (node (node (node (lf 1122313) (lf 85769423847452) (lf 1122313) (lf 1122313)) (node (lf 101716973625493) (lf 122610043633734) (lf 101716973625493) (lf 101716973625493)) (node (lf 16577781959) (lf 1044936275599786040) (lf 16577781959) (lf 16577781959)) (lf 3195219)) (node (node (lf 98966516703364) (lf 136353804124246) (lf 98966516703364) (lf 98966516703364)) (node (lf 35738221977645) (lf 90166127788044) (lf 35738221977645) (lf 35738221977645)) (lf 112434676543674628493180980) (lf 13086916624)) (node (node (lf 1319067) (lf 119852807913550) (lf 1319067) (lf 1319067)) (node (lf 63228026200147) (lf 828743699860488212) (lf 63228026200147) (lf 63228026200147)) (lf 16846315739) (lf 13086916686)) (node (node (lf 1417261) (lf 1004411578487455764) (lf 1417261) (lf 1417261)) (node (lf 12839366271999406669852) (lf 1044925280483311652) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3293453) (lf 786456))) (node (node (node (lf 15944059559941) (lf 11677630510) (lf 15944059559941) (lf 15944059559941)) (node (lf 135802102669479) (lf 127558314950748) (lf 135802102669479) (lf 135802102669479)) (node (lf 13355992209000575352874) (lf 108856617779268) (lf 13355992209000575352874) (lf 13355992209000575352874)) (lf 3375457)) (node (node (lf 18143619751945) (lf 837764095133827116) (lf 18143619751945) (lf 18143619751945)) (node (lf 1564855) (lf 101159096745996) (lf 1564855) (lf 1564855)) (lf 8121147447) (lf 107212853477404)) (node (node (lf 2214797329) (lf 1135043453861691476) (lf 2214797329) (lf 2214797329)) (node (lf 51132995624981) (lf 1098959680724041748) (lf 51132995624981) (lf 51132995624981)) (lf 17249050869) (lf 1117012567442522202)) (node (node (lf 16040452263) (lf 122606553104420) (lf 16040452263) (lf 16040452263)) (node (lf 843877) (lf 945847186716393510) (lf 843877) (lf 843877)) (lf 3359007) (lf 1116992771199516696))))) (node (node (node (node (node (lf 155659) (lf 119852807913496) (lf 155659) (lf 155659)) (node (lf 1425580) (lf 122606687125542) (lf 1425580) (lf 1425580)) (node (lf 843843) (lf 9002812842170206535722) (lf 843843) (lf 843843)) (lf 3178789)) (node (node (lf 5301739535) (lf 102266661453876) (lf 5301739535) (lf 5301739535)) (node (lf 9076653869361651826838) (lf 828737101985054728) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2072811) (lf 118761349333060) (lf 2072811) (lf 2072811)) (lf 3514795)) (node (node (lf 10330428896601853558792) (lf 1116988373153202222) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 96718788228421268288241696) (lf 118759604289548) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 16712130743) (lf 12080930868)) (node (node (lf 6510092321) (lf 122604673818632) (lf 6510092321) (lf 6510092321)) (node (lf 51132995510293) (lf 9002956945263654748180) (lf 51132995510293) (lf 51132995510293)) (lf 974959) (lf 1135043458626453624))) (node (node (node (lf 1409359877) (lf 10469769244) (lf 1409359877) (lf 1409359877)) (node (lf 1482805) (lf 122607492481074) (lf 1482805) (lf 1482805)) (node (lf 1990851) (lf 97861098766386) (lf 1990851) (lf 1990851)) (lf 3424565)) (node (node (lf 5570453523) (lf 136351656640566) (lf 5570453523) (lf 5570453523)) (node (lf 136902151184565) (lf 972870987127537672) (lf 136902151184565) (lf 136902151184565)) (node (lf 202317723713640) (lf 1044950569250947154) (lf 202317723713640) (lf 202317723713640)) (lf 3178869)) (node (node (lf 14698111115) (lf 98963563380788) (lf 14698111115) (lf 14698111115)) (node (lf 11953940565910645915652) (lf 1099005860212703244) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 136905775456473) (lf 16644595832)) (node (node (lf 88255274414894044026257412) (lf 1004411577682149384) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 9076798002144061472918) (lf 7748398213060121411620) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 8658067569) (lf 786448))) (node (node (node (lf 2617368583) (lf 8043618171436002656284) (lf 2617368583) (lf 2617368583)) (node (lf 33538661720085) (lf 14966030396) (lf 33538661720085) (lf 33538661720085)) (node (lf 1892455) (lf 1098979471933276216) (lf 1892455) (lf 1892455)) (lf 3293509)) (node (node (lf 83418980732527781374738436) (lf 786510) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1126004372998013082) (lf 828743699054886924) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 16846315699) (lf 3383707)) (node (node (lf 87971467575444) (lf 9298140900131284402234) (lf 87971467575444) (lf 87971467575444)) (node (lf 58829979639883) (lf 9002758786880050085908) (lf 58829979639883) (lf 58829979639883)) (lf 9187586568371679461560) (lf 878304194132918326)) (node (node (lf 8486322024707295297670) (lf 14967046156) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 53332555817045) (lf 972878685588095012) (lf 53332555817045) (lf 53332555817045)) (lf 3285391) (lf 981870486713761816))) (node (node (node (lf 9195012228) (lf 98967589650476) (lf 9195012228) (lf 9195012228)) (node (lf 1098979476296319140) (lf 14967046218) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1621357445551800420) (lf 6174572604) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3408215)) (node (node (lf 5838659603) (lf 917600) (lf 5838659603) (lf 5838659603)) (node (lf 68723839311901) (lf 118758396182540) (lf 68723839311901) (lf 68723839311901)) (lf 139104933028069) (lf 13086916632)) (node (node (lf 1269903) (lf 117654187327572) (lf 1269903) (lf 1269903)) (node (lf 102158438020456222141603906) (lf 9002839851673342902292) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 9298289549712696230074) (lf 117658683621460)) (node (node (lf 11611234469) (lf 1044957719029415956) (lf 11611234469) (lf 11611234469)) (node (lf 778331) (lf 945846087875969060) (lf 778331) (lf 778331)) (lf 3277077) (lf 94563234840600)))) (node (node (node (node (lf 1138821) (lf 1135026961187029016) (lf 1138821) (lf 1138821)) (node (lf 32439284441139) (lf 122610043371558) (lf 32439284441139) (lf 32439284441139)) (node (lf 106994141370981130044981282) (lf 93463454908458) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3326245)) (node (node (lf 11745222795) (lf 117659824472116) (lf 11745222795) (lf 11745222795)) (node (lf 31339772813337) (lf 74772964802568) (lf 31339772813337) (lf 31339772813337)) (node (lf 16980418733) (lf 14496268356) (lf 16980418733) (lf 16980418733)) (lf 3309923)) (node (node (lf 1946378259) (lf 7084387492795500675124) (lf 1946378259) (lf 1946378259)) (node (lf 17248559289) (lf 4563894284) (lf 17248559289) (lf 17248559289)) (lf 16577781943) (lf 13087801408)) (node (node (lf 319523) (lf 14965833791) (lf 319523) (lf 319523)) (node (lf 1761367) (lf 1044916484390486036) (lf 1761367) (lf 1761367)) (lf 2105583) (lf 105557411430416))) (node (node (node (lf 2483134469) (lf 774704903452196892) (lf 2483134469) (lf 2483134469)) (node (lf 33538661834789) (lf 1044957721042681906) (lf 33538661834789) (lf 33538661834789)) (node (lf 7852597349) (lf 118759201734706) (lf 7852597349) (lf 7852597349)) (lf 3440955)) (node (node (lf 14161191059) (lf 12483035194) (lf 14161191059) (lf 14161191059)) (node (lf 136352328261814) (lf 972878683709046792) (lf 136352328261814) (lf 136352328261814)) (node (lf 1990771) (lf 1099005860212703324) (lf 1990771) (lf 1990771)) (lf 3252619)) (node (node (lf 51129237069845) (lf 1135006070466150452) (lf 51129237069845) (lf 51129237069845)) (node (lf 12027736550504384708614) (lf 738671706776043540) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 141303956283609) (lf 107214061289518)) (node (node (lf 1026919682161262724) (lf 122604674056200) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1794139) (lf 9002776810074652622884) (lf 1794139) (lf 1794139)) (lf 8658034785) (lf 98961684070416))) (node (node (node (lf 10134560903) (lf 8043645193033766928412) (lf 10134560903) (lf 10134560903)) (node (lf 93091568025198314593337364) (lf 122609640030276) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7047274535) (lf 972886383511781432) (lf 7047274535) (lf 7047274535)) (lf 3162443)) (node (node (lf 83418980840616371656237060) (lf 14630469716) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 68723839311931) (lf 747687700647411724) (lf 68723839311931) (lf 68723839311931)) (lf 68727597867093) (lf 3539327)) (node (node (lf 10537353364) (lf 105559559405632) (lf 10537353364) (lf 10537353364)) (node (lf 12175328519691862294538) (lf 801722101559345172) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 8389615675) (lf 107214598307894)) (node (node (lf 102816082665643) (lf 1004393986301149204) (lf 102816082665643) (lf 102816082665643)) (node (lf 51133398294557) (lf 118758262145060) (lf 51133398294557) (lf 51133398294557)) (lf 3350935) (lf 11677319192))) (node (node (node (lf 2885804043) (lf 11543412780) (lf 2885804043) (lf 2885804043)) (node (lf 1098979476296204436) (lf 122610043732050) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 16712016103) (lf 1044950569250865212) (lf 16712016103) (lf 16712016103)) (lf 3359067)) (node (node (lf 12282159239) (lf 16912449648) (lf 12282159239) (lf 12282159239)) (node (lf 68723570745373) (lf 118758664650764) (lf 68723570745373) (lf 68723570745373)) (lf 9298276040563618513076) (lf 878300893853155356)) (node (node (lf 1826967) (lf 1117012562409111636) (lf 1826967) (lf 1826967)) (node (lf 1089990970954113218) (lf 118757188403220) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 68727329235005) (lf 6443139107)) (node (node (lf 1433647) (lf 1004403882979688484) (lf 1433647) (lf 1433647)) (node (lf 1827031) (lf 1098997067341004836) (lf 1827031) (lf 1827031)) (lf 3424537) (lf 819754091852234776)))) (node (node (node (node (lf 1204359) (lf 98966515908636) (lf 1204359) (lf 1204359)) (node (lf 133602945179827) (lf 1004411579963850794) (lf 133602945179827) (lf 133602945179827)) (node (lf 1876163) (lf 118758664863786) (lf 1876163) (lf 1876163)) (lf 3162411)) (node (node (lf 1224996691971784716) (lf 136351522422836) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 66524279136281) (lf 6272631650169745866760) (lf 66524279136281) (lf 66524279136281)) (node (lf 1957999) (lf 134148203970628) (lf 1957999) (lf 1957999)) (lf 3342697)) (node (node (lf 6107389979) (lf 864790090139303988) (lf 6107389979) (lf 6107389979)) (node (lf 614467) (lf 134148203708428) (lf 614467) (lf 614467)) (lf 66528440393833) (lf 14362894422)) (node (node (lf 1368227) (lf 14966030399) (lf 1368227) (lf 1368227)) (node (lf 12618104422856248672278) (lf 747687702660694052) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 2056431) (lf 85767544340496))) (node (node (node (lf 4630814725) (lf 7084360458003596869660) (lf 4630814725) (lf 4630814725)) (node (lf 64324987412517) (lf 1004411580903374904) (lf 64324987412517) (lf 64324987412517)) (node (lf 7852564517) (lf 118759201931314) (lf 7852564517) (lf 7852564517)) (lf 3408193)) (node (node (lf 14161240211) (lf 12885590080) (lf 14161240211) (lf 14161240211)) (node (lf 94905178124558541550665754) (lf 74772965261320) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 7718199347) (lf 3506553)) (node (node (lf 51129237020685) (lf 100061195911222) (lf 51129237020685) (lf 51129237020685)) (node (lf 1777863) (lf 738671708923527188) (lf 1777863) (lf 1777863)) (lf 136905641107641) (lf 107214061436974)) (node (node (lf 10847144912192639614982) (lf 122606552645644) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 67626206978123) (lf 7305712384087305895972) (lf 67626206978123) (lf 67626206978123)) (lf 8657838145) (lf 119852807913488))) (node (node (node (lf 11208417415) (lf 963856087936253980) (lf 11208417415) (lf 11208417415)) (node (lf 99517816152213) (lf 134155384815684) (lf 99517816152213) (lf 99517816152213)) (node (lf 15638257831) (lf 118759604584504) (lf 15638257831) (lf 15638257831)) (lf 3490127)) (node (node (lf 85771907383428) (lf 16912449620) (lf 85771907383428) (lf 85771907383428)) (node (lf 33539064438813) (lf 90164517175308) (lf 33539064438813) (lf 33539064438813)) (lf 112434676557187077582389332) (lf 1597456)) (node (node (lf 221207) (lf 1135012667535917120) (lf 221207) (lf 221207)) (node (lf 12322920488879339913230) (lf 801722103706828820) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 16980599019) (lf 981891933633462330)) (node (node (lf 8633859947400709554314) (lf 81370236289044) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 68725987057693) (lf 945846087204765732) (lf 68725987057693) (lf 68725987057693)) (lf 3326217) (lf 639000))) (node (node (node (lf 11476787339) (lf 138550008840236) (lf 11476787339) (lf 11476787339)) (node (lf 93696104730989123407757334) (lf 14967046236) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7449960523) (lf 134154915053628) (lf 7449960523) (lf 7449960523)) (lf 3244381)) (node (node (lf 13745439023113) (lf 810742497369554988) (lf 13745439023113) (lf 13745439023113)) (node (lf 516143) (lf 828760191729549324) (lf 516143) (lf 516143)) (lf 1135043461982748852) (lf 107212853379100)) (node (node (lf 2214830097) (lf 138546787385428) (lf 2214830097) (lf 2214830097)) (node (lf 8929206034056095482002) (lf 945837291111743508) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 14020102025499227422780) (lf 117660831187030)) (node (node (lf 11745452175) (lf 122606552956964) (lf 11745452175) (lf 11745452175)) (node (lf 12987084341976450695200) (lf 765703200144965670) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3391773) (lf 98962489376792)))) (node (node (node (node (lf 1597587) (lf 10469621788) (lf 1597587) (lf 1597587)) (node (lf 8929061901273753084066) (lf 1004403883919212594) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1892547) (lf 9003056036550084984874) (lf 1892547) (lf 1892547)) (lf 3162419)) (node (node (lf 5570207763) (lf 117659958689846) (lf 5570207763) (lf 5570207763)) (node (lf 66524816023577) (lf 972867688592605192) (lf 66524816023577) (lf 66524816023577)) (node (lf 7449731119) (lf 115454895603786) (lf 7449731119) (lf 7449731119)) (lf 3457393)) (node (node (lf 14698127515) (lf 98961684283444) (lf 14698127515) (lf 14698127515)) (node (lf 1459221260487139394) (lf 108857825738764) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 13872528070710259417144) (lf 917539)) (node (node (lf 10773132750418740527108) (lf 1004392885984198664) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 135804116164807) (lf 9002758795676143108132) (lf 135804116164807) (lf 135804116164807)) (lf 2023647) (lf 12482723856))) (node (node (node (lf 1006706695) (lf 9297969746852769595420) (lf 1006706695) (lf 1006706695)) (node (lf 64325524332597) (lf 14965833788) (lf 64325524332597) (lf 64325524332597)) (node (lf 15638241445) (lf 101160036302904) (lf 15638241445) (lf 15638241445)) (lf 3547567)) (node (node (lf 29139004497941) (lf 136352327729216) (lf 29139004497941) (lf 29139004497941)) (node (lf 138001260109979) (lf 9002956938666584981512) (lf 138001260109979) (lf 138001260109979)) (lf 16443662515) (lf 3391869)) (node (node (lf 85837127663781805736280084) (lf 864793389479493690) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1908953) (lf 747678906567671828) (lf 1908953) (lf 1908953)) (lf 136904835801273) (lf 963877534721294388)) (node (node (lf 819750800901554310) (lf 14965768204) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 137453853434066) (lf 801730899799851044) (lf 137453853434066) (lf 137453853434066)) (lf 141304157634752) (lf 1135026961187029008))) (node (node (node (lf 13745036271623) (lf 1134992876326518812) (lf 13745036271623) (lf 13745036271623)) (node (lf 134702591025317) (lf 122608834805830) (lf 134702591025317) (lf 134702591025317)) (node (lf 16577781927) (lf 1098979471933538360) (lf 16577781927) (lf 16577781927)) (lf 3227987)) (node (node (lf 1237015) (lf 138552827412566) (lf 1237015) (lf 1237015)) (node (lf 35738221977629) (lf 1044925280483049484) (lf 35738221977629) (lf 35738221977629)) (lf 112434676557187076642734132) (lf 117660831105040)) (node (node (lf 1319063) (lf 6443139150) (lf 1319063) (lf 1319063)) (node (lf 50033483997203) (lf 828743700263141396) (lf 50033483997203) (lf 50033483997203)) (lf 16846315707) (lf 117660831105102)) (node (node (lf 33538124898341) (lf 122605479215124) (lf 33538124898341) (lf 33538124898341)) (node (lf 12839492372788973043740) (lf 1098968476817063972) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 3326221) (lf 917528))) (node (node (node (lf 24740957921293) (lf 11677728814) (lf 24740957921293) (lf 24740957921293)) (node (lf 135801968418983) (lf 134155384815708) (lf 135801968418983) (lf 135801968418983)) (node (lf 1958123) (lf 945864778902454340) (lf 1958123) (lf 1958123)) (lf 3408225)) (node (node (lf 31338296188949) (lf 864785692092792876) (lf 31338296188949) (lf 31338296188949)) (node (lf 1564847) (lf 101159633616908) (lf 1564847) (lf 1564847)) (lf 7986667575) (lf 1116999920441557020)) (node (node (lf 4362346521) (lf 981902372954128470) (lf 4362346521) (lf 4362346521)) (node (lf 64327135158341) (lf 891794096254402580) (lf 64327135158341) (lf 64327135158341)) (lf 140754468946164) (lf 13087146080)) (node (node (lf 16040452239) (lf 1044957720103157796) (lf 16040452239) (lf 16040452239)) (node (lf 876645) (lf 91265639677990) (lf 876645) (lf 876645)) (lf 3440927) (lf 105558351282200))))) (node (node (node (node (node (lf 286739) (lf 6443139096) (lf 286739) (lf 286739)) (node (lf 1573038) (lf 1004411579695415334) (lf 1573038) (lf 1573038)) (node (lf 843811) (lf 828755793951522858) (lf 843811) (lf 843811)) (lf 3195173)) (node (node (lf 5301723147) (lf 105565196386356) (lf 5301723147) (lf 5301723147)) (node (lf 9076653868811560468630) (lf 74770817318920) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16980467885) (lf 115454895603780) (lf 16980467885) (lf 16980467885)) (lf 3539297)) (node (node (lf 10330428900450345598984) (lf 1116988373153251374) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 11806492703664705601568) (lf 101161244229644) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 16577880279) (lf 13087703092)) (node (node (lf 12953329821) (lf 122605479125012) (lf 12953329821) (lf 12953329821)) (node (lf 64327672045589) (lf 118757188665364) (lf 64327672045589) (lf 64327672045589)) (lf 115457138689183988937637950) (lf 85763786211344))) (node (node (node (lf 2483101701) (lf 10469900316) (lf 2483101701) (lf 2483101701)) (node (lf 33538930286643) (lf 1004418177570586674) (lf 33538930286643) (lf 33538930286643)) (node (lf 1990819) (lf 118759201669170) (lf 1990819) (lf 1990819)) (lf 3359031)) (node (node (lf 10134659219) (lf 138550679928886) (lf 10134659219) (lf 10134659219)) (node (lf 105565532897460) (lf 765686709618032648) (lf 105565532897460) (lf 105565532897460)) (node (lf 202318730371182) (lf 1098993765584699474) (lf 202318730371182) (lf 202318730371182)) (lf 3195253)) (node (node (lf 14698373275) (lf 1135006070466052148) (lf 14698373275) (lf 14698373275)) (node (lf 1630279) (lf 6272631656766815633428) (lf 1630279) (lf 1630279)) (lf 136905775456441) (lf 16913031292)) (node (node (lf 810742502000967812) (lf 122604673908744) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 9076798001593970114710) (lf 972870989006585892) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8658067553) (lf 917520))) (node (node (node (lf 4764917767) (lf 837755299040804892) (lf 4764917767) (lf 4764917767)) (node (lf 64325524299813) (lf 127558314950716) (lf 64325524299813) (lf 64325524299813)) (node (lf 7449944167) (lf 118759604387896) (lf 7449944167) (lf 7449944167)) (lf 3342661)) (node (node (lf 83418980840616371656237074) (lf 16643981390) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 35738222026805) (lf 81367887151116) (lf 35738222026805) (lf 35738222026805)) (lf 16309182643) (lf 3441023)) (node (node (lf 87971467575444) (lf 1135009369001033786) (lf 87971467575444) (lf 87971467575444)) (node (lf 58829174300683) (lf 6789167512429386874900) (lf 58829174300683) (lf 58829174300683)) (lf 9445854497302006923448) (lf 107214598160438)) (node (node (lf 32438747504683) (lf 14966030348) (lf 32438747504683) (lf 32438747504683)) (node (lf 68725987057755) (lf 828752497564123172) (lf 68725987057755) (lf 68725987057755)) (lf 3293443) (lf 85768349646872))) (node (node (node (lf 1812045835) (lf 100067101294636) (lf 1812045835) (lf 1812045835)) (node (lf 1098979476296319124) (lf 14966030410) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1621361843598311524) (lf 127550328700988) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3424599)) (node (node (lf 5838921751) (lf 16643981408) (lf 5838921751) (lf 5838921751)) (node (lf 33538661785629) (lf 828755793682972684) (lf 33538661785629) (lf 33538661785629)) (lf 139104933028021) (lf 13087014936)) (node (node (lf 1564827) (lf 1135024762163740756) (lf 1564827) (lf 1564827)) (node (lf 102158438002440724053245970) (lf 81368424349716) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 2072701) (lf 117660831105108)) (node (node (lf 1417387) (lf 1099000914557960212) (lf 1417387) (lf 1417387)) (node (lf 778327) (lf 9002956954059747770404) (lf 778327) (lf 778327)) (lf 3293461) (lf 94564442800152)))) (node (node (node (node (lf 1204357) (lf 138546787385368) (lf 1204357) (lf 1204357)) (node (lf 92487031301390908245950482) (lf 122606687322150) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1892581) (lf 118758664798250) (lf 1892581) (lf 1892581)) (lf 3162407)) (node (node (lf 11745222791) (lf 119858847760436) (lf 11745222791) (lf 11745222791)) (node (lf 66524279136309) (lf 6789068426640514777096) (lf 66524279136309) (lf 66524279136309)) (node (lf 1876141) (lf 127557845188676) (lf 1876141) (lf 1876141)) (lf 3178857)) (node (node (lf 1946378251) (lf 837768492375031860) (lf 1946378251) (lf 1946378251)) (node (lf 1153027620231119008) (lf 14496006156) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 16577650871) (lf 1335374)) (node (node (lf 352291) (lf 122608834625599) (lf 352291) (lf 352291)) (node (lf 65426781003847) (lf 1098959680724238356) (lf 65426781003847) (lf 65426781003847)) (lf 2105567) (lf 119852807421968))) (node (node (node (lf 4630618117) (lf 8043555121041219354652) (lf 4630618117) (lf 4630618117)) (node (lf 33538661834773) (lf 1099000916571226162) (lf 33538661834773) (lf 33538661834773)) (node (lf 7047258181) (lf 97862709444658) (lf 7047258181) (lf 7047258181)) (lf 3522875)) (node (node (lf 12013723795) (lf 12483166266) (lf 12013723795) (lf 12013723795)) (node (lf 136352328261812) (lf 118756383096840) (lf 136352328261812) (lf 136352328261812)) (lf 7852679251) (lf 3375481)) (node (node (lf 33537051025421) (lf 1135006070466281524) (lf 33537051025421) (lf 33537051025421)) (node (lf 15503909063) (lf 738671707312914452) (lf 15503909063) (lf 15503909063)) (lf 141303956283577) (lf 107214061338670)) (node (node (lf 8412526040113556504708) (lf 1044957718224109576) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 51133398278219) (lf 6789203550022498926628) (lf 51133398278219) (lf 51133398278219)) (lf 8658034753) (lf 98962489376784))) (node (node (node (lf 11208302727) (lf 864776896805077020) (lf 11208302727) (lf 11208302727)) (node (lf 101716973740197) (lf 14967046212) (lf 101716973740197) (lf 101716973740197)) (node (lf 6912794663) (lf 118759604437048) (lf 6912794663) (lf 6912794663)) (lf 3260747)) (node (node (lf 99516339626131) (lf 786516) (lf 99516339626131) (lf 99516339626131)) (node (lf 33539064504365) (lf 801730896981164044) (lf 33539064504365) (lf 33539064504365)) (lf 68727597867061) (lf 13086425104)) (node (node (lf 10738704532) (lf 105560633147456) (lf 10738704532) (lf 10738704532)) (node (lf 61028197556295) (lf 801722102096216084) (lf 61028197556295) (lf 61028197556295)) (lf 8255266907) (lf 1135014320695902262)) (node (node (lf 129205167038635) (lf 1004400583371014164) (lf 129205167038635) (lf 129205167038635)) (node (lf 68725718605853) (lf 90166127984676) (lf 68725718605853) (lf 68725718605853)) (lf 3211529) (lf 12080021528))) (node (node (node (lf 5033287691) (lf 11543511084) (lf 5033287691) (lf 5033287691)) (node (lf 1499191) (lf 122609640112210) (lf 1499191) (lf 1499191)) (node (lf 16712016101) (lf 1098993765584617532) (lf 16712016101) (lf 16712016101)) (lf 3391835)) (node (node (lf 14429642887) (lf 138555109113976) (lf 14429642887) (lf 14429642887)) (node (lf 532543) (lf 93464662720524) (lf 532543) (lf 532543)) (lf 1135043461982863540) (lf 878301993364799516)) (node (node (lf 8191210140627507527822) (lf 1135026961187029076) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 981902380672499858) (lf 81370034962452) (lf 981902380672499858) (lf 981902380672499858)) (lf 14020102025499227619420) (lf 13087014996)) (node (node (lf 11142328850567594852366) (lf 122606552842276) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 70925010313249) (lf 1044925280483508260) (lf 70925010313249) (lf 70925010313249)) (lf 3473689) (lf 864790088797028376)))) (node (node (node (node (lf 1597575) (lf 100066027552796) (lf 1597575) (lf 1597575)) (node (lf 133603213615283) (lf 122606955610154) (lf 133603213615283) (lf 133603213615283)) (node (lf 1876131) (lf 93464662933546) (lf 1876131) (lf 1876131)) (lf 3244331)) (node (node (lf 1224996691971784712) (lf 138550545711156) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 35737953542169) (lf 6567779555349635563528) (lf 35737953542169) (lf 35737953542169)) (node (lf 7584211023) (lf 1099005860212703300) (lf 7584211023) (lf 7584211023)) (lf 3506539)) (node (node (lf 10537361555) (lf 864790090944610356) (lf 10537361555) (lf 10537361555)) (node (lf 680003) (lf 108856349327372) (lf 680003) (lf 680003)) (lf 70926621122665) (lf 14631329882)) (node (node (lf 1400995) (lf 127558314950719) (lf 1400995) (lf 1400995)) (node (lf 12618104422856248573974) (lf 7748380198661611896868) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 2056415) (lf 11543085072))) (node (node (node (lf 10000343173) (lf 810733700471226396) (lf 10000343173) (lf 10000343173)) (node (lf 64324987412501) (lf 1004418177973239864) (lf 64324987412501) (lf 64324987412501)) (node (lf 6778560549) (lf 1098997068280528946) (lf 6778560549) (lf 6778560549)) (lf 3440961)) (node (node (lf 14161436819) (lf 117660629778496) (lf 14161436819) (lf 14161436819)) (node (lf 94905178124558541550600218) (lf 1098953083654275080) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 16577896691) (lf 3187075)) (node (node (lf 51131384569877) (lf 100062001266742) (lf 51131384569877) (lf 51131384569877)) (node (lf 1908935) (lf 9002749779680795328532) (lf 1908935) (lf 1908935)) (lf 141303956185305) (lf 107214061568046)) (node (node (lf 100617059360903) (lf 122606686879756) (lf 100617059360903) (lf 100617059360903)) (node (lf 51133398212635) (lf 801730898591891492) (lf 51133398212635) (lf 51133398212635)) (lf 17249050873) (lf 6443139088))) (node (node (node (lf 13356032135) (lf 981870486714220572) (lf 13356032135) (lf 13356032135)) (node (lf 134702322573477) (lf 122608834658374) (lf 134702322573477) (lf 134702322573477)) (node (lf 16040911047) (lf 1044953873154637880) (lf 16040911047) (lf 16040911047)) (lf 3539279)) (node (node (lf 98966516703378) (lf 14362083414) (lf 98966516703378) (lf 98966516703378)) (node (lf 68723570860077) (lf 945846087204503564) (lf 68723570860077) (lf 68723570860077)) (lf 112434676557187077582258228) (lf 107214597963792)) (node (node (lf 221199) (lf 1135012667536048192) (lf 221199) (lf 221199)) (node (lf 1728595) (lf 9002812830075578630164) (lf 1728595) (lf 1728595)) (lf 16980599003) (lf 107214866743354)) (node (node (lf 8633913990596238000266) (lf 122605479100436) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 68725718556701) (lf 118758262210596) (lf 68725718556701) (lf 68725718556701)) (lf 3178765) (lf 688152))) (node (node (node (lf 93468824289419) (lf 98967723868206) (lf 93468824289419) (lf 93468824289419)) (node (lf 101717107957927) (lf 127558315868264) (lf 101717107957927) (lf 101717107957927)) (node (lf 8255266891) (lf 127550328897596) (lf 8255266891) (lf 8255266891)) (lf 3277149)) (node (node (lf 31337759301653) (lf 810742498443296812) (lf 31337759301653) (lf 31337759301653)) (node (lf 1581247) (lf 97860561813516) (lf 1581247) (lf 1581247)) (lf 2023543) (lf 963877533110681628)) (node (node (lf 4362346525) (lf 136347495825492) (lf 4362346525) (lf 4362346525)) (node (lf 51132995625029) (lf 118757188468756) (lf 51132995625029) (lf 51132995625029)) (lf 14020102025498824769596) (lf 117660831318102)) (node (node (lf 16040452267) (lf 1004418176631062564) (lf 16040452267) (lf 16040452267)) (node (lf 12987084341976450695200) (lf 972878685722312742) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3490077) (lf 1116991671687872536)))) (node (node (node (node (lf 7158066364012550996100) (lf 10469670940) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8929043885775664726162) (lf 122607492366386) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1892515) (lf 828760191998033970) (lf 1892515) (lf 1892515)) (lf 3227955)) (node (node (lf 5570224147) (lf 119858981978166) (lf 5570224147) (lf 5570224147)) (node (lf 106115288719541) (lf 738665111853760520) (lf 106115288719541) (lf 106115288719541)) (node (lf 16040943791) (lf 134148203970634) (lf 16040943791) (lf 16040943791)) (lf 3482023)) (node (node (lf 12550627475) (lf 963869282075836468) (lf 12550627475) (lf 12550627475)) (node (lf 1459212463387459588) (lf 14496268300) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 136905775554793) (lf 1335408)) (node (node (lf 10773348927599370608674) (lf 1004393985495842824) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 9076798002144061571270) (lf 6567806592340562624548) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2023615) (lf 638992))) (node (node (node (lf 1543577607) (lf 819740899725983772) (lf 1543577607) (lf 1543577607)) (node (lf 31339638464533) (lf 122608834625596) (lf 31339638464533) (lf 31339638464533)) (node (lf 2007269) (lf 945857082320977976) (lf 2007269) (lf 2007269)) (lf 3178821)) (node (node (lf 46731190542357) (lf 138551351017536) (lf 46731190542357) (lf 46731190542357)) (node (lf 855786745484361882) (lf 1044953869933412360) (lf 855786745484361882) (lf 855786745484361882)) (lf 16577880275) (lf 3416479)) (node (node (lf 85837127663781805736280076) (lf 9298023806540972556346) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1777801) (lf 7748380189865518874644) (lf 1777801) (lf 1777801)) (lf 9445854497302812360920) (lf 981891933230809140)) (node (node (lf 1035927981531652258) (lf 14965833740) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 122060489244826) (lf 8560090981101837107236) (lf 122060489244826) (lf 122060489244826)) (lf 3162371) (lf 10469212184))) (node (node (node (lf 1188959098322862084) (lf 981870487116922908) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 134702591025301) (lf 1044957722384859206) (lf 134702591025301) (lf 134702591025301)) (node (lf 15503777959) (lf 4966613052) (lf 15503777959) (lf 15503777959)) (lf 3277139)) (node (node (lf 3691192343) (lf 14630518874) (lf 3691192343) (lf 3691192343)) (node (lf 68723839311925) (lf 1098968476816801804) (lf 68723839311925) (lf 68723839311925)) (lf 139104933028083) (lf 13087014928)) (node (node (lf 1319055) (lf 117654187327566) (lf 1319055) (lf 1319055)) (node (lf 63228026216531) (lf 972878684514353172) (lf 63228026216531) (lf 63228026216531)) (lf 16846250203) (lf 119859854393422)) (node (node (lf 24741897609229) (lf 1004418175557320724) (lf 24741897609229) (lf 24741897609229)) (node (lf 12839492374438441811996) (lf 891802892347424804) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 3457297) (lf 16643981336))) (node (node (node (lf 9887580933094851559428) (lf 11677859886) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 7010591510958326464662) (lf 1099005867393450088) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2056427) (lf 108857825738820) (lf 2056427) (lf 2056427)) (lf 3440993)) (node (node (lf 31337759285257) (lf 864785692898099244) (lf 31337759285257) (lf 31337759285257)) (node (lf 1581121) (lf 891813885987192844) (lf 1581121) (lf 1581121)) (lf 16712130803) (lf 1135014318951071772)) (node (node (lf 6509830169) (lf 1135026961187078234) (lf 6509830169) (lf 6509830169)) (node (lf 46734814781461) (lf 118757188517908) (lf 46734814781461) (lf 46734814781461)) (lf 1056879) (lf 136352529055840)) (node (node (lf 8781505959233624260750) (lf 1099000915631702052) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 942181) (lf 1098969576328691750) (lf 942181) (lf 942181)) (lf 3473695) (lf 105559559241752))))))
set_option maxRecDepth 524288 in
private def p19717 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x33860c18ce899a316d466841cb88f2072a660c4c719c10c961888324856b0664660419385e20ad206dc19301b5173e18985ce83ff0bf40ff41ad832606b20d4c193035107460cb81d083ab065c0ea41d3832e074a1dec3eb077913d60cc84f485030bec140428585f60a12143c2fb050d0db618d836c85830be416042bf85f20afa0e1c195038506fe0ca81be838b06540e241d7832e075a10dc1990435087e0cc821e86eb0c6c1ba436f86360dba0dec19503790e9e1f683a6874b0fb41d243a387da0e8a13fc2fb04fd0a0e17d828284470664111421d83320872110c199044107660cb81d886670c64199437386360dca1cfc3ed073d0e861f683a087830fac1e043bf87d60efa1e1c3eb0785350618c8d409a170c6c6854cbf87da32fa667c199199d330e17d8cc29a97040c6a4c67f0bdb1acc2f64d47956a0c8a6a2c43b08e2106c27646698d0a19a2314c6b30c512d160e682be967b136419186ab8c8a1aaa0facb3d168901d60fa807503a9350e02780570685350602b845f0665023e0cc85590aa6088a046c08f011a007a191c311064534fe0088415035534f620e8017038134de1f185b507e92fee2da83d3017e34b466d8d36967f2cfc1c0837d16ed2cfe5c0838919090dc618d8370967b2cf459f838917f52cf61c0837d167934ee17083d31a6534e60c984550ca2002c0e14d3782ee0b2c088813c8cdb0e0464346658b5a0f9c69883590cda19bc36286bf0cf619941fa8153072934d62d683d31a5a05e4343813d0bf318f42fc4d33830a347a698c1150aa20d641dc4b318ab20b02597cb3117aa2cbc1bd8bd887f30f8c1fc4bf996822fe40998ae49a5f19fc358c6b30d6134b61f1817907a60fd2695cd2b0fa60a4c3e84d2b853a0a5444c4d298dc60a743864d2788aa11c2692c04f006e019268cc44103d606aa653cb8f192a0dfc65340c9862200cc0648ab506450dc62638370980334643ef4bff87da142c19783a4968b2d14600837f17fd348e4f38a7306fe2952690cb7318de0dfc6344371816e0dc268fc3e30b6a0fd4669830685870be41614d1d8072346e02780649a3322f414888a49a2f02b41b94d158022005c0324d13806e0354688c01500c9343e1f683aa9a1b013c0e14d0b87d60fb41b64d0988ba11642d0420f8322083a683c31b015a0dc2682c55905852cc66828b3106ee2cd2682c38506fe2f92187c5b9061d340e18d83709973112c021846700c21a4c2e9c6790ba5186e65c861a9a03020c0f842c585f20b1267fc2f90ab20b1267ec11b029524662d184cf0ae5242e217846687ef0fdc3ed49098942127c214431f86220c7a3fcc33306851fde58280ff15951fbe21783228fdb1fe43f687ef12120a7448547ef85220a5448c47ed8ff21fdc3f682930fdd034e01d80d299f7164c2c4854699f30be425c84bd0581072e0c780730395191633c864499ef110c27645e78cf2179a55ac6470bd318c42f447fb95762b041be8ab48f9b117c3fd45998b3216542c981b9050e05ac0ff43f784021f343c487dd07c616c40c18cf307ee33dc08d81270f7e0f243ec4cf787c61e240c187dd0b620bdc10087cd19e60fdc67b81e7058933de2ac85630fc233d61e387d899e716c4678c4990d0233be34f869d094d33b624c84a699d716a41824ce987c616c41fb4ce78aaa16dc2d04ce586320fb41994ce380e6072230ec6b70c39338605b837484e70bcc13945c98b921902668c2ef19a1337e014832099bb1b1430d4cdb8cfa17d635f85f499b332e432945558aaa154c21441c1832a07023fdc1950ff5335e17b830e99ab10ec299847099a718e4341c6850d0533460c28308856b154408a82b4999f131c05b821e829f12dc214850109e105360a6815b029d333611b8389198b026c06546b98862068a2e7c44f00920cb22e4c6b90b9d15265e28cc518b115162a4858b0a890c76582842b087e3164623831d0c8a17243058441178a33340d081e3188133362208bc5006a311a665cb5f199309146204cc78c8a172430581a0998b091c6204cc38a1e03c4141464d8c9a1adc31f431d86220c741c18c54864b10cc0198389064933062628563044132fe28780f1074532f60bc815907ea17ec362867a8bcb032c30486990bc932ee28f852b0b411ad62f886850d6932d631386c50d5d036e21e81a881af036c00780d6815310a425184b90b41029e05480a702dd184e0cc8259196917362e686128c9719e43254cb98d8a1a6a324c6b70c9917062e086488cbf02ac06c46158d6e18522e2c5c50cbd1a4623385c38b861a42499c0ad01a9200600c80d48c4317143104651887a06aa0d3c193034d187e2e486508357064c0d5460f8d6e183a30bc61f0d5a185a0d7c193035d177e34080ef8d3e177a075c0eb01de007a074c0ed01d2007a3fdc05703850c1e177830689eb0944055821e89df13d420984ee8ff31fec400829b051e1fe2400c7fb12660a3440047fb85320a2c14b87fa859f0b3c49d4cb7988e0ddc6284cb5815612f410f4cb382ba058c0a54cb182be05940a54c5d98ba091c5e34c5387060ddc62941a18316068258accb3196a32c257bcaf715a608d458a4cb5996a2f4c1148c2a996732cc11e822704722f0265ac22b04822ec2658ccb1196732cc1188247175d32ce5e4822d184532c65e18c1f046a3112657c1850609) (ReplayFast.packedGroup 6 0xc8a716c3af069938ae22584649c5312ec6814e059c0a068a713c5c90645389601483230b92017a711c0290c8e19042ea85c300c20a5448541af888609840d74e21813a04dc0654e1f8156088a676c0e11b861ad635a81028c3733b430d86b69bc7378c4414e1d815a002c06c4e15806a38540d14e1b8086018270cc5191129385e21084ec9c2b181c2e18dea9c2736140d14e0d9c1a068a708c0431c1f03fc0304e0d8c16191434f4e0b8cd21a32704c4790695359e6b3862a9adb10c46b686789c0f0fa404581588b8f171c3054e058c16380e32283209c0301ac6ffc60b0bb602026fecd85034937ee0398479069937e616582e5128537de31585f1020537d625d84ea9be702dc26382229be3110c0d549138596244a41ac069010120ce41a8833059a20f26f7c44b1bdb010c1964deb8896242a6f4c1eb0351379e17e82f7040d379625d8ce89bc71f3c14888869bc30bec17b82a69bbf00e422181ac9bbb0bc42a686888983131426045758a9a15d26edc041005201842e4831e9bb303842d68dd782fe375608185ed0cfe0fe22bfc1270afd2d162d38b448bc317841844d878306361a6e9c18307f1374607084f9072918b6314862c9b9f082c265826a9b9b0f5446a4dcb892e129a05ac295016909d614a80df09f609d2565c13702722b2a6e4c0f1074d1f261e387c89b8f152c6004dc389f2146a05ac0df1b8502c605a80b102dd371601b80d49b8716b46aac17f1aa937060be82df0b520a5c1824dbf82360b126dec3d11a6536660738d989b7709546b74d959b2a0c82698c1851a6136e608d8d049b6f12f427846338c660c226dac16500ea0b126d9c6890d3536c60e682c49b5f16c40c18d828bff17fc04a45df8306177c04b47ef87c603843f783f89b4b3694090821a9b5b01040da4da5999e369410e4dab8a9615d26d4c5f10c55369e2c985090a1e341c1e04da5898a0f020c9c20d0325368e1e8817f16893686055821a9b3f03c41d24b459a6e15ce5a28572920b021404189049b3b05ec6c14c018b4e30026cdc31b077d366627e82728caf134c0618b8e8bc705d403e85e28bf317f432b413f8bf204fa6cbc5dd0c8d365623385618b8619020e7c561039e0b12392c0370e4a01926c9cb451a6d35d60bc80bf1aea34b26c8c411084213c26c7c443035136360d381a9001a10440ea4d8b817e04ea337c66f0cf936262fb86389b0f021404a4d859aa60c8a6c1c497010a178a6c0c03b0359198e331867b07f135fe08b8119003d35f608e814a9af712ec68345ff81de17fa6bcc1b105091a6e34d84a69aef046c67f4d759a9204226b9c5070b41130626085a09ae3061c67e4d6f807606ba6b6c4671ad7170c3034d698c72359e34183f89acb15841624d63810612642f14d4f85ca353a6b0c1b7050a357e2cd81fe9abb169c69b46c185ca1b0215bc1110a9a0ada6adc48103a535662d483070aea18d635486349aaf1a2c333839699c7338c2534d5587f235240834d538c1a191a2efc5df07f1347e074828482af0f540ab46c182ee0f5468f457f8ac60f020abc17900fa33842bf868102ae03bc04a45f98bf21b026a8c04f0381353e2d483069a9b11040d44d29823a0f0a2bfc1791a5112ae09385630785129605f813c83df12ac2bf84a4838f071c0f745e18bc218e2698c5b5060d34ae01c81ac9a53338466d813e9a03338c2544ceb8d3a12a2671ccaf07f1337e2f88638999b044c2a58359077132f669b8caf8d061a82600cd370aea2d16354867c8fdf172c33d4725809601340b746cd887211c2351c1590d19178e04a84a70bc61a8a365c01300c91b261ea8d368d8f02dc26382208d8b0f8c65e466589f219921fac5ad07e91b0e17c8b448d7f0f9469846bd80521fba35ccd290e491ade17a8d008d6734ac60046ad85de33aa34fc31119bd1a1623c8ce28cf3062c35c4655806633320cec18b03390c26177830883df0bd40f741c9831e0722196c313065909d61798274836b06340da41b3831a06ca0f8c2f503e10d2e18a834a8347062c0d1419f8316067a0d2c18b034908460c882108c7b0bbc657430585de0c12181c2ef06050c06177830086430c441904367862e0d9a195c31306550d9618b836486a70fa41a945fd8c7a17f231dc63d0c7518be31e862e8be718f42f945e38c7a178a0acc68502b117de34285f68c631a1432a45e18d0a17822f8c6850be1002631880088c1b18c430645dd8c6217722eac6310ba9171e33c85c68bb719e42ed469d8d3e1a72330c6b30cc1189635986248ccf1acc33346a98d7e1af2337c6bf0cdd1a2636286888b971b142e546638d8a198a329c6c50ca5189e36286268d331a6435446778d3219da33ac6ad0ce9176635685d88c071adc30145bf8d6e16fa32cc6b70cb1161e36485868d2f1b342c3468d8d96161a345c6c70b0d1a26361858688f71a5c23d440d8d161032301c68908191806346840c82b318040ac45ff8bfe05622fec60302b117ee2fe81588b9717ec0ac40098b9600222e3c5c7001116fe2df8008856f0bc415b43b987ca0ee21c9c3e707250e561f38394872f0f9c1cb435587d20d521a4c31506910d3618a834c86d30c5c1b44d3787c60fd21f8c3e307e10fce1f183f280eb065c03a4d17830a34da598c2f916610c3e17b830e9a1b06546864d0585f23412674c31b1a2d)) (q (ReplayFast.packedGroup 6 0x18c60ed81af13ee078c52144738902124a1d8c43f062e01ac7398631149a10bc01783230c7e191c32186490bba19dc1a68473076202041ee81db0ace124a318c16102d20fac318814b147a04e442b463187d60c5c0b08169085e00bc191863f0c9238b41d8814b10ad0ec618b847507d625a4098896b06bf16c467143179ce6298c5338a4b085e00bc1bb83230c7e196421f83171c76289425e825909e619cc09c8a40862f299c7398a6306ee00bc21783230c7e0c5c1f683b10dc225944ae876d06be0d840438a65066a295c22583290c0616fc23dc49b00d20d4c318847a8dc3299c0b08169078e0f24339814b10b919ce0b08169092206bc0a58a4113ea078c416467187d60f4c1eb8903092225fa31ace7302c205a41f589e313ba051c4ef83af0c6a215c1bb89d88c6b18d44f1462f875e0fac3178901105e0f4c481462f875e18bc31ac13913ad18be1f5885710be0f4424888608ba310c401681a489670ebc71d43b983d206ba096c02d0862331a073c4371c8102262e8805e808b294c0228e7314e202241bb8a7a811304b40738088825b10ac21b89fd008a04b415bc25d1bd104b60b6858f02c2167451d812d0506335c31a8227916a0a4444d412d808a05840b4825714f62724523814b0272089c41b4089808a39cc53883ed0646191c3068a77075614d451d80890132027405289e5145a096406c803b13fa272c0d1408994ee0c8c31f88cf066a297c02283ed1ce629c418b83eb0112256c3b48963010e0ca42df812d00e229a2096c3eb07da258c31a817f132e1fbc2d8896a81f31a1c1f9408994ee0cd452f80451ce629c446080890c6a233c0bf804507da0eac29a8a3b1ce629c44cb83e114d20ebc1a883f3067e19ec4d780f90b9502261d98a7a808b294c53f8089008a039e01789c8808b01140738e7114f501160738a7f08660c8c32186990c7e18743238635132e0fb41f083eb14e20c6c6608a2d0dc212c42f48433062208dc32a809b09b613640b981130966084410783cf07720b6406f86710ce618a431785fd04ea011415b40e794fe10cc19186430d32191c2f4863f0c3a0c4431a899707da0fac3f98a71063633045168191096229ec71e89e5046e195404d84d902e604b410780e707aa136a073c3ed07c20fac4be896101ce374404385fb8cce17ea3f9ca7f08660c8c32186990c7e1964257836506d202743f98cf5101e13542898e6a99eb163c2ce82890a8239aa407c63507d625a4406c0e102fe169c405cd4b1a6d1fce53f8433064618fc32c84af06d2027405180050c6a0d9407086430d32191c2ee89970b1e0f842ce83eb12d2256c53b817f1a1e144c2a084d505120f5408185eb0b962724042807e80a30144672408987120df404489e48dc338f44f2439187d621744b783c912e90e3e1c8838f06a20d3c35140899c7a29c2043c087011216fa31ac6e114f60fac67a8a7b07d6367440545718c6a15c2370ca7b07d61b844068d81101d1f161f683eb1cc91b860b0816902961b8472d80d68dc3396c3f98a4714f60fb40b0816907d627940a48137045e1f143708a2d198229c4738c3af14d1396e2cb858f1cb615f2735cd0f14ed1f263e48e6b10160f544064e6b87920f3c4074e5b87da139c1d58a769b3b0f2c4034d81878a20223f9ca7b07d61fd43f983c50fe1272e11c8a46844f089411d8227047227945168e3113f906be01d81ae8bb305e44dc8d368ba317642e849c78b6233844dcccaf0951098613089c48d2b191c2ea8d9d1c3509864e4842f137a098434a89b3006639d419186410b86396c28980331cea0c8c32385e91372272c124888a937310fc27884bb097a271c4e189b9026e027411780ca8d2b09844e48695087e39ac01a8d81136939ae21783ed0756144c72d8e030d251a5671e89c3139210bc1f689cb0d2a0df41918e6b0c8138f61f683eb1cdd38c605580d28d2b098401a89b508823602130c9c9137a10bc2c7859d0d2a00d401989b5136638f413085411a1d1a564e4842f1ce21a5419186410b86396c2898d0e8d2b08944e4842f0b1e167473a89b31a1e144c2a08e5b04c21a5471889b49ceb0e241bf89cb138639ce25d8d0a9ce308944de842f07da38f44da81a30c0e39ae2e18e6b1cb539be056836e9cdb0fb459e8e6b8a260eaa734c535075538f6112825b04ba093c4d989cb137200cc1c484b101360c8c31f86470c8618742f48e3c9ccf11046f44e6586363302731c4411a55398601c8d189cbf092c0d14d9d8c82170c32385d50c7e17042258e49008611946ce805e938327046a089b69cbb11046b74e5b885e0fb46f589c11a8226dc22684668aef169c2bb4e59878e215a72bc563024e0b12259c4b30a9a084272ac3e307a213341fa8d2f0a351f263e287c90f8d394e2b084649ca301240d94e2d80d638b22f2c1e30bc9393e1b38003065939362ab83bc9c97106c0e145e5848a04cc2f281a480cf0c5c05180670b7d392622580430655391e13b81c29c8b11346d64e438896119a6e4c50f1b91390601a81a4951300b40138a889b6f09646db4e3f806a10dc1914e3d8d32084432a82d909b538ee05284b506d1381e703868c9c2710fc279406d886e00d47094045831a01b402280089c73108427545cd8b9a191a71bc2d9127538d607f80c89c670bf417b82029c6318340d14e2f86fe) (ReplayFast.packedGroup 6 0x11e04f8383085a00bc19186430d3218fc2e08315130e0fb41f083eb075e0ed44ef831b1982273c0c884b10112145428b860308ea0d14346866901460e4c1ca80470655028e1f6895f0792215204fc3ed089a112c4e68d4113b50226258800789aa15b44eb400386c604b402283b11c7a001c188842f005e000c0448a6314d60ddc25783230c7e024c301818b031e06444fa8a1706ba2892049c3ed089a112c5048d4114ad02260178045085e0c4471e83ed07c201ac051899314e6027c1c186bd011218fc32386410b82183c32485d50bba170c1a6834b00fe0ed40498a591a82282c22680411c8a06cc6ed846708ca13ec24c80df0a2e0eda049c44b00860d3c04940a3805e0ddc716864d0645027e71e80a280070d8c09683b1000e011471e84010006298c539847508ee027c051c33f1351027e017842f07060c8c32085c30c8e175431f85c11c7a264c1f0833514b2010c049c32d08ce018428a85171c163742044c42f007a0d4a001c40906c604b41d88007005e011421783e106ee0c8c31f86470b8219642ee8089132229ac1fe89a701a60da40028003013e028c1b0849b00fe024c1a9c0911c49024e2fc835280ff00bc098809300fd0d86724844681a72644017842f06ee0c8c32085c30c7e183c2e0840107da0f842a783b301a6392452b8d411412010472281b31bb6119c712846509f6126406f85170122024c35140d38a9e00bc2178377064618fc32c85c10c8e102c188836506c20f64069436586ca111e19a8a5681a70fb41b080d30012295c0208d4114110ff619f83b087b3021c23d438f8be61a5a1b2c4090802393a069c361065216fa044c363025a0ec4003802f008a10bc1bb83230c7e1964204840100d611e41d784b306ca0da400180d3143628bc1ae89ff01120cfc4d840898c82170c323860d0baa00bc217890b0cf2119404480610b560a6c67640d3881204b41b183b1000e0ddc0178045085e0c8c31f8659075e0da4051836501ca000c324806b069219042e1840101a60cfc485842f0646190c33b86470c1a175428b8519071e0f642678678871f0f841f58dd90f1e02140c183f900c219ec4c285ca84b702142ef40d387620cfc09683630762001c1bb802f008a10bc191863f0cb219042e1840108ce011428b85190a2a10241d78369013212cc0698989071e2672069c16102d2096c0a580d284b7095412d8a1c800f38f40228a4b14aa293421684af06f20ff428c8a33067e15ac0038479088e284c4f8844103d2096c6b74007875e0c54716864f0c3e1714300800706d115ae1f6844d089615a65028d411491111e1f0898d08ea011428a851708ee161c34e8401005a0de4257842d13460e3c32d85c3094e11921c7c47507c211dc34686690d060ebc03583eb06ca0da400180e501460e5c04483f9071e2582044c1310126022403f43fd94aa38f45268379095e0114216898d07c218c44f8818b088e10041fe86910d4d111e1bc83af095e10b418a8e2d0c9e187c34c85c50c0213541b28369088e112422585690ad603946ab4631885a18d45108379075e12bc18a898d07c218c41b28369000e039432f8e2d0c9e187c34c860109aa111c224844b0ad215ac6ab465f88f20d74509463586f212bc25986318cb21a941fec4d50ada28f21d8c3b1149d0ede1db83b50d450ec62ce812d0b1e14fc1b18045085e00bc31883230c7e191c320860f0baa18342e18a7907fa146428b8a390c6a113432f89ab008239140d989ab005e0114217846500c2389406f817b020612641d8465f806e1b844fc8679044a08d432f8a288dc3096c731463587da28346a086348ce30fb45068d4114b518d669283428c630e0c53c45d187da28446a08a6087fb29e42cb858f07d60e0c4b68973078e15f44bd43b9815608821b1c12d06c50ec667785ee86c70d8c0178a5086c729f40228a5106c638f453784af06b610b4533806b062a0fac1be83230c7e191c32c85dd0c1a180c23c83b1143238ec515835d13f60ee41fe890087730fac0ed8491010217444b782eb14890ec671e8a6f062a0fb4370834512b10d8e0c5818f032227ec50c8a2b06bb11040f48dba86b70fb4226844b062f283c6a08a5c825b01147398635062e0c5403583b114de2944217802f0c6204b4190863f0c8e19243068363069a0d6c1ae86030b7e112c3388a5c86c711e450c83b913f60ff40d0412d808a18d418b83b114a200bc2178e7314de01ac0b0816907d60c8c31f86490cb20d8c1a68e3b08f228ac50c8259077224844fd814b148a04b4173885686c718c421f8045085e39cc537831507da1b843b389590eca0d143b480a506c628ac30184bd04b21114279848508511da632c8e7314de163c2ce85bf06ce19c425a8a5d1456010c02486131b6e26b4507833f04ee151a370c3610b7e19c452e80430ce729d419f89ac8ce30fb46a08a0f067201044d646318316063c4fd83b914310ff60f18a4487630c5c03583b10dc218c41bb8a4f0ce60cfc33889a300460ddc339806b07fa0202339c1db035e19cc4f843fd86ee175c2ed86490c1638b41fe847914260ee44f881a10ce7078c51e46319ce62934318842f005e19c433946e180d639cc1d783cd149a18c4217802f0ce702042ee864706410ec618b806b1ce60ec41d78a4d085e00bc19186470bba18c404081391485))) (q (q (ReplayFast.packedGroup 6 0x342c5108099002a106c2568a4b0176268c686826f0382083c310840d03e611e4509409f80de00c421880b907da0fac1c48d2314220c6c660836f1a1628bc04c8015083612b4119809f041e09bc0e140bb8862062c1898043034618142e085bf0c060d1c724409f9c06188a037c46300de027c05d89f1071227fa05dc0b907da0fac05d80fd0712348c5088a7906de032468540fd87da0fac5028a4d06de342c52780c9801e005420d8413076206b205dc16d07da16741f580bb140a293418d8cc106de342c14180151c9502ee1c4835d14f1027e0378e73149a0e145374047946e011c4d4406f86fe01461bd8a50808f343c07f8513197100fe2318261007e0cb4023403f808e19c4188803f06ca1af432085c31a1e00f4289890a808f0fb42b4403f867228fc19c804713e600fc1a4404786723474503403f867200fc023841b08c610c400180510062179473980fd06fe2922028c3ed07d6026404e837501f900fe023841d0ba2014419c803e80a30fb41f584af096203f4660806e807f118c1b08e6113e61744216858f0b3a118c05c8031049600fc1a985410a3222540d182690c121f1434c80bb01f900fe503804f0ba239844f9803f0c3a092c1ed81bd085a00f40f98a151492062c188860308f2295a01fc42d0c0a00fc0188e5e808f118c028809f00de1f1402380fd06a603244f98261076a17441218519149212bc217803306fe2cf2064c09f00de011c1a9805107de118c1b08051013e01bc21887c501fa00c40d1860b0c8a38bc52440bb8702136204fc051140e013c0b6859d0416027c14181c2813f01445038d0d1aa200fc04f89f3018a174411b80c50ba210b405d40c584ba377a05dca0709620f6c3118645149200cc1c48322813f00fc0188233086207b4503834903e628540ef8069034a181430a861d039210241ed40939ad6068a01fc46306c100f6222844d089600f41b28051007e0e3a023c05106c500fe226844b007a0d9404f8225088a281c04980471a56377c20985d1048608dc1a9803f00dd024e119823f00de0cec1a9406382661efa01fca0704ee087c00a8e46807b118c130844b089a018c2e8856b0052027c1c9844907f6100c1f08389046e0c8c31f86470cb217a42ea806f0f8a03f401e809d06ce03141b48113007d00f6226844b00c6174404f823700de1f1407e856b00520fec1c483230c7e196420180bb06d203ec225844d0ad6018c2e8809f071202ec01e839301ea0f84224840300520fec191863f0cb208dc03787c501fa0d9c1cb866b0bfa0ecc1ad406f87da032201ec02907f60c8c31f8405080e00f42df806f0125018e225844d0ce20d141ec403f80c601840ba803f007a17ec1cb43d9871e112c226835301fe112c22683d90ba219c42b5802907260fec202840707d639cc68780fd0a260dfc04e8323100e200c402863f0c8e190404385e90baa170c062806108d6044c1e4803f0b621b121f7c239147d0f6604f8463048609821d8c1c305420eaa04fc56b089611341c7809f065b0e241bf832d0ba1027e04f844b089a19c41d885d10a6a0f621edc26f04ee288c04d820e87b3343c33843b1871e00cc225844d0ce20fec2018e6c87270fb44c78d4113150e3e231826086c7281c19dc04f1c8d0cb673980fc813f112c226809f0ce103265118d411401027e226844b06a60fec1c787c5013e0d9406480fd0ad602741bf8e3481fb0fb45058d4114b1032623183630659027e1c787c5089a112c1a983fb08060cec52c8363013e0ec41c980c90ba2146459e856a81930e3c3e2844b067629641b1809f07260ec4226835307f615ac6c287c508960cec52c8393076202744c7844907f6100c202840707c20c8c064863f0c8e03f407b86590bd20da41b380cb072e044c33585fd010e247412b81a3008d0ed622182571a550ec6226844b08c609840158348871f1134225835306c6027c1c78a0702da167414184451a1a1134225835306c6027c1b280ff071e163c2ce84631a1e15043eb844b1ce629641c9c37f0ad50e3e22683fb088a0fb41f58d4119ca0cec500899f002a026c07f856b01920dfc1b78a0a86cb0fb44d28d41133d0d8e226844b08c602e41b0c00306910d762c783ed0b3a15041d5435387da28d46a08a0286930fb44e0404787da011a1a2c5351a1d0cb600189b2865700d41904305852e040c66f830484c3000c13089be8653078418ac139010106461e783d512d104c62b0890a825b0c8c6cb808081c700dc68880d881a7113402081b2814710c40d040a18902075a044c03b1a31011e226844b13d235044f94007830a16d41848cd31a2d000e02283ed02c205a41f0812d0006278c4ee8987028e279c18a806b085a27640178383064618fc32386410c1e19242ea85dd0b86278404f8047069a102c23a8477000e276c6a0833b139a266c020807f0b7e242c03081b501c6145428c8517071e040a003c9e713c627641c1842d005e0c8c31f864900d605840b48147008e0d3423b8475081610241a4809f0b820c541a88089000e0cb4021833f1335001e1c1842d005e0c8c31f8329000e16fa044c9e713c627641c1816102d2051c1f588570c5e01f43da400781ca0e0c216802f0646190c33b8699130e0fb41f083eb13be0c6c66089cf0142022427c800681130e5433586670bfa1a2c09883ef07b5) (ReplayFast.packedGroup 6 0x5fc3e140eb8cb203aa407c2c705ba0b7c42447ff8ffe05cc427480b8ff2115c1a14803897a33da3f9c2131a0a1fbe0b182828f1f03c432b82868dc30a5437046b581be24c2331c0bf07ae169c33143ef8a9a0b5c1f745eb8d6a17aa2c0c4cf0b5a16023b6c3c902261b123b4c0e109f21d9614d84d08dc3168c37046f3817a030441f46e182e602fc35ec4cd0c5d1abe05f888a8c5719340aa80bf1a6917c6139862b0c4e1a0c2f886af0782040c1c3851a8d0b169c342463187a218c235ac1130b9517de20d8421094504f605f817d05ca0f5c35686370c7217b42fb813c8c5f037c27d862e8d4f0a5c44a46a585060a0407681c08247048c0ea46a38b4e02f41ea86628d3f0cd41d3469181be193232fc5a302f2197a342c17f01820f44405440782fe101a33cc47d092519d608d867184260b0a335c19503320a0232fc2eb0cbd198e0b98d370cfe19f42f685f5027b04f4081465f87aa133c2c0c5811a6d114622884708cbb085c161465b8b46133428d44d181821344317447b81be05fc146847a8cb30c6c18c839e8caf066418d84c70851193e1248bec8c9b05fc05f8d4b1a5903ae07583a48c97134426788d48b0319fc33e86b10d52146c2c089188c8b030440f463d82fe037c1f94635899e133444545759b2615d2318c2df071d042605f81088c5f1ad428d46238b5a0fe21f9cd4b07e5188607882868c3f05cc2d183d50aef364c2bb461d8c3e187441d461f817a02fc492461d8182216a30dc2a30a8118560bf817b0f49126e2d688ea82a3126c0a8460d8b4e0f4469b4603842609aa300c3d505ca0e3a2e4c17f0b9117ee1098d048bf3037c13945f387860ef40908d0288cb0b6c23245cf8b5a05fc2e745e58b620fe22efc0df020517462d883f08b9f359c13a45cd889635b228ec4fb052a14722e4c5b11a0117162da8d54823f049c08f837282a703c41424141806a05020a8c44f1ca1050e0bb82e50d590506663832a827f044c09f8daa821305040a88142820b04240a98104827b055409e459d80aa070a2c3c7dd11760a44451456b80ae07022b4c041089115864a7846512e1153e27d84068a2f05fc27d80df0b5a0fe433f85ed0c521ac41398103046e146a28ac5a3099e146a027c04f009a0a1a26ac5ad02fe0fe2259c29710d112b614d88648937184432585ce88cb0614232447b817a375223ac0ab043d0e3e68b8cd3071d11962da8d69071d1126014805f088f172434f44439a5e0fe2213c0e11aa91036729832088170da42e680d28813032c002808086cf004c0ea43298a0e0d9a107c377041d021e1e2808680d301a419444078b463952202c3c71b8d0ff624c861a87eb10bc70a43ef8b4e368a1eec3d70cad0d1e2288346833710dc0cd43db805e0c8a0abc2ed02ad0f661e68ccc87830f8c1fa432b886e0caa1dac02701450ece01a8a88876305dc6a7439786221af21c9c18f0d090e3e2da863c86d700e43284369885e1a7a1b3c427084a03ac00f833107490d961e28d1686c700dc06c43618a1e367a1aec45108a616821adc4bd04a613c2139c4fb04e50d560e68e5686a704741e043498ab60d220a3c16302ba051a1a4c11d06d60f021a3c47d087210a219dc33b16a608b4599433b848a08bc5dd432d889a06ca189c25102910ade260822084df05f40814269832a0c6422f8554841f0ebc25983dd0cea19720e4c3d3170d06b6042849706a9069625e84ea833700d46fe40c98b6e14fa05dc18719ad027e24b89c6810f1afc33783f280a305e409e40478b5a370a01fc5ad02fe198c6e8403188c6098402380bb07da0fac01884bb06ea003c68d4031813e00c42178033064619042e1803f007a119201fc05114da02ec04f8031007e10bc01983230c7e0c4c53a809d00b602e40b08169138a051c09a86f310a621643ca80870b62177a05dc051007e0c9c2318342813f0144527406f897a13b2028c46304c200c40288261137e02e40b08169147a0514099881e80a3032404f842f08c601bc0cd8261088600c4019809d035a0c8c32385e901760ed401c8051035502ee4d080bb133101be064809f085e118c0378003067e26d44de81a5006a08e4706406f885e00c4019809d0646191c2f4860d00de27bc4da80bb847602ea0d6c029007e10bc0188e271c210696217846313322674001802b00de00c46c240c9868a032207ec44304ba06a2028c09d006607ac4da89ef00a202ea064c09f085e165c0b484631376000c0158031013a0c8c32385e9019227b42218a310266032c112822f035a06a450e800f097a08840f282c48193118c4dd8003005610bc018809f013a179451840bb8266032a04fc42f1ce6118c4e18003005600c419186470c1a027c51b8463000610bc73980bb13ee290c12281e31c8102ee22182b6813f118c001802b007e10bc01883230c8e18342ea85e9005638444d4806f13ee377c1da82251486289c0998cc480df08fc0d1405180a227ac1228a1e80a308cc11789ee808f118c0238003136d011e018803f140a118c023842f064619042e18a0d1a1e144c6f5404780660982018c09f1ce601bc01f80bb0062014452640319ce600c421883ed06fe29b473480468177027c73980bb06fe0cfc53640bb867e293a04fc06f006210c40c5803f062600f41f683eb013e281452a824b0702293418d8cc106de)) (q (ReplayFast.packedGroup 6 0x25c62698970944b10fc25d84f29447090411c8c7492f3123c244842892e30f442bb494f90b6253c4b8860112f1288647288d10fba07244134a1f84be0aba50ec93f0fb9280e5018b329437104470b4a1997ae2f8c1bf8b32942f166c2c68546942b137c2728428942700d4663832294232fac28c8bec895f16ec257493f91d60a6c449462d85d624fa1d1c50307451036217844d0819188e58c89a715b118860c186228003351c000420d8a1e1882098c13106d1064e169820d032618b46cc41818302350204cc099071a0dd2507c4bf06e5283611a824704962d32505ca0b046609146154a0b96e608b45ab464b844a192a504cc7907123192481c90319852106208842109e520ce419880f10a2210218ac06b06290fb61f68d72940f13041114a0585e6037c2fe4a0397d20e1c5f649fb82c60b0a32ec55d0cb9278e4af86cc9373103c20d84f286cf06fc0de841906cd26562dd80ba83df07bc67047918b7627ea339c491040917fe265857c89b30a7c0a944af854614142a34449893216c44dc89c4883f16c467889c4882f02dc6e443e184a20aba1c0c3591ba10cae0be8380862f02dc6f2826485f310bc1954261883a1054238418d883e105c2384181997e1f3207dc3610ad6054a07ac505050502760158133010101c617c82fb04a2086a022c17d03021e4201ec03b0ca100c60188a0504c229444f1837f140629f2018c67314ce0c5c5288a05008a10bc1308033064218fc307809d007a0c444ca83e1095e00c40c68ddb036616fc22480f501f6020c03580710bfd12be53e8a0504c212bc1248a44895f29f425786430d3228140228a51085e0fb426c8513075629d2502c33d14e9280e7398a6e93c70e241be8a0313c50c5e1f6804100860c5a501ce3d14dd1f1621c8492813b027404d87c4895f12c425787c594561f1453745778b4e15da500ca0116ae0df45a84a0187120dfc61949ff88620ed46b58e428d7f271466985b286cb0f141b2866f0d7d17ae2f5810289430bf425085a0926736dc6614125824a24ca4fec257058527ee15180ba93f3156c1e149f7897212ec1a949f5824e158c16149f3887613aa499c121003d157e01b89328a3b147465a85f88ab7156c2af84289003003440049ef802a03524f6c1ed040927ae011805e93d31134020863f1c46183c6d645d9892e0f4c2ec49e585f614142d049e18982087225fc4c3097e1682283c5070b42130c1d349dd86f22f524edc37d17c9275e25c84b70b4115be2a583cb0add0c1e0c082e3060d273e06780d1011915ce2b983f0818f16d406349cd8c721a0c6e949cb8a0213fc2144849890e21224e4c5bb054a02ea2f0c1810bc2025a1c0c0e109f216bc18486370bda199c358826f1ba20e0428d49c799be16ca4e0c46d138127162d88dd2938311bc2aa49bd853a3342064c4df019126ee28183a4936f03440a649b388b61682325c64b136526d61bb8383195126ce44a88d309a623ba49dcd5f050d243e1c28b8a91fb0b4c16f893a91f310fc71c8492859f0b3c47e88f3058e23e247ec2db0592243a167c8fd059e24524afc40f0832124a09fc17505da01f409f40cd88fe124a063c18512bd00c601880448003033400080c68b8f171c0ce45d98b6217624d8c2cd1031256640d88bf05b222a2416c9591059255e2d885a712ad21361e983c51099237e46f88e9079e2092411c3d3104526be1c4819a8ccb0f14332480384ae200a12ac2551c6117e614a85f882a7143c0a9456b88be15aa3fcc55f1a510ede1f283b68f8f1f1c3fc480b8f8e202a4d6c03903551e3e3c78cbe9357318c4d38bcc93532f4458981df18250c064a6884b0792252a083c10719be0c024c7c9991352263c0f08ad706fa2b7a4d4c1e303ba2bac1be8af2934f10dc01a8e04934b2b340f08b90933326640ee81e315d106ae22081aa934711640df49a181be040c6d48d98933f16c465e84a68fff001c3e987ff11751f0e6e483aa88a310f422843f382fe0fca170c2e10f85267647588bb053a1f724cdc0731c1126665d181e115a9265e0f181dd15c1264e5878bcd03be303a4c8c1dd1505263e5d68ba306fa2e924c6c38306ee2af2411c3c51045262e0f08a94865710cc5f940e781ce354c195498984da09dc135498788b207024c2c45903f607024bec44d1ad925ee25884da91ff139c06444c7966603fc5e240b7898e02da3e1c8ff109d05de0bb87c291ff24f416a88fe8c5f0a5431747ff8b6205fc67147c38f861ffa4b7c0b106dd25b65c1837d16f125ae1388b5492d3044c1e480508b6716cc1844141886e05024b0c5b3094d17462e881ef995e07ba4afcd6919a1256e05580d4839302fc0e4484782e6362a418c1850b6a0fe46698d3085c30b8442382c9106123ee273854085c30b8416588fa82472cc40918d048f8f0c641a141778f8605f40bb87c692b3256416682e5108d25664a382cb10c524c60e68dbe923310fc037444388ae128a023c5ad0886011a485c4cd07a22d12481c6c71b91240602481b4894b0f5c25246c98b461b2242bc4e304d5214616882d310a10cc619883a690ab2d6460f82331785214e0c283f890931234214483f8d5215ba1c5c0c109a60e2a05bc0b706e51fbe10987ef058511ee2d8847a9077033c0a2419f9ad6067a2bac3d50ae920b6427893d05b225523e1c18502f2) (q (ReplayFast.packedGroup 6 0xa4c00d84230df6124425342738dbe1d1c371817b052629043bc81150eae156452c85cb0dba1cd43b785af053a13443a0834f0df619d43a682730c650d3e1f2834e893b12741e283d30df1127637d83cd0ef1111e0148446869f02fc2f5429385261e0438985cb099a168c149871107d2109420a84eb022a0c6418d87570e6a1b742bf8779079615bc64d86bb0eee0d3c2b943f19a7a1c2c109861685e70f4400342938c4e0a4a177c70b13f61c1a149c1150e16172c389872707a20fc433f86b10d0616b438883e9063615fc17782f309f6196c1498149093a1a342a5871685df0c6c2bf874b05de172c2d687270e260f441f8867d0d5215ba177c5cb0e26133439341cb85de0bd40e5466586fa3262203c4fb080d15ce18d8c83193a0df464f43f18b5a0fc2253c1d51aed076618c831b0ea637243a241438b2615f208ac11502861ba208aca35022a19943b741158e26172c25385a30a9a109420a811509d60ac400e801b084613341e886890c4e052411181d91872306c1598572880f0a5420346898a9a061446f4665894e172c313854d05e21de43a683e50efa1b742d18a670d161ac432d82950dcd189e18c831b1b920eac52e44a7822a1c9a0a1c1150e4e189c3728627094e172c2d1854d02220bc40b98a3302861cbc3ad83e914dd050e51981730b9605243ad814307d218e451b81588c4f0b642e5812b084a105408a84eb003a004418d84cd01aa348208aca41022917fe2c985b38bfe146a2a8c17d0b65129e2e58319063619920e3c997134904563918a53022a1de43af84a719ba125c37e81490e66124404581c70e51129e24b869a822b294c17885cb06320c6c1f28551022a129c36e876f14ce1a3433486270e9a37243ba83591ba21b9a313c3e514a6299c2e586dd0d2e1b7c3a386e702f62812253ca53094e189a332c4f909f61d9a313c55107ca0bc42e586db0cca1b5c27d86270d1219ec5284627892e1b62253c1150aa20f9417885cb0306271433d84a709f2021c31344a7894e172a313c689092e1d6a253c9c50cf60f9431384a709f61a2424b875c894f2714340869d0d9e129a313c9c50d0e19ec0c183190636189c367868909ee0e9c06e85fd010a1cc2367c4970e61189e4e2867b030613ec344849709321cb40a482930d7d127624b849d0e6d172e2e586810d3a1e0c367862712c2052237ec18506bd189e39c85cb0f0633cc3bf45cb8efe1dc42e5877b078a294c1f845cb8b9628d437e45cb8efe29043c2831b0afe1d64529817905b215d2139c6df0e8e0f9439a86270b9629d41398115041636e43ab4a77930a1c3253ac6fb0e6a1b7c08987470b9529a66a483c0939b05cc0bd86d08eef0c6c3448ddd0a9629a23b0c0e104dd0c1e2d389cd060d1b7618c831b09f213ec36e4143853a050a3a3c0850ec11cc618c831b0e8e37243ae46d786320c6c36b472b8eee33cc18c831b0e5637243984a7182b60b12537c49d1c0d29ae4de870c907f20fc33e44b58ab215f2052c4b501491cd617782f502921cd2534c7790afe1d5a533c4970ec128de04286da8ee705a42d046b986361ae451b837b070a321235cc31b16ee2dfc5c08b87075e0ddc3b9461785121ae4108c5050501072e0a4872e814b029415982110c2e072a532c11b057d175e2eb8a498c9238b23b9c76b148228d4524877294c732141bd8b769217091c1228b8a901f242c4074a61984208d462c4a5f8b4e1db252ecd1507f127ee109828104fe164c4fd4a5b878e20323b1c43703411b3e24b8762888f111c03044a98b2616242a143f98e461c6c2d884a9138a0fe40bf86ce895316c418c834308c61a0434e84a9092e1c42480c3af1bf5113e2278900941b0c6c1bfcb3f19222e2c1bf8ca28cdf0bcc17a872a812b020c0c1809487b30f540bc85a707b219bc69b4a0b941a282a52cc3190636037c07086dd8e9a37243ba46d78dae372436e4a5782b6335a528c4d50d9d052636a870d02922942529ca530efe16c43c14a538b5616b43be426183060d7a0a4c149130a08040c38017083a0c6418d80bb0b76098452981c31b920c6468a83ab0685294e2c58a5319660a12529c425082a13ac69f801d14a6099467e822294a7109420a84eb1a7e007410f8b150e0d26160c3830e829308041868a53003a005c20e80110292070c14f89848293053400d8423084a052427a8db903ae007400880d904be15f42ca8cb103fd05260c38425003a006c2118011053e03640a3814902ca046c0eb8221127529463868a5114a7105421182010925294624886e90e221c04391807d1b5e1c6a4c8ca8713222a02527c49706bd292652483d707aa1dba524c6f507a21bea32cc3a90a061962523c68101de361a522cc6d18ee0ddc6334a418636393251fc15f03fd28ee652837f171928e66508c8d06fa32aa51bc31b194232341bf8b86946b04746cd43138b72061c1894a3386320c6c06f80e10ecd0c4e18980ba9463084c07a47678e9237243b34a2f848e2eea4c2c0d9029905b6151850505f60a0c140816d01da26142d0483b822e20ea489c4c306d9242e1728832901f20cc407891291bf0b34485422f845e091c505422f845e2cdc1188b28845f08bc1248bc09047208c46f4a2d89d21512515c297051a226223ec47d08fe1682514c29b110d284e21b8a12944f0cbc3c7c50f0f1d) (ReplayFast.packedGroup 6 0x213441782c910890e461bd837703221244298856f07d628f452589d9075e06bc4f889bf03c604e441741918ade15cc0c883908ae70fac08a8573078a0f2c431457387d6045443083d110bd14c62b9857f0aea38f42c283870a6116164f3838514a915fe1bc837714a915d65398383149915ce2b785970b1e06442be8390832315bc1f581911cb221620c8c3eb032114c64f3838313b1000e2988002860b05f4182456f82c205a40a545638f6a0f443de455b81c2375a023c17f0536011a2aac8e9099e239a0ecc3730976154c2be41c7838e2fd457181df1725035614f81d90fde0a0c2c480d48a97121424584a48a37003436544e989d2138420e431588f2175c18a4517999e15fa182c0e106090f3e237846d083904fe1e7813e824f049c2b1867087cf0f9c343863b1379140646b88d90f460984461423797a608dc5d8446b8b5a0752234c59b0b1a15020c5c18b0b8d0fee23583fb08d1115e22b89b28023004450a44ff802225e227ec011109113c600889f889ab00442ad412580220492268c0111afd129e00889c0894b00444e5449f8022273a24ec0111a3d0d1e00883468853004448444258022339a0a7c011029d108e00885548153004405440e9802203a200fc011003d10760088428882b03842e2410782fa041a1fcc02f15b50fd60b3877287b305e41ec42ff85fe203a0b6c5bb02d906160c286be87e300d43b143e78b6a214a1f2c55707850be621b82f8808b061402240c989fe03221eec5b512ad01c60558070811b0044177808c87b3169c2ba43cd82e612921c0c5ad0c550d9617586a286b3125c2e4434f82e61b2218dc2c710a10c6614d851683ab135414a81d50cfd0c4e09c8d62860f061c6be42ef8e321c3c369871f04c3125c13042b1810a1782149c5ab0bc509ce0b581fe84e315346ac426f98f22f3c11a8c28833306640cb8b3083eb127c0ff41d98b26162c52b82c283ab13ec06f85ed0c521ac408185f90a3602e46e741cd8a4214b42d041cb889a10c423341c58b36163429f41498a02118208ac3cd07ae0f4c4bf40f985b2246a045c08b05be0b7442e408b924e0b9441b4049919e207c45a860111a9004638d81150e361c4c37180f90e0e1c8c2d882ff02920124008808b1a5a193406f80e10e55022e04589c90dd106d60be89c704dd03e637187230e3605fc2d880f901be03843678ce281f305fc39185e50cfe17b407c4115822a1c320a3c1cd14c9045600880c681f3004408180c10e2500463718d150021012632c808a802300441fc401b8b6e23ea008c08b07520044144804900361c3438587150e261c6c5fd83650dd228d438b401b81160bfc2dd8149003503560ae8cd680930a2404580d502921c344ca804881ab0a4438440498022022c1d489cd0e161b5438a87130e361c2438186e907ce020c08883d3140a03e200ec5950af9004600882910e121b54045850500220a5c144801d0e0e28c410987f302c61c9c38d83070d861c0200ec011052e0bfc15883f10e0d004614481490e1a007400886d501061c0a00ec08b0b76006e66b815d1a7a005a008c28902921c3400d808b0b7602ec00886f50cde1d2406f871b063615fc3938a5f0e2d005e282828480230a24045870d0b76052418d857f0a26007400b841d00220c6406a8115044a335c24e815d0d72051c05f8b8316f22df41be8ca70a6228ec217844b146207145a1804908ce0fd43478b350c1e095c4b581b4828f007400880d500360c6c2bf870d0d72022c2dd8cd702e2052437f86eb0df21bec368860d075219fc33d86f70cce33741ac80e1072a161427e86b70dde06c44fd4115803a004406a828900360c6c2bf8425082a0c6427981151b92051c06081cb0dfe1be437b84d306b22e120e5c01d00220354212841509e60f7439341478e861bb439f873d07b21d0208ac4250512006c20a84f3003a004406a8149002e107418d821f038a07d408a828d04e21bb450080bf169d0456212801d0512006c20a84f30022035418d874f0dde1cec26982eb1a41006e045870d0b76052400d84230ab2335c0ad82c503ce0752045c5cb0dc6022c14e82ee8117022c3748713022a0a4c6dc820b0ab20c6c2bf86e304e605fc2e5814703b219d40e5874b0c720f1434183c083b3109400e841500220c6418d84f101b2087c3e18a0c8397045408d82931b7209cc37185cb062629aa0a3c17f0b5a13ec06f85f0822b022c371827302fe172c2d68293022a0c6418d87510de2072c5208755078a0f0433f85ed0d620d3c08180b90d720eac1c6814703b20e9c27d858b0bfd0d3e37182930b960a2414e8a768117172c13985ad0dc60a4c08a808b0ea234b4520867f0eaa199c0e5864d052a0e040ec41cb8dc6045406f80e103b1022e1498559063615fc2e582730b5a1b8c18c808b053a072c32680dd14ba0eac1d3858b069d072e2e586e3053a09cc3b583c9000d022e1498559063615fc2e582730b5a1b8c0a4870d0b720bbc1a781cb0ed628cc397876d01161d6a1a7c5cb04e616b4371829306320c6c696867f0d6219346ba80dd00b60fe41d583a709ee16ca177c1490dc604542e58289052a0a6c3848d3d05dd09ce3718293022a172c3b787570e6a296452087790dbe05ec3a382730e1a16e41f2834f05120a5414d8cd70e9a1d040ad85fa87cb09cc0a481150eae))))) (q (q (q (ReplayFast.packedGroup 6 0xea44dd4419883234340fa45e7887211b42f3422f97ba08c45d940d5845e03523a1cc2d190a32040528c148c3316c42d2897487270e4c58d813715910e4e09c813316f10b865698bb1165a2f2c1708bce8057317c5b38c6518162c341c981350056186235cc57b0af21ae23a0c9650dd2253234dc967078e258a1f0cb3316ee2e2c1f08b6c882b247c4918915082a1fc2336c8b5018e233a316c89511060a543e74417882e0eaa057c0af0c59178634684228b23167c2c88546870f19b42f083870d3511ee44d88cf11a211ec40f428b8fa20a2c3e9473f8b3e16442a0473d887e11f42bc849285c304d4170473b910e031c44843bb877602c2255c4ab0d8d1ce614688a4895b21cc25687ca8da706e427f43f58b720fd2279c6d709e61a9e2fb858e896733542dc857906b90a7625987ca85330a64369829d0d4d1b4e51488bc8393035c0e446a38b0a1a8a064c0c908521b4a39bc2fb0a0a11f239ac5b70ccd1cce2db857c8d730bec35c4731963e04cc5c3472f87d627ca375c19b005e1baa396c5930b1214fa1f5c41b07d51cae1bb8ca28e530b34456472781ce0e0c5f6472598c6039c5e646d38b6e1b4a391c84310ba0b34425471f8826124a05ac825016a20a238dcc8d01ce2fa2194c32917fe13fa36dc82711da23941ec88ae816b205c05a87be8d7b003c688449d9406039c38a404f9a4a013a1f0c24701cd013e28d803700ca12741f0804e8a63122c298431583c20c522aec5a30d79085e2ae82168c7316ac36d41e983d218e225ac5b90969088e26282228d7b0a5435e4719944e0d8238bccc30372195a122c245048e2d9238acc8d19220e1c5bb4713848e08c45de42839172224414b87da84ff0a0c0ca827e864716fc31f83228d370dec34d8c8a8383106400981c08d5b2544175884a893b19ac24e462d816605ba10bc2170581089e11387d685970b2c3164291852204f2165c95905ca0b2c458462d905626c440d413d91d21f6c46788b9027a2092119cb6d179a08cc61345a992ea2504166894c8ae316a42b886ac81f303e4486431b863618b234bc713156119b665386970cda1782389cc77179e27fc63540b1816216ca388c5a7107e34da1f6c3ed0add0f6616c83d88da7129436b85790add059e08e81668b5f156405043f58aae15ba0b3c16707ea046c36943038b5e0c0a2bacde70ae91c3e0ef8aa28e1b2b6c0f08ba88e17078c0ee8aee8e13373440f470798822f140f18b048e072c345e581df181503a60b1807701d11c0613582bd86e20dfa111c2bd0166088a37fcafb1786077c60346fd98222c440ef8bce8df7240c1d546f993261be457681dd15b11be60f081e3174d1bde6208b0503c2302237ac949129a1f5c4a88a5b12951bc64028807078e2022148c7db11720a4445046ef87a60f44415432b91de1f8445f88d511ba0a7419546ed8b1e13aa375c03315851a36285868c8dd30384083440f881e106c27546e791d220c445f42998f9e1f4c14c87de8dcb225c3f0829b11dd1b8e2298510850719d4141427581be37dc13a46df88721b5236ec8ad0a9a23a236dc5ad0b46260a36cc59b0b1a150a36bc4a50a7d1b5623e84928da711f42b246d1887e286c24946cf8916121433a46cb897e340a364c17f0b011afe06f8df68baf16ec2eb405380a606f235dc5f306d91ae633a856e8d6f16dc2c246a987aa2032351c57503851a760bc81750f491a6e1c285e08d2f17841c48ca688ff11fc2ae841c87db0fb4285841c8c031e543d987b70c021eea346c32f08c11a2e0bf89708d130f141e889528ac7158c1e283c70f751a0e3fb8a8a8ceb1434284841c8ce3120420e466f988231cc28c8c748ccf12942a0465b8afa164c23084228cb30bbc0b2815f028a127c72e4639888211ca2f3c5e7092518ce07f8b6c84fb379c260827d08fa1072315c5930b121502314cb9517360ddc5cb4189831205ba313c4390a72349a30dcc4504962d622f3c4a5084913561218bd2802b00541ba440989aa0ef2015c02b0bce176c2044617815e03ca0cecdff033918361258c748bff130410f45f1848e08b461943bb87760fd2092c12500ed17ae119823f184108de72b80b681ab282c11b8b2c80c3084c06a4055811a07fa029c05500a605ba012c04301fe009403045e5807237c22f1c01901b117862f085e3170a0e0c5ba45e386ee0de45bd45e192da2e3a2ebc5050c35172e12589ae8b9310fc42084928b8f140c1d48546898f0ce419f83a488af131c54e40038006115a0e6c0030399171600189e088fb000c23e45b38006283a2d0c003140d128600184a08b2f000c4b745078006141a15bc003056d12fe00184be8b1f000c4eb4585800627921aec00306b9130600184c08163000c058457f80061c922bac0031a11109600184248ae7000c65d40a9800602a2053c003014d15be00185a082df000c0b74531800606542bc857b090a342420e43eb882611c21d7c0271ad90e4619e8542868b124410442e181360b0a018c01903ad000e00180308593350c0e1400180660002161c03301962ad418f4191886a08d44bd4169801627ba001c0030ade0fac40f88cf079223320b0c9e906d1000e2988e73072229340c885311ce60e445218491087e15bc2cb858f02c205a41c289df14da0d1466b82c9058636dc00189c285930fac17083c507a6) (ReplayFast.packedGroup 6 0x31d202fc027008e0a6414d805f130a20a417380bd0397035c5b641c981ae2e2a0a3c24101ae2cca02fc14705361b94174868b11a5011e013804700be01be44a88910f9e0f9c443405f808e0c740d48bc5004e01bc0e488eb0fba22ec2d682db0606072c31b85490c4a1ac4265826900be093446c820b19850726023806f039211943e941c9804e011c03781c90b620c740d481cb0a92132c1348b5f1266092a134c31d035233245e2424b82fe16c46768500839705fc5e285490996332431783e71131072623288bc80df0a7445c405f860a092c6e14047804e072c02387cf00be261440a888b017e0a0a02fc895112e1b4431a8c58808f011c02f89850f7e0b9c620405f8fbe1f8426781c8808f011c475805f130a209c173838111a1017e475817f063a23b4174865f099e16044138c59078e13b44fb88e0808f017c18e81a91bce01bc2dc80470a1e03ec0a9836103f609a42b74047930a0ac417084cb050602f4023882085c326145e28c5904960a0a158c5b111b620a4070839e80df0c740d48bc50a9216c418e8a1b00de09fc2f580dd1bad017e02f88eb0b5a228c27d817f01be1d94468405f863a06a45e28aad0562017c4c2854905c2184c66542e18bd60a0a02fc17f063a06a45e282e118ae017c0e484cf046a092c45386bf0bf1017e18e81a9178a017c5fb81b30da2333c53042b18b6205fc18e81a9178a0ac44c283a50a92132c6648ced0c5e22721d2c5b1114a20a406f839f8c9a234a158c17f063a06a45e282b10392133c11a824b114e268446e42e1863a06a46a285488563229447780df0d0a234a0e5c8910fb6072c4c28825017a0a0e06b8b5e839722442aa81c98da231620a3c8e705361f6a062c0c50fbe0a3c3e840c585361ce2013c513004e151450b8cfb1b1e051c0628c57155a2f141da89ff0c0e31342e181cb17ee1f3425786b7082a21a20a3c02719f6285c0a3889111260a0c15887cf0a8a0b840e4889685c30b84176899510290b860bf84cb0aee0f4444542838a8a363c2898c57155a2f141d7805f08962fdc62683a50f99051e01385451b1e33ec50b814705061adc145898501ae0b843eb87bf05ce030c5b642e18d6e0a2c4c280d7051a115c379823916d90a0e0a382e105060e7c3e982db10610e7e14b88bf05d20e7a170c0270a8a164450b85bb0b1e384a0a3c0270a8a363c383402788c6009c0a388908563378c44386b7112e0b8c418414791261f3c1ac8888804f009c6f3846d08de0ac414585050cd6051c29582e1084b379c36a4147828e009a145ca2b05150e7e34588b48563009c06d84630562261406b839f0fb61f743df87d70bb21f521cfc457047208fc5b642b1804e051c6f3851f08de16ec36a402788da11bc06d8aad178a009c15888910f9e0e7c0638886873f036c1588705178a379c23185bb084a147c1cf86d509be0d1a212c5bb112616c428984a90db231642c284351106068c06f86050c12192434c84250ace261426e864d10291096449835908e630244cd8c4e85630ac4295854885632f146f382b10a3e1b5423e82ef00210ac66f384a90db20ac220ac86f10ca21d4318886c874b15146c784af040607cc37c439f8a56379c21286d485c3137c212842904050b163e6859d13750ac662c8a610b0a092c260821f01562d7a14ec2db188106ce65f87cd073e0e8422e859c80bf009c0e58041089a1a3c349860f0ba606cc20f805e8393222c4c281c91029096e24c835e849f16ec10440c5818a16ec2c288650f960a3443341fd83c62c82059c0b30589051e06d810794462f3411e8bec81d7186c5e140c5853a2192046ca8b155e0784552408b905620943df8407102d00e601c8208809f2444166892c8097022c3568914807301240f280391a3a0194026804b009e0ab4157824f1276081a027c049007201940258d1d03ca031419f8341038a07fc103404980920bf41034049841202341578225067e0ce4156836103b61af4144804f143e094c7148301068a076c19f820700b603ac0a38048809f0ce415682af0682013a075c1070b520f740fe402b8e460b84073802a811b016c1a0833f011a140c19c8747073e0a9c1d280dd02c60574177851b01d600dc10388ff0512096c158822503b6094c0a287250d8620b212dc3dd018e096a158c72d1b6237cc1354107856215842d281070e82201a1b1cb7717020ddc5c3425b9aaa1e3412d87fc856320244a886e912cd07f639285a9020f1f5c06384271291023619f82ef0682081c0468487091a0322046c6bd011a0d8c153820703ce076c1778289091e0534158852f144a384c20d84bd0b1e10240fd81fd1276037419f805b00920c0419d810718e10c063a4871a85631af41b1814d03b60cfc02d828905620dc420a42b185120e1c024408d840e079c158833f0d7a0d0401b825f1a4a02340e281fe8563081c19f86bd0512016c0a6822503b61c9438d82b10e0238a43a442b18c02253c30c82b10e460d5418042b1830a0ac44ae47499432039c531471f88421c7a391c7490e4638dc4a8408f811e15f2169c93d05a625523a7c6a709d50dee59780e718ca2d9c1bd8c608e9b0b5c600441581aa127420a474b899a15c23a4cdf90e45013e104820705de123c2448675009e09ac4c482150852118427f41078f920454083884d109d1d1e1d483608e8b)) (q (ReplayFast.packedGroup 6 0x11244b941ef84de02da058c14d19fa0ee2040c489091e1244100830d0616079c0f581db010202c41f5864b17da0504648419383261f5a058c2a307d602c41f0809681630bbc36b8463012e0ffc12388cd029a233c51087a111aa0f1c0f7408189220804186830b05ee079c0f581db01020eac155822f041a02c41f5422f87560bbc0f3822f1b92105c137ce570d8d08be244832f0886130427f4193919e21ec468861504b502c62b582771b92035405680d701b2052c08e8cb10016261c058408185120a8c29e83eb05ee064c1f080d501ae04ac0a5811d1962045c06c8021014602041d4859681470af41374081810208b41174081948a2bdc04085db0c16028c1b78bca83271f5c20580d719fa052c08e81928817053423d43ff9cae36921f5c89311221e6420f887687c308dc1c3824781ae33f46d0422d845a17c41238377186108be117836f87060ddc5f341938752226c46688cb11aa064c455431f8f560b643ce42c397c62e9c5f080a517750276266882a800b1bac18f86470bd200145618ad71c422b6a002c31f0c8e17741b781330586001404e436f964e01a459a4081906a02040358c0c86532fb40738c90857b1c4c5f8822d1871025e04b8231857a08c451742bd986e08b45f6409798ea309c11a8bcc8093164c2cd859f07d900e60f58049012e00e419f833906c20a8c07181eb03b61244277814d07c20af4392871b093a04dc41b42bd829a0af41f5881e80730a7c01c409783d6012419f805b05120bdc18583ff017200dc2bf86bd0a36344c071816313920474112825f04020bbc0f581db09220ca41b7871b012e0d663938c91020b0de464240978fae0d64082817b0bde17b4077867f119e025c310890487ff0c3419f83ff044a0a942054237846e37ca205c20105ee07ac0ed8491091e0534205874f0939102e40f89ab15961c6a1ffc3ff05550af615e80d487ff080418682f706820cfc1778491091e122427943eb87d62db45e68c750b96318a1f5c90b15b204e45f443e791ce1e943ed88a111d205ec2ae41c5838a17fc06a433b8676318c0a08bcc83eb03c428781f51b9100c624182bb006216821dac3d710490d263fc834908390b8e1718dbc86331e6c3d587a90f121e942d1817f06310e963d287930f560f643ce439f848e312a18cc1d506321e62074c16b01d10e064148295102d0d9e40e82ed11910d662b187b6860721941818896869f209417688e8863b054c1d54305916a001c4674179830605e43c342d785da0b5c40c430385da2052170cc49134e2f1a16dcbc3134e30ea162c4bf06d90a7614e824104562a5a14ecaab04522a82145c2651c3e09b2062c0c50c590a0e1458de284af311c0a08bc4835b30ec0a08bc2807700ec0d5418d815e087a0b6ca131875018e4058062820f041c2a44063853a0d0a013c06310e221bc0138797138a19ec3298343064e06b44354027831a009c6f381c90db208244e4806305de179c231848504ae1f9c3f587c107aa05b212bc86f10e20d64435424f978a039c62341f5877605ba0b6c7e70fd21f9404f878a80c7018c01381f50a8a285c67d8a2d09ce257c239824f0356095c005828302da070a127c02703ea018c2a284e7145a11cc37c41f580c6379c01381c90db207d40ca85e7058a34e41278736858b009c0fa81c10df107d601381f500c507f649b893906b224d20facde703921b6417782830902179a046c6750509018e013806303821be40d5803b011a1f743ed878903060d7c0e9c4970fa9023637b82c5011903fe527881c80c708140f68209004e06340e9822503fa06ac0068021007607d44c282db00c603fc549808d155e04cc0508061016903fe07f804101a6102c3088b770ba6383a07fcbf9168203fc3df4063957e31cc5c480ff00c50b6e5458b211632058457241f5835600ec220820508e6124c04681f50cb20744162c6830c6603fc0f08b4a83fb26ac0fe862303c62a745eb840b17310ac63d387890f4a1e7c101c615149d07f60fe8bea83a72ab462b8bf7188e27b420541d18fbe1f6c3c487bf0faa188403e8a46831b379c0c684510ca210f40068d2708e2278c1028209061e16e40af835d0b5e07fa0c6c18d07d6379c013843913c61b341a38d2708a608242dc830f06ba057439e8559050a09b413280ab0b4107060f982b1040601840e981c103a109f60dc827c856307cc1b3429d8ade000c28842818cea0a02141c2090b76335c51f820484d329c42d0424b93321c0a0e5c4850839072621d851f0a56139c36a41a98e8e0b120d3c16503fd05b60b68208828f07845d0413f89ba0ffc26b405f9b9633640d640478b4a04fa013c027008e12b402f8141188d017e18e81a91789011e013804700be22440a38299130a20542dc862d0e0a379c0d382d519ae22140ad855919fe08140fb86cf0add069e14c8985102a1f3c44580d7017e2db20a3c7cf143a0a6437284ef112a051c40a8187034e0b5c66b88850b1236fc0e489e303d228444d38c908393225428c856d0ba1069e44a89e30cdd051e0bf85ad07aa0d3c176861f18021a0428c858319d5017e01380470532017c3ef824b130a1efc17381471b1e072c11f8bcc828f0a644c287bf0fbe051c06187d6828f07240a38b8b1cba2fb20a3c519028e069c06d803b1711072612081c884971b9417484cf0da2) (q (ReplayFast.packedGroup 6 0xbee58e8b2315b627fc546411f823e242c3278b3282f318540bc41a7834e359203bc11900ed047e5b6860d17990476737811d023d0be65ef815117350ad615a82f917ba10b45ed406d98ca01b45e741d38b7a0eac0e983a685a7208c10b42c785a60aaa117c517043907f63eb822f0a3a07f20a2c49f02890b0e10083ea855b1bbc10b424d9b9212ac20b417d849a05f2153c8170f7e173c41242a18f3a1eac1ec87a48117022c46a88cd078e233a045c08b07cd059610b86ef07cd049e09383ec823f341c737841b09e1012e02580f9023e0e1a0a2c16502be0512143c8d5119e22d4360881e83372f440cd8c6681f303e441982ff063503e617f80f91065091e3f087d9078e1f6a0c0c2c70add00762c6801c815f02bc2d041438b16050a01cc7250586039c3a1402b863e1e4a003c247000e00ac29a85230a5e14cc21f8039092226e45128e13108212f41438343030203b4153428785ee080435340ed8f1e0a1c07687c6848f00ac15082a5000e139c27082530a6a14cc21f803905de079c14483430f9a081c21481ff196205dc12382908057001c015849109dd00ae003843f05f60ab4003825f044a10fc1ad81e703d6076c2488df509d633e40a6820703da0c0401542ad800e10fc15682fb85ee0c341008491081e1bb424484a2855b001c1568335087e0d6c17783ab087e08346e484bb1bea13f424384590d710b7e00685e285a70eac10681ef1b910b1e2ba84a28583127c10342bf86ba1b3211acbcb184a08d463442bd898a36fa15ac2f9086a10c464b42b397a6050463441278b2a1782038c07106de049a157c0d5111509de5e78a1318c9029655d8aa915622a9c0528ab8810326d40404231985e305c64380a5190504160828a38824f27745ee411581ce0dba040cc8906f2325a038cbf113b62f6202bccad19260df46524053931a2acc1bc8ab6800f079c0298127000e015c08a823103de02040a680b9015601c446781b705120a9c3788cbf04ed06de15a835280e3053403880ab03ce06dc1574081822a0204003426f924e0f1c4904231822a015c09381eb012e222a0c2c8fd12a20b1c4a1417d924620dc1ea8491124d04160be8383020905f63958c90824b0f141e8892a822b049c003826f00ae014c0f38289054e0abc17d811503de0dfc06b80ab036e05f41e283d1024a395c3448981030a1ef2092c3d1078a0ee42628353024a1a24163894482fb0a9c0f3817c836f16dc3998d770b2a0ada08ac26f03ce07ac248811514ca013c1e88231024b246c49781850f61013e02782d305be0b1c4a3411583d6035c06a824c80af001c08a805704a20534040c491042d015e08a8007024e014c0f381eb04d602e42488217019e034402b82a10512233c1ee808080af32c465980b905de0a241568057119e1f5c13b811d1b4e081c14381b7024909de37a869b19a2337c3b042178e12233a08ac007024e045412887150706243a08ac225000e049c02981e703d609ac2488115019e034415982a100a60a240f38127000e02e415982bf057a085c01c87cd0686379c0f581db04ed0af605c8053057909de313827706b10afe0f3828900a6049c0038115196626ec3e682bd03ce085a15ec28903690ace0f38053024e001c08a8cb105de0ab402b82b307a20caa159c053055a079c093800702fa045213bc6cb03f6081a02bc361041a015c00f84d100ed045613786ef022909be63a838318c5001e003805305120c12003c1e7024e28e408f8c7100a607ac144849104de07bc0518007009f013c48b426f84de05340f381271472047c63880530512094413b80079832001c61a82b3115109de24881e7024e28e408f8c7100a623a439488b884df079c0938a39023e31c402984910595047e72b80b7023d093612683d307a2124441e424d90720f5c248892c823f0b0415f84c3023d058e5048b6e824f12440b1805303ce07ac1448127029a09bc0be80c7029a05f405c82890fa622fc0bf83d1101a22dc1268a65014622a4443854d05421c4426688bc849b053412883a9055d05f614487db11d2239445c817d0aa218dc312824d14ca22b436e82cd0e9615c447384d305422242126c0b90512082c128889109a60b7c126426f829a02e414481b5018e1f4c45d82031165085e1038055092a0ac4063818306be22ea0dac8a10fb6239445c80df036904f608e83be824f1224247816300a60bbc0f381eb051204f41ee86ef000e1f4c45f881b04de0f6405f83650c9a1aa433a88a9110e037445b82170426049c301828709fe33a422f8dc884df1f4c40d86911131091e10381930db6031c52788b2822b20b472b811510c60f2c42f4125824a007a0c9c2ef042e0afc21481a682c7014c144866c81031f5c6eb80c70d69014e0f381eb01020a7c15280530326091c13580b9032608940f581db09220f9c38d808b878a0f441e988e311de0c1c045405381020a9414f8201061a0c2c17b81e703d60a241d580530326091c135820103ce07ac19e8335092202e41f382ef05ee0eac247848903a60c640c18163073609bc283868d09fd09be24a85950bee0d7c1608ce9060e1b6a0b1c163074d074e2c9859b07d9058e06e816319660afc1df88230db60fcc0e9899e848f094411b8386832708040c940538ad606fc02989a308ba058c0b283bb074d08be48387b912ee) (ReplayFast.packedGroup 6 0x12d4057400d835607a4006835e8027069c104804d0616002c08c820503ee01d414f830d1c6609ac018857d015d002e0d380a70356003c22080e9012e0824026830d002638cc005814307ea16cc06c400b834e029c0d5800b009a01d44d68441012e082414f830d002638cc38f89e30daa03341a18063073a036604e81050109029e0d380130df2027204bc04d034e082403a830b002626dc41d81ab029a0c1c12880d9012d01d60d38205022e07dc0f9848100ea029c06b804d05563534104830b1c66004c08f81290916050c1fa87190b2e041444541299a9a047c18189aa822f029c06b81a70026353408f86f9093a23ca053c1a70412066c02682ab034e0824185830d040a38cc1778117014d02c61378922814f05346588cb3014e24ec094871f0161045e185830d03f209ec13c81fb02de045c094871f02cd01be03789a705f1054e408816510e502be0a980ae823335c40a58119014104a624582b70afa1664211404d834e004c01389ad041204a41368d25006e01940268d13130a02ec6b8871f0b160c12094c013034e009c4d6819d112a038c1a088650e0e222c0948a10834f001c0d881eb04ca08940f3848f091212440ed8013034e08040de810506521c9438d856d11a906f61b880fb046d069e13282ef040e16f40de86b3034d06f613e8018836307ac009800703b606c4100810707d506c614c81a7820e093a0cec02701c603aa0cdc14d1ae20b7c05041518d3204fa094c9a70e29025e04b80f2823b04742098d0681e71be401c408f81d611d458a401f88fe36fa00cc2150cea0a1421482728027004c00f81eb0076027468c800f001a002c102844101d20cf419a815105ee006417783610562074430a808f04ce0a7c185819b02860fd425a8175025207e40b780f307360e1c042408f9a32003c005844103d603a40ce819b0b72023a0cdc44103d2257c249819b0386069a0cec061033616e413e8174833703fc03e86db0c72066c6c188c4833701f40ab8daf119105d62dc865a82cb219c43787cb0d3a11aa057c867063221bc40888730f9605d4235401f803e08140a882f7002600641778335067a059424585b9096a00740a1857d07ea154c2118461036207040dc81f905160a2418580af04d602e404e802b06c20ac40e882a702ea09d445083c9113d059600f81510026006404e8153844a0d8415881d102f6054c07f807d161a269c56940ff904a03fc41341538c720d9c1a78a4f03aa1b6c03088a2813b21c4024c7cb10de080c435402b86561c3437e401f82a208040f3849103b6004c00c8225067e0cf4003801f05b60d8411f82e1005618e42b6806107ee20ac45388e902e60752015c361047e0e9417086db0c7215b441588810d3a0c4a00fc265041609b405c849103b60eac0b4801f046e06f41b081650c7200ac02b81fc80571464024401f844a018426c81b1003e0d8431c8152803f00ac159801f013a0d82015c3610c7200aa0b6c3810f7d054e15086db0d3a0ff443e8a4f10f1007e00f8360805700ac36d83fd1025054619a820903d608242488489091e001c1d581510d66004c00c826d017208940b282e082a3054c6e48717040d03a600e867880b30b0c09c81371589007e0b6819b0a320aca009c013003e00ec0a64013803203a41d5801f033a0a7c144818705de0cfc19a89b7060e35c40a68cb1196620ec10f80d9017205440098059028602840d881d9052507d64c58a9883b3022c1ac898f0df9067600c80bb04da162c0678151866a0c1c65980d9074d03a600f820880ef00b40ce406f98fe05445fe4049992a2b040b08c02803f001c00f81870756006417780bb03d6162c13680d119660c1c10f83170661007e0f58019029a32cc65889b7000e09940678489091e0bbc1d584910b7a01240f3820700ee03a400f8237066100661d5801905560c7417b806f066a09341068205061a0c2c0fd81f903e90366674871f0b72076200cc31d05ee01bc6a682ef0756036406b80eb0442122c00e8143096a16e418783f50ade0574211832f063e240c1d380c503b2006405082d50dfd08860378d4d063a0eac06c80d701d60d9443240d985ee05346588d71030e261405d82df0142029c4af871f040a16340ff80d90442002c66181c286cb225c3cc88931122055c40a42b785ee007425a85b9056d0c760378208843f13440a540b3843e02cc10e42c396b2310c09a8afa849b09341d5406f80de08041f582c301ae07ac0038b1500de08040f382c30176086c2c48dbf063a15ac37d43618fbe231c475820311cd01be16182ef040e01bc24885bd03d6079c003848f162a035c10d831d04fb07ec13e421b8156086a0c2c18500e2314c1cf42bd847201c40c2421b88ea0af410d42c3800e07ac07582c300dd0d7e25a80a0828f051c37f435d91ce228414a87da828f078c0a342938f2e21cc3e5829310cd0d663eb889b0f42234c149c17b04e9048e24081231ab50216460881f0f4223444698085092e0a4a16ac81510ca0b54442432b8e161bf218fc7e311ee23d410188f081d303a403b8d61003d091620d85090d4908fe5e48141189508ee5e7824118f103ae075823f04761354596423b847a08ec59b40eb81d609145e4824916550c6e2c58048860b0a14145416d82da2f0a17fcc5d188508fe11f823904822dca029c0530ff5)))) (q (q (ReplayFast.packedGroup 6 0x81200ec00500ae003410485230a5e10fc17b86d4801b015c00685b7003a1cb42be401d80ae0034002806d075208242db8de11a9a0a2415184b50e6600742ab89130b8a013c05c80530146007c038822d046a0e0c1bb8c6e803f1f5c46788cb003e2342029c7cf11162234447888511221854043404f870e0aba006c0050412015c006872d000a1c7c0368de11a9a0a8c2dd853f0a0617cc1b68105009e1af407181c51115013e1a1832700bd0036002806d00ae0ea419f82090a763784294847d0e3e353428982a3040a0c2c04e804f001a035c68384f51ae204f40cd814b014601940b3805300e208b404081fb046a04c422681c6801b053406a821d031a003415d8db480db015c00282a50411017e46888c10f42186402f4065919e235446683c70fae22ac467886d11aa18542a6874c80af015c031c0050411015e02b8065001615e40028063087e081418682ef00da097c155806f090a1b3c35c81fb06b6038c076406d80ae01940058579000a10fc102830d05de01b46a682ab00de121435c841d03ee0d6c25d86f9067603ca037c50d094101b602b806500160014031843f040a0c3417b82ef053e0974271842900de0534036406f85de072a036c0050af215bc271845b0a160d0c2f982c500b6054c0e88085016a02fc1b14065800a23e4005406385ee12cc4f14057800a0bbc19a82050412002c186806304be015a031c43f05561b4424286b903ee07ec1634057887e097412988f90af2121442b841d0756142c250404f9126012e444889104061f3a01cc47d0301004615683b511d1001e00884a5094100160038004803f16c42ad40198102015a002c00509220064397800a803312240028439003e0bbc23684a509d200642dd83908033001417784390912007c23684e9079e07ac13282150cae076c112833d020a089c127400589121244025843f003e08940f581e703b6001420784eb1bea069425b8cf904c600641008245037e02e417784090632022c01c80d907560cd41ae838d074e060c0378cb304b61b6a00cc225040e0bf421f81a51bea0bbc2de86ed03f60a04359824f066a074c16d8cb3059500162448491009610fc00f822503d6079c0ed82ef0a2613a42528019139216ec66b85c70a8e05c40ad804f04c60dc419a833f077e0ac407f82d305f601e4002404f8b76335c0ad85c7139211142708513044a09646898d07066a02941df82d280330bbc025843f003e13841038429091213a42228513092208940f581e703b6013c1318019046e01940a481ff00c60cd403b406583ce07ac00f81db0096124424482ef09d2081c0278263003210fc270842905fa07e43e681bb00da01940108263046e08940ed833f022a0c04113407781ce0a1a036c3430752073430b8223029a0622027c2ef087e1384214844509960964027807703fe064c031817705960a4403685770dcd01de12c84e10a2608941778d250f9a0d0c1d48d0700ee01b4052407784b22994074406d855a0a42027c1b90421012e17781e7003e07ac132826d0156069c0258207003215141d4837108d2144c248822503b601b40ff8055058200dc19a804f050d01b669287cd009e089c336404f814e025a00cc48f0912006410a86d2809711a4315873f0b76175c1348cd6803f007c24884ef034d007e00f820105ee123c244849105de16ec252804b0152150a025c33d003e0bbc244848f0b76129410082f7092202a4333401f8922007c277800a803f076c0f381eb0922007c025804f1c26081c25c82fd0ae607ec70984bd04220a0c12b404f83ce007c2488e1319f212f44dc8a2503d61224247804b040e285c027814d01f208cc0ed817d06f601b2027c0d7196632c413f82c903fd012e10382fd0a5a384c25e8cf90b1e12540fd82110506012c0a680f910aa1cea025c2830172035c4fb81b50cda031c34487fe803f01dc103849103d6079c0ed801f01d605340be849d009624546998922803f041c36c80d7196207fc177854508da007c25480d708da118c1778337035234a408e80b1020a013c492891d013e1eb203bc33d0752081c24881eb03ce076c03b80eb029a05f405740778c5611a424881db01ae32cc658893103fe01dc58a811f03de02ac0db80f5030a06b207ac11f057a0acc1238241052e01c445a40778c56035c49882ef091e12242528513092201dc20d80f50436070c70e84c881eb035c07a821903de06dc058804f112e222c44381171b7901de06b849103b613fc683844503720d4c14180b118b601dc5e3411f85fe08ec11e823917e1007e00f8dbf087218aa08bc885112e0b344434115988231545828c09189e0c5462840e79432050464780778862067c233400585f61a5c03b8b2f000a2f6203bc07701ce0e4a052c697014a08c40a0813117dd02c60588125125a0f2c49440e99bce10fc1d4852d0a4213846bd847d083a15d409e856481b32f1c0a08c48815311f421f89b9015102be06b804b02c609da025c0d70095029e15a807100a6020408a83b303460ebc4ff8605080231ec58b8a4918f9025e038805300ae27fc63f86651935013e3d787f502f624b448b8911009e09c203ac29b0d91018e1778144809b0bdc1fa4031832e19c2015c19909f9004e21f84f0801b08bc169802a8017069c104800b001a013403a829f0616046400988010142) (ReplayFast.packedGroup 6 0x1c00e859b029612ec27180c500da011a00ec5b9061e057c102848500b615e4177800702ba02340ad898503fe04a400e851b0142341430983ab008e01940b6405b85de199c005403180b619cc0fd85b908aa1174018800d0a82002a02dc1950916108c2dc867303f615f4029c11f024900c62bc803080a3055407b8050808f011c556805b178a000c6278c09160a077c1a0805280b7011c7308aac80a7315c623842f18aa2f1404081391881011e023825703d6019a023c05b010d010630e80d7008500a612080e6802f011c0f5802916c60cf400b4029808e2d740148a8f158a2d6c0178b6113a20da432385dd0082014c59c404180d60da432385dd00fe18fc324860f085e00bc2268041081a15a4722832d0262111c2d5809101be13ec24c8149076e11dc1a6405380ee2d1c0348b58808f2cac562800316b62d1c0ef8140806315ec07e4029958a2d747308b2b0052077c0018b4680532b145ad843700b20202010c02f005200d4540401d8756009a00dc28902b1005e1b580268023209c40e879304c22092001c1e70412006c07f80170902124c21f826504da10ac3e28225000608140f9833f0016144c4ad8011004203640758bfd192625f45ec401b802e079c1048003040a07dc0f98481032e16e419e848b024e006a00bc003002e122c0cb81e7040a07cc0fb8209067a0cd40ba801f0151005e0f382090902124c21f801719ae16ec005401783ce08140f984810f8a124c21f871f02b6057400e80310c56005c1e1808f111d00760f3820901fe0074023882b1022205441282e90809011e0f3820503e61204249843f0e3e00c400b808f10ca1e644498047112d00c60f38481092610fc005400383ce082424080a5092616e4013830f02b6146c0eb8d05041215642be898519ae057415c85590902065c21f84bd024a00c402f8003011a02dc3098053040a1284003814f075603cc032809f02da1c1a042c1430015013e05a80c2806f15e42bd803701fa10fc2488205029612ec25e85790af600dc07e843f0922013c6dc8cb1196605442b3812b029607ec271893b010a061c1558cd6810b0aa43f6806d017602141674159930a0d1201bc2ef096e15e4001814d0d9e054421f848506360eac371800d006e0d0a0a8c2ef0af216dc0a881538a9603f20a8c4df09ca19cc0a5c2ef0851050e2bc857b026903e60a180f88293050c6d941458286281200dc3ab067a006a001c43f0af61214001841c82870fa41f188c4827b19e409188f8819704e4065401b89ce050c00d40a9887e17242bd80a8826f0b9c02140a79bce029a06acde701a903a66f380e88153379c05440399bce00e209acde7057d049e6f381268267379c0e4401f9bce007a096cde70d4504a66f383ec824b379c29840039bce000a091cde70399047e6f3858e81fb379c2b740eb934e0c845f78a9f13d22e6a072c00d19ad013e0fb804e81a705cc2ef40bd817a010a064c1e708e5019e02d80268087379c0588b7100862a447308b2d08620014563802d16ce00341908141134e2d6431f81df01d608a43078b49087e007c5a68473097a15ec0188531088a2cec001811716d20a3c2274043958e02c45b88b67085e0c44011805b000a274c4ea8b6b00d60c8431f86470c82170430786490baa170c102800d03da009c0698b3b03e62d240c7899b066a2da402180fd019237bc70d8e4306a216fc27c80e500cd02c60028341001a02c2033c17b0b5618fc2e08def1c921a546e580670d410476413807d10e104661a3846881871f5c3df80c30f9d045e2178d94822b0eb467440798622010c191400980f201740044107885e12c42b6838309b61aac1cb410585da198a07ec42f1c5503d61e880f4813b03f404e40ff830e046207cc67b19ba1a1c17a85fd03e203746bc40f582fe3572079c55913fa15f200ac3990029016602c82c3160e04cc5b040ed95ba2eac0f089a880ef079403b40e981aa278a073c2290155038e60e8b2503be2fca05dcc43187e30ec60f820f1879029e2c585930b3602a201bc005006e146c35e8d25014e08246b880e303ad029e10480bb0b1a029a071c421082226144ca84ea81b3047c17040cb805e04b204dc09b026e0e140198d470195035629b85250dbd02d605a8645102902d605e86ae815f0c9412181510c8502ae57c8c31016a3014055860b185602bc5e080350bb601a461c40b5816a003461140b583ce02bc5e08289016a30ac13281e310c902d614480b481572be405580af17820fc461840c9808627aa05ac0af1629019e334815900ce0e52055c0af01562f02057c1eb015e3532058c33d004d02be0f5800d0076099a055c1e3185502a62b781cd1b22053a022c0450611029e02a8204810300b47008080814b003421f843901471514005409f829a0194408409d8bca009a04bc0970b62126a04bc8e50b56239a045c17f14d2040a043c1db004d021665b8c548023004410b4081805a068203bc1f303823632037c99103ea078c387406d8d3e0eaa032c06515961cc2032cb6d161e04d4638405f87ca257c2784015802a0cca02bc2ef08461cca029c31b074d013e0918472803f164c2c4873c803b05e430a87da801b015c177800d0a4e14e400e84a70a7214cc2be401d88720014212400d801a007402b8005041214d4291852f087e0bbc17b847d0192)) (q (ReplayFast.packedGroup 6 0x1402480030002012c014829d004a08ac0718bdd02c22e72011c005009e0034011404f809e015e00680a2809f001401a85c8807f082401f81b9040d013620c820480230bbc008404785de0462021c2ef014d01061778348807f0bbc27f401385de004a01ec01f077900e60068003003b0034004804900de00740e3800102c2092a00cc01900e2024c1fd403783f600e2017c00d004d00b6006802c804b00945df833d17750096567800d004a2ef42458491090a2ebc5d88139007a00dc40881e1005d00f617784630156099458a87351c31009601e81db004a02ac2168bb3177a2edc567838300d6032c5d8403d804a02ac01e8bb307062ef201ec03f0e3e0094055842d007a2ecc5de8bb7159e2e7c1ed84790c7e19247168dfb022a2ee201fc025015600345d7851916522ecc5de803f0ada2ec201ec00d000500be0018b9e804b10fc0068baf17662ef45db8acf085e00bc002832108e618fc3238b9f0c9217546fd8901075a2ee46f28b29007a2ed40128a97067e2eea01ec335177500d60068007068900ce00f843f027900c61bf802a805b0014013402b919e1e84004802b083e21ea015c20110da00ac40f801b054a1e840048157000e235200dc02b103e006c24882050056080406b886d009e04dc445401b80561f5c06b88d50036222a015c00d13290086226811680370bac05e400991a21f7400d80091126008445180df051a1a1447240218036234400488930fba03043d3817b11ca03d41e885a70cfe1a1c33086b10c760e2c6e083571176008417588270f220d8449f85150ed2022c27b88d901ba01b465f40218fba006c004889311a203d4343863b1b8222ec1e8807500821e441b0400980361f74468800910e200840158361099a239417183ef11760184457402b91ca0084004887100361f7446887a701ea0b8c33e88bb0bea2724030882705ae00aa010c00910e2006c3ee88d10f4e00841b0802d0b0e2724472882701ea0bb466d802a805b00841b0800904120024438801b0fba23444e48827020a2392010c02d1145002600d87dd11a20084451800906c2101c47240218042006c46888e507a200c445d838f00122672018c06100650026468801b11ca00840048827139236f445d40218012209c00d803111760b3445780350042081a01ac01b006222ec468858705e62392018c031006722bc00d854d0fba2344004882713920d8426687a702f623941e88710805b006c3d387dd02f600b446840318fba2344004882713920d8400d87a702f60184451802d852a153c472400980361e9c3ee817b11a2002417282d9117622bc100806111ca21fc45180f501061a04343814501de04bc02c4009803623441eb87dd017e04ac0ed82250f4e05ec390871d05de010c01688e501ea198c1ec867f0cfa22bc2f685f500c20f3408489690062228c085810f021a01ec47081010dc2073c32e89f500ba00241b083cf04aa062c3238bd106d22f2a016c7dd11a2006c45d8033115e00b408988e106aa081a019c01b0fba234402b88ba80570f5c03e8108803700cc45d88ed0036209c3ee802b11260b74020402b806622ec476801b104e1f7446888e517f634ec01e88af10e20a24015858680671f7446888ed0036209c05f87a702f623941e9803502b6016c02f8361012e0f04019867f0cfa17b42fa8047114617ec45782f10222211c08e820110fe020c36280e111b2143c07d84d9198603e42b58495009a105a02fc2a5000d016e476803502b6006c41387dd1126010417382d110e222bc0f38cfe806b23b400d882711a223941e985b90fba02fc66b828900660d84151863d114500ce14488ed0036209c46888e507a61f7405f87a702f60f0401984910239006e01a88e50036031c45d40598f4e080404a887e80af044401640539a26009a028c3a90a89011e14a80d2808b15ec029403f871202ba015c7f30a1a1424015403d8b6a34b4343863b008900d62dc818701c900ce33f867d0bda17d40818155027500b61d882e51b120f32011c341004d008608d82130d85005e01083b31536008c56a4015802a2c6c0168bd8802b00d41fc40118b6e054a000c001028e00440448016802302e402c814d002100060238ae700a2076c5838b0b15fa2b9c5808001002e00545688e61088200f46b78a851b762c241128afb020e2bd200ac47900e60e0c71f863f0c86192434c834d12020eb458180ad016e0dcc57a871f0ace0642000c33f150a2bf45838b0115ce2c2c192863f0c922404581807308f20d341d685c100660e0c219818f00021c7c4af8015067a2bfc584844b00f202646f64001950a2bf45838b0115ce2c2c192863f0c9224040398479069a0eb42b38b03064a190c33b86990c8e17a431f85c101722c1c1c1843300b22bec32a83df04922bd426d813f00023994201803f073237b457f405195fa076c00f8b07160201445688e61035e005c1c2805915f6053404e80570ace15ec02d80db026604d202dca8508f201cc57e8b0906d218fc32186490cee0d2c1ef885b1b5e1e5202bc1af002e2c1c21f801f0e3e19e419e81231612200c276842f15ea089404d405183ba2bea018c3d500a100764d480ed03ba078c5784007803a16e41778439000a0814242808508da129c0038056803b122c018830f02ba0bbc2488205090a02342dc805b0af2) (q (ReplayFast.packedGroup 4 0x9b2001c005040a001c00080350006257c00486790082003c0a6871f019e034467481b300a9003e01a800700170ea4019800a801310fc003800d08720144005400780020024003803503d600cc04e4007801207ac01a871f1cc2018c003800d004e00ec68c800f06ea0e1c01583aa801300d400480050e3d00260318035000e0db400483ab005600440028033070d00460068005006a002401983ab01aa18ac03189c9008e05a419f803501aa018c2dd812d007100260088035000a018c003836d12be002401786cd00621af44e48dc48023015c004c035000e0db403180b1087e13ac4e482d3005a0ce4002895f095e00b4686802b0a26089400a8009134e18a40108bee80132f6464985cd18fd001e00680050412001c00280110e3e029400440118e3e00340748011001618ac2f9401192be004c0908e290079002606685f2800700340f4800280030004002803500121c7c7338023001a000c005833d067e18ac00e80b30bae00fa004c01f087e008c33c812312310006011800d000a0004012833d067e353400b8029075211a431580110e3e1aec00482090a260ad400d804b003100a6000800b004b001400f843f004600cc021857b006e0112000c0230002001401a80328003008c19f8e67000100260068b1480030034011833d0012) (ReplayFast.packedGroup 2 0x8035000e00140054001806a0014003800101e205ac00680a50192124c026802680030014001800d00a6001c01a80050002003400483a311f200b4730826c801300140068027000e00241ce84c6801300d40028007000600040068745074223e40168e610abe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19717 : (runProg 6 (evenMask 217) (s19717,get4 s19717 0) p19717).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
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
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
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
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h20 h44 h76 h84 h88 h94 h100 h102 h104 h106 h118
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u101 := (R u118 (R u104 (R u102 Z1953 102) 104) 118)
  have u98 := (R u118 (R u104 (R u102 Z1962 102) 104) 118)
  have u110 := (R u118 (R u104 (R u102 Z1964 102) 104) 118)
  have u70 := (R u118 (R u104 (R u102 Z1966 102) 104) 118)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u104 (R u102 (R u100 Z2057 100) 102) 104)
  have u112 := (R u104 (R u102 (R u100 Z2067 100) 102) 104)
  have u120 := (R u104 (R u102 (R u100 Z2068 100) 102) 104)
  have u72 := (R u104 (R u102 (R u100 Z2069 100) 102) 104)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s19717 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5010 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u88 Z1210 88),Z6244,(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨(R u49 Z2514 49),Z7387,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3465⟩,⟨⟨(R Z272 u38 38),(R (R Z5221 u20 20) u84 84),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1389,(R Z6714 u70 70),Z1389,Z1389⟩,⟨(R u118 (R u113 Z2733 113) 118),(R (R (R Z7743 u44 44) u98 98) u101 101),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,Z3761⟩,⟨⟨(R Z587 u44 44),(R Z5398 u106 106),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R Z1627 u24 24),(R (R Z6974 u70 70) u101 101),(R Z1627 u24 24),(R Z1627 u24 24)⟩,(R u127 Z3049 127),(R (R Z4192 u20 20) u84 84)⟩,⟨⟨(R u15 Z766 15),(R Z5867 u120 120),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2146,(R Z7158 u44 44),Z2146,Z2146⟩,(R u63 Z3237 63),(R Z4720 u112 112)⟩⟩,⟨⟨⟨Z35,(R (R Z5067 u20 20) u84 84),Z35,Z35⟩,⟨Z1286,(R Z6412 u98 98),Z1286,Z1286⟩,⟨(R u113 Z2534 113),(R Z7573 u44 44),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3559⟩,⟨⟨(R u1 Z423 1),(R (R (R Z5243 u20 20) u84 84) u112 112),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1424,Z6763,Z1424,Z1424⟩,⟨(R u127 Z2850 127),(R (R Z7833 u44 44) u110 110),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3831⟩,⟨⟨(R u79 Z657 79),(R Z5567 u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z7028 u44 44) u70 70),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,Z3100,(R (R (R Z4243 u20 20) u84 84) u120 120)⟩,⟨⟨(R Z887 u20 20),(R Z5988 u94 94),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2237,Z7190,Z2237,Z2237⟩,(R u127 Z3263 127),(R (R (R (R Z4777 u20 20) u72 72) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5127,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1303,(R (R Z6504 u94 94) u101 101),Z1303,Z1303⟩,⟨(R u118 (R u113 Z2574 113) 118),(R (R Z7638 u44 44) u94 94),(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩,Z3633⟩,⟨⟨Z475,(R (R (R (R Z5285 u20 20) u84 84) u103 103) u106 106),Z475,Z475⟩,⟨(R Z1495 u94 94),(R Z6880 u110 110),(R Z1495 u94 94),(R Z1495 u94 94)⟩,(R u113 Z2953 113),Z3879⟩,⟨⟨Z696,(R (R Z5689 u106 106) u112 112),Z696,Z696⟩,⟨(R u104 (R u100 Z1863 100) 104),(R Z7063 u44 44),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,Z3119,(R Z4408 u112 112)⟩,⟨⟨(R Z966 u84 84),(R Z6068 u70 70),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2344 u110 110),Z7226,(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3318,(R Z4905 u76 76)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z5186,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1334,Z6600,Z1334,Z1334⟩,⟨Z2645,(R (R Z7691 u94 94) u98 98),Z2645,Z2645⟩,Z3710⟩,⟨⟨(R u15 Z519 15),(R (R (R Z5304 u20 20) u84 84) u120 120),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1514,(R Z6917 u70 70),Z1514,Z1514⟩,Z2995,(R Z4052 u76 76)⟩,⟨⟨(R u79 Z746 79),(R (R Z5828 u103 103) u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2096,(R Z7114 u110 110),Z2096,Z2096⟩,(R u127 Z3165 127),(R (R Z4636 u103 103) u112 112)⟩,⟨⟨Z1084,(R Z6152 u44 44),Z1084,Z1084⟩,⟨Z2401,(R (R Z7267 u44 44) u101 101),Z2401,Z2401⟩,Z3397,(R (R (R Z4936 u20 20) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5041 u76 76) u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R u88 (R (R Z1234 u72 72) u84 84) 88) u120 120),(R Z6264 u101 101),(R (R u88 (R (R Z1234 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1234 u72 72) u84 84) 88) u120 120)⟩,⟨(R u49 Z2518 49),(R Z7429 u44 44),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3493⟩,⟨⟨(R u15 Z318 15),(R (R (R Z5227 u20 20) u84 84) u103 103),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1394,(R (R Z6721 u70 70) u98 98),Z1394,Z1394⟩,⟨(R u118 (R u102 Z2789 102) 118),(R Z7756 u98 98),(R u118 (R u102 Z2789 102) 118),(R u118 (R u102 Z2789 102) 118)⟩,Z3765⟩,⟨⟨(R Z591 u44 44),Z5510,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R Z1631 u24 24),(R Z6979 u70 70),(R Z1631 u24 24),(R Z1631 u24 24)⟩,(R u127 Z3057 127),(R (R Z4204 u20 20) u84 84)⟩,⟨⟨(R (R (R Z810 u72 72) u76 76) u112 112),Z5886,(R (R (R Z810 u72 72) u76 76) u112 112),(R (R (R Z810 u72 72) u76 76) u112 112)⟩,⟨Z2156,(R Z7164 u44 44),Z2156,Z2156⟩,(R u127 Z3248 127),(R (R (R (R Z4734 u20 20) u72 72) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5071 u20 20) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1290,(R Z6432 u44 44),Z1290,Z1290⟩,⟨(R u113 Z2540 113),(R (R Z7584 u94 94) u110 110),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3575⟩,⟨⟨(R u65 Z437 65),(R (R Z5247 u20 20) u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1443 u76 76),(R Z6814 u110 110),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R (R Z2884 u24 24) u40 40),Z7841,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3847⟩,⟨⟨Z669,(R Z5577 u112 112),Z669,Z669⟩,⟨Z1783,Z7040,Z1783,Z1783⟩,Z3107,Z4296⟩,⟨⟨(R Z912 u84 84),Z6008,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u100 Z2276 100),(R Z7198 u110 110),(R u100 Z2276 100),(R u100 Z2276 100)⟩,(R u63 Z3268 63),(R (R (R Z4782 u20 20) u72 72) u84 84)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5137,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1307,(R Z6536 u98 98),Z1307,Z1307⟩,⟨(R u49 Z2596 49),(R (R Z7648 u98 98) u110 110),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3642⟩,⟨⟨Z483,(R (R (R Z5291 u20 20) u84 84) u103 103),Z483,Z483⟩,⟨Z1502,(R (R Z6891 u70 70) u98 98),Z1502,Z1502⟩,Z2961,Z3884⟩,⟨⟨(R (R Z720 u94 94) u110 110),(R Z5732 u106 106),(R (R Z720 u94 94) u110 110),(R (R Z720 u94 94) u110 110)⟩,⟨(R Z1893 u38 38),(R Z7071 u94 94),(R Z1893 u38 38),(R Z1893 u38 38)⟩,Z3123,(R Z4444 u106 106)⟩,⟨⟨Z1046,(R Z6092 u70 70),Z1046,Z1046⟩,⟨Z2352,Z7237,Z2352,Z2352⟩,Z3326,(R Z4920 u76 76)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5197 u20 20) u84 84),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1338,(R Z6620 u101 101),Z1338,Z1338⟩,⟨(R (R Z2672 u20 20) u36 36),(R (R Z7696 u94 94) u98 98),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,Z3722⟩,⟨⟨(R u79 Z550 79),(R (R (R Z5309 u20 20) u84 84) u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1518,(R (R Z6936 u70 70) u98 98),Z1518,Z1518⟩,Z3006,(R (R Z4124 u20 20) u84 84)⟩,⟨⟨(R u79 Z750 79),(R (R Z5843 u106 106) u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2108,(R Z7119 u94 94),Z2108,Z2108⟩,Z3183,(R Z4653 u106 106)⟩,⟨⟨(R u118 Z1109 118),Z6172,(R u118 Z1109 118),(R u118 Z1109 118)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7283 u44 44) u110 110),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3420,(R (R Z4949 u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5057 u20 20) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1260,Z6292,Z1260,Z1260⟩,⟨(R u113 Z2526 113),(R (R Z7440 u94 94) u110 110),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3505⟩,⟨⟨Z354,(R (R (R Z5231 u20 20) u84 84) u112 112),Z354,Z354⟩,⟨Z1400,(R Z6737 u94 94),Z1400,Z1400⟩,⟨(R u118 (R u102 Z2799 102) 118),(R (R Z7762 u44 44) u98 98),(R u118 (R u102 Z2799 102) 118),(R u118 (R u102 Z2799 102) 118)⟩,Z3794⟩,⟨⟨(R u15 Z621 15),(R Z5528 u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z6988 u70 70) u94 94) u110 110),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z3068,(R (R (R Z4224 u20 20) u84 84) u103 103)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5922 u101 101),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2204,Z7173,Z2204,Z2204⟩,(R u127 Z3252 127),(R (R (R Z4747 u72 72) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5084 u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1295,(R Z6452 u94 94),Z1295,Z1295⟩,⟨(R u49 Z2545 49),(R Z7596 u98 98),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3613⟩,⟨⟨(R u65 Z447 65),(R (R Z5257 u20 20) u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1447,(R (R Z6835 u94 94) u110 110),Z1447,Z1447⟩,(R u49 Z2921 49),Z3860⟩,⟨⟨Z686,(R Z5601 u106 106),Z686,Z686⟩,⟨(R u100 Z1800 100),Z7047,(R u100 Z1800 100),(R u100 Z1800 100)⟩,Z3111,Z4348⟩,⟨⟨Z917,Z6028,Z917,Z917⟩,⟨Z2301,(R Z7216 u94 94),Z2301,Z2301⟩,(R u63 Z3272 63),(R Z4825 u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5147,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1317,(R (R Z6556 u98 98) u110 110),Z1317,Z1317⟩,⟨(R u113 Z2621 113),(R Z7673 u44 44),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3668⟩,⟨⟨Z502,(R (R (R (R Z5295 u20 20) u84 84) u106 106) u120 120),Z502,Z502⟩,⟨Z1506,(R Z6905 u70 70),Z1506,Z1506⟩,Z2981,(R Z3980 u72 72)⟩,⟨⟨(R u15 Z726 15),(R Z5737 u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1990,Z7101,Z1990,Z1990⟩,(R u63 Z3140 63),(R Z4488 u106 106)⟩,⟨⟨Z1070,Z6121,Z1070,Z1070⟩,⟨Z2360,(R Z7245 u94 94),Z2360,Z2360⟩,Z3353,(R (R (R Z4924 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R (R Z5205 u20 20) u84 84) u120 120),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1343,Z6664,Z1343,Z1343⟩,⟨(R (R Z2695 u84 84) u120 120),(R (R (R Z7723 u44 44) u94 94) u110 110),(R (R Z2695 u84 84) u120 120),(R (R Z2695 u84 84) u120 120)⟩,Z3737⟩,⟨⟨(R u79 Z557 79),(R Z5332 u103 103),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6943 u70 70),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R Z3015 u106 106),Z4144⟩,⟨⟨Z758,(R (R (R Z5847 u106 106) u112 112) u120 120),Z758,Z758⟩,⟨(R Z2133 u106 106),(R Z7125 u94 94),(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R Z3199 u54 54),(R Z4668 u106 106)⟩,⟨⟨(R Z1154 u24 24),(R Z6196 u98 98),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z7289 u110 110),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,Z3437,(R (R Z4972 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5061 u20 20) u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1277,(R Z6336 u110 110),Z1277,Z1277⟩,⟨(R u113 Z2530 113),(R (R Z7479 u44 44) u110 110),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3524⟩,⟨⟨Z406,(R (R Z5236 u20 20) u84 84),Z406,Z406⟩,⟨Z1407,(R Z6753 u94 94),Z1407,Z1407⟩,⟨(R u63 Z2815 63),(R Z7783 u110 110),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3823⟩,⟨⟨(R u79 Z646 79),Z5540,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z6996 u44 44) u70 70) u98 98),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z3086,(R (R (R Z4238 u20 20) u84 84) u112 112)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5956 u70 70),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2217,(R Z7183 u44 44),Z2217,Z2217⟩,(R u127 Z3256 127),(R (R (R Z4770 u20 20) u72 72) u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5111 u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1299,(R Z6476 u44 44),Z1299,Z1299⟩,⟨(R u118 (R u113 Z2568 113) 118),(R Z7629 u110 110),(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,Z3618⟩,⟨⟨Z459,(R (R (R Z5264 u20 20) u84 84) u112 112),Z459,Z459⟩,⟨Z1490,(R (R Z6859 u101 101) u110 110),Z1490,Z1490⟩,(R u113 Z2943 113),Z3868⟩,⟨⟨Z691,(R (R Z5635 u106 106) u120 120),Z691,Z691⟩,⟨(R u104 (R u100 Z1851 100) 104),Z7056,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,Z3115,Z4364⟩,⟨⟨Z961,(R Z6052 u70 70),Z961,Z961⟩,⟨Z2318,Z7221,Z2318,Z2318⟩,(R u127 Z3294 127),(R (R Z4887 u72 72) u106 106)⟩⟩,⟨⟨⟨Z139,(R (R Z5174 u106 106) u112 112),Z139,Z139⟩,⟨Z1324,Z6580,Z1324,Z1324⟩,⟨(R u113 Z2633 113),(R Z7681 u44 44),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3697⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R (R Z5300 u20 20) u84 84) u120 120),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1510,(R (R Z6912 u44 44) u70 70),Z1510,Z1510⟩,Z2989,(R (R Z4020 u72 72) u103 103)⟩,⟨⟨(R u15 Z741 15),(R (R Z5817 u103 103) u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2084,(R Z7107 u94 94),Z2084,Z2084⟩,(R u127 Z3154 127),Z4508⟩,⟨⟨Z1075,(R Z6132 u98 98),Z1075,Z1075⟩,⟨(R Z2369 u38 38),(R (R Z7253 u98 98) u110 110),(R Z2369 u38 38),(R Z2369 u38 38)⟩,Z3375,(R (R (R Z4932 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨Z249,(R (R (R Z5214 u20 20) u84 84) u103 103),Z249,Z249⟩,⟨Z1375,(R Z6688 u44 44),Z1375,Z1375⟩,⟨(R u49 Z2719 49),(R (R Z7729 u94 94) u110 110),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3756⟩,⟨⟨Z573,(R Z5356 u106 106),Z573,Z573⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6970 u70 70),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u63 Z3024 63),Z4172⟩,⟨⟨(R u15 Z762 15),(R (R Z5851 u106 106) u120 120),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2142,(R (R Z7133 u98 98) u110 110),Z2142,Z2142⟩,(R u118 Z3208 118),(R Z4696 u112 112)⟩,⟨⟨(R u88 Z1161 88),(R Z6216 u44 44),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R (R Z2479 u40 40) u44 44),(R (R Z7348 u44 44) u94 94),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,Z3458,(R Z4980 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z5029 u76 76) u103 103) u106 106),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R u88 (R Z1230 u84 84) 88) u120 120),Z6248,(R (R u88 (R Z1230 u84 84) 88) u120 120),(R (R u88 (R Z1230 u84 84) 88) u120 120)⟩,⟨(R u49 Z2515 49),(R Z7394 u110 110),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3467⟩,⟨⟨(R u15 Z308 15),(R (R Z5222 u20 20) u84 84),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1390,(R Z6716 u70 70),Z1390,Z1390⟩,⟨(R u113 Z2744 113),(R (R (R Z7744 u98 98) u101 101) u110 110),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3762⟩,⟨⟨(R Z588 u44 44),(R Z5408 u112 112),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1628 u24 24),(R Z6976 u70 70),(R Z1628 u24 24),(R Z1628 u24 24)⟩,(R u127 Z3050 127),(R (R Z4196 u20 20) u84 84)⟩,⟨⟨(R u15 Z767 15),(R (R Z5870 u112 112) u120 120),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2153,(R Z7159 u110 110),Z2153,Z2153⟩,(R u63 Z3238 63),(R Z4724 u120 120)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5068 u20 20) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1287,Z6416,Z1287,Z1287⟩,⟨(R u113 Z2535 113),Z7577,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3560⟩,⟨⟨(R u1 Z424 1),(R (R (R Z5244 u20 20) u84 84) u120 120),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1427,(R Z6782 u94 94),Z1427,Z1427⟩,⟨(R (R Z2855 u103 103) u120 120),(R Z7836 u44 44),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩,Z3832⟩,⟨⟨(R u79 Z658 79),(R (R Z5568 u106 106) u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1736 u36 36),(R (R Z7031 u70 70) u110 110),(R Z1736 u36 36),(R Z1736 u36 36)⟩,Z3101,(R (R (R Z4244 u20 20) u84 84) u120 120)⟩,⟨⟨(R Z888 u20 20),(R Z5992 u98 98),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z2238,(R Z7192 u98 98),Z2238,Z2238⟩,(R u63 Z3265 63),(R (R (R Z4778 u20 20) u72 72) u84 84)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5131 u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1304,(R Z6512 u94 94),Z1304,Z1304⟩,⟨(R u113 Z2576 113),(R (R Z7639 u94 94) u110 110),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3637⟩,⟨⟨Z478,(R (R (R Z5286 u20 20) u84 84) u103 103),Z478,Z478⟩,⟨(R Z1496 u94 94),(R Z6884 u70 70),(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R u113 Z2955 113),Z3880⟩,⟨⟨Z697,(R Z5692 u106 106),Z697,Z697⟩,⟨(R u100 (R Z1868 u98 98) 100),(R Z7064 u110 110),(R u100 (R Z1868 u98 98) 100),(R u100 (R Z1868 u98 98) 100)⟩,Z3120,Z4420⟩,⟨⟨(R Z967 u84 84),(R Z6080 u70 70),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z2345 u101 101) u110 110),(R Z7227 u94 94),(R (R Z2345 u101 101) u110 110),(R (R Z2345 u101 101) u110 110)⟩,Z3320,(R Z4910 u76 76)⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(R Z5189 u112 112),(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨(R Z1335 u94 94),(R Z6608 u101 101),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2647,(R (R (R Z7692 u44 44) u94 94) u98 98),Z2647,Z2647⟩,Z3716⟩,⟨⟨(R u15 Z524 15),(R (R Z5306 u20 20) u84 84),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1515,(R (R Z6921 u70 70) u94 94),Z1515,Z1515⟩,Z2998,(R (R (R Z4056 u20 20) u76 76) u84 84)⟩,⟨⟨(R u79 Z747 79),(R Z5838 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2102,Z7115,Z2102,Z2102⟩,(R u127 Z3166 127),(R Z4644 u103 103)⟩,⟨⟨Z1093,(R Z6156 u110 110),Z1093,Z1093⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7278 u44 44),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3399,(R Z4938 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5047 u76 76) u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1235,Z6272,Z1235,Z1235⟩,⟨(R u49 Z2520 49),(R (R Z7434 u94 94) u98 98),(R u49 Z2520 49),(R u49 Z2520 49)⟩,Z3495⟩,⟨⟨(R u15 Z320 15),(R (R (R Z5228 u20 20) u84 84) u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1395,(R (R Z6726 u44 44) u70 70),Z1395,Z1395⟩,⟨(R u118 (R u102 Z2796 102) 118),(R Z7758 u98 98),(R u118 (R u102 Z2796 102) 118),(R u118 (R u102 Z2796 102) 118)⟩,Z3771⟩,⟨⟨Z618,Z5519,Z618,Z618⟩,⟨(R u88 Z1649 88),(R Z6981 u70 70),(R u88 Z1649 88),(R u88 Z1649 88)⟩,(R u127 Z3061 127),(R (R Z4208 u20 20) u84 84)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5890,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2159 u44 44),(R Z7166 u44 44),(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R u127 Z3249 127),(R (R Z4735 u72 72) u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5072 u20 20) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1292,(R Z6436 u110 110),Z1292,Z1292⟩,⟨Z2541,(R Z7587 u94 94),Z2541,Z2541⟩,Z3578⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5251 u20 20) u84 84) u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1444 u76 76) u84 84),Z6817,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R (R (R Z2885 u24 24) u40 40) u54 54),(R (R Z7845 u44 44) u110 110),(R (R (R Z2885 u24 24) u40 40) u54 54),(R (R (R Z2885 u24 24) u40 40) u54 54)⟩,Z3848⟩,⟨⟨Z671,Z5580,Z671,Z671⟩,⟨(R Z1788 u36 36),Z7041,(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z3108,Z4320⟩,⟨⟨(R Z913 u84 84),(R Z6012 u44 44),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),Z7199,(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,(R u63 Z3269 63),(R (R (R Z4783 u20 20) u72 72) u84 84)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5141 u106 106),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1308,(R (R Z6540 u98 98) u101 101),Z1308,Z1308⟩,⟨(R u49 Z2597 49),(R Z7651 u98 98),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3649⟩,⟨⟨Z484,(R (R (R Z5292 u20 20) u84 84) u106 106),Z484,Z484⟩,⟨Z1503,(R (R Z6896 u44 44) u70 70),Z1503,Z1503⟩,Z2965,Z3885⟩,⟨⟨(R (R (R Z721 u70 70) u94 94) u110 110),(R Z5733 u106 106),(R (R (R Z721 u70 70) u94 94) u110 110),(R (R (R Z721 u70 70) u94 94) u110 110)⟩,⟨(R Z1894 u38 38),(R Z7077 u44 44),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u63 Z3127 63),Z4452⟩,⟨⟨Z1048,(R Z6100 u70 70),Z1048,Z1048⟩,⟨Z2354,(R (R Z7238 u94 94) u98 98),Z2354,Z2354⟩,Z3327,(R (R (R Z4921 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R (R Z5200 u20 20) u84 84) u103 103),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1339 u94 94),(R Z6628 u101 101),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R Z2673 u20 20) u36 36),(R (R Z7701 u94 94) u110 110),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,Z3724⟩,⟨⟨(R u79 Z551 79),(R (R (R Z5310 u20 20) u84 84) u120 120),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1519,(R Z6940 u70 70),Z1519,Z1519⟩,(R Z3012 u106 106),Z4132⟩,⟨⟨(R u79 Z751 79),(R (R Z5844 u106 106) u120 120),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2121,(R (R Z7120 u94 94) u101 101),Z2121,Z2121⟩,Z3189,(R Z4656 u106 106)⟩,⟨⟨(R u118 (R u88 Z1115 88) 118),Z6184,(R u118 (R u88 Z1115 88) 118),(R u118 (R u88 Z1115 88) 118)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7284 u44 44),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3432,(R Z4951 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5058 u20 20) u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1262,(R Z6312 u98 98),Z1262,Z1262⟩,⟨(R u113 Z2527 113),(R Z7441 u94 94),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3506⟩,⟨⟨Z364,(R (R (R Z5232 u20 20) u84 84) u120 120),Z364,Z364⟩,⟨Z1401,(R Z6743 u44 44),Z1401,Z1401⟩,⟨(R (R u118 Z2801 118) u120 120),(R (R Z7763 u98 98) u110 110),(R (R u118 Z2801 118) u120 120),(R (R u118 Z2801 118) u120 120)⟩,Z3799⟩,⟨⟨(R u15 Z622 15),Z5531,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6989 u70 70) u94 94),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z3071,(R (R (R Z4228 u20 20) u84 84) u106 106)⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z5930,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z2210 u44 44),(R Z7177 u94 94),(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R u127 Z3253 127),(R (R (R Z4751 u20 20) u72 72) u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5103,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1296,(R Z6456 u98 98),Z1296,Z1296⟩,⟨(R u49 Z2549 49),Z7622,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3614⟩,⟨⟨(R u65 Z449 65),(R (R (R Z5260 u20 20) u84 84) u103 103),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1452,(R Z6842 u98 98),Z1452,Z1452⟩,(R u49 Z2930 49),Z3861⟩,⟨⟨Z688,Z5606,Z688,Z688⟩,⟨(R Z1817 u103 103),(R Z7048 u44 44),(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z3112,Z4352⟩,⟨⟨(R Z940 u20 20),(R Z6032 u70 70),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2302,(R Z7217 u98 98),Z2302,Z2302⟩,(R u63 Z3273 63),(R (R Z4852 u72 72) u106 106)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5165 u103 103) u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1318,(R Z6560 u98 98),Z1318,Z1318⟩,⟨(R u113 Z2622 113),Z7677,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3680⟩,⟨⟨(R Z506 u76 76),(R (R (R Z5296 u20 20) u84 84) u106 106),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1507,(R (R Z6906 u70 70) u94 94),Z1507,Z1507⟩,Z2984,(R (R (R Z3982 u20 20) u72 72) u84 84)⟩,⟨⟨(R u15 Z727 15),Z5746,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z2001 u40 40),(R Z7102 u44 44),(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R u127 Z3151 127),Z4492⟩,⟨⟨Z1071,(R Z6125 u94 94),Z1071,Z1071⟩,⟨Z2361,(R Z7247 u94 94),Z2361,Z2361⟩,Z3357,(R (R (R Z4926 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z5206 u20 20) u84 84),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1364,Z6672,Z1364,Z1364⟩,⟨Z2700,(R (R Z7724 u44 44) u94 94),Z2700,Z2700⟩,Z3741⟩,⟨⟨(R Z562 u76 76),(R Z5333 u106 106),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6945 u70 70),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R Z3016 u106 106),(R Z4161 u106 106)⟩,⟨⟨(R u15 Z759 15),(R (R Z5848 u106 106) u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z2134 u106 106),(R Z7127 u94 94),(R Z2134 u106 106),(R Z2134 u106 106)⟩,Z3200,(R Z4672 u106 106)⟩,⟨⟨(R u88 Z1156 88),Z6200,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R (R Z2476 u40 40) u44 44),Z7291,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,Z3439,(R Z4974 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5062 u20 20) u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1282,Z6348,Z1282,Z1282⟩,⟨(R u113 Z2531 113),(R Z7485 u110 110),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3536⟩,⟨⟨(R u1 Z414 1),(R (R (R Z5240 u20 20) u84 84) u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1410,(R Z6754 u98 98),Z1410,Z1410⟩,⟨(R u63 Z2820 63),(R Z7793 u110 110),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3826⟩,⟨⟨(R u79 Z647 79),Z5541,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z6997 u70 70) u98 98) u110 110),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R Z3094 u44 44),(R (R (R Z4240 u20 20) u84 84) u112 112)⟩,⟨⟨Z864,Z5960,Z864,Z864⟩,⟨Z2219,(R Z7184 u110 110),Z2219,Z2219⟩,(R u127 Z3257 127),(R (R (R Z4771 u20 20) u72 72) u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5112 u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1300,Z6484,Z1300,Z1300⟩,⟨(R u113 Z2569 113),(R (R Z7633 u94 94) u98 98),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3619⟩,⟨⟨Z462,(R (R (R Z5265 u20 20) u84 84) u120 120),Z462,Z462⟩,⟨Z1491,(R Z6870 u110 110),Z1491,Z1491⟩,(R u113 Z2946 113),Z3873⟩,⟨⟨Z693,(R Z5656 u106 106),Z693,Z693⟩,⟨(R u100 Z1853 100),(R Z7057 u94 94),(R u100 Z1853 100),(R u100 Z1853 100)⟩,Z3116,Z4372⟩,⟨⟨Z962,(R Z6056 u70 70),Z962,Z962⟩,⟨Z2340,(R Z7222 u44 44),Z2340,Z2340⟩,(R u127 Z3297 127),(R (R Z4888 u72 72) u106 106)⟩⟩,⟨⟨⟨Z141,(R (R Z5175 u106 106) u120 120),Z141,Z141⟩,⟨Z1328,(R Z6584 u44 44),Z1328,Z1328⟩,⟨(R u113 Z2634 113),(R Z7682 u110 110),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3699⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z5301 u20 20) u84 84),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1511,(R (R Z6913 u70 70) u110 110),Z1511,Z1511⟩,Z2990,(R (R Z4024 u72 72) u106 106)⟩,⟨⟨(R u79 Z742 79),(R (R Z5818 u103 103) u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2089,(R Z7108 u98 98),Z2089,Z2089⟩,(R u127 Z3162 127),(R (R Z4624 u103 103) u106 106)⟩,⟨⟨Z1076,Z6136,Z1076,Z1076⟩,⟨(R Z2370 u38 38),(R Z7254 u98 98),(R Z2370 u38 38),(R Z2370 u38 38)⟩,Z3378,(R (R (R (R Z4933 u20 20) u76 76) u84 84) u112 112)⟩⟩,⟨⟨⟨Z258,(R (R (R Z5215 u20 20) u84 84) u106 106),Z258,Z258⟩,⟨Z1376,(R Z6692 u110 110),Z1376,Z1376⟩,⟨(R Z2724 u54 54),(R (R Z7733 u98 98) u101 101),(R Z2724 u54 54),(R Z2724 u54 54)⟩,Z3758⟩,⟨⟨Z576,(R Z5359 u112 112),Z576,Z576⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6971 u70 70) u94 94),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u63 Z3025 63),(R Z4176 u112 112)⟩,⟨⟨(R u15 Z763 15),(R Z5852 u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2143,(R Z7136 u98 98),Z2143,Z2143⟩,(R u118 Z3214 118),Z4704⟩,⟨⟨(R u88 Z1162 88),(R Z6220 u110 110),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u49 Z2509 49),(R Z7356 u98 98),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3460,(R Z4989 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5037 u76 76) u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R u88 (R (R Z1231 u72 72) u84 84) 88) u120 120),(R Z6256 u98 98),(R (R u88 (R (R Z1231 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1231 u72 72) u84 84) 88) u120 120)⟩,⟨(R u49 Z2516 49),Z7422,(R u49 Z2516 49),(R u49 Z2516 49)⟩,Z3488⟩,⟨⟨(R u15 Z309 15),(R (R Z5223 u20 20) u84 84),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1392,(R Z6719 u70 70),Z1392,Z1392⟩,⟨(R u118 (R u102 Z2787 102) 118),(R (R Z7754 u44 44) u98 98),(R u118 (R u102 Z2787 102) 118),(R u118 (R u102 Z2787 102) 118)⟩,Z3763⟩,⟨⟨(R Z589 u44 44),(R Z5486 u103 103),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1629,(R (R Z6977 u44 44) u70 70),Z1629,Z1629⟩,(R u127 Z3051 127),(R (R Z4198 u20 20) u84 84)⟩,⟨⟨(R u15 Z768 15),Z5874,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2154,Z7162,Z2154,Z2154⟩,(R u63 Z3241 63),Z4732⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5069 u20 20) u84 84) u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1288,(R Z6420 u101 101),Z1288,Z1288⟩,⟨(R u113 Z2537 113),(R (R Z7578 u94 94) u98 98),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3566⟩,⟨⟨(R u1 Z426 1),(R (R Z5245 u20 20) u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1433,(R Z6788 u44 44),Z1433,Z1433⟩,⟨(R (R (R Z2882 u24 24) u40 40) u54 54),(R Z7837 u110 110),(R (R (R Z2882 u24 24) u40 40) u54 54),(R (R (R Z2882 u24 24) u40 40) u54 54)⟩,Z3842⟩,⟨⟨(R u79 Z659 79),(R (R Z5569 u106 106) u120 120),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1737 u38 38),(R Z7035 u70 70),(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z3105,(R (R Z4248 u20 20) u84 84)⟩,⟨⟨Z889,Z5996,Z889,Z889⟩,⟨Z2240,Z7196,Z2240,Z2240⟩,(R u63 Z3266 63),(R (R (R (R Z4780 u20 20) u72 72) u84 84) u112 112)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5133,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1305,(R (R Z6520 u94 94) u110 110),Z1305,Z1305⟩,⟨Z2594,(R Z7642 u94 94),Z2594,Z2594⟩,Z3639⟩,⟨⟨Z481,(R (R (R (R Z5288 u20 20) u84 84) u103 103) u112 112),Z481,Z481⟩,⟨(R Z1497 u94 94),(R Z6889 u70 70),(R Z1497 u94 94),(R Z1497 u94 94)⟩,(R u113 Z2956 113),Z3881⟩,⟨⟨(R (R Z718 u70 70) u94 94),Z5701,(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨Z1885,Z7067,Z1885,Z1885⟩,Z3121,Z4424⟩,⟨⟨Z969,(R (R Z6084 u44 44) u70 70),Z969,Z969⟩,⟨Z2349,(R Z7233 u44 44),Z2349,Z2349⟩,Z3324,(R Z4916 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R (R Z5194 u20 20) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R Z1336 u94 94),(R (R Z6612 u44 44) u101 101),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R Z2670 u20 20) u36 36),(R (R (R Z7693 u94 94) u98 98) u110 110),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,Z3718⟩,⟨⟨(R u15 Z525 15),(R (R (R (R Z5307 u20 20) u84 84) u112 112) u120 120),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1516,(R (R Z6927 u44 44) u70 70),Z1516,Z1516⟩,Z3002,(R (R Z4096 u76 76) u106 106)⟩,⟨⟨(R u79 Z748 79),(R (R Z5839 u106 106) u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2104,Z7117,Z2104,Z2104⟩,Z3175,(R Z4650 u106 106)⟩,⟨⟨(R u88 Z1103 88),Z6160,(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7279 u110 110),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3417,(R (R Z4944 u76 76) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5050 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1236,(R Z6276 u44 44),Z1236,Z1236⟩,⟨(R u49 Z2524 49),(R (R Z7436 u94 94) u101 101),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3496⟩,⟨⟨(R u79 Z340 79),(R (R Z5229 u20 20) u84 84),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1397,(R (R Z6727 u70 70) u110 110),Z1397,Z1397⟩,⟨(R u118 Z2797 118),(R (R (R Z7759 u44 44) u98 98) u110 110),(R u118 Z2797 118),(R u118 Z2797 118)⟩,Z3773⟩,⟨⟨(R u15 Z619 15),Z5521,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u88 Z1650 88),(R (R (R Z6982 u70 70) u94 94) u98 98),(R u88 Z1650 88),(R u88 Z1650 88)⟩,(R u127 Z3062 127),(R (R Z4212 u20 20) u84 84)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5914 u98 98),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2189,(R Z7167 u110 110),Z2189,Z2189⟩,(R u127 Z3250 127),(R (R Z4740 u72 72) u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5081 u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1293,Z6440,Z1293,Z1293⟩,⟨(R u49 Z2543 49),(R (R Z7592 u44 44) u98 98),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3593⟩,⟨⟨(R u65 Z441 65),(R (R (R Z5254 u20 20) u84 84) u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z6824 u44 44),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2912,(R Z7850 u110 110),Z2912,Z2912⟩,Z3854⟩,⟨⟨Z678,(R Z5583 u112 112),Z678,Z678⟩,⟨(R Z1789 u36 36),(R Z7042 u94 94),(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z3109,(R Z4340 u103 103)⟩,⟨⟨(R Z914 u84 84),(R Z6016 u110 110),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z2295,Z7201,Z2295,Z2295⟩,(R u63 Z3270 63),(R (R Z4819 u72 72) u106 106)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5143,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1311,(R Z6548 u98 98),Z1311,Z1311⟩,⟨(R u49 Z2598 49),(R Z7655 u44 44),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3661⟩,⟨⟨Z485,(R (R (R Z5293 u20 20) u84 84) u106 106),Z485,Z485⟩,⟨Z1504,(R Z6901 u70 70),Z1504,Z1504⟩,Z2977,Z3886⟩,⟨⟨(R (R (R Z722 u70 70) u94 94) u110 110),(R (R Z5734 u106 106) u112 112),(R (R (R Z722 u70 70) u94 94) u110 110),(R (R (R Z722 u70 70) u94 94) u110 110)⟩,⟨(R Z1896 u38 38),(R Z7096 u94 94),(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R u63 Z3128 63),(R Z4456 u112 112)⟩,⟨⟨Z1051,Z6108,Z1051,Z1051⟩,⟨Z2355,(R (R Z7243 u44 44) u94 94),Z2355,Z2355⟩,Z3328,(R (R (R Z4922 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R (R Z5201 u20 20) u84 84) u106 106),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1340 u94 94),(R Z6656 u44 44),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u100 Z2681 100),(R Z7720 u94 94),(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3733⟩,⟨⟨(R u79 Z555 79),(R (R (R Z5311 u20 20) u84 84) u120 120),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1520,(R (R Z6941 u44 44) u70 70),Z1520,Z1520⟩,Z3013,Z4136⟩,⟨⟨(R u79 Z753 79),(R Z5845 u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z2130 u106 106),(R (R Z7123 u44 44) u94 94),(R Z2130 u106 106),(R Z2130 u106 106)⟩,Z3196,(R (R Z4657 u106 106) u112 112)⟩,⟨⟨Z1129,Z6188,Z1129,Z1129⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7286 u44 44),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3434,(R Z4966 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5059 u20 20) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1265,Z6316,Z1265,Z1265⟩,⟨(R u113 Z2528 113),(R (R Z7448 u44 44) u98 98),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3517⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z5233 u20 20) u84 84),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1404,Z6749,Z1404,Z1404⟩,⟨Z2806,(R (R Z7765 u98 98) u110 110),Z2806,Z2806⟩,Z3800⟩,⟨⟨(R u15 Z634 15),(R Z5535 u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6991 u70 70) u94 94),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z3073,(R (R Z4232 u20 20) u84 84)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5938 u110 110),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2212 u44 44),(R Z7178 u98 98),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u127 Z3254 127),(R (R Z4761 u72 72) u106 106)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5104,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1297,Z6460,Z1297,Z1297⟩,⟨(R u49 Z2550 49),(R (R Z7623 u44 44) u110 110),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3615⟩,⟨⟨(R u65 Z450 65),(R (R (R Z5261 u20 20) u84 84) u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1470,(R (R Z6844 u98 98) u110 110),Z1470,Z1470⟩,(R u49 Z2932 49),Z3863⟩,⟨⟨Z689,(R (R Z5625 u103 103) u106 106),Z689,Z689⟩,⟨(R u104 (R u100 Z1849 100) 104),(R Z7049 u110 110),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,Z3113,(R Z4356 u112 112)⟩,⟨⟨(R Z941 u20 20),(R Z6036 u70 70),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2303,Z7218,Z2303,Z2303⟩,(R u63 Z3274 63),(R (R Z4884 u72 72) u106 106)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5166 u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1322,(R Z6568 u98 98),Z1322,Z1322⟩,⟨(R u113 Z2624 113),(R (R Z7678 u44 44) u110 110),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3686⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R (R Z5297 u20 20) u84 84) u106 106),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1508,(R (R Z6907 u70 70) u98 98),Z1508,Z1508⟩,Z2986,(R (R (R Z3984 u20 20) u72 72) u84 84)⟩,⟨⟨(R u15 Z731 15),(R Z5749 u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z2002 u40 40),(R Z7103 u110 110),(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R u127 Z3152 127),Z4496⟩,⟨⟨Z1072,(R Z6127 u94 94),Z1072,Z1072⟩,⟨Z2364,(R Z7251 u98 98),Z2364,Z2364⟩,Z3359,(R (R (R (R Z4929 u20 20) u76 76) u84 84) u103 103)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5207 u20 20) u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1366,(R (R Z6676 u44 44) u110 110),Z1366,Z1366⟩,⟨(R u49 Z2712 49),(R (R Z7726 u44 44) u94 94),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3745⟩,⟨⟨Z567,(R Z5336 u112 112),Z567,Z567⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6959 u70 70),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R Z3017 u106 106),(R Z4164 u106 106)⟩,⟨⟨(R u15 Z760 15),(R (R Z5849 u106 106) u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2135,(R Z7131 u98 98),Z2135,Z2135⟩,(R Z3201 u54 54),(R Z4680 u112 112)⟩,⟨⟨(R u88 Z1158 88),(R Z6204 u101 101),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2477 u44 44),(R Z7296 u94 94),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3452,(R (R Z4975 u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z5065 u20 20) u84 84) u103 103),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1283,Z6404,Z1283,Z1283⟩,⟨(R u113 Z2532 113),Z7487,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3553⟩,⟨⟨(R u1 Z415 1),(R (R Z5241 u20 20) u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1413,(R Z6759 u44 44),Z1413,Z1413⟩,⟨(R u63 Z2826 63),(R (R Z7804 u101 101) u110 110),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3829⟩,⟨⟨(R u79 Z648 79),(R (R Z5559 u103 103) u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z7005 u70 70) u110 110),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,(R Z3096 u44 44),(R (R (R Z4241 u20 20) u84 84) u120 120)⟩,⟨⟨(R Z885 u20 20),Z5964,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z2229,Z7187,Z2229,Z2229⟩,(R u127 Z3258 127),(R (R (R Z4772 u20 20) u72 72) u84 84)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5114,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1301,(R (R Z6496 u94 94) u98 98),Z1301,Z1301⟩,⟨(R u113 Z2571 113),(R (R Z7635 u94 94) u101 101),(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3620⟩,⟨⟨Z471,(R (R Z5266 u20 20) u84 84),Z471,Z471⟩,⟨Z1492,Z6873,Z1492,Z1492⟩,(R u113 Z2947 113),Z3874⟩,⟨⟨Z694,(R Z5659 u112 112),Z694,Z694⟩,⟨(R u104 (R u100 Z1861 100) 104),(R Z7058 u98 98),(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,Z3117,Z4400⟩,⟨⟨(R Z964 u84 84),(R (R Z6060 u70 70) u94 94),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z2342 u101 101) u110 110),(R Z7223 u110 110),(R (R Z2342 u101 101) u110 110),(R (R Z2342 u101 101) u110 110)⟩,(R (R Z3316 u112 112) u120 120),(R Z4897 u72 72)⟩⟩,⟨⟨⟨Z146,(R Z5177 u106 106),Z146,Z146⟩,⟨Z1329,(R Z6588 u110 110),Z1329,Z1329⟩,⟨(R u113 Z2635 113),(R Z7684 u110 110),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3701⟩,⟨⟨Z512,(R (R Z5302 u20 20) u84 84),Z512,Z512⟩,⟨Z1512,(R Z6914 u70 70),Z1512,Z1512⟩,Z2991,(R Z4028 u72 72)⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5819 u103 103) u106 106) u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2090,(R Z7110 u101 101),Z2090,Z2090⟩,(R u127 Z3163 127),(R Z4628 u103 103)⟩,⟨⟨Z1081,(R Z6140 u101 101),Z1081,Z1081⟩,⟨(R Z2373 u38 38),(R Z7256 u98 98),(R Z2373 u38 38),(R Z2373 u38 38)⟩,Z3380,(R (R (R (R Z4934 u20 20) u76 76) u84 84) u120 120)⟩⟩,⟨⟨⟨Z261,(R (R (R Z5218 u20 20) u84 84) u112 112),Z261,Z261⟩,⟨Z1382,(R Z6700 u110 110),Z1382,Z1382⟩,⟨(R u118 (R u113 Z2727 113) 118),(R Z7735 u98 98),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,Z3759⟩,⟨⟨Z577,(R Z5366 u106 106),Z577,Z577⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6972 u70 70) u98 98),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u63 Z3037 63),Z4184⟩,⟨⟨(R u15 Z764 15),(R Z5853 u112 112),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2144,(R Z7141 u110 110),Z2144,Z2144⟩,(R (R Z3226 u94 94) u110 110),(R (R Z4712 u112 112) u120 120)⟩,⟨⟨(R u88 Z1165 88),Z6224,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u49 Z2510 49),(R (R Z7358 u98 98) u110 110),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3463,(R (R Z5004 u76 76) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z5038 u76 76) u106 106) u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R u88 (R (R Z1233 u72 72) u84 84) 88) u120 120),Z6260,(R (R u88 (R (R Z1233 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1233 u72 72) u84 84) 88) u120 120)⟩,⟨(R u49 Z2517 49),(R Z7423 u94 94),(R u49 Z2517 49),(R u49 Z2517 49)⟩,Z3489⟩,⟨⟨(R u15 Z315 15),(R (R Z5224 u20 20) u84 84),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1393,(R (R Z6720 u70 70) u94 94),Z1393,Z1393⟩,⟨(R u118 Z2788 118),(R (R Z7755 u98 98) u110 110),(R u118 Z2788 118),(R u118 Z2788 118)⟩,Z3764⟩,⟨⟨(R Z590 u44 44),(R Z5492 u106 106),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1630 u24 24),(R (R Z6978 u70 70) u110 110),(R Z1630 u24 24),(R Z1630 u24 24)⟩,(R u127 Z3056 127),(R (R Z4200 u20 20) u84 84)⟩,⟨⟨(R u79 Z787 79),Z5882,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2155,(R (R Z7163 u44 44) u110 110),Z2155,Z2155⟩,(R u63 Z3247 63),(R (R Z4733 u72 72) u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5070 u20 20) u84 84) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1289,Z6428,Z1289,Z1289⟩,⟨(R u113 Z2538 113),(R (R Z7583 u44 44) u94 94),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3572⟩,⟨⟨(R u65 Z434 65),(R (R Z5246 u20 20) u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z6789 u110 110),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R (R (R Z2883 u24 24) u40 40) u54 54),(R Z7839 u110 110),(R (R (R Z2883 u24 24) u40 40) u54 54),(R (R (R Z2883 u24 24) u40 40) u54 54)⟩,Z3843⟩,⟨⟨(R u79 Z660 79),(R Z5571 u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1765,Z7038,Z1765,Z1765⟩,Z3106,(R (R Z4252 u20 20) u84 84)⟩,⟨⟨(R Z911 u84 84),(R Z6000 u101 101),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z2241,(R Z7197 u44 44),Z2241,Z2241⟩,(R u63 Z3267 63),(R (R (R (R Z4781 u20 20) u72 72) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z5134 u112 112),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1306,(R Z6524 u94 94),Z1306,Z1306⟩,⟨(R u49 Z2595 49),(R (R Z7647 u44 44) u98 98),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3641⟩,⟨⟨Z482,(R (R (R Z5290 u20 20) u84 84) u103 103),Z482,Z482⟩,⟨Z1501,(R (R Z6890 u70 70) u94 94),Z1501,Z1501⟩,(R u113 Z2958 113),Z3883⟩,⟨⟨(R (R Z719 u70 70) u110 110),(R Z5704 u112 112),(R (R Z719 u70 70) u110 110),(R (R Z719 u70 70) u110 110)⟩,⟨Z1887,Z7070,Z1887,Z1887⟩,Z3122,(R Z4440 u103 103)⟩,⟨⟨Z1025,(R (R Z6088 u70 70) u110 110),Z1025,Z1025⟩,⟨Z2351,(R Z7234 u110 110),Z2351,Z2351⟩,Z3325,(R (R Z4917 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z5195 u20 20) u84 84),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1337 u94 94),(R (R Z6616 u101 101) u110 110),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R (R Z2671 u20 20) u36 36),(R (R Z7694 u94 94) u98 98),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,Z3719⟩,⟨⟨(R u15 Z531 15),(R (R (R Z5308 u20 20) u84 84) u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1517,(R Z6934 u70 70),Z1517,Z1517⟩,Z3004,(R (R Z4108 u76 76) u112 112)⟩,⟨⟨(R u79 Z749 79),(R Z5842 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2107,(R (R Z7118 u94 94) u98 98),Z2107,Z2107⟩,Z3177,(R Z4652 u106 106)⟩,⟨⟨(R u118 (R u88 Z1106 88) 118),Z6168,(R u118 (R u88 Z1106 88) 118),(R u118 (R u88 Z1106 88) 118)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7282,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3418,(R (R Z4948 u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5053 u76 76) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1259,(R Z6280 u110 110),Z1259,Z1259⟩,⟨(R u113 Z2525 113),(R (R Z7439 u44 44) u94 94),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3498⟩,⟨⟨(R u79 Z343 79),(R (R Z5230 u20 20) u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1398,Z6736,Z1398,Z1398⟩,⟨(R u118 (R u102 Z2798 102) 118),(R (R Z7760 u44 44) u98 98),(R u118 (R u102 Z2798 102) 118),(R u118 (R u102 Z2798 102) 118)⟩,Z3793⟩,⟨⟨(R u15 Z620 15),(R Z5525 u106 106),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R Z1655 u94 94),(R (R (R Z6987 u44 44) u70 70) u94 94),(R Z1655 u94 94),(R Z1655 u94 94)⟩,(R u127 Z3063 127),(R (R (R Z4222 u20 20) u84 84) u103 103)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5918,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2203,(R Z7169 u110 110),Z2203,Z2203⟩,(R u127 Z3251 127),(R (R Z4746 u72 72) u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5083,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1294,Z6448,Z1294,Z1294⟩,⟨(R u49 Z2544 49),(R (R Z7593 u98 98) u110 110),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3596⟩,⟨⟨(R u65 Z446 65),(R (R (R Z5255 u20 20) u84 84) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1446 u76 76) u84 84),(R (R Z6834 u44 44) u94 94),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,(R u49 Z2920 49),Z3858⟩,⟨⟨Z679,(R Z5585 u120 120),Z679,Z679⟩,⟨(R u100 Z1799 100),(R Z7043 u98 98),(R u100 Z1799 100),(R u100 Z1799 100)⟩,Z3110,(R Z4344 u106 106)⟩,⟨⟨Z915,Z6020,Z915,Z915⟩,⟨Z2300,Z7215,Z2300,Z2300⟩,(R u63 Z3271 63),(R (R Z4822 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5144 u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1316,(R (R Z6552 u44 44) u98 98),Z1316,Z1316⟩,⟨(R u49 Z2610 49),(R (R Z7662 u44 44) u101 101),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3666⟩,⟨⟨Z491,(R (R (R (R Z5294 u20 20) u84 84) u106 106) u112 112),Z491,Z491⟩,⟨Z1505,(R Z6904 u70 70),Z1505,Z1505⟩,Z2978,(R (R Z3976 u72 72) u76 76)⟩,⟨⟨(R (R (R Z723 u70 70) u94 94) u110 110),(R (R Z5735 u106 106) u120 120),(R (R (R Z723 u70 70) u94 94) u110 110),(R (R (R Z723 u70 70) u94 94) u110 110)⟩,⟨Z1989,(R Z7097 u98 98),Z1989,Z1989⟩,(R u63 Z3138 63),Z4468⟩,⟨⟨Z1058,Z6120,Z1058,Z1058⟩,⟨Z2358,(R (R Z7244 u94 94) u110 110),Z2358,Z2358⟩,Z3352,(R (R (R Z4923 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R (R Z5204 u20 20) u84 84) u112 112),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1341,(R Z6660 u110 110),Z1341,Z1341⟩,⟨(R u100 Z2687 100),(R Z7722 u94 94),(R u100 Z2687 100),(R u100 Z2687 100)⟩,Z3735⟩,⟨⟨(R u79 Z556 79),(R (R Z5312 u20 20) u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z6942 u70 70) u110 110),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R Z3014 u106 106),Z4140⟩,⟨⟨(R u79 Z757 79),(R Z5846 u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z2131 u106 106),(R (R Z7124 u94 94) u110 110),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R Z3198 u54 54),(R (R Z4660 u106 106) u112 112)⟩,⟨⟨(R Z1153 u24 24),(R Z6192 u94 94),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2470,(R Z7287 u110 110),Z2470,Z2470⟩,Z3436,(R Z4968 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5060 u20 20) u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1268,(R Z6320 u101 101),Z1268,Z1268⟩,⟨(R u113 Z2529 113),(R (R Z7449 u98 98) u110 110),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3521⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z5234 u20 20) u84 84),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1406,Z6751,Z1406,Z1406⟩,⟨(R u63 Z2814 63),(R Z7767 u98 98),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3808⟩,⟨⟨(R u79 Z645 79),(R Z5538 u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6992 u70 70) u98 98),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z3082,(R (R Z4236 u20 20) u84 84)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5942,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2214 u44 44),Z7182,(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u127 Z3255 127),(R (R (R Z4768 u20 20) u72 72) u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5108 u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1298,Z6472,Z1298,Z1298⟩,⟨(R u49 Z2551 49),(R Z7626 u44 44),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3616⟩,⟨⟨(R u65 Z452 65),(R (R Z5262 u20 20) u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1471,(R Z6847 u98 98),Z1471,Z1471⟩,(R u113 Z2940 113),Z3866⟩,⟨⟨Z690,(R (R Z5634 u106 106) u112 112),Z690,Z690⟩,⟨(R u104 (R u100 Z1850 100) 104),Z7052,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,Z3114,(R Z4360 u120 120)⟩,⟨⟨Z960,(R Z6040 u70 70),Z960,Z960⟩,⟨Z2304,(R Z7219 u101 101),Z2304,Z2304⟩,(R u127 Z3291 127),(R (R (R Z4885 u72 72) u106 106) u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5173 u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1323,(R Z6572 u101 101),Z1323,Z1323⟩,⟨(R u113 Z2632 113),(R Z7679 u44 44),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3688⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R (R Z5299 u20 20) u84 84) u112 112),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1509,(R Z6911 u70 70),Z1509,Z1509⟩,Z2988,(R Z4000 u72 72)⟩,⟨⟨(R u15 Z732 15),(R Z5751 u120 120),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2083,Z7106,Z2083,Z2083⟩,(R u127 Z3153 127),(R Z4500 u112 112)⟩,⟨⟨Z1074,(R Z6128 u94 94),Z1074,Z1074⟩,⟨Z2367,(R (R Z7252 u44 44) u98 98),Z2367,Z2367⟩,Z3372,(R (R (R (R Z4930 u20 20) u76 76) u84 84) u106 106)⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u101 101),(R (R Z5208 u20 20) u84 84),(R (R Z244 u70 70) u101 101),(R (R Z244 u70 70) u101 101)⟩,⟨Z1369,(R Z6680 u44 44),Z1369,Z1369⟩,⟨(R u49 Z2717 49),(R (R Z7727 u94 94) u110 110),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3746⟩,⟨⟨Z568,(R Z5337 u120 120),Z568,Z568⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z6960 u70 70) u94 94),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,Z3018,Z4168⟩,⟨⟨(R u15 Z761 15),(R (R Z5850 u106 106) u120 120),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2141,(R (R Z7132 u44 44) u98 98),Z2141,Z2141⟩,(R Z3203 u54 54),(R Z4684 u120 120)⟩,⟨⟨(R u88 Z1159 88),Z6212,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2478 u40 40),(R Z7338 u44 44),(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3456,(R Z4977 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R (R Z5066 u20 20) u84 84) u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1285,(R Z6408 u94 94),Z1285,Z1285⟩,⟨(R u113 Z2533 113),(R Z7567 u94 94),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3557⟩,⟨⟨(R u1 Z421 1),(R (R Z5242 u20 20) u84 84),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1421,(R Z6760 u110 110),Z1421,Z1421⟩,⟨(R u127 Z2847 127),(R (R Z7814 u101 101) u110 110),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3830⟩,⟨⟨(R u79 Z656 79),(R Z5566 u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R (R Z7027 u44 44) u70 70) u110 110),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,Z3099,(R (R (R Z4242 u20 20) u84 84) u120 120)⟩,⟨⟨(R Z886 u20 20),Z5968,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z2236,Z7189,Z2236,Z2236⟩,(R u127 Z3259 127),(R (R (R (R Z4776 u20 20) u72 72) u84 84) u103 103)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5120 u106 106),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1302,(R Z6500 u94 94),Z1302,Z1302⟩,⟨(R u118 (R u113 Z2572 113) 118),(R Z7637 u94 94),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,Z3632⟩,⟨⟨Z472,(R (R Z5267 u20 20) u84 84),Z472,Z472⟩,⟨(R Z1494 u94 94),(R Z6875 u44 44),(R Z1494 u94 94),(R Z1494 u94 94)⟩,(R u113 Z2952 113),Z3875⟩,⟨⟨Z695,Z5662,Z695,Z695⟩,⟨(R u104 (R u100 Z1862 100) 104),Z7062,(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,Z3118,Z4404⟩,⟨⟨(R Z965 u84 84),(R (R Z6064 u70 70) u98 98),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R (R Z2343 u101 101) u110 110),Z7224,(R (R Z2343 u101 101) u110 110),(R (R Z2343 u101 101) u110 110)⟩,Z3317,(R (R (R Z4904 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z5183 u112 112),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1330,Z6592,Z1330,Z1330⟩,⟨(R u113 Z2636 113),(R (R (R Z7689 u94 94) u98 98) u101 101),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3703⟩,⟨⟨(R u15 Z518 15),(R (R (R Z5303 u20 20) u84 84) u112 112),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1513,(R Z6916 u70 70),Z1513,Z1513⟩,Z2992,(R (R Z4036 u72 72) u112 112)⟩,⟨⟨(R u79 Z744 79),(R (R Z5824 u103 103) u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2095,(R Z7113 u44 44),Z2095,Z2095⟩,(R u127 Z3164 127),(R Z4632 u103 103)⟩,⟨⟨Z1082,Z6148,Z1082,Z1082⟩,⟨(R Z2374 u38 38),(R Z7261 u110 110),(R Z2374 u38 38),(R Z2374 u38 38)⟩,Z3395,(R (R (R Z4935 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R Z269 u38 38),(R (R (R Z5219 u20 20) u84 84) u120 120),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1388,Z6708,Z1388,Z1388⟩,⟨(R u118 (R u113 Z2731 113) 118),(R (R Z7737 u98 98) u110 110),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,Z3760⟩,⟨⟨Z579,(R Z5369 u112 112),Z579,Z579⟩,⟨Z1606,(R Z6973 u70 70),Z1606,Z1606⟩,(R u127 Z3045 127),Z4188⟩,⟨⟨(R u15 Z765 15),(R Z5865 u112 112),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2145,(R (R Z7147 u44 44) u101 101),Z2145,Z2145⟩,(R u63 Z3234 63),(R Z4716 u112 112)⟩,⟨⟨Z1181,Z6232,Z1181,Z1181⟩,⟨(R u49 Z2511 49),(R Z7361 u98 98),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3464,(R (R Z5008 u76 76) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19717 ok19717)
