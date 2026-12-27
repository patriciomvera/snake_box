import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1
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
private def s25905 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109964249595948) (lf 57349) (lf 57349)) (node (lf 8633913991695749628042) (lf 8855364980474223640600) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12470512453668972421186) (lf 1117024657305698416) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 8658034753) (lf 765688910251900940) (lf 8658034753) (lf 8658034753))) (node (node (lf 9731907717) (lf 927848738507571264) (lf 9731907717) (lf 9731907717)) (node (lf 12617949362) (lf 95665833492524) (lf 12617949362) (lf 12617949362)) (node (lf 7315693605) (lf 6375899172) (lf 7315693605) (lf 7315693605)) (node (lf 3457327) (lf 1062942977795899428) (lf 3457327) (lf 3457327))) (node (node (lf 5570207763) (lf 98965710405648) (lf 5570207763) (lf 5570207763)) (node (lf 9224227824150620029082) (lf 95665833902126) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 13429788193594314358828) (lf 12818464836) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3473761) (lf 8560136020396645777450) (lf 3473761) (lf 3473761))) (node (node (lf 1269903) (lf 927820694115958800) (lf 1269903) (lf 1269903)) (node (lf 118210990497927) (lf 1080966173472718906) (lf 118210990497927) (lf 118210990497927)) (node (lf 2039929) (lf 6936741458422261956616) (lf 2039929) (lf 2039929)) (lf 900827137522073616))) (node (node (node (lf 1335431) (lf 878304193596047406) (lf 1335431) (lf 1335431)) (node (lf 25841409253391) (lf 6442811420) (lf 25841409253391) (lf 25841409253391)) (node (lf 2040023) (lf 74773166587912) (lf 2040023) (lf 2040023)) (node (lf 3178761) (lf 8707754992490189996044) (lf 3178761) (lf 3178761))) (node (node (lf 13624254603) (lf 1080973874818842696) (lf 13624254603) (lf 13624254603)) (node (lf 100617327796375) (lf 900822184887795756) (lf 100617327796375) (lf 100617327796375)) (node (lf 15638257863) (lf 129757338239012) (lf 15638257863) (lf 15638257863)) (node (lf 3473723) (lf 1062952873400696868) (lf 3473723) (lf 3473723))) (node (node (lf 14429659287) (lf 927820693310373904) (lf 14429659287) (lf 14429659287)) (node (lf 105565801365684) (lf 109963243110472) (lf 105565801365684) (lf 105565801365684)) (node (lf 16175194287) (lf 111057050419274) (lf 16175194287) (lf 16175194287)) (node (lf 3211631) (lf 8560199075189475590194) (lf 3211631) (lf 3211631))) (node (node (lf 6509830169) (lf 9150666003643397701648) (lf 6509830169) (lf 6509830169)) (node (lf 57729259986953) (lf 1116998268757950528) (lf 57729259986953) (lf 57729259986953)) (node (lf 2056315) (lf 828737106011947016) (lf 2056315) (lf 2056315)) (lf 107212584615960))) (node (node (node (lf 2483200005) (lf 109964250480712) (lf 2483200005) (lf 2483200005)) (node (lf 1433745) (lf 1116992771199516700) (lf 1433745) (lf 1433745)) (node (lf 1585337444088922144) (lf 747674510333100044) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3490073) (lf 891806189405683732) (lf 3490073) (lf 3490073))) (node (node (lf 1171471) (lf 10939531354) (lf 1171471) (lf 1171471)) (node (lf 12416639157) (lf 1117002666804314156) (lf 12416639157) (lf 12416639157)) (node (lf 132506789404873) (lf 1062940778773078054) (lf 132506789404873) (lf 132506789404873)) (node (lf 3342661) (lf 129750157590564) (lf 3342661) (lf 3342661))) (node (node (lf 10805780617) (lf 927840488949137424) (lf 10805780617) (lf 10805780617)) (node (lf 96718788228421268288241696) (lf 7896071254737473241142) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16175177961) (lf 6936606350433440595976) (lf 16175177961) (lf 16175177961)) (node (lf 3506553) (lf 8707908139066776682552) (lf 3506553) (lf 3506553))) (node (node (lf 1315106069726666786) (lf 1080947480969183256) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 1941707) (lf 963880279742267464) (lf 1941707) (lf 1941707)) (node (lf 14020102025499227619388) (lf 8707908112678497615880) (lf 14020102025499227619388) (lf 14020102025499227619388)) (lf 100066497314844))) (node (node (node (lf 13355901063) (lf 963877534855512118) (lf 13355901063) (lf 13355901063)) (node (lf 102816485367955) (lf 1117002666804314140) (lf 102816485367955) (lf 102816485367955)) (node (lf 1990887) (lf 12818350100) (lf 1990887) (lf 1990887)) (node (lf 3309861) (lf 1062977062656868372) (lf 3309861) (lf 3309861))) (node (node (lf 13892968591) (lf 684626310076760080) (lf 13892968591) (lf 13892968591)) (node (lf 1531963) (lf 8322285612) (lf 1531963) (lf 1531963)) (node (lf 7181262891) (lf 122607895085112) (lf 7181262891) (lf 7181262891)) (node (lf 3342673) (lf 1062940778772856870) (lf 3342673) (lf 3342673))) (node (node (lf 10478020867438799962124) (lf 837748701971038224) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1663171) (lf 1080963973644025910) (lf 1663171) (lf 1663171)) (node (lf 1675407239156768868) (lf 846751500763168776) (lf 1675407239156768868) (lf 1675407239156768868)) (node (lf 107214597963811) (lf 1062977062656868420) (lf 107214597963811) (lf 107214597963811))) (node (node (lf 1908903) (lf 8855256894083166552088) (lf 1908903) (lf 1908903)) (node (lf 1071978770998018190) (lf 1117005965339394126) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 2105535) (lf 6272640659568023879692) (lf 2105535) (lf 2105535)) (lf 131954482479132)))) (node (node (node (node (lf 548869) (lf 13086965804) (lf 548869) (lf 548869)) (node (lf 33538124898317) (lf 1080947480969609240) (lf 33538124898317) (lf 33538124898317)) (node (lf 102158438020456222074355730) (lf 105012487421960) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 17249018097) (lf 828739301813977100) (lf 17249018097) (lf 17249018097))) (node (node (lf 13490069641) (lf 105564055797824) (lf 13490069641) (lf 13490069641)) (node (lf 31339772796951) (lf 109963242962988) (lf 31339772796951) (lf 31339772796951)) (node (lf 15906709733) (lf 122608834625572) (lf 15906709733) (lf 15906709733)) (node (lf 3277107) (lf 1062947375842476068) (lf 3277107) (lf 3277107))) (node (node (lf 97866870866067) (lf 927820693310242832) (lf 97866870866067) (lf 97866870866067)) (node (lf 35738222026797) (lf 100067638509622) (lf 35738222026797) (lf 35738222026797)) (node (lf 1957999) (lf 127550328922180) (lf 1957999) (lf 1957999)) (node (lf 3162467) (lf 1044928579018194986) (lf 3162467) (lf 3162467))) (node (node (lf 1564823) (lf 927820696397660176) (lf 1564823) (lf 1564823)) (node (lf 127008023044231) (lf 8855337980866691924032) (lf 127008023044231) (lf 127008023044231)) (node (lf 66528306077753) (lf 8707628889501600137224) (lf 66528306077753) (lf 66528306077753)) (lf 89619862077456))) (node (node (node (lf 1597579) (lf 927848737299611694) (lf 1597579) (lf 1597579)) (node (lf 11142328850567594852390) (lf 95663954444316) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1646745) (lf 1004413776705437704) (lf 1646745) (lf 1646745)) (node (lf 3178765) (lf 91262015537172) (lf 3178765) (lf 3178765))) (node (node (lf 13624369291) (lf 113262784626766) (lf 13624369291) (lf 13624369291)) (node (lf 9076653869361651925158) (lf 102262903357484) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16577781959) (lf 860280998456541222) (lf 16577781959) (lf 16577781959)) (node (lf 3375425) (lf 5503483940) (lf 3375425) (lf 3375425))) (node (node (lf 14429642887) (lf 1080943082922672144) (lf 14429642887) (lf 14429642887)) (node (lf 1564735) (lf 113261778042958) (lf 1564735) (lf 1564735)) (node (lf 16040714415) (lf 127550328922194) (lf 16040714415) (lf 16040714415)) (node (lf 3457393) (lf 7453331383668640809016) (lf 3457393) (lf 3457393))) (node (node (lf 10805780625) (lf 819738698689249304) (lf 10805780625) (lf 10805780625)) (node (lf 7047028745) (lf 105561438552128) (lf 7047028745) (lf 7047028745)) (node (lf 8389615675) (lf 8707709954294892953608) (lf 8389615675) (lf 8389615675)) (lf 900827138058944536))) (node (node (node (lf 9396355205) (lf 13087703130) (lf 9396355205) (lf 9396355205)) (node (lf 1581201) (lf 1116994970222805020) (lf 1581201) (lf 1581201)) (node (lf 876647) (lf 76972189843468) (lf 876647) (lf 876647)) (node (lf 3490077) (lf 101159633616916) (lf 3490077) (lf 3490077))) (node (node (lf 3154239499) (lf 136352529055834) (lf 3154239499) (lf 3154239499)) (node (lf 106115288719513) (lf 1080977167783411756) (lf 106115288719513) (lf 106115288719513)) (node (lf 16175145189) (lf 860290894329774122) (lf 16175145189) (lf 16175145189)) (node (lf 3260743) (lf 765703200681836582) (lf 3260743) (lf 3260743))) (node (node (lf 1269787) (lf 1080962876280012816) (lf 1269787) (lf 1269787)) (node (lf 141300197728441) (lf 9150449851752004452406) (lf 141300197728441) (lf 141300197728441)) (node (lf 1990771) (lf 8707493781512778776584) (lf 1990771) (lf 1990771)) (node (lf 3375485) (lf 103361878196284) (lf 3375485) (lf 3375485))) (node (node (lf 1368103) (lf 7379481339386699038744) (lf 1368103) (lf 1368103)) (node (lf 15839346828) (lf 109959485014088) (lf 15839346828) (lf 15839346828)) (node (lf 1056891) (lf 76970377510924) (lf 1056891) (lf 1056891)) (lf 105564055535644))) (node (node (node (lf 13745036271623) (lf 1116999922186387510) (lf 13745036271623) (lf 13745036271623)) (node (lf 133603213631667) (lf 117654187327516) (lf 133603213631667) (lf 133603213631667)) (node (lf 1925315) (lf 6376013844) (lf 1925315) (lf 1925315)) (node (lf 3260711) (lf 828753594659684388) (lf 3260711) (lf 3260711))) (node (node (lf 1140957193) (lf 6715299469142098378768) (lf 1140957193) (lf 1140957193)) (node (lf 94905178124558541550600218) (lf 864790096179101742) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15906726059) (lf 1062954527768805432) (lf 15906726059) (lf 15906726059)) (node (lf 3359063) (lf 1062940778772971558) (lf 3359063) (lf 3359063))) (node (node (lf 221199) (lf 7600923328666862616592) (lf 221199) (lf 221199)) (node (lf 11953940559313576148996) (lf 864793389076840506) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7986798647) (lf 1044909887320260616) (lf 7986798647) (lf 7986798647)) (node (lf 107212047613968) (lf 8707908148962381332554) (lf 107212047613968) (lf 107212047613968))) (node (node (lf 1908873) (lf 7600923333064909127704) (lf 1908873) (lf 1908873)) (node (lf 5302198289) (lf 117654187360342) (lf 5302198289) (lf 5302198289)) (node (lf 2023647) (lf 7305658327697637818380) (lf 2023647) (lf 2023647)) (lf 95668450738220)))) (node (node (node (node (lf 77978150488493595035746308) (lf 131948912074796) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59927477723173) (lf 1080947481775046680) (lf 59927477723173) (lf 59927477723173)) (node (lf 12618104422856248672326) (lf 122604673597448) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3162371) (lf 8560136003903971360780) (lf 3162371) (lf 3162371))) (node (node (lf 2885787659) (lf 1116999922857476160) (lf 2885787659) (lf 2885787659)) (node (lf 30239992635415) (lf 12080611372) (lf 30239992635415) (lf 30239992635415)) (node (lf 7047274567) (lf 6376013860) (lf 7047274567) (lf 7047274567)) (node (lf 3424567) (lf 909828284765110308) (lf 3424567) (lf 3424567))) (node (node (lf 1243008891726479364) (lf 1116971880478375952) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 68723570860077) (lf 900825490670551104) (lf 68723570860077) (lf 68723570860077)) (node (lf 7584210991) (lf 129757338239044) (lf 7584210991) (lf 7584210991)) (node (lf 3211625) (lf 8707755008982864412714) (lf 3211625) (lf 3211625))) (node (node (lf 8191210140627507527822) (lf 963849493416689680) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8486466154191170060422) (lf 8855365002464456196160) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13872528070710259417144) (lf 8560090965708674318344) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 1080953530431176720))) (node (node (node (lf 1089541) (lf 107214061436974) (lf 1089541) (lf 1089541)) (node (lf 11745452175) (lf 109963242962972) (lf 11745452175) (lf 11745452175)) (node (lf 12765696389844702937114) (lf 1062954524547579912) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3408145) (lf 4563697684) (lf 3408145) (lf 3408145))) (node (node (lf 24740152582155) (lf 1080977171206242382) (lf 24740152582155) (lf 24740152582155)) (node (lf 1515577) (lf 105559156588588) (lf 1515577) (lf 1515577)) (node (lf 1908841) (lf 860290894061338662) (lf 1908841) (lf 1908841)) (node (lf 3506497) (lf 1044943972181000228) (lf 3506497) (lf 3506497))) (node (node (lf 31337759301641) (lf 7379481334988652527632) (lf 31337759301641) (lf 31337759301641)) (node (lf 516143) (lf 131953475846240) (lf 516143) (lf 516143)) (node (lf 7584211053) (lf 127556167565416) (lf 7584211053) (lf 7584211053)) (node (lf 3178869) (lf 909828284765208632) (lf 3178869) (lf 3178869))) (node (node (lf 303139) (lf 1116976278524887064) (lf 303139) (lf 303139)) (node (lf 127556839325832) (lf 7896134315027861192776) (lf 127556839325832) (lf 127556839325832)) (node (lf 16846250171) (lf 1044909887320522760) (lf 16846250171) (lf 16846250171)) (lf 1116999920173121560))) (node (node (node (lf 4764803079) (lf 131954483036272) (lf 4764803079) (lf 4764803079)) (node (lf 131954281660560) (lf 963875879145439260) (lf 131954281660560) (lf 131954281660560)) (node (lf 876579) (lf 76972189958156) (lf 876579) (lf 876579)) (node (lf 3440927) (lf 108856349327380) (lf 3440927) (lf 3440927))) (node (node (lf 5301985295) (lf 131954482479200) (lf 5301985295) (lf 5301985295)) (node (lf 12953526453) (lf 1080981565829988396) (lf 12953526453) (lf 12953526453)) (node (lf 16712081641) (lf 1044940128319766570) (lf 16712081641) (lf 16712081641)) (node (lf 3195211) (lf 6936804525309719674918) (lf 3195211) (lf 3195211))) (node (node (lf 6107127819) (lf 7379517363785671557136) (lf 6107127819) (lf 6107127819)) (node (lf 17248559289) (lf 8855337975369133785142) (lf 17248559289) (lf 17248559289)) (node (lf 7718199347) (lf 846751500763037704) (lf 7718199347) (lf 7718199347)) (node (lf 3539325) (lf 1044943972181000260) (lf 3539325) (lf 3539325))) (node (node (lf 10847144912192639614982) (lf 927840489486008344) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 61028197556295) (lf 9150666034429723279432) (lf 61028197556295) (lf 61028197556295)) (node (lf 974959) (lf 765688905285795852) (lf 974959) (lf 974959)) (lf 113260637044764))) (node (node (node (lf 9739988966106397196292) (lf 900827140340645946) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8929043885775664726162) (lf 131948912312348) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8929278100447367282850) (lf 105014500835364) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3244331) (lf 1044926379994693668) (lf 3244331) (lf 3244331))) (node (node (lf 88520417976457) (lf 7600743184681767469072) (lf 88520417976457) (lf 88520417976457)) (node (lf 103916399583387) (lf 8855274920576303972398) (lf 103916399583387) (lf 103916399583387)) (node (lf 9224444023324234301610) (lf 1044938474623066172) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3539287) (lf 8560090984400371990570) (lf 3539287) (lf 3539287))) (node (node (lf 778255) (lf 9150449830861283524624) (lf 778255) (lf 778255)) (node (lf 98531217821735768226848834) (lf 8855337977568157040698) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16712130775) (lf 6789149491433807593480) (lf 16712130775) (lf 16712130775)) (lf 878297594512916496)) (node (node (lf 90068884478223274941366282) (lf 864774699660869656) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7584096329) (lf 1117010363654537302) (lf 7584096329) (lf 7584096329)) (node (lf 9445859000902036996286) (lf 747674511742386188) (lf 9445859000902036996286) (lf 9445859000902036996286)) (lf 100066497314860)))) (node (node (node (node (lf 1335429) (lf 10939760684) (lf 1335429) (lf 1335429)) (node (lf 11068532865973856059428) (lf 105557411594268) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 14430036119) (lf 1004403881100640264) (lf 14430036119) (lf 14430036119)) (node (lf 3285391) (lf 1044912086343778316) (lf 3285391) (lf 3285391))) (node (node (lf 5033517067) (lf 963880284506996808) (lf 5033517067) (lf 5033517067)) (node (lf 93696104730989123407855638) (lf 100062001020972) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7986798631) (lf 127550328922148) (lf 7986798631) (lf 7986798631)) (node (lf 3326265) (lf 103358656905252) (lf 3326265) (lf 3326265))) (node (node (lf 5838921751) (lf 819734300642869264) (lf 5838921751) (lf 5838921751)) (node (lf 68723839311901) (lf 1080969475765698624) (lf 68723839311901) (lf 68723839311901)) (node (lf 110620845065368920025317422) (lf 909835982755938374) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3195245) (lf 8707709977384637136946) (lf 3195245) (lf 3195245))) (node (node (lf 4362346525) (lf 79173159436304) (lf 4362346525) (lf 4362346525)) (node (lf 57729259987013) (lf 963875879816708160) (lf 57729259987013) (lf 57729259987013)) (node (lf 17249018089) (lf 7453313342881852227592) (lf 17249018089) (lf 17249018089)) (lf 79173159247888))) (node (node (node (lf 4630585349) (lf 1080971124630487086) (lf 4630585349) (lf 4630585349)) (node (lf 131403384971431) (lf 12080611356) (lf 131403384971431) (lf 131403384971431)) (node (lf 778327) (lf 105012755988492) (lf 778327) (lf 778327)) (node (lf 3293461) (lf 129749620129812) (lf 3293461) (lf 3293461))) (node (node (lf 9887652997285959254020) (lf 117660831137878) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 66524816023577) (lf 105561438289964) (lf 66524816023577) (lf 66524816023577)) (node (lf 13282196222757368004680) (lf 105014501195814) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3195205) (lf 1062960569982205988) (lf 3195205) (lf 3195205))) (node (node (lf 10330428900450345598996) (lf 783705508321542160) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1564847) (lf 131953475944560) (lf 1564847) (lf 1564847)) (node (lf 13577380161132323242088) (lf 6124949611188743929864) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3252619) (lf 101162854940728) (lf 3252619) (lf 3252619))) (node (node (lf 1368227) (lf 864774695634173976) (lf 1368227) (lf 1368227)) (node (lf 12175328513094792527882) (lf 9150512912042392404040) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 70926889558125) (lf 8560181037701221892104) (lf 70926889558125) (lf 70926889558125)) (lf 95668450738204))) (node (node (node (lf 13355786375) (lf 864791194952532022) (lf 13355786375) (lf 13355786375)) (node (lf 11289920815357025861650) (lf 105561438289948) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1990885) (lf 6375637012) (lf 1990885) (lf 1990885)) (node (lf 3178789) (lf 129749620391956) (lf 3178789) (lf 3178789))) (node (node (lf 11745222795) (lf 131952335093872) (lf 11745222795) (lf 11745222795)) (node (lf 16711622837) (lf 131948912263212) (lf 16711622837) (lf 16711622837)) (node (lf 1925227) (lf 97862910771250) (lf 1925227) (lf 1925227)) (node (lf 3178833) (lf 7305757421183091310630) (lf 3178833) (lf 3178833))) (node (node (lf 102264984453258) (lf 819734305340571664) (lf 102264984453258) (lf 102264984453258)) (node (lf 581699) (lf 8855364996966898057270) (lf 581699) (lf 581699)) (node (lf 68727597867123) (lf 74774575480840) (lf 68727597867123) (lf 68727597867123)) (node (lf 3441023) (lf 1062960569982206020) (lf 3441023) (lf 3441023))) (node (node (lf 127005875364007) (lf 7084369463003828371480) (lf 127005875364007) (lf 127005875364007)) (node (lf 131405532684431) (lf 8855401038958056620110) (lf 131405532684431) (lf 131405532684431)) (node (lf 2105595) (lf 891789696731217932) (lf 2105595) (lf 2105595)) (lf 13086965788))) (node (node (node (lf 9740205143287027277828) (lf 900825483422728227) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 103366442524850) (lf 131949717749788) (lf 103366442524850) (lf 103366442524850)) (node (lf 7047258181) (lf 105015708942372) (lf 7047258181) (lf 7047258181)) (node (lf 3506477) (lf 846770192460890148) (lf 3506477) (lf 3506477))) (node (node (lf 720655664502898824) (lf 9150269686876188377104) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 138001260109979) (lf 9150485876150976970798) (lf 138001260109979) (lf 138001260109979)) (node (lf 13429788193594314408036) (lf 122608834625604) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3318163) (lf 7453313361573549899818) (lf 3318163) (lf 3318163))) (node (node (lf 1319055) (lf 900799096754339856) (lf 1319055) (lf 1319055)) (node (lf 118211393167559) (lf 102261024571450) (lf 118211393167559) (lf 118211393167559)) (node (lf 16577781975) (lf 8707610875103090622472) (lf 16577781975) (lf 16577781975)) (lf 837759150552727568)) (node (node (lf 837765199679471754) (lf 8855337958876459368472) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1513271053890732104) (lf 1117024657037197402) (lf 1513271053890732104) (lf 1513271053890732104)) (node (lf 8658067553) (lf 765688907030675468) (lf 8658067553) (lf 8658067553)) (lf 105564055535660))))) (node (node (node (node (node (lf 90117) (lf 113260637044780) (lf 90117) (lf 90117)) (node (lf 33538124898341) (lf 9150512885654113337368) (lf 33538124898341) (lf 33538124898341)) (node (lf 12470404365078690807826) (lf 14965792804) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 8657969249) (lf 6936777489418304241676) (lf 8657969249) (lf 8657969249))) (node (node (lf 10268778629) (lf 963877535526600768) (lf 10268778629) (lf 10268778629)) (node (lf 12617973941) (lf 100067638165548) (lf 12617973941) (lf 12617973941)) (node (lf 7852564549) (lf 14965833764) (lf 7852564549) (lf 7852564549)) (node (lf 3506479) (lf 93466273333284) (lf 3506479) (lf 3506479))) (node (node (lf 5570453523) (lf 837748699420655632) (lf 5570453523) (lf 5570453523)) (node (lf 9224227824150619963546) (lf 1080959576402952238) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16175177963) (lf 6376013892) (lf 16175177963) (lf 16175177963)) (node (lf 3490145) (lf 8707709972986590625834) (lf 3490145) (lf 3490145))) (node (node (lf 1564827) (lf 927820694518611984) (lf 1564827) (lf 1564827)) (node (lf 127008023109831) (lf 7600959383852160712768) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528440393785) (lf 765686708007419912) (lf 66528440393785) (lf 66528440393785)) (lf 927820693310300176))) (node (node (node (lf 1597575) (lf 864786796906020910) (lf 1597575) (lf 1597575)) (node (lf 61026049810471) (lf 131948911886364) (lf 61026049810471) (lf 61026049810471)) (node (lf 1761433) (lf 122604673859592) (lf 1761433) (lf 1761433)) (node (lf 3211529) (lf 8560199054298754662412) (lf 3211529) (lf 3211529))) (node (node (lf 11476787339) (lf 109962102538312) (lf 11476787339) (lf 11476787339)) (node (lf 135801968418983) (lf 102261024309292) (lf 135801968418983) (lf 135801968418983)) (node (lf 15638257831) (lf 12818743332) (lf 15638257831) (lf 15638257831)) (node (lf 3506491) (lf 103361878130724) (lf 3506491) (lf 3506491))) (node (node (lf 12282159251) (lf 963849490866208784) (lf 12282159251) (lf 12282159251)) (node (lf 12886450362) (lf 109963243159624) (lf 12886450362) (lf 12886450362)) (node (lf 16040943823) (lf 1044946177043005514) (lf 16040943823) (lf 16040943823)) (node (lf 3285391) (lf 8707908135768241799218) (lf 3285391) (lf 3285391))) (node (node (lf 4362346513) (lf 1080943083728535568) (lf 4362346513) (lf 4362346513)) (node (lf 7047028805) (lf 105561438502976) (lf 7047028805) (lf 7047028805)) (node (lf 8389615731) (lf 846751501300236296) (lf 8389615731) (lf 8389615731)) (lf 98966986489880))) (node (node (node (lf 4630683653) (lf 113261778591822) (lf 4630683653) (lf 4630683653)) (node (lf 1974447) (lf 864793387331960860) (lf 1974447) (lf 1974447)) (node (lf 843877) (lf 765688908842614796) (lf 843877) (lf 843877)) (node (lf 3522841) (lf 1044928579017981972) (lf 3522841) (lf 3522841))) (node (node (lf 1140973579) (lf 13087015002) (lf 1140973579) (lf 1140973579)) (node (lf 101717107974297) (lf 109959484866604) (lf 101717107974297) (lf 101717107974297)) (node (lf 16175145191) (lf 105014501474342) (lf 16175145191) (lf 16175145191)) (node (lf 3162439) (lf 6567806593440074252326) (lf 3162439) (lf 3162439))) (node (node (lf 12416458905) (lf 963869285968166928) (lf 12416458905) (lf 12416458905)) (node (lf 11806492703664705601568) (lf 864791190053584950) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 17248952557) (lf 630578719186059272) (lf 17248952557) (lf 17248952557)) (node (lf 3539321) (lf 891816085010546748) (lf 3539321) (lf 3539321))) (node (node (lf 10773348923200854310916) (lf 1116976278525018136) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1663117) (lf 109957605965896) (lf 1663117) (lf 1663117)) (node (lf 14020102025499227553852) (lf 1044909888126124040) (lf 14020102025499227553852) (lf 14020102025499227553852)) (lf 107214597963804))) (node (node (node (lf 13356032135) (lf 107214598258742) (lf 13356032135) (lf 13356032135)) (node (lf 133603213615283) (lf 109959484866588) (lf 133603213615283) (lf 133603213615283)) (node (lf 1892547) (lf 6375899156) (lf 1892547) (lf 1892547)) (node (lf 3326245) (lf 127551134302228) (lf 3326245) (lf 3326245))) (node (node (lf 7600842263877932630150) (lf 684626311150501904) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 32439015923739) (lf 1117024657037197356) (lf 32439015923739) (lf 32439015923739)) (node (lf 16040960235) (lf 1004411580903374904) (lf 16040960235) (lf 16040960235)) (node (lf 3162451) (lf 91267250290726) (lf 3162451) (lf 3162451))) (node (node (lf 270363) (lf 8855274904083629555728) (lf 270363) (lf 270363)) (node (lf 1459221259681833026) (lf 1116992771199860790) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 2023543) (lf 74771354386440) (lf 2023543) (lf 2023543)) (node (lf 13087014947) (lf 127551134302276) (lf 13087014947) (lf 13087014947))) (node (node (lf 15637733513) (lf 7084387477402337886232) (lf 15637733513) (lf 15637733513)) (node (lf 8781650092016033906830) (lf 113258019946574) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2056439) (lf 6789149493632830849036) (lf 2056439) (lf 2056439)) (lf 136352529055772)))) (node (node (node (node (lf 90119) (lf 10939531308) (lf 90119) (lf 90119)) (node (lf 59927477723179) (lf 1116976278525444120) (lf 59927477723179) (lf 59927477723179)) (node (lf 1761367) (lf 122604673466376) (lf 1761367) (lf 1761367)) (node (lf 17249018049) (lf 8560117989505461846028) (lf 17249018049) (lf 17249018049))) (node (node (lf 13490135177) (lf 107215269396544) (lf 13490135177) (lf 13490135177)) (node (lf 65424767508531) (lf 117659824472108) (lf 65424767508531) (lf 65424767508531)) (node (lf 15839592677) (lf 111057050353700) (lf 15839592677) (lf 15839592677)) (node (lf 3309875) (lf 846777889042399268) (lf 3309875) (lf 3309875))) (node (node (lf 15944596496403) (lf 963849490866077712) (lf 15944596496403) (lf 15944596496403)) (node (lf 35738222026781) (lf 1080963978207559734) (lf 35738222026781) (lf 35738222026781)) (node (lf 7584211051) (lf 127558314950724) (lf 7584211051) (lf 7584211051)) (node (lf 3309923) (lf 1062942977796112426) (lf 3309923) (lf 3309923))) (node (node (lf 1826967) (lf 963849491134988304) (lf 1826967) (lf 1826967)) (node (lf 8486466157489772093634) (lf 9150485886046581620800) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 113643749955258445950943288) (lf 6789203534629336137736) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 107212048121872))) (node (node (node (lf 1335443) (lf 95668451098670) (lf 1335443) (lf 1335443)) (node (lf 11142328850567594852366) (lf 1080959575597105180) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 2039961) (lf 74773166702600) (lf 2039961) (lf 2039961)) (node (lf 3244301) (lf 93461307228180) (lf 3244301) (lf 3244301))) (node (node (lf 13624500363) (lf 113260637192270) (lf 13624500363) (lf 13624500363)) (node (lf 9076653869361651925142) (lf 900825483422728236) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16577781927) (lf 860285396503117862) (lf 16577781927) (lf 16577781927)) (node (lf 3408193) (lf 127550328700964) (lf 3408193) (lf 3408193))) (node (node (lf 14429905047) (lf 1116971880478507024) (lf 14429905047) (lf 14429905047)) (node (lf 532543) (lf 1080977172347093070) (lf 532543) (lf 532543)) (node (lf 8855513644349823500462) (lf 129749620613202) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3482023) (lf 8560136028093227171896) (lf 3482023) (lf 3482023))) (node (node (lf 12953329817) (lf 864774695634042904) (lf 12953329817) (lf 12953329817)) (node (lf 15638012103) (lf 9150666030031676768320) (lf 15638012103) (lf 15638012103)) (node (lf 8255266875) (lf 891787497708224520) (lf 8255266875) (lf 8255266875)) (lf 107212584992792))) (node (node (node (lf 1105927) (lf 12080930912) (lf 1105927) (lf 1105927)) (node (lf 1974465) (lf 102262903357468) (lf 1974465) (lf 1974465)) (node (lf 942183) (lf 122604942295052) (lf 942183) (lf 942183)) (node (lf 3522845) (lf 1044936275599491092) (lf 3522845) (lf 3522845))) (node (node (lf 5301723147) (lf 10939760730) (lf 5301723147) (lf 5301723147)) (node (lf 136902151184567) (lf 1117005965339246636) (lf 136902151184567) (lf 136902151184567)) (node (lf 16712016101) (lf 105014769516586) (lf 16712016101) (lf 16712016101)) (node (lf 3293511) (lf 7305676356389798494246) (lf 3293511) (lf 3293511))) (node (node (lf 1946378251) (lf 1116991673299042320) (lf 1946378251) (lf 1946378251)) (node (lf 12953559201) (lf 864791192335286326) (lf 12953559201) (lf 12953559201)) (node (lf 7852679251) (lf 74769206771720) (lf 7852679251) (lf 7852679251)) (node (lf 3391869) (lf 8707908141265799938108) (lf 3391869) (lf 3391869))) (node (node (lf 56628540203047) (lf 819754098428919832) (lf 56628540203047) (lf 56628540203047)) (node (lf 1695823) (lf 1080973869248675912) (lf 1695823) (lf 1695823)) (node (lf 1056887) (lf 1044912086343385100) (lf 1056887) (lf 1056887)) (lf 107215269134364))) (node (node (node (lf 40133852209159) (lf 100066497888310) (lf 40133852209159) (lf 40133852209159)) (node (lf 133603213598867) (lf 1080981565829988380) (lf 133603213598867) (lf 133603213598867)) (node (lf 1925283) (lf 127550328922132) (lf 1925283) (lf 1925283)) (node (lf 3309863) (lf 846767993437601828) (lf 3309863) (lf 3309863))) (node (node (lf 10035172900632860393480) (lf 6862873421732043227152) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 103916399648939) (lf 900818893198131246) (lf 103916399648939) (lf 103916399648939)) (node (lf 16040943787) (lf 122607895478328) (lf 16040943787) (lf 16040943787)) (node (lf 3408215) (lf 6789203553321033809962) (lf 3408215) (lf 3408215))) (node (node (lf 778267) (lf 864770299332657168) (lf 778267) (lf 778267)) (node (lf 1459221259480481796) (lf 9150449853951027707962) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7986667575) (lf 1062924286098178056) (lf 7986667575) (lf 7986667575)) (lf 89619861700624)) (node (node (lf 127555698213000) (lf 864774697379168280) (lf 127555698213000) (lf 127555698213000)) (node (lf 7584096335) (lf 1080981565830021206) (lf 7584096335) (lf 7584096335)) (node (lf 2023615) (lf 747674509460684812) (lf 2023615) (lf 2023615)) (lf 107214061027372)))) (node (node (node (node (lf 1106053) (lf 131954482479148) (lf 1106053) (lf 1106053)) (node (lf 59926403915789) (lf 1116976278794076184) (lf 59926403915789) (lf 59926403915789)) (node (lf 12618104422856248672278) (lf 860278797419986952) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3187075) (lf 8707709956493916209164) (lf 3187075) (lf 3187075))) (node (node (lf 5033271307) (lf 105564056027200) (lf 5033271307) (lf 5033271307)) (node (lf 65424633258023) (lf 864791188308672556) (lf 65424633258023) (lf 65424633258023)) (node (lf 7047274535) (lf 14965948452) (lf 7047274535) (lf 7047274535)) (node (lf 3506487) (lf 1044936275599491108) (lf 3506487) (lf 3506487))) (node (node (lf 1237015) (lf 79173158928400) (lf 1237015) (lf 1237015)) (node (lf 68723570860061) (lf 927847088434823232) (lf 68723570860061) (lf 68723570860061)) (node (lf 7449960495) (lf 12818743364) (lf 7449960495) (lf 7449960495)) (node (lf 3309929) (lf 8560199070791429079082) (lf 3309929) (lf 3309929))) (node (node (lf 1318945) (lf 79171280388112) (lf 1318945) (lf 1318945)) (node (lf 8486466157489704943750) (lf 9150512907644345892928) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13872528070710125199416) (lf 6936804508817045258248) (lf 13872528070710125199416) (lf 13872528070710125199416)) (lf 1080971122617221136))) (node (node (node (lf 872488965) (lf 1080959575597105187) (lf 872488965) (lf 872488965)) (node (lf 16040452267) (lf 12080381980) (lf 16040452267) (lf 16040452267)) (node (lf 1826911) (lf 1062924286098661384) (lf 1826911) (lf 1826911)) (node (lf 3490065) (lf 108856349065236) (lf 3490065) (lf 3490065))) (node (node (lf 24740957921293) (lf 1080977173353726030) (lf 24740957921293) (lf 24740957921293)) (node (lf 35737953558553) (lf 105559559241772) (lf 35737953558553) (lf 35737953558553)) (node (lf 66528037642313) (lf 105014501081126) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522881) (lf 1062958370958917668) (lf 3522881) (lf 3522881))) (node (node (lf 18143619751945) (lf 783705506039840784) (lf 18143619751945) (lf 18143619751945)) (node (lf 1581247) (lf 136351522422880) (lf 1581247) (lf 1581247)) (node (lf 7584211049) (lf 127558315049064) (lf 7584211049) (lf 7584211049)) (node (lf 3277173) (lf 101160573239352) (lf 3277173) (lf 3277173))) (node (node (lf 319523) (lf 83571205439512) (lf 319523) (lf 319523)) (node (lf 1663051) (lf 927851480441536584) (lf 1663051) (lf 1663051)) (node (lf 138004951548090) (lf 1062924286098440200) (lf 138004951548090) (lf 138004951548090)) (lf 89620399226904))) (node (node (node (lf 4765048839) (lf 12080930940) (lf 4765048839) (lf 4765048839)) (node (lf 1466419) (lf 105559559241756) (lf 1466419) (lf 1466419)) (node (lf 106994141370981130044981282) (lf 1044940126306500620) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3473695) (lf 111055641018388) (lf 3473695) (lf 3473695))) (node (node (lf 9731956875) (lf 136352529055840) (lf 9731956875) (lf 9731956875)) (node (lf 106115288703129) (lf 1117010363385823276) (lf 106115288703129) (lf 106115288703129)) (node (lf 16175145161) (lf 1044928579018416170) (lf 16175145161) (lf 16175145161)) (node (lf 3244363) (lf 828753595465138214) (lf 3244363) (lf 3244363))) (node (node (lf 6107389979) (lf 819734303461523472) (lf 6107389979) (lf 6107389979)) (node (lf 9445602264933595545760) (lf 9150485880549023481910) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16577880243) (lf 74771354255368) (lf 16577880243) (lf 16577880243)) (node (lf 3359103) (lf 1062958370958917700) (lf 3359103) (lf 3359103))) (node (node (lf 12282355879) (lf 98966247833624) (lf 12282355879) (lf 12282355879)) (node (lf 43435743043599) (lf 1080973870054113352) (lf 43435743043599) (lf 43435743043599)) (node (lf 974943) (lf 828739301008506892) (lf 974943) (lf 974943)) (lf 113262784528412))) (node (node (node (lf 9740205138888510980100) (lf 102265520865338) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8929061900174174208146) (lf 136347495694364) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1876069) (lf 122606686879780) (lf 1876069) (lf 1876069)) (node (lf 3391789) (lf 1062940778772611108) (lf 3391789) (lf 3391789))) (node (node (lf 9731940489) (lf 684626314237509648) (lf 9731940489) (lf 9731940489)) (node (lf 138001394393259) (lf 7379562416274619760686) (lf 138001394393259) (lf 138001394393259)) (node (lf 1941613) (lf 1062954528037240892) (lf 1941613) (lf 1941613)) (node (lf 3359067) (lf 6936804527508742930474) (lf 3359067) (lf 3359067))) (node (node (lf 86441664369572614215221262) (lf 864770301614358544) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 98530627489893313900199942) (lf 9150485882748046737466) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16712130743) (lf 747672309497905160) (lf 16712130743) (lf 16712130743)) (lf 98966986424336)) (node (node (lf 90068884532266470469812234) (lf 7600959361861928157208) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 6510157841) (lf 131948912312410) (lf 6510157841) (lf 6510157841)) (node (lf 2105473) (lf 6567806579146423091212) (lf 2105473) (lf 2105473)) (lf 107214597963820)))) (node (node (node (node (lf 1597573) (lf 98967724777518) (lf 1597573) (lf 1597573)) (node (lf 11068532865973856059404) (lf 109955994976284) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 16577650839) (lf 860290892048072712) (lf 16577650839) (lf 16577650839)) (node (lf 3293443) (lf 1062926485121695756) (lf 3293443) (lf 3293443))) (node (node (lf 9597722763) (lf 109962102259784) (lf 9597722763) (lf 9597722763)) (node (lf 93696104730989123407757334) (lf 1080963973643681836) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6912794663) (lf 127558314950692) (lf 6912794663) (lf 6912794663)) (node (lf 3359035) (lf 891816085010481188) (lf 3359035) (lf 3359035))) (node (node (lf 10268893331) (lf 837748699420786704) (lf 10268893331) (lf 10268893331)) (node (lf 68723570745373) (lf 1116998272784728128) (lf 68723570745373) (lf 68723570745373)) (node (lf 16175194347) (lf 122608834723910) (lf 16175194347) (lf 16175194347)) (node (lf 3244397) (lf 97862038356018) (lf 3244397) (lf 3244397))) (node (node (lf 6509830173) (lf 1080943082923098128) (lf 6509830173) (lf 6509830173)) (node (lf 40136939708425) (lf 963875881695756352) (lf 40136939708425) (lf 40136939708425)) (node (lf 17249018041) (lf 828737103730245640) (lf 17249018041) (lf 17249018041)) (lf 107212048400400))) (node (node (node (lf 1409392645) (lf 95668451377198) (lf 1409392645) (lf 1409392645)) (node (lf 131403384971407) (lf 864791188308672540) (lf 131403384971407) (lf 131403384971407)) (node (lf 778319) (lf 76972189581324) (lf 778319) (lf 778319)) (node (lf 3326229) (lf 7784923156) (lf 3326229) (lf 3326229))) (node (node (lf 9731940491) (lf 117660831187030) (lf 9731940491) (lf 9731940491)) (node (lf 1405158271937331224) (lf 927851479636181036) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 13282196226605860044872) (lf 122606687240230) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3227973) (lf 129749620506660) (lf 3227973) (lf 3227973))) (node (node (lf 10330428900450345598984) (lf 819754097892048912) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1581121) (lf 136351522455672) (lf 1581121) (lf 1581121)) (node (lf 132507192107241) (lf 6272523563778688778248) (lf 132507192107241) (lf 132507192107241)) (node (lf 3375481) (lf 8560181064089500958776) (lf 3375481) (lf 3375481))) (node (node (lf 1400995) (lf 900803493190008856) (lf 1400995) (lf 1400995)) (node (lf 15772278987) (lf 927851482723237960) (lf 15772278987) (lf 15772278987)) (node (lf 70926889492541) (lf 8707754990291166740488) (lf 70926889492541) (lf 70926889492541)) (lf 107214061027356))) (node (node (node (lf 11208351879) (lf 878307492667850806) (lf 11208351879) (lf 11208351879)) (node (lf 102816619602099) (lf 927851479636181020) (lf 102816619602099) (lf 102816619602099)) (node (lf 1876163) (lf 14965571604) (lf 1876163) (lf 1876163)) (node (lf 3195173) (lf 7785185300) (lf 3195173) (lf 3195173))) (node (node (lf 13892706443) (lf 131954482577520) (lf 13892706443) (lf 13892706443)) (node (lf 12953526425) (lf 136347495645228) (lf 12953526425) (lf 12953526425)) (node (lf 7449976939) (lf 1044932977064927282) (lf 7449976939) (lf 7449976939)) (node (lf 3211601) (lf 8707709970787567370278) (lf 3211601) (lf 3211601))) (node (node (lf 33537051025429) (lf 7379535378184181071888) (lf 33537051025429) (lf 33537051025429)) (node (lf 614467) (lf 9150512902146787754038) (lf 614467) (lf 614467)) (node (lf 1675407239156768882) (lf 747672307484622856) (lf 1675407239156768882) (lf 1675407239156768882)) (node (lf 3473791) (lf 111058459639876) (lf 3473791) (lf 3473791))) (node (node (lf 8486322024707295297670) (lf 7379517368183718068248) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1071978770998051014) (lf 113256140849230) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2105591) (lf 1044912086343516172) (lf 2105591) (lf 2105591)) (lf 10939531292))) (node (node (node (lf 9731907719) (lf 900825489529700416) (lf 9731907719) (lf 9731907719)) (node (lf 103366442524850) (lf 900815587817930796) (lf 103366442524850) (lf 103366442524850)) (node (lf 7047258149) (lf 122607894986788) (lf 7047258149) (lf 7047258149)) (node (lf 3359023) (lf 93463052107812) (lf 3359023) (lf 3359023))) (node (node (lf 1204243) (lf 684626316519211024) (lf 1204243) (lf 1204243)) (node (lf 138001260044443) (lf 900815591307804718) (lf 138001260044443) (lf 138001260044443)) (node (lf 13429734148749317144620) (lf 111063492804676) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3375457) (lf 8560118005998136262698) (lf 3375457) (lf 3375457))) (node (node (lf 1564833) (lf 8855337954478412857360) (lf 1564833) (lf 1564833)) (node (lf 127007486189767) (lf 1080966172667232314) (lf 127007486189767) (lf 127007486189767)) (node (lf 16577781943) (lf 747672312719130632) (lf 16577781943) (lf 16577781943)) (lf 878304191582781456)) (node (node (lf 1053944579064422562) (lf 9150485864056349065240) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1513262256589701136) (lf 1117024657037197408) (lf 1513262256589701136) (lf 1513262256589701136)) (node (lf 8658067521) (lf 7305676342096147333132) (lf 8658067521) (lf 8658067521)) (lf 105557613084716))))) (node (node (node (node (node (lf 155653) (lf 117660831105068) (lf 155653) (lf 155653)) (node (lf 24741897609229) (lf 83569326899224) (lf 24741897609229) (lf 24741897609229)) (node (lf 12470512451469747699730) (lf 12818571332) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8657969217) (lf 8560090967907697573900) (lf 8657969217) (lf 8657969217))) (node (node (lf 13490004101) (lf 105564055748672) (lf 13490004101) (lf 13490004101)) (node (lf 1499191) (lf 102266661453868) (lf 1499191) (lf 1499191)) (node (lf 7852564517) (lf 108864469516324) (lf 7852564517) (lf 7852564517)) (node (lf 3162419) (lf 97861098684452) (lf 3162419) (lf 3162419))) (node (node (lf 12013723795) (lf 864770297587531792) (lf 12013723795) (lf 12013723795)) (node (lf 9224227823600260169882) (lf 864791196093382710) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16175177957) (lf 14965948484) (lf 16175177957) (lf 16175177957)) (node (lf 3514795) (lf 846770196219133994) (lf 3514795) (lf 3514795))) (node (node (lf 1826971) (lf 8855364976076177129488) (lf 1826971) (lf 1826971)) (node (lf 118211393151111) (lf 900825484630753344) (lf 118211393151111) (lf 118211393151111)) (node (lf 66528440295481) (lf 7305676339897124077576) (lf 66528440295481) (lf 66528440295481)) (lf 927831143100301328))) (node (node (node (lf 1204363) (lf 878307492130979886) (lf 1204363) (lf 1204363)) (node (lf 61026049777679) (lf 136347495268380) (lf 61026049777679) (lf 61026049777679)) (node (lf 16711868569) (lf 891817738707189768) (lf 16711868569) (lf 16711868569)) (node (lf 3293449) (lf 8707908114877520871436) (lf 3293449) (lf 3293449))) (node (node (lf 13624270987) (lf 109964250021960) (lf 13624270987) (lf 13624270987)) (node (lf 135801968320663) (lf 1080966172666970156) (lf 135801968320663) (lf 135801968320663)) (node (lf 16040911047) (lf 7785406500) (lf 16040911047) (lf 16040911047)) (node (lf 3522875) (lf 108856349327396) (lf 3522875) (lf 3522875))) (node (node (lf 14429642899) (lf 79170877358096) (lf 14429642899) (lf 14429642899)) (node (lf 12685099188) (lf 1080973873812209736) (lf 12685099188) (lf 12685099188)) (node (lf 16040943791) (lf 1044946171204460618) (lf 16040943791) (lf 16040943791)) (node (lf 3375473) (lf 846777889579302968) (lf 3375473) (lf 3375473))) (node (node (lf 6509830161) (lf 1116971880747565072) (lf 6509830161) (lf 6509830161)) (node (lf 4899512329) (lf 1080969471202164800) (lf 4899512329) (lf 4899512329)) (node (lf 8389615723) (lf 7305757404690416893960) (lf 8389615723) (lf 8389615723)) (lf 878301993096364056))) (node (node (node (lf 4630814725) (lf 113262785364046) (lf 4630814725) (lf 4630814725)) (node (lf 12953444497) (lf 900822184887795740) (lf 12953444497) (lf 12953444497)) (node (lf 876645) (lf 860290892316508172) (lf 876645) (lf 876645)) (node (lf 3375389) (lf 1062942977795899412) (lf 3375389) (lf 3375389))) (node (node (lf 3154255887) (lf 131952334995546) (lf 3154255887) (lf 3154255887)) (node (lf 136901614297269) (lf 113255738097708) (lf 136901614297269) (lf 136901614297269)) (node (lf 16712016103) (lf 122606687518758) (lf 16712016103) (lf 16712016103)) (node (lf 3211591) (lf 6789167522324991524902) (lf 3211591) (lf 3211591))) (node (node (lf 12416393353) (lf 98965710913552) (lf 12416393353) (lf 12416393353)) (node (lf 11806492703664705568800) (lf 864791190456238134) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 17248952553) (lf 7305541231908302716936) (lf 17248952553) (lf 17248952553)) (node (lf 3187075) (lf 1044938474622844988) (lf 3187075) (lf 3187075))) (node (node (lf 1315106069256880132) (lf 83571205570584) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 15906463885) (lf 1080973869248626760) (lf 15906463885) (lf 15906463885)) (node (lf 14020088513050675347516) (lf 76968230027276) (lf 14020088513050675347516) (lf 14020088513050675347516)) (lf 102265520603164))) (node (node (node (lf 7305658333200028598407) (lf 107214598307894) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 133602810945683) (lf 113256140750876) (lf 133602810945683) (lf 133602810945683)) (node (lf 1892515) (lf 14965833748) (lf 1892515) (lf 1892515)) (node (lf 3162407) (lf 765703198936973348) (lf 3162407) (lf 3162407))) (node (node (lf 1187857) (lf 6420151563962208682000) (lf 1187857) (lf 1187857)) (node (lf 94902964506261946789871642) (lf 131949717749804) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 16846266603) (lf 122607895199800) (lf 16846266603) (lf 16846266603)) (node (lf 3277139) (lf 8707755006783841157158) (lf 3277139) (lf 3277139))) (node (node (lf 270351) (lf 837748703850086416) (lf 270351) (lf 270351)) (node (lf 1459205866317692932) (lf 100063880413238) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 8121147479) (lf 891787497707962376) (lf 8121147479) (lf 8121147479)) (node (lf 878285499884830736) (lf 129750157590596) (lf 878285499884830736) (lf 878285499884830736))) (node (node (lf 1515657) (lf 7379535382582227583000) (lf 1515657) (lf 1515657)) (node (lf 6510207049) (lf 9150666037728258162766) (lf 6510207049) (lf 6510207049)) (node (lf 2056431) (lf 6936723446222775697420) (lf 2056431) (lf 2056431)) (lf 10939760668)))) (node (node (node (node (lf 155655) (lf 13087014956) (lf 155655) (lf 155655)) (node (lf 59926403964941) (lf 83571205996568) (lf 59926403964941) (lf 59926403964941)) (node (lf 65426781003847) (lf 105012487553032) (lf 65426781003847) (lf 65426781003847)) (node (lf 17248952513) (lf 8707691942095406694412) (lf 17248952513) (lf 17248952513))) (node (node (lf 7379382255801213173892) (lf 1080969474624847936) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 31339772698647) (lf 12080381996) (lf 31339772698647) (lf 31339772698647)) (node (lf 7449944167) (lf 122609103093796) (lf 7449944167) (lf 7449944167)) (node (lf 3326259) (lf 101159633616932) (lf 3326259) (lf 3326259))) (node (node (lf 15944596496389) (lf 79171279880208) (lf 15944596496389) (lf 15944596496389)) (node (lf 68723839311931) (lf 1116992775226589238) (lf 68723839311931) (lf 68723839311931)) (node (lf 7584211047) (lf 129755190755396) (lf 7584211047) (lf 7584211047)) (node (lf 3342691) (lf 93466273546282) (lf 3342691) (lf 3342691))) (node (node (lf 1564815) (lf 963849491537641488) (lf 1564815) (lf 1564815)) (node (lf 7896134315035445444742) (lf 900825486912454720) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13872528070710259515448) (lf 801715505026449416) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 89619862126608))) (node (node (node (lf 1597587) (lf 107214061387822) (lf 1597587) (lf 1597587)) (node (lf 11142328850567594819598) (lf 102266661453852) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 136353804779672) (lf 1044940126038065160) (lf 136353804779672) (lf 136353804779672)) (node (lf 3293453) (lf 101158828146708) (lf 3293453) (lf 3293453))) (node (node (lf 7453250302387237781643) (lf 113262784675918) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9076653869361651826838) (lf 927847081589604396) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15503777959) (lf 860288695038050342) (lf 15503777959) (lf 15503777959)) (node (lf 3440961) (lf 129749620391972) (lf 3440961) (lf 3440961))) (node (node (lf 7896026202252887867526) (lf 79173159059472) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 516155) (lf 12080382042) (lf 516155) (lf 516155)) (node (lf 1974385) (lf 7785406546) (lf 1974385) (lf 1974385)) (node (lf 3506545) (lf 8707709980683172020280) (lf 3506545) (lf 3506545))) (node (node (lf 12953329809) (lf 83569326391320) (lf 12953329809) (lf 12953329809)) (node (lf 13490512009) (lf 1080969472007602240) (lf 13490512009) (lf 13490512009)) (node (lf 8255135803) (lf 909801896486141960) (lf 8255135803) (lf 8255135803)) (lf 107212585041944))) (node (node (node (lf 1006706695) (lf 13087703136) (lf 1006706695) (lf 1006706695)) (node (lf 1974417) (lf 900825483422728220) (lf 1974417) (lf 1974417)) (node (lf 942187) (lf 891789698409218060) (lf 942187) (lf 942187)) (node (lf 3359007) (lf 103358656905236) (lf 3359007) (lf 3359007))) (node (node (lf 3154239495) (lf 13087244378) (lf 3154239495) (lf 3154239495)) (node (lf 12416639129) (lf 113258019799084) (lf 12416639129) (lf 12416639129)) (node (lf 15638241481) (lf 93464864260138) (lf 15638241481) (lf 15638241481)) (node (lf 3342663) (lf 8707628905994274553894) (lf 3342663) (lf 3342663))) (node (node (lf 3959660571) (lf 98965711192080) (lf 3959660571) (lf 3959660571)) (node (lf 17248559293) (lf 7600959378354602573878) (lf 17248559293) (lf 17248559293)) (node (lf 7852679219) (lf 765686706262409224) (lf 7852679219) (lf 7852679219)) (node (lf 3416479) (lf 1062952873937961020) (lf 3416479) (lf 3416479))) (node (node (lf 10846928735012479320070) (lf 864790094702706712) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5302214727) (lf 1117002666804510792) (lf 5302214727) (lf 5302214727)) (node (lf 1056863) (lf 1062926485121302540) (lf 1056863) (lf 1056863)) (lf 109962102112284))) (node (node (node (lf 13745036271621) (lf 107214598537270) (lf 13745036271621) (lf 13745036271621)) (node (lf 6863008549520194945170) (lf 6443188252) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1990851) (lf 7785406484) (lf 1990851) (lf 1990851)) (node (lf 3326247) (lf 91264028819492) (lf 3326247) (lf 3326247))) (node (node (lf 9731956877) (lf 7084234350616960499728) (lf 9731956877) (lf 9731956877)) (node (lf 103916399648923) (lf 98967724228654) (lf 103916399648923) (lf 103916399648923)) (node (lf 16846250155) (lf 103360468910140) (lf 16846250155) (lf 16846250155)) (node (lf 3424599) (lf 801734196724121642) (lf 3424599) (lf 3424599))) (node (node (lf 778263) (lf 864770299735310352) (lf 778263) (lf 778263)) (node (lf 1630279) (lf 864793391358541882) (lf 1630279) (lf 1630279)) (node (lf 16712130803) (lf 74774575611912) (lf 16712130803) (lf 16712130803)) (lf 107212047745040)) (node (node (lf 1400875) (lf 864774697781821464) (lf 1400875) (lf 1400875)) (node (lf 6510206993) (lf 1080981565830070358) (lf 6510206993) (lf 6510206993)) (node (lf 1958111) (lf 8560036924712169029644) (lf 1958111) (lf 1958111)) (lf 12080930860)))) (node (node (node (node (lf 1138821) (lf 136350381572140) (lf 1138821) (lf 1138821)) (node (lf 59927477723149) (lf 12079955996) (lf 59927477723149) (lf 59927477723149)) (node (lf 12618104422856248573974) (lf 1004393985495842824) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3195139) (lf 846753703544717324) (lf 3195139) (lf 3195139))) (node (node (lf 2885804043) (lf 107215269625920) (lf 2885804043) (lf 2885804043)) (node (lf 65424633159703) (lf 900819985864507436) (lf 65424633159703) (lf 65424633159703)) (node (lf 7449927751) (lf 127550328660004) (lf 7449927751) (lf 7449927751)) (node (lf 3522871) (lf 1062950674377408548) (lf 3522871) (lf 3522871))) (node (node (lf 3691192343) (lf 783705503087034384) (lf 3691192343) (lf 3691192343)) (node (lf 35738221912093) (lf 105565196599360) (lf 35738221912093) (lf 35738221912093)) (node (lf 7449927727) (lf 7785406532) (lf 7449927727) (lf 7449927727)) (node (lf 3342697) (lf 8707908131370195288106) (lf 3342697) (lf 3342697))) (node (node (lf 2214830105) (lf 1080943082923048976) (lf 2214830105) (lf 2214830105)) (node (lf 1646665) (lf 927847084676726848) (lf 1646665) (lf 1646665)) (node (lf 16712130793) (lf 828737102790721544) (lf 16712130793) (lf 16712130793)) (lf 79173158985744))) (node (node (node (lf 1409359877) (lf 1080959579020197934) (lf 1409359877) (lf 1409359877)) (node (lf 16040452263) (lf 131953475846172) (lf 16040452263) (lf 16040452263)) (node (lf 794719) (lf 122604674252808) (lf 794719) (lf 794719)) (node (lf 3178773) (lf 111055640756244) (lf 3178773) (lf 3178773))) (node (node (lf 80999653353768227677749252) (lf 113260637421646) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 66524816023607) (lf 1080969471201902636) (lf 66524816023607) (lf 66524816023607)) (node (lf 13282196226605860044900) (lf 122606687125542) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3547567) (lf 108859436351524) (lf 3547567) (lf 3547567))) (node (node (lf 31337759285257) (lf 783705506442493968) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564859) (lf 12080611424) (lf 1564859) (lf 1564859)) (node (lf 7584194665) (lf 630578715964833800) (lf 7584194665) (lf 7584194665)) (node (lf 3309941) (lf 1044936275599589432) (lf 3309941) (lf 3309941))) (node (node (lf 352291) (lf 98966247407640) (lf 352291) (lf 352291)) (node (lf 12175328519692063694914) (lf 927851480844189768) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 68727732084845) (lf 74774575874056) (lf 68727732084845) (lf 68727732084845)) (lf 107212585271320))) (node (node (node (lf 9597689991) (lf 13087703164) (lf 9597689991) (lf 9597689991)) (node (lf 11289668611578869858322) (lf 1080969471201902620) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1892581) (lf 1062926485121916940) (lf 1892581) (lf 1892581)) (node (lf 3490079) (lf 5503483924) (lf 3490079) (lf 3490079))) (node (node (lf 9731956871) (lf 10939760736) (lf 9731956871) (lf 9731956871)) (node (lf 136902151184565) (lf 117656066375724) (lf 136902151184565) (lf 136902151184565)) (node (lf 16712016073) (lf 1062954526829281322) (lf 16712016073) (lf 16712016073)) (node (lf 3260747) (lf 8707691956389057855526) (lf 3260747) (lf 3260747))) (node (node (lf 12550627475) (lf 8855256889685120040976) (lf 12550627475) (lf 12550627475)) (node (lf 1597507) (lf 900819989354315830) (lf 1597507) (lf 1597507)) (node (lf 16846315699) (lf 1044909887320129544) (lf 16846315699) (lf 16846315699)) (node (lf 3383707) (lf 108859436351556) (lf 3383707) (lf 3383707))) (node (node (lf 12282290311) (lf 1080962876816883736) (lf 12282290311) (lf 12282290311)) (node (lf 131405532717255) (lf 1117002667073142856) (lf 131405532717255) (lf 131405532717255)) (node (lf 909407) (lf 846753699786424332) (lf 909407) (lf 909407)) (lf 117660831105052))) (node (node (node (lf 9740205143286557491204) (lf 107214866694202) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8929061901273685835922) (lf 8322285596) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 7315726437) (lf 105014769303588) (lf 7315726437) (lf 7315726437)) (node (lf 3440941) (lf 91267250044964) (lf 3440941) (lf 3440941))) (node (node (lf 10805715085) (lf 684626314640162832) (lf 10805715085) (lf 10805715085)) (node (lf 102816351084699) (lf 864786792409727022) (lf 102816351084699) (lf 102816351084699)) (node (lf 68726792478765) (lf 108864469516356) (lf 68726792478765) (lf 68726792478765)) (node (lf 3391835) (lf 828755794488393770) (lf 3391835) (lf 3391835))) (node (node (lf 1319067) (lf 7600959357463881646096) (lf 1319067) (lf 1319067)) (node (lf 98531217785703672605851654) (lf 900822188377571386) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577880279) (lf 7305658325498614562824) (lf 16577880279) (lf 16577880279)) (lf 107214464483344)) (node (node (lf 102816082649227) (lf 900803494398197784) (lf 102816082649227) (lf 102816082649227)) (node (lf 7583899665) (lf 136347495694426) (lf 7583899665) (lf 7583899665)) (node (lf 8658067577) (lf 6789167508031340363788) (lf 8658067577) (lf 8658067577)) (lf 107214866432044)))) (node (node (node (node (lf 1138823) (lf 107214464729134) (lf 1138823) (lf 1138823)) (node (lf 11068532865973856010252) (lf 113254932512796) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1108007568553853078) (lf 74771354607624) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3318163) (lf 76973599129612) (lf 3318163) (lf 3318163))) (node (node (lf 10403029131) (lf 109964249743432) (lf 10403029131) (lf 10403029131)) (node (lf 101717107957911) (lf 1116992771199516716) (lf 101717107957911) (lf 101717107957911)) (node (lf 16040927463) (lf 129755190755364) (lf 16040927463) (lf 16040927463)) (node (lf 3391803) (lf 909830483788398628) (lf 3391803) (lf 3391803))) (node (node (lf 10268893319) (lf 864770297587662864) (lf 10268893319) (lf 10268893319)) (node (lf 106115557187765) (lf 105565196877888) (lf 106115557187765) (lf 106115557187765)) (node (lf 16175194343) (lf 1044943978019749958) (lf 16175194343) (lf 16175194343)) (node (lf 3260781) (lf 1044932977064706098) (lf 3260781) (lf 3260781))) (node (node (lf 2214797329) (lf 1116971880478933008) (lf 2214797329) (lf 2214797329)) (node (lf 7047028807) (lf 105559559454784) (lf 7047028807) (lf 7047028807)) (node (lf 16712016057) (lf 8560117987306438590472) (lf 16712016057) (lf 16712016057)) (lf 107212584484888))) (node (node (node (lf 2483134469) (lf 107214061666350) (lf 2483134469) (lf 2483134469)) (node (lf 8781505959233624260750) (lf 900819985864507420) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1827031) (lf 122604942032908) (lf 1827031) (lf 1827031)) (node (lf 3375385) (lf 91264028819476) (lf 3375385) (lf 3375385))) (node (node (lf 9731940485) (lf 1080981571400237142) (lf 9731940485) (lf 9731940485)) (node (lf 1405189058732695606) (lf 109957605818412) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 13282196226605860028488) (lf 1044940128051331110) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3260741) (lf 1062977062656868388) (lf 3260741) (lf 3260741))) (node (node (lf 10268893321) (lf 864790094165835792) (lf 10268893321) (lf 10268893321)) (node (lf 11806208975238779568160) (lf 7379562420672666271798) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16175194349) (lf 6567671468958578475016) (lf 16175194349) (lf 16175194349)) (node (lf 3424633) (lf 8707755016679445807160) (lf 3424633) (lf 3424633))) (node (node (lf 1466531) (lf 927825091356885016) (lf 1466531) (lf 1466531)) (node (lf 13893197963) (lf 963880277863219272) (lf 13893197963) (lf 13893197963)) (node (lf 68727329366077) (lf 891787500795248648) (lf 68727329366077) (lf 68727329366077)) (lf 12080930844))) (node (node (node (lf 13355835527) (lf 900827140072210486) (lf 13355835527) (lf 13355835527)) (node (lf 100617462112403) (lf 109957605818396) (lf 100617462112403) (lf 100617462112403)) (node (lf 1876131) (lf 105014500835348) (lf 1876131) (lf 1876131)) (node (lf 3227941) (lf 1044943972181000212) (lf 3227941) (lf 3227941))) (node (node (lf 11745222791) (lf 136350381604984) (lf 11745222791) (lf 11745222791)) (node (lf 16711688377) (lf 131948912312364) (lf 16711688377) (lf 16711688377)) (node (lf 7315742795) (lf 860290895269298232) (lf 7315742795) (lf 7315742795)) (node (lf 3244369) (lf 891803990382641190) (lf 3244369) (lf 3244369))) (node (node (lf 33537050976269) (lf 7600896307069098344464) (lf 33537050976269) (lf 33537050976269)) (node (lf 680003) (lf 963870382258569270) (lf 680003) (lf 680003)) (node (lf 1675405039932162148) (lf 765686706262540296) (lf 1675405039932162148) (lf 1675405039932162148)) (node (lf 3506559) (lf 129749620506692) (lf 3506559) (lf 3506559))) (node (node (lf 1515687) (lf 7600878297068635340824) (lf 1515687) (lf 1515687)) (node (lf 999912930287337614) (lf 1080977167783510094) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 2105583) (lf 1062926485121433612) (lf 2105583) (lf 2105583)) (lf 13087014940))) (node (node (node (lf 10268778631) (lf 900825483422752832) (lf 10268778631) (lf 10268778631)) (node (lf 103366442524850) (lf 95663954444332) (lf 103366442524850) (lf 103366442524850)) (node (lf 7852630117) (lf 105015977410596) (lf 7852630117) (lf 7852630117)) (node (lf 3408175) (lf 891806189405683748) (lf 3408175) (lf 3408175))) (node (node (lf 1812111379) (lf 79167790219280) (lf 1812111379) (lf 1812111379)) (node (lf 7010609527555859234970) (lf 95663954804782) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 13429788193594314407980) (lf 111057050353732) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3408225) (lf 8707691958588081111082) (lf 3408225) (lf 3408225))) (node (node (lf 1826977) (lf 9150485859658302554128) (lf 1826977) (lf 1826977)) (node (lf 113812943986823) (lf 1080966172667281466) (lf 113812943986823) (lf 113812943986823)) (node (lf 16577650871) (lf 6567806576947399835656) (lf 16577650871) (lf 16577650871)) (lf 864780748316999696)) (node (node (lf 1053937981793255562) (lf 900803496679899160) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1513271052682723344) (lf 131949717749856) (lf 1513271052682723344) (lf 1513271052682723344)) (node (lf 8658034801) (lf 8560054939110678544396) (lf 8658034801) (lf 8658034801)) (lf 107215269134380))))) (node (node (node (node (node (lf 286725) (lf 10939482156) (lf 286725) (lf 286725)) (node (lf 59926403964965) (lf 1080947480969560088) (lf 59926403964965) (lf 59926403964965)) (node (lf 12470512453668770955282) (lf 1004379691844468744) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 8657838145) (lf 6936804511016068513804) (lf 8657838145) (lf 8657838145))) (node (node (lf 10268844169) (lf 107215269347392) (lf 10268844169) (lf 10268844169)) (node (lf 31339772796967) (lf 105565196386348) (lf 31339772796967) (lf 31339772796967)) (node (lf 6778560549) (lf 108858027065380) (lf 6778560549) (lf 6778560549)) (node (lf 3227955) (lf 1044932977064558628) (lf 3227955) (lf 3227955))) (node (node (lf 12013756563) (lf 900799095143366672) (lf 12013756563) (lf 12013756563)) (node (lf 1548349) (lf 900819993112412214) (lf 1548349) (lf 1548349)) (node (lf 131957302051044) (lf 127556167467076) (lf 131957302051044) (lf 131957302051044)) (node (lf 3539297) (lf 891806189405896746) (lf 3539297) (lf 3539297))) (node (node (lf 1237135) (lf 9150512881256066826256) (lf 1237135) (lf 1237135)) (node (lf 127007486173319) (lf 900825485033406528) (lf 127007486173319) (lf 127007486173319)) (node (lf 70926621122665) (lf 8560054936911655288840) (lf 70926621122665) (lf 70926621122665)) (lf 927848735286345744))) (node (node (node (lf 1335435) (lf 900827139535339566) (lf 1335435) (lf 1335435)) (node (lf 11142112669538808283150) (lf 900815587817930780) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 2040009) (lf 1004411577682149384) (lf 2040009) (lf 2040009)) (node (lf 3326217) (lf 1062926485658894348) (lf 3326217) (lf 3326217))) (node (node (lf 11476885643) (lf 113260637143118) (lf 11476885643) (lf 11476885643)) (node (lf 7010591510958326464662) (lf 1116994970222805036) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16040911015) (lf 14966226980) (lf 16040911015) (lf 16040911015)) (node (lf 3350935) (lf 111055641018404) (lf 3350935) (lf 3350935))) (node (node (lf 12282159239) (lf 79171280011280) (lf 12282159239) (lf 12282159239)) (node (lf 12886450356) (lf 109963243389000) (lf 12886450356) (lf 12886450356)) (node (lf 16040911055) (lf 1062960569982378058) (lf 16040911055) (lf 16040911055)) (node (lf 3408241) (lf 7305757431078695960632) (lf 3408241) (lf 3408241))) (node (node (lf 6510092321) (lf 83565836730392) (lf 6510092321) (lf 6510092321)) (node (lf 57729259970569) (lf 1116998268757999680) (lf 57729259970569) (lf 57729259970569)) (node (lf 8389615707) (lf 8560136001704948105224) (lf 8389615707) (lf 8389615707)) (lf 878307490654584856))) (node (node (node (lf 9463472261) (lf 12080930906) (lf 9463472261) (lf 9463472261)) (node (lf 16174669969) (lf 1080966172666970140) (lf 16174669969) (lf 16174669969)) (node (lf 942181) (lf 105012756250636) (lf 942181) (lf 942181)) (node (lf 3391773) (lf 97861098684436) (lf 3391773) (lf 3391773))) (node (node (lf 5301739535) (lf 131954482479194) (lf 5301739535) (lf 5301739535)) (node (lf 12953526455) (lf 113256140750892) (lf 12953526455) (lf 12953526455)) (node (lf 15638257865) (lf 860288695306485802) (lf 15638257865) (lf 15638257865)) (node (lf 3227975) (lf 6936741474914936373286) (lf 3227975) (lf 3227975))) (node (node (lf 828750302635278472) (lf 98965710962704) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12953559225) (lf 8855301946572114755638) (lf 12953559225) (lf 12953559225)) (node (lf 1153054011731837160) (lf 8559919828922833928200) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 3219847) (lf 1062952873400762428) (lf 3219847) (lf 3219847))) (node (node (lf 10773348923200854310916) (lf 7084333434206809341976) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1941645) (lf 1117002666804461640) (lf 1941645) (lf 1941645)) (node (lf 14020102025498824900668) (lf 765688905285664780) (lf 14020102025498824900668) (lf 14020102025498824900668)) (lf 107214866432028))) (node (node (node (lf 1122313) (lf 1080971125167358006) (lf 1122313) (lf 1122313)) (node (lf 102816619585683) (lf 1080977167783411740) (lf 102816619585683) (lf 102816619585683)) (node (lf 1990891) (lf 122608834625556) (lf 1990891) (lf 1990891)) (node (lf 3211559) (lf 801731996492808228) (lf 3211559) (lf 3211559))) (node (node (lf 1140973577) (lf 810731505474273296) (lf 1140973577) (lf 1140973577)) (node (lf 94905178124558541550665754) (lf 136347764326444) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15906726091) (lf 1044940129259290680) (lf 15906726091) (lf 15906726091)) (node (lf 3293523) (lf 8560199068592405823526) (lf 3293523) (lf 3293523))) (node (node (lf 778273) (lf 7379562399781945344016) (lf 778273) (lf 778273)) (node (lf 11953940559313576148996) (lf 9150666024534118629430) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8121147447) (lf 74772293910536) (lf 8121147447) (lf 8121147447)) (node (lf 89619861569552) (lf 8707908146763358076998) (lf 89619861569552) (lf 89619861569552))) (node (node (lf 1908921) (lf 7379562404179991855128) (lf 1908921) (lf 1908921)) (node (lf 7583948873) (lf 1080977168588996686) (lf 7583948873) (lf 7583948873)) (node (lf 2023663) (lf 747674508521160716) (lf 2023663) (lf 2023663)) (lf 13087244316)))) (node (node (node (node (lf 155659) (lf 131948911886371) (lf 155659) (lf 155659)) (node (lf 33538124849165) (lf 9150666008041444212760) (lf 33538124849165) (lf 33538124849165)) (node (lf 47834326425623) (lf 74773166325768) (lf 47834326425623) (lf 47834326425623)) (node (lf 141303889133760) (lf 846753700323491852) (lf 141303889133760) (lf 141303889133760))) (node (node (lf 1138699) (lf 1080971125838446656) (lf 1138699) (lf 1138699)) (node (lf 65424767508503) (lf 131953475846188) (lf 65424767508503) (lf 65424767508503)) (node (lf 7986815079) (lf 12818464804) (lf 7986815079) (lf 7986815079)) (node (lf 3359031) (lf 891813885987192868) (lf 3359031) (lf 3359031))) (node (node (lf 1243006692703223812) (lf 1080943082922541072) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 33539064438813) (lf 864793395116638266) (lf 33539064438813) (lf 33539064438813)) (node (lf 7584211023) (lf 129749620613188) (lf 7584211023) (lf 7584211023)) (node (lf 3178857) (lf 8560181056392919564330) (lf 3178857) (lf 3178857))) (node (node (lf 1826959) (lf 8855401004873196158992) (lf 1826959) (lf 1826959)) (node (lf 8486430125394151096454) (lf 927847082797678656) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13872496543863466164280) (lf 7305712368694143107080) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 107212048171024))) (node (node (node (lf 7158066364012550996100) (lf 95668451147822) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745452199) (lf 105565196386332) (lf 11745452199) (lf 11745452199)) (node (lf 12765696389844703002650) (lf 1044909887320743944) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3326221) (lf 103358119837716) (lf 3326221) (lf 3326221))) (node (node (lf 1155085) (lf 1080977167783411747) (lf 1155085) (lf 1155085)) (node (lf 9076653868811560468630) (lf 963875879145439276) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076870068535266164902) (lf 1004403883113906214) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3473729) (lf 7785185316) (lf 3473729) (lf 3473729))) (node (node (lf 1253401) (lf 810743600102359056) (lf 1253401) (lf 1253401)) (node (lf 516151) (lf 131953475846234) (lf 516151) (lf 516151)) (node (lf 62129856946281) (lf 1062977068226936936) (lf 62129856946281) (lf 62129856946281)) (node (lf 3539313) (lf 891813885987291192) (lf 3539313) (lf 3539313))) (node (node (lf 105563922038928) (lf 1080947480969052184) (lf 105563922038928) (lf 105563922038928)) (node (lf 15638012041) (lf 1116998269026631744) (lf 15638012041) (lf 15638012041)) (node (lf 16846315707) (lf 74772294172680) (lf 16846315707) (lf 16846315707)) (lf 1080971123154092056))) (node (node (node (lf 2617319431) (lf 131953476264048) (lf 2617319431) (lf 2617319431)) (node (lf 16174817425) (lf 927847081589604380) (lf 16174817425) (lf 16174817425)) (node (lf 876611) (lf 909804096918732812) (lf 876611) (lf 876611)) (node (lf 3408159) (lf 1044938474622779412) (lf 3408159) (lf 3408159))) (node (node (lf 5301723143) (lf 131952334995552) (lf 5301723143) (lf 5301723143)) (node (lf 16711622839) (lf 117654187327532) (lf 16711622839) (lf 16711622839)) (node (lf 136905372803273) (lf 122606955561002) (lf 136905372803273) (lf 136905372803273)) (node (lf 3162443) (lf 801731997700866086) (lf 3162443) (lf 3162443))) (node (node (lf 6107144219) (lf 7084369458605781860368) (lf 6107144219) (lf 6107144219)) (node (lf 12953526433) (lf 900819987475267638) (lf 12953526433) (lf 12953526433)) (node (lf 7986896979) (lf 828737101985120264) (lf 7986896979) (lf 7986896979)) (node (lf 3506557) (lf 108857154650180) (lf 3506557) (lf 3506557))) (node (node (lf 10847144907794593103878) (lf 900818891721736216) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7449731143) (lf 109959485063240) (lf 7449731143) (lf 7449731143)) (node (lf 1007727) (lf 747674506507878412) (lf 1007727) (lf 1007727)) (lf 109964249595932))) (node (node (node (lf 40133852274697) (lf 864793393975787578) (lf 40133852274697) (lf 40133852274697)) (node (lf 8929061901273753084066) (lf 131948912263196) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1990819) (lf 91263693275172) (lf 1990819) (lf 1990819)) (node (lf 3162411) (lf 891803990382395428) (lf 3162411) (lf 3162411))) (node (node (lf 9731956873) (lf 7379382255796850196496) (lf 9731956873) (lf 9731956873)) (node (lf 138001394393267) (lf 7379535394676855488558) (lf 138001394393267) (lf 138001394393267)) (node (lf 15772246187) (lf 1044940129527726140) (lf 15772246187) (lf 15772246187)) (node (lf 3490135) (lf 7305712387385840779306) (lf 3490135) (lf 3490135))) (node (node (lf 516111) (lf 8855301925681393827856) (lf 516111) (lf 516111)) (node (lf 47834058006599) (lf 900822186498523194) (lf 47834058006599) (lf 47834058006599)) (node (lf 16712130791) (lf 6272640657369000624136) (lf 16712130791) (lf 16712130791)) (lf 783715955024183312)) (node (node (lf 32438747504683) (lf 8855301930079440338968) (lf 32438747504683) (lf 32438747504683)) (node (lf 7583948817) (lf 117656066457686) (lf 7583948817) (lf 7583948817)) (node (lf 1958079) (lf 8707610877302113878028) (lf 1958079) (lf 1958079)) (lf 13087703084)))) (node (node (node (node (lf 1204357) (lf 136352529055788) (lf 1204357) (lf 1204357)) (node (lf 11068316684945203691532) (lf 100059182366748) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 16577650887) (lf 860280996443275272) (lf 16577650887) (lf 16577650887)) (node (lf 3219847) (lf 891789696731480076) (lf 3219847) (lf 3219847))) (node (node (lf 5033287691) (lf 927851487487967304) (lf 5033287691) (lf 5033287691)) (node (lf 93696104730989123407855654) (lf 963870381587218476) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 7449927719) (lf 127556167467044) (lf 7449927719) (lf 7449927719)) (node (lf 3277113) (lf 101162854842404) (lf 3277113) (lf 3277113))) (node (node (lf 5838675991) (lf 98965710536720) (lf 5838675991) (lf 5838675991)) (node (lf 68723839311917) (lf 105565196648512) (lf 68723839311917) (lf 68723839311917)) (node (lf 7449731119) (lf 14966227012) (lf 7449731119) (lf 7449731119)) (node (lf 3178861) (lf 828760192534904882) (lf 3178861) (lf 3178861))) (node (node (lf 2214830097) (lf 1116971880478883856) (lf 2214830097) (lf 2214830097)) (node (lf 4899528773) (lf 963875879414054976) (lf 4899528773) (lf 4899528773)) (node (lf 16712130745) (lf 7305739390291907379208) (lf 16712130745) (lf 16712130745)) (lf 89619862355984))) (node (node (node (lf 2483101701) (lf 1080959575597277230) (lf 2483101701) (lf 2483101701)) (node (lf 96218744414351) (lf 136351522422812) (lf 96218744414351) (lf 96218744414351)) (node (lf 778331) (lf 76972189450252) (lf 778331) (lf 778331)) (node (lf 3277077) (lf 127550328438804) (lf 3277077) (lf 3277077))) (node (node (lf 9887652990688889487364) (lf 113262784905294) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 66524279136281) (lf 1116998268757737516) (lf 66524279136281) (lf 66524279136281)) (node (lf 13282160193960349040712) (lf 1004411579695415334) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3178821) (lf 1044946171204288548) (lf 3178821) (lf 3178821))) (node (node (lf 31338296188937) (lf 8855220860888101011472) (lf 31338296188937) (lf 31338296188937)) (node (lf 1564855) (lf 1117024661063794800) (lf 1564855) (lf 1564855)) (node (lf 8657969261) (lf 630578717038575624) (lf 8657969261) (lf 8657969261)) (node (lf 3342709) (lf 1062950674377506872) (lf 3342709) (lf 3342709))) (node (node (lf 417827) (lf 819738698689380376) (lf 417827) (lf 417827)) (node (lf 12175256455500754599946) (lf 8855365006862502707272) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 68727732019261) (lf 891787498513547272) (lf 68727732019261) (lf 68727732019261)) (lf 10939105308))) (node (node (node (lf 10134560903) (lf 878304194132918326) (lf 10134560903) (lf 10134560903)) (node (lf 11289920813158002606098) (lf 1116998268757737500) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1925349) (lf 12818087956) (lf 1925349) (lf 1925349)) (node (lf 3522847) (lf 127550328700948) (lf 3522847) (lf 3522847))) (node (node (lf 13892722831) (lf 13087244384) (lf 13892722831) (lf 13892722831)) (node (lf 12416622745) (lf 6443188268) (lf 12416622745) (lf 12416622745)) (node (lf 9150666052579048063176) (lf 1062942977796333610) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3293515) (lf 846767993974652966) (lf 3293515) (lf 3293515))) (node (node (lf 12550627467) (lf 9150404794865009737744) (lf 12550627467) (lf 12550627467)) (node (lf 565315) (lf 927841585239539766) (lf 565315) (lf 565315)) (node (lf 137455464243378) (lf 1062924286098046984) (lf 137455464243378) (lf 137455464243378)) (node (lf 3408255) (lf 1044946171204288580) (lf 3408255) (lf 3408255))) (node (node (lf 15503646887) (lf 1116991673835913240) (lf 15503646887) (lf 15503646887)) (node (lf 113813078204559) (lf 963883576398102606) (lf 113813078204559) (lf 113813078204559)) (node (lf 115457138689183988937637950) (lf 76970377641996) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 10939482140))) (node (node (node (lf 9740205143287027277830) (lf 102265521143866) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 103916265447603) (lf 1117024657037197340) (lf 103916265447603) (lf 103916265447603)) (node (lf 7852597349) (lf 122606955348004) (lf 7852597349) (lf 7852597349)) (node (lf 3457325) (lf 828755793682972708) (lf 3457325) (lf 3457325))) (node (node (lf 10805715081) (lf 8855121781696298680336) (lf 10805715081) (lf 10805715081)) (node (lf 138001260109995) (lf 900815589428756526) (lf 138001260109995) (lf 138001260109995)) (node (lf 68727060930605) (lf 108858027065412) (lf 68727060930605) (lf 68727060930605)) (node (lf 3490139) (lf 7305739408983605051434) (lf 3490139) (lf 3490139))) (node (node (lf 1319063) (lf 900799096351686672) (lf 1319063) (lf 1319063)) (node (lf 98531217821732469624815622) (lf 8855364999165921312826) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577880247) (lf 747672310437429256) (lf 16577880247) (lf 16577880247)) (lf 878301992559493136)) (node (node (lf 129205167055019) (lf 900803494800850968) (lf 129205167055019) (lf 129205167055019)) (node (lf 7584096273) (lf 8322285658) (lf 7584096273) (lf 7584096273)) (node (lf 8658067569) (lf 6936741460621285212172) (lf 8658067569) (lf 8658067569)) (lf 105557411594275)))) (node (node (node (node (lf 1204359) (lf 878301994572759086) (lf 1204359) (lf 1204359)) (node (lf 1433647) (lf 117653515894812) (lf 1433647) (lf 1433647)) (node (lf 1761481) (lf 105012487815176) (lf 1761481) (lf 1761481)) (node (lf 3350935) (lf 8560181039900245147660) (lf 3350935) (lf 3350935))) (node (node (lf 11476770955) (lf 109964249792584) (lf 11476770955) (lf 11476770955)) (node (lf 135802102669491) (lf 864793387331960876) (lf 135802102669491) (lf 135802102669491)) (node (lf 16577798375) (lf 129749620613156) (lf 16577798375) (lf 16577798375)) (node (lf 3440955) (lf 1044938474622779428) (lf 3440955) (lf 3440955))) (node (node (lf 12282175639) (lf 900799095143497744) (lf 12282175639) (lf 12282175639)) (node (lf 105565801365684) (lf 927851486481334344) (lf 105565801365684) (lf 105565801365684)) (node (lf 16175194319) (lf 122608835002438) (lf 16175194319) (lf 16175194319)) (node (lf 3342701) (lf 1062947375842623538) (lf 3342701) (lf 3342701))) (node (node (lf 4362346521) (lf 79173159485456) (lf 4362346521) (lf 4362346521)) (node (lf 4899528713) (lf 1080969471202115648) (lf 4899528713) (lf 4899528713)) (node (lf 1153058410315186360) (lf 8707691939896383438856) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 89620398571544))) (node (node (node (lf 4630618117) (lf 102266662314042) (lf 4630618117) (lf 4630618117)) (node (lf 1581231) (lf 1080963973643681820) (lf 1581231) (lf 1581231)) (node (lf 1827023) (lf 860278797688422412) (lf 1827023) (lf 1827023)) (node (lf 3424537) (lf 93463052107796) (lf 3424537) (lf 3424537))) (node (node (lf 79174300680324) (lf 117660831416406) (lf 79174300680324) (lf 79174300680324)) (node (lf 106115288719541) (lf 1080973869248479276) (lf 106115288719541) (lf 106115288719541)) (node (lf 136905372803303) (lf 1062954526560845862) (lf 136905372803303) (lf 136905372803303)) (node (lf 3293509) (lf 127551134302244) (lf 3293509) (lf 3293509))) (node (node (lf 12416393367) (lf 900818891184865296) (lf 12416393367) (lf 12416393367)) (node (lf 11806492703664705601592) (lf 7600923349557583544374) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16175194345) (lf 6789032397843495747592) (lf 16175194345) (lf 16175194345)) (node (lf 3449251) (lf 8560199078488010473528) (lf 3449251) (lf 3449251))) (node (node (lf 1315075282931302404) (lf 83569326522392) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 1053955576127045770) (lf 8855401035659521736776) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 114852675792889672658419772) (lf 1044909887320637448) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 13087703068))) (node (node (node (lf 11208417415) (lf 927848737836482614) (lf 11208417415) (lf 11208417415)) (node (lf 133602945179827) (lf 1080973869248479260) (lf 133602945179827) (lf 133602945179827)) (node (lf 1925351) (lf 122607894986772) (lf 1925351) (lf 1925351)) (node (lf 3260709) (lf 1044946171204288532) (lf 3260709) (lf 3260709))) (node (node (lf 13892706439) (lf 136352529088632) (lf 13892706439) (lf 13892706439)) (node (lf 9150449853405433594008) (lf 136347495694380) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 7315742763) (lf 105015709040696) (lf 7315742763) (lf 7315742763)) (node (lf 3293521) (lf 1044926379994939430) (lf 3293521) (lf 3293521))) (node (node (lf 10478020867438799962132) (lf 837748701568385040) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1630403) (lf 100062001315894) (lf 1630403) (lf 1630403)) (node (lf 1675407238955417700) (lf 828737101985251336) (lf 1675407238955417700) (lf 1675407238955417700)) (node (lf 3539327) (lf 7785300036) (lf 3539327) (lf 3539327))) (node (node (lf 1368201) (lf 819738701508034584) (lf 1368201) (lf 1368201)) (node (lf 1071978770998050958) (lf 1080977167783559246) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 2105567) (lf 76973598867468) (lf 2105567) (lf 2105567)) (lf 131952334995484))) (node (node (node (lf 13490004103) (lf 927847087293972544) (lf 13490004103) (lf 13490004103)) (node (lf 12349513906) (lf 1080959575597105196) (lf 12349513906) (lf 12349513906)) (node (lf 7315693637) (lf 12818350116) (lf 7315693637) (lf 7315693637)) (node (lf 3440943) (lf 1044928579017981988) (lf 3440943) (lf 3440943))) (node (node (lf 3422724115) (lf 783705503086903312) (lf 3422724115) (lf 3422724115)) (node (lf 9224227824150620029098) (lf 1080959575597514798) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 13429788191944845590572) (lf 122609103093828) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3440993) (lf 846770192997908522) (lf 3440993) (lf 3440993))) (node (node (lf 1269911) (lf 900799098633388048) (lf 1269911) (lf 1269911)) (node (lf 127008023060679) (lf 102262903668794) (lf 127008023060679) (lf 127008023060679)) (node (lf 9150697582724241866934) (lf 6789167505832317108232) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 878307490117713936)) (node (node (lf 1053944578863022218) (lf 927825092565123096) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1513271053890732048) (lf 136347764326496) (lf 1513271053890732048) (lf 1513271053890732048)) (node (lf 8658034785) (lf 8707628891700623392780) (lf 8658034785) (lf 8658034785)) (lf 109962102112300))))))
set_option maxRecDepth 524288 in
private def p25905 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x732116c3310459089e198822687730d6c1dc4297865e0a5a114c331045107160d881c4838306c40e04259836e096237bc32b1ed50d061958340867f0cac19f433d86560cf235ac04306c910161ae840486e70d641b9437586b20dd2200c35d080110261ae840888070d742014431886e10c2328c6b50ca11ace35a86b28d4b1ad435246958d6a1a52321c6b50c8505ce38281728c931c1432446a78e0a1bda319c7050c65190638286408cc71a9c331462f8d4e18ba313c6a70c4d1a36353868c80231be400846df8df21b7a316c6f90c591b9e37c86e68e531cac39446818e561a0233bc72b0ced1bb639f86ec8e671d343a546f58e9a1bd234ec74d0d3919ce3a686728e131d54384461b8eaa186a379c7550de51ba63aa86e88d371d5434d468f8eaa1a3a391c7230e651a5e39186968dbb1ce436e46d38e721b4a315c7390c5514663a385188db71d1c36d44538e8a114a308c7450c211b8e3a286e28baf1d6c2eb47538ebe175a390c7570bad1c363ae85d68e171d642eb47098ea6175a28cc7210a31114e38484528caf1c3422946558e16114a0b9c65502e5194e32981728ca3195c0b9464d8ca205ca30dc64d02e5004630d80108c2b185400846118c220042172c32d05c90b9e19682e685d30cb4174442f886e10ba208c4390821104e21c8412882b10e420a43b786b60eda1dac35b0769101e1ae8406888310d422050038376400a7ffc1a71ffd3f063038fc09f470d5c7d141c78902071a1bbc35906ed08f619c823c87c710fc1f141f9837607e20fec1bb03f907ee0dd81fa877f0d841df43dd887e0f721edc43f07b50f8621f83e085530cdc15442ad866e0ab2157c337055d0c1619a830485ff0cd417f42fd866a0bf20edc1b903b507fe0dd81fe9ee3028c7b8426d837a09b2138c1bd04e10e461af8390883b10f420e42a7866e0a9a155c337055509d60de827484df06f41374273837a09ca100c1bb04010e4e1af8392871f0d7c1c7438b86be0e2a1c6c35f07190d4e1998352a0030d7c8004b0d83762c327d2c3371f4918fe39f863e8c9f193c0b9500d80860da2805c101154d1a4e34986ef8e0a1bba348c73f0d21402602d8190a00f15741b486bf0e69401607f8aa6a00708c405181fc895718e439a44a38956128c2cf500180c612b41c940dd81ba0364017436986ae0da27ffc4350c0e1102325c6b50c952dae0d38b6a9ffb06a40a34ffb8a3a146c2384ff9866e047c1534ff78dfe1cf639f873c954f0d5c021810f1fca0da2524caa714ae29241848a2496d710d430384411f860d0a553cb6b156e0c2c5534301866a0c027fac17502fe051a7f9c4ab094e17c212bc1b704ad2dae187831516d53fc603a8fef8e26189637c86249fdb3d541e68f5a9fd703141164303866a0c0a586c4ef015607fa582c4790971275e26f84e11eb127360da809103e5184e10686129397272c4e68b0505722c324e6c2b3056e2c6a4e5c9d713960ad44e64fe9807e0dae23f836a8c2711fc26f8357036a024401f86128d7f1be435f4fe7820201047cf8637021d18e637c86388dcb06c437287230cbe07127f2c6c10c771a9c31d4fe388be11842d94fe18a220cc4062822a9fbf17ec1a0436786ae11fc1b34fdd81223eca7edc47d0b7a13fa7ecc48109be06d404881c703e23e1432c4fd78c6a1a163a286849fab035c07c4fd39fa612142408f649fa73ab423e8eae85330cbc14c4fd18c461ae27e0c32b1f813f3e01c83669f9b0d7c02e80e107253f2e354867b8eaa19ea7e4c17b031a03e27e3c6fd0c8f1d343234fc5829e10c21efc43f01c20f7a7e1c6b10e071c143814fc1834e0d127dfc3350b62146c2f84fbd81fe04427ddc47b03890dde24d805306ed3ee60e18f9180e61c4632d86238e8e188a30bc6b90c2e1c447c84fb78e3619727dac6e90eaa18f27d9c03301d202da7d8c6c30d6d0d8e1ab83629f5f114c38b87450e11071e0d8803d0426071a7d6c4dd09f53eae1ab836a9f53137c10684fa9f4f1aec38dc7390e3503c607880be8c3b1afc30e866f8cc2070a30cc6190e66157a309c1f30cde184c35b836a9f4b15f409582aa8d9f1b3c3a286b69f47120c021836a9f4304040884f9f890a071a7cec19b02e6110432687550df518de32f87230c6d3e6e05b83ef09f53e6608b85651f2f04ec2c886410e0a1d027cac32f022a159c14d85911f271a3c3aa873a8a03027c05f44fd8b2a16642f844458a02111427e4f91889612e27c3c449096d3dee04f822f03f919967c3866487bf14a41ef4009887e14a41f140038012000c7bd4f8f823e0b0c0a3466d887e0f7a30fc61f0cd93e3633586cb8df21b2a7c5c7450d9d1b0e30986c2800f001c0008493039d3e263618f878e8a1c3a7c2c7450cdd1b1636286d08d33187c34c4f838c321b927c0c00900023dfe24883749efb185c38846898c321a22362c6170d893dee26e83b88ccf1d1c33346d78c3a1b5a343c7450cc919c634387390ce13de624984b8824b0494094802e823b049c091802e8237047408d802e82df05bc0b485a905d2170c7bbc69b0eaa1d221a1c32b06853dd603d8081005d3dce05980ea9ee306e411b81f8838706c40e14f6f9e5614d47964f6d80b6017c0c8436586ae0d9269acf6d1a6a00cc01b8dc49a6b3db46a5803d1a693db601a803b008234da7b5c1a70681) (q (ReplayFast.packedGroup 6 0xee21b8c49106e1271e02c83908ebb32e44e386590d0a197c3918c710082198431c8111021e32a4661875d03324334879855f0aba0c642fd82b919620d0465686ad04ee1a4465590a504ad32a687a8c70938f271c638804121ea070a3aecc710eba32f423d89c718ba01040e186610d7e32cc61fc3a306d1304e1898a9e938f31c48698ca9040a30fc10383c7197d1d760c4817b18ba1d748698ca903d2079c6098147195a04d44e350d398e243b486890d28ebb31c43ae90f5890a330a3aeccc318e2317402081c30cbe1c8c330863919720cdc19990f30abe1d745494cb9820232e23aecc71008212c42ae810f0bea1d72879c54b197143c60df90ef8c5602da5a3c1c70cba1c6c24084fa93c72eac15b8b46938f0cd419c833313c6271c0f789b8a1db0cd419c90e8a1d72adc1598a9ca1a30cd419c90468957043c255855ca19b433463850cf812202e2315c62b0cb9433686681e7219a433c6558337066632f423d8cb3008a1cac330865f0d7e1c8c1b483a71826051416f858121a143a604f81f8a1cf043c31b872aa1cb160416f50cda19a32ca871c04121b3043c31b81c4a19b43640978487008a0714330863918ba433408750e18732124458250af808a42ba86fc4a1072143762a881030809436e58389cf05662c4286cccad1986317419b83331396433c655854d090a160402090d7a1aa0712867c335066e0ccc13680fb18ba330c0208485038a198432f86390e46043c867812f0b020b7c4e58caca1ab1574391865ea1a732fc1098c3ea1a3330c2a6855ca19f0cd419b826f0a92157466150cd866a0cdc07d80ff04da32aa865c32d0b521c22347c68f0d5125d68658975176a0fbc4bc497587ee0fac4ba50cb92f62edc1f68bcaa193011430e83628aa715542a950c78b52170a862c041037d430e2b2811708294306052809b079142fe01b8485217b01d485dc711038942e61b690b789620ec22e0c5f90b81034e06980d5005d406680c8344a16b05342d482e6a16715ac08c829aa0970c6c0f7904a8827045c2b28412a163094c14049bd87d626f2857c48706d140ae189902aa15b1a543834be5823a00bc12e82aa97732f941f883eb177142ae1f883e514cd42a61f58a5ea14f066c0a79013a0261102852c2b7022a159c14d50a382561072850c1a10275427e2b2858c952f045408b8a96a0c3037c28f9060a13b01bc82e4be597a20f945f2509b8c0613dc7de509983a608f251bc1fd0a4628da4c3c98717f626841f68be4930f261c1fb83ef17c1261e4ce83eb130d425e29480e107c142268448ae2a0530c240f79028a12b0fdc5e6509389ae07aa848c2e9211a0d0a847c1a7202b07bc18485ad02a64054174908d8d3a1aaa845c09f210d422656f83f7125541be8378368a10f13a40fe4fcb9f9608aa842c1a72029420e840899d17c20fa45e65081a102261c1f2897ca1030fcc1f68bb8a0ff16b4839507d808e02fa83dc04f03a141e627681fe9f7b169c2e145c188823ef42e050778d2a1d4a0b7c1ef02dd41ce0f78fe120e60ba283ac1ef1fc1192e3258160a0e71a7433e502b829a16a48158160a0e302dc31786c0a0df12e482bcf7d0d712cee19a905696673ef4220494b9666252c59d506d862a417a58dc63f0d5a0d1251bc4ef0cd9252e51b894b163641ae0cc902120d31ac43818ffea0cf0df41ee50658c8e0582831c67b045141861be83e0a0bf0d0c0b086490d6140de81b8368a09305341899048a0bb045409d505b89fe18bc38f50598aea17c282bc5af0602154e2a985f0a0ab145c1155053897241467be865aa09f16c4181504d8c2219640e150218632408228ac3130a29412e0a690498b520ba2823c4e903f541162fd9043868641062e187330d5540fe0f782e8a07b3df438c503b89a63dfa81cc1c5206f198c3605035830e051a819c3410c8204ea59bc11d0559252e124824b12962cdc1fb8b32a06315ac2b4c119082914562d4814d065a17e40cd84350df61bf434d86470e660ba4173815f02c2170c2e08f730122137c2a680ff09f61c5c7c2868508a607c412b85690a2a1c22817c11f055509ae2d7815504d60c12816c6470c9d40ae2e1864b8c961d42814c1530b5a0ba2133c267054d409e08f82aca04b07f418245218a42151a811c117027540862fd8342a03f12b41c8501d830203e27f3c7250cf61a6c7f3822a82df16a42e1816f0e9219ec115501b8c0a0d0a80cc6330d61405e1a1821d0cee1aba80ac6070685404e7e38160a0231c0c341500f829e0582803c14d02c11cbe359872e9fd7184435b46418c821ac27f3c16905d13f7e381872c9fbb145c1164fd99f061af27e7c5a7085d3f1622085c31f7b1ccc37e4fbb8d7e19527dcc7090df5015e05180ab0cd9015602a805703213e7e0b9870c9f3b147c1f04f958906401a7bfc51f0a8d1d162d387449ef717e42204f738b8211f42e14f6b886a3e723afc0371f711d7615b8f948eb7065c7b9475986623faa3abc32b1fbd1d560d88fe686d70d5c1b5474d84263f623a5c3571f9d1d1e1068fdc8e8b10dc7e2473f86b23dfa39cc0411f3d1cae0d88fba81e3011c078470580863ef237cc1bb1ef509560db8254837f06c40df434586560d12115c331045507ce0da81f283e306d40f8437186b20dc214dc32f053507460d981d0839f06cc0e741cd8366) (ReplayFast.packedGroup 6 0x1c6c27c4cbb887a10fc65d90011a3545be0e2916e996f077c65b4c15887a10fc6139001182932be21e843f19c64004657516f887a10fc8b75181813e07f285ec037009e42f2605cc9b1816326c62d8c6508f640da605cc0b18c945fe23d90c8a1a706d423a90d2a2fb040c2a88caaa2f709342835179809e1d7a605cc0b0732319a8bbc10304b145d61e68d0aa2e70e9c3a54003873a000a8b8c4e903fd45be249849122db31cc8008c88a0d3069c303906906893fde0278ff6981710f421f8395074e0e3402c8c0aa2c310f421f9160a2d70e9c03a5169887a10fc249849122bf32d48008cf8a0f70db41d84ff781d24472662c43d087e33148008d1e9fd313a42834bbf807a070a30ec3571fd2084c01e847b0c391c2e39e870a977b2ef41f58bbe9a17014c24d83749937326c68546d38da641ea64dd15f193534ce0d085ff08823fdc2c84c9b9a66120c7d586c10cc6071464d440f868e0c8a206c43f07a702ac27783be87a3103c20683d307a23e7a067c01d017d032e06580cf0c21459e1758320a2cb0aac156825f22c7075c238505581a241528b0c3ad22b1457e0228c9a9f97034428b8fcaa2bb181419f515b834e0c5c82146198c321af2895c54d01fe0da435b86c10d7a1a1431d912aa2b301641c651578bf2171a8aac565022e180415c83450d5a18fc376873d027642ae20a83a10b21410e2fd85a720851d0623f8740a03f018c80f50a9a15642a452d5153859a0ab27ebc0ff0a9a043c7eb8258a2a30d8c8a7d057096d40760ba901ca29b0b840ff514b80a6073a8a4c24303f9451e1098738a28b08146c4467184b219c44e64c7198e2084c24081c28cdf18b43374c7181261374638514388ce07fa8a0c2eb16191a2e373868aa27f179c2a3513d88f6070a89dd10304b144e604980b68287050c09f8190a26f137489ac53509f544ce249804f039d41ee049907aa26312441d0805106e941ee26e83b8939b137c10689cc8caf124c83d461f8c3e195a897c3a90a6a12da851c57d214544b601e80371a85199e333865aa2571c8c12c87050626157a894c487224f01140e251038d0a196287dd0210c361aa282fc19920bd30fe2438c3ea1ef121c02281c29f33121c022861d1f5532f665e870c9f030c345434d1d8d661d0a38ec7230e3932ae12c868d8d1a195a647c60106892aa618c8aa89873187c3604097812e30e46514c47809e447261cc09718fe32ac61c8d1d18ae323c2a58c470e6a157c19a83330b7a0c8c63e4d1d878e3272683c6b719971a1c0e74cab812e32ac2418c7e9957328c04bc097090e12146894c5389be13ea623c6bf1f451d067d58fa709f5025e04b804519550ca602783a52239025e6298d07180a311c6808c610082332c6898d1d038a152c080835d0eba06cc19486590cc2197c37186390e4610142038fa1021e15742af8565022e169c0a781950bea16447cc8741009e1a9c0b98611012e10c268ec0e50082311c3ae81c50cc2189468e80f3183d3476027813500e1332e68e8d0d06720ccc8768251199614b410384df2249347619c83330a82094267ac36d07c132e62c4855c984b30943604c5398a630fe022872b0cc21afc61f4c5398a61cac0208c6098a7311c32d8f7d18a6307c3ae8493197212d40f28cdf0b12344a65cc52d06720ccc079825098a7196c7be86610c4a1d7424983390666013c01b83a921ed3096331872a8ebb30943ae8f81184a314c23d875d0e561964330865b0d86189435f8f7d197230fc8814cb9984a314c23d875d197243ec68e8cf4a1f70ea4248805121f544960e08fb709f5448e29a84dd222713ec87fd0ff0e3d43362488535219943d619c833304a143361ce84b69fdf01cc7f784b69f67311c1028cca9f03011401b910298a71d740ef90cd18a63e041e38d2e9f033094866875d1f02081c8894f81a19a30b487a8d071a3a1b043318f811849314e87a90cd18a63ecc61290cd0eba0814889d11719a143d686691149f6743346128c2d006e070c86686610d7e341c68ecc25006e34741b44f81806e070a691c62d1f651b1626f84dd19a243d46914003879a000c3628f80984b444c612912318fd438624884b6984b309463f4c858d8a0ee2612d0cd192e11e43ae8cb903be30941b486b91efa07746428c7921c216246514d1da19a1d7465c83a707363472891c04500723032890cb3d056e2e2a88fc467040133ee0488093199643d467d511d80720da47e88072a2371b2c32a5119856e0ae45494c2587320e9c6125117866a0cdc19c8c5d83f631740fc5115a22a11ec23c8c7ea22b341c2438c968c9b1a44326511383be1d72888c0ff021d443e0288074a21b16244a5510b808204d485e50e5825e4392884d051096940de02290370389441e028813500e9441604880b6a207077c60f51019efa12da87fc663038543f635f8368a1f71cfc03990f987de12da87bc073096e03942968250a1eb0cd419c84ef01560802879c0370e55439e82884b6a1a7137c22950cd83c21d72829c4e1077140e632c81c49f3704042a58404998711ec829872a997f12140e24cbd887603440b948e991d20ad447640118022198265cc337067232ce256806303b532c6020813521cd317622f801d03b51d763ae8c5c995b01142438caba0723eaa654c663038931c632c86610cba3e2c316871b1f36))) (q (q (ReplayFast.packedGroup 6 0x49de4a083e5127d34761f68b828b1f34742c7527180a60742934c5f508813dde7bb9048a49b1804938517f874645fa804c11305352da62d38b6896cf17bc2f692692012076a49ec94b127a0ae44734971927a252c15a893a92af096c9268300929f159c15a8b6691f3011c04648e991f223a415c82b7129d23e64b888f90566255a1c2c38500c949d61f28988a33b46744b6527386fa01928bbc54d22ed26a64d582b513511e9692182b50f4949c62fa8ba890d322441598868a48b49c492289f6a4e30fc41f389fe9eeb055c7ba526f8c020d022d6c32d0b5949b62528392a4d7035c1ee51d98bfe18045d24b678c02476206ac0d500c927864f082b513dd278e5b389e2a3b718048ed526980be3fca933cb8917a20ae44fc5265834e066c0d089aaa4c712941c5525b88aa496a010c021003a004c0ea811d00c949864fb82b91799497e4f6819514a5497615c89cea4b7115c295525988fe44727f9c5ef0bca17b42ee8ff2a4af027404d8190a4ab004c00a80e2a4a713ac0fe5251814e06427f9cff303b5493e08c9248a49b05fc155524b83020c123abc2b90ead3dde7bb90c68b5b10d42d691b2a493053c7b5524789d607ea922c3eb13e5490e3d382b710b549063bb82b70ec948fe1f9922aa15700841c7503388c2119c2954757822e15940cf860106321d5c81986ad0dda1cf4855523d942a0c2c54251b585fe46d4180523ba4760aba173c6a305cd45f60db917ca47705fc182523989c6141a91bc1b9037a0aa291ac49d09ad463e293918ea467098c180523194460c64572480586be201485187f2a23317742f382d90b3d43ae88c90ea902f0134039480d902a205c238480b90162034238522f84be0aaa2c9c2b5238d163e2c985cb0b1d48b60718190a45724841f2891ea453028c0fe52278d3a193a83dc06720f52cce59990c6a44b2a1c15c89b4a4470c6451052218582487290fc2eb03f5487612d8fa4a43704ac1575157832a17d45999156a4332b7c15b8a98a42f0fdc90b42cb8596167a90bc3eb1241485618e827504fd42ce1cb8eaaa0ef0cbc2b5907721652d9e15c82b316cd3ed67da813aa4270c647dc462382fe0aba14cc1150531185603986230c2948460cd9007861e401a907d00107614836348829aa1770e9c1d08ea480e342ec038520b8922330a904c0451f55481e13f8261064548161f38b8ea407159c15b8590a4030f9c1f88ac6a3ff159c08a8f96a3fb040420251fb8c4a01ca8fcc667038947de09582aca3eb0fc44934ccb9996196200fc01f011947ce1cd8f0e9ecf37047b0839b1ecd452e24d914aa3e3066418c8756a20b1bd4355466f807a19bc882464b829e192c7de513b8a9a44ea8f7c2eb04fd47b602081c2a3d72cac4a483ed166147a61758322a3cf10742164f7582aa3dd28f2c6012065295652a8cbb173d40ce0cf9032a3c7027405f4fd19fa201e28f0cc471ce5477e24991330ccb199425b468f8c02067c34751dd97220fb45d251db833e47661a091d79a3a16428eac06108320e428e9c567022a3e7a067c013019d46fe00a91bea3a32b0415c8aaa8d1f42943478340936f0ad44db51cf806a358a8e6c2f103fd472e1b784149f870e841d38f529f733ffc7e186f68b5b16b47dc51c983a6454a8e3c5670b2147161f68ac8a3873f443a551c18d7e45ca8dfc01d01191c3e02c838e800f124c1d184b70e1e1c4c34386bf000e0da28dec3a306cd46ee2a691b981fe09628dbd14f06d1457e07f915e8e771cec2c651b5814e07f28bec35d22f944962409124997311dc65c5137890244da897c475225d44d623a9134a13b067484e51a7893a469a8d9c19b088146c6079907ca20f11e488351478362451a8d7c03f1f55433623a90cca33f049c8cf51ad806e44f28a9c11f22a544b6022912ca16b0c4c85a50218332408239cc1b10e711bde30386f6a3570e741d18ea4a2e711e48b941f189be07c28d4c3bd01b60f725d9c479224d0a662b38298930326045e1897707da2eca4bac98312e926064c083f307d22f6a4c0c99307ca26028d2c46308b6135a1c6c0610719260e8d2898307d20fd45ef4983a34a260c1f3899aa34f138c2448470a34b0fcc1f883e51309468e252838ea34301740c8519f83aa0ab28cecb8f07d22e1a8cbcb5707d22d3a6dcd197233a36e41ce8db0a33b46748cbc3a5232d46766dc8daaa3370e7c75851998926073a8cbc3a9073e3d426dcc3a3072e36e28cac55304e5464e0cf8138a32306640d1819f11c1293e52a83eb149d463e2918470a0db066c303906ca30f027c0ff5185829e45b20afc19b02bd45b60cd816094170ad41598a0aa13f17fc84f515f8a9a095a883c399201943661f58aba998b04048714cbb8bfe429a65bc025002e02fa365c6cb0cc132d601a9106982b3054658c43d087e45b260ac4b1182a302a657c43d087e457a60accbb196e30546588cb503ba32ba65accb7182a00dc23d81c50cbe1c8c33086bf087a43640978cb5072a10b42c08cc5230e157265ac369196918de31b9184a31b11ec658800d221532de8b08cb6a317439c0e24cbb820232ea89bc213226d461e2a58cbaa2df01040e2514d8d0a06dc229825909b245328b4d169230e010c22183a306d21b04331916ea313010c1b486b70d0a03fc12b90a5154d461e2588c0aa30b010408751838d76) (ReplayFast.packedGroup 6 0xed4392800b0132112433d8cd704561be40e78cc08e7311cc3a58c33181e01141b3472d985e11cc2008039189a34a2058cc6d080202c427981e9091502c623986d9008a313498192fd0162122469540b18db242bc35b86c10cc618ec7c5806718d6175421d843702ce05c42e687390a721cb431980eb0eb60814058820f0e0a334c1db8cf119b60bac5868d248db31b6464c4c4d86d23f6461546e598aa0f0c69346d98912327a204d2fb06c5100621b84390dca10241d18d290a9610047c186bd1f4631aa204c3950dca34241ce8cf7075230842048d0308e63124640803d1899102602384551a06152c02c91d5180a10ec2198435078e343c29a84090db20ffc07280bf11f2050492b4c2b8a9610dc21c84008dcb30ac201cc8108e6340c631840300821b92626d0390a9610dc21c8c4c8813117422d843708723e2c3718d15081233f407d80a1005d3136371840098570e541d28397260e31341b5cc0f008a30ac21b843906d5313662c8c4d190d0dae2a5930506d531360228d19189a4c261098f989a330dac35b8f8b1a2a0f0c68c4c5998b232440228455138e01641b586c10cc64c240e38c50a613011c07984230119316623984370872152c2008f830d7a3eac7d1804518b14c1e2448473086e10e464f80451a56152c7d593059fb21002696c09b014219b268ac43b086e13741da4371887610e41b84ca581260eda636cc6d1a2a010c69684031f061af47d584871949100e21b84390202100a981c43b086a42bc97d83faa5fb10ec21a92fc84af154412b40578a3e015c843530187ee0fbc59452ff80c64c022b8c5710b3d3db67b681daa3e70e9c8f9519b9e0e3c241d08d82a1774bfc85d919aa60312b41c752ff9ad2358c1cc8d64a0f30bcc83c426f8aa609ba97ed0af07f24bee36e86baa5f3065c18d80b302c14bde0d1831706854bd60d1830906853f760688fdca5e70ae4834473f8d5a1bb486183ed21c23e2439f52f18ade15b423852ef8aca1642976c18707c14bae3568fc0a5d30944973c0e10a524b841ef45cb8b960d1266ac379212d01e615c8fc080ef081466a400180f2000403b52638716498c972c4a90be14b8e0dc823ca5c32c3411e52df83460d0a96ec11f028d4b6e1038e3e8b1f068c2c752d983d2079c0a350938372119422e90929f033e041ed50ab88ca42aa96bca8925ab2c4418b8b268fff1ffc400802ea5a7115422f8506a5a3082c74f4f81872201743364a85950a3e0454851d7a3ae0d12967c197063602cc325509189ca141a0b2c5e50bb2151a0b1c30903de18142888163045605940b4909082c719f433d869d0d520ba40b1901a998b121c66241bf8362013c00881be9e37040407f8f1aa59b180c2fc8bac9e772f3c5c3831914b926c64d88f35072e3cea956c48725594a462799290a49b17fc92651d98bfa4762917c577245d0a6615b8298a3ef15f48fb43d188760f42655c1b719554b2e1098e76a59317fc22050f19f4e0d8a709c03d21e137e66e88e129bef37dc109820d1cf537de6fc82071bad37466e88df6a53f3af494f8e249ba3085410582111ba137de95f8dd5040e37da95fc213257d4b1e02c91a2893b127429552c59d3e38441028f008c8304ec320833ca06f121c81b52c39b9e082473252bba576080c1078df896bb045408b8b5c9df3137426f8ef8a1b32afc86c8abca5833a5470682051df94afe10682151cf14a86950820d0426357295ed24513f145560cf9154a0a7026482952bb9cf608246eb52b9841e080c6f052b7840634ea95ac2091ab94ace08d8ffca5630404553c483154d4abe2418ebea55b11fc23c8ebca55711ec24092a9890e3d82953c6c322e94a9676a82071d8940562a6855e93eb152c2af49e593ee26ec4f389e5139240544fa528786164a1a951ce57074a35525c8cb911b060e8c6c34b9187522e426d3d2a31b4e0e8c6d152a387520e947a252a19a76081c69b49dd856a277294fc2051e2945166a491451ad54a760278f90a537013c94d42398472494a94dc4811f2300dc7c881c49e8f3ab478582031e8d3f463a580391fa14a660218f94a1e3024410290f0a52f01046a9529589020712949cf531a163b8282dc4df041a024482d80b6a52311fc7e94c259b523d2c7508f47007230948b9528f9afe081c6af528d9dea081c746525f829a07bc1724a419482497a945d0eb13714a26944831506162a82944ca1b06122912943c14d20bd4a160cc894e967f0adc59f49b7a1d626dc4e14f419e82084c74949b187460e7479749a9935226c2932c6a10d02415292fd26524bd474670882131d3d384e7098f03040a3a822c7c6010b1e0d124d4c2b913512d8e0f790549417069c0cf89f693bf282c5b182b913bd1ec68e889ba8f4b1e943d8415f829e057a337c47b0cdd490e3028344a193121c86447a58f4a0ae492142978ace0a5a941cb5107d62d32940cb6105662822902c1b903d52e461d28f08970748145c883f107d62e0a5c8cb8907ca2e42902cba5240a2e1a394c7290a7149fe1e380f8a4fb181429c527b8926330a93cc6050a721cbc80d5165817602f408e5163858248dc8b24be1858248dc09591f7245e458a337c2050cdd2ee60bb818701f110462b28410948349940cf8199135926c652082b313612d8e5058b6290d32ee45fd8be107ce2f323d8c8690f61)) (q (ReplayFast.packedGroup 6 0x145c1ed88808eff1dfc44585f9110e10844418245104a0cc4924811708561e9a3bfc245104a0d7c1b080c501a21ff43bf488f86be0d8467e47fda4d62202122cdf71a1a091444a8d2b111e17dc3e5845b08d20d84443814f0ffa141c27b8fbd0e9e19241e480af22da222a6fbcd0d048a22543e5831b0ff934ae1238d0c9a53066c93486fd0e6617e41b08cbb015e0f242798fbc9a4f02241d8464b90aa21242fb84f70636192a692c8d111ae230c617c5f7185d34861af8115022e219445dd0a31175346627b90c69a1b08fc6864d158f86428c3ea4d139a824adc69b485b86be159c2b2885b2146220a686c2431a19343e12d827a9a1b1dfc681888107de223a681c5291a0534262d388869a070d7c1b080e107c534061af83610a3e0f8a67ec51f07b533ee2f283e2801303840044cf784b61bd2678c1a124d242b414c4ceda3de0a0a66fc3c10cd90ff697d83fc99b712a42be89c699b30f945984cd78a3e4b1a669c4e309ca17c2666c115056e4282665d2572459330618a8912994b24a48e28adc8ad315ac08b8fb50ad12c2e58589d505662c6264fd07d0791326695592ad1d5a11d47554c918cb61124880436386c6124c8a74c8b807e0da2643c54d04b1001e23c8006990311e424991b682b7056c07e811098ff0fb45004c718a3e49b2636c0d706e531ae2be921a98d306ac96e4c63895a07747d281da98c302ac27781fc98b3118422c84d68c9b0454326829898ab0534189816098a30acc82e4c4f887a4162626c55304e912ae2a581010955312617682749887278c5074c41890e46ba61dc32f022a1942180c17f060130de2fd8c33829e417a617c4f7259d30ae2ff924e984316bc9194c1f809e303e23c83a7223930160fc80a324a12f8615f91f68eab12043aa4b1b83ca077c8fb4257833e2c6a081c10304ad2f6e26284cb08e12d7e6ee82031bfd26de10a8dd28da31b44945462b88f24aba05ac03d038618ac05a4755807a084c638473f88be115c26b473983764b8a37ac57305551bae12e82a68db337dc7858ead040a386a0dfc6d918c20cdc680835d18fe025c01e8cfb0eba0ccc08081bf183e079466f86eb21d61d5468946eb9a020d7463f875d012e00f467d8101037e307c0f281e90dbb17842f5859e8db3025c63f80af04263ecc8688d0c817300ec0ae80b88dab124c25b46d1867626da367c3f30d5a1cf4376863f05720fdc2ff90c3022e4bbc84f90a108ee014439f46c989be13fa2e9c1b5012218422e6c3ef158d17060f48c9a8aeb41c43a5447389121504283444f9996070a222c19b0b8110ce37a86ea8807066c809434189420e2a0b8ca7107ea24320b6d0410681059e1bd852707c102c60b68171016210dc21a836b083e2f0c2118421140a2fd45968403086a10dc21d8bdb01ae264c1fa806f02ce2fca201c435086e230421d8bdb118617341ee866d082e1794291918f17c2155c5af82530803480c7c98298876f13cc1e443738a3e19b21b8c0d707c105b621b8439086a2fa42008171087610e421a83c31a1231240b6839507560ebc67b8c2101d201441fd86dd06e505b620083c302e234241b88361016210ec21b8435080623045ed8bf317860fd44c9816d035210841db440388020f0c0b88d09189210dc21a824d03d2264c0748c2082db10dc21a8bf317860fd44c981e91fa9059e0b3824b05722e720b3c5d302ce05b42e68f96880331b424183c3080230ac7c186bd1f463eac01f8c3688030f041e18c6d18d231446958fa30d82198c8a38c90876f135c91a83ff09420eda1ffc49f0aea11c21dbd2ed23cd0dc621d8437086a0eec5ed417186e231b40b883b7080231241db8473076e301429a843b086610d468a86d90da20e541d486db18420ffc02c804701ca023405f8141027a495a200cc6d02e20edc2008cfd1a2a3e2c38b9137190110066368171076e10042018c8088030dc46368171076e32041db8c63076e0ea46108401042601641ca835f0a6a11dc21d8435228e198432e86df0e360ffc62980e5199a02340dd80ab025e00bc07d90e28803084c1db853508ee005463191470cb2197438d913518a61114224844d089e33342de8ced161a0bac66c80ff22990dc66368171076e0dc41ce8cf686e331b40b883b719ee05c463683b706e2100436443b788ee0e8c1db417198da05c423b8d0f07460d8c35b86e3185634aa0b8c3c7078231b43678c4919fa05c436a84019f061002367c3c118da11dc1d183630d6e1b8c6158c5107461b3c69046dd8dba1b1a367c03f02e21b3c1b4472d8a7a17c2373c6e70e691b96020872a8db310ec21a8d1507f21b6c36844098c12151a201c43b086a14d420483f8816302c420145d584223f6a239c3c319f910263708663038d10066158d02876f102421d84350a6a0fe21b5c437087210d45f440b198da100423980b118563e0c35e83628163324405884b118da1004245836b08e601141b486b70d0e3e2c22b843b086e0f1c1e08c4f076e002c0478099188607f4117821f233231021b5c4730802011462683690d6e3e2c0b883c11a4105c621d8437194902c6636840101621cb4244873902e20dac61941718d721b6c35b8f8b0d0e10ec21a81711a2a0fec074903718760f0c64543b58d2a0a6a0b8c4570baa10ec21b81710b9a1b6498192fd01d231543728539076e) (ReplayFast.packedGroup 6 0xa4234835f06c2091432587710eea33dc12d86350ed305fc1f185e52049192e3e588310c6b0344456424582a20ac403580290c960914428883919ee096c068817f1a1a22cc31a82398bca08e4182464b80d615cc060835f06c21dc43ba8b6b01a20c1c3c38cfb12ad09160a882b1048a1f2c1f58828848b034444a851100d633dc12d817f1a1a07247ff8b6b0df60c1c33d82fd03da08a20a8c35f06c2207c06280d10eee49ac42f40fd856201ac122877f0c16192c1a98193035a03f43fe876902a21e6c3c5878f1ef6092c37e876d0f261ccc18d909a82a303140a8824b07ee20e23fec06b0c160d4c0bb85730fde07842cf4769856209143bf806b0c16192c07e8353035a11b422d846908c61ff43b48115100a1e3c1258d2510152016035860b06a606b44028809119a4924125860311b5202645f824b07ee231a402c79b117e1e2a3b4c76910c91fbe2b982ac8ed301ac4368863117e108408b88608ec70fcc3b140fd80d6182c1a981ad0ed203f43ee464b8efe0c7432547bf818a40b497c464b8f7e06543f7824904961dd442880b30c951f9e01c88808fc7159c15a858c887710ec65e47d5833e490a3dad2b925851eb61af8d268f5713cc82247a590ba01bc3bb479d88f2441c2488fba8ec71e041f683f7112e223c450476187ca0fc4459463586be0d847d546298bfe46ca30dc32d06622082086c08d1b7101ae035810d10a9153e4478850821b01ac4a5806b021a1efc4248d291099144e1a38df8849f17e4853410d8fde0c6c3df410b862e1fba035c06b0216043412784290a26093421a802d004600a400d87ff07e61db2289c02d004600a400d84350ffe0fc44094435862e2daa127c06b0852042c3bf824b049e0fcc1fb88a0849f09243c083f10f2504360358429114a042c1af836107ca0fcc08688b6848f0d7c4d8410b8fba235c236845b08d2118c785806b0852227c3ee88d3048e093c21a824b0efe06644a7888f10ca042c456443580d6227c1af88d1234a36e404383f50f1d093e0d481ab049d09f61fa88d0849f1dfc3c787dd11ae17d4236845b08d2118c461880b029e34aa123c8d70bea12cc468824b0efe1f74236845b08d2118c461814f101634ac126878e82173e3c04383e90f1d01ae035810b0fb905a6125877e82bf10e421b88b8821b49ac3cd410b80d6235c03587ad11a609f43c7810b10621f2c45680d10a2e057a085c27d0f1e17d40ca8d210ec60d546818245115a0c6415c824f0d5a1ac4355863f0c921a9c39991930216043412388d11f26057c0b480cb0c52230c3a28fbd02c213dc89c427d9a420d7c0a8815f0ba23e4c468888f115a145c418824506320ae48ed91e50962019c03783b1113d093e15c91f082bf230c2fa81951a423e5c1af84370b4e053c0b991d30e1a21942b288ba82a3031c0628f8280d7054430d806b02be093c122877f0bf2066c22086fb0d362324416827d10ea412c404427d863a0afc4318cf104a60b4413e42bf863a0afc687424fa4260ae4464415f8bf2066c22087070d66057c810877e82bf053c2fc819b08821bf4399864702be0c6c84d92f9049609243c9415f867609142d385f9029e153c28985f9033611043818435067609143b6815f049d153e236845b08d2118c40645138336110438384350fd60cc40628f6b1876045c402424f849e204a0afc7eb0662144482e870c82a3186c03585f90336110437e86470f56169c0a781510a26057a0a8c1510a270c6c3d041518bf2066c80980af0bf2066c22086fd0e660d840ae83b70b8501ae3ce87e30342186c2fc806b0c7e1bfc220406b8c360d7c03590a302a206842fc835f1a2a1f5408b90a100ce10b422086ff0e7a42dc2c8415185721dfc07e82490ed103f61fb824b0fc101ae03582b70f4a092c124886707ee4902035c1a10bf2110437f873d00d633343e1406b834217e421a83550d2201ac07e87c3022a159c14c9203214a04e42c681b701fe11dc249804f006a3e8431a86870d0a114c2209199104a1bec28990ca81fb153c2ac858c80d71a4437681a1082601ac09c81150f8501ae0d085f906aa00d422086fb0fce03f408886350d0a1ed40a98151104a1d844308611083e01ac42e48258ace0a64643858c8fcf1bcc7e787b586be22e4431841f240622741d083a71e9d186e3f3861b029e233230dc7b50342237c2ff84410e0e1acc37d87b5104a237c0d084350c3620f403c82448c370cc430d80c501a24162412c35f022e045441250718f36223c1f688b6a0bb15942b388049a2b0d7c2b285671a2932f628b8cbca0b31e6c3e588b6a0af13440f5504d87ee1e0481cc35f06c20fac93588969fb7181c2fd88d69f6b0c6461b4fb38a120f6a7d5c0d707c53e5e1958331048a20c27c9c50f0a223e0e4568d0310610b4e16982789e170c6c4054e1b86be0d841ee4dff8126081427081f29bef423485a4d2b8166417a0c2c1850be134362b982a89a1306c401e8093209922fe2fc9248912b1f2c4224891806e222e2409112910f17e4809430184b60aa415385e30601220e23c917320ae4382440d1c300e9216e24d9270904b21b485188be8ffb0cbc198881e8f970d7c1b0926a8eff22543bf87ca8f4f0c440b7477f91161e9c3bf88910bea216c1228825066210d40cd84410e06342438647a7848a20941af83610a12)))) (q (q (ReplayFast.packedGroup 6 0x1f7c46c8c371189153e302854f0fca30cc465454f89ee1edc61b88068a4b068c92144cf81660c6c61b4463861a4b7a21ac0e10a521ce21afc7b9107620ac3f4835f104610d42fd814f1a561dbc267904309ee118a267c35f1046069c4174469892611ec8c54463849a20d222dc4cf1efd10d618381bd0502206a1b7c5f71a310d860de827e86bf206c1aac1bd05a209fa13ec5250479091e2e385c90b8908e60f785111fce14e2100c5ff238d057e34890b10531054624383a525390436224918281fb407c063ccdb204d01be0cd8199032e25b2035c199032e1df2016c12b0afa479a011c48306d1006e00d802d004601aa00dc02d003601ac213904c805b006c1f883f5021a1e3a011c427113d006e035801b09a2008c063835f136200a60f28db88037006c42840238472210400dc06f00d60b64063835f136208e44508029005a008c00d87ff01fa092c3bf8435113d03f611c88a500de01ac16c80c7048d01be03582d9047201bc0638023005211a4231835f09a2219c45080fd1e5e108445e88d102320dbc4598d031072076c76981fd118e3bd43f0806f10ce0cbc11088bf11b503f611c806b09a222840378867018e108421588bd11a21ebc0d080fd074a15a207ec06b09a208e41cb88a080df01ac167806f00d615cc1aa406f81fa057c1af90a3018e1ebc45e819f022e01bc033820080df0d7c1b088d102a222cc935879300de0ec43b1415182a20fb43c9415180d60f940a888a0840304ec31f92eb11a103f607e806b0efe182c2b9824900de167a0b4d28f1b3d01be0af835f018e01ac26884d50f5e1e4c450806f1b2a0e5c6cb40fd80d61dfc0af802300360924213808c818f03f4063816904020434468420181fa0d7c1b0926b0ec105a606380fd02d2116c3c9416981fa0fcc13e40c7818e0934100816920e2235a0b4c169062e153c5b5878e8a9f03f41f9888f07d222b222dc3f10f1d05a60af8169018e1ebc07e877f04920fd43b2420180d610ac3d040fd81fa08040a8806a8403031c3d4815f885601aa07ec23901f9031e0af80c704720804086889e82bf0ac4035815f0ae6116c1aa88d088b7057c11c80c7056201ac2b9835511420d7c1b083e524d622ca1aac60909a2167a0afc0c706aa1dfc159815e86ab0924063420187e240e2086c35f06c20f9c1f8926b1159042e1e68eb6818f08e4063810b1a06090c086879307ce1e1a086cd0307d20fd4459410b9a061e0444b824307de2282063c0c701fb1e043b1889e818f042c1af80fd050a00a406384690402008c00d812f011a0d541b0810d03c2116c6b98daf1b5636b46c18d631b6a06cc029849b03a2152c27084850c3d116e1af845b1b7a35b46bd854f10b5116e035858106be120c22d855d0896152c6bb8db71ace014c0e8854f8cce44a222dc7310e6e1a1c33191271ab6216c6b2410d86be008c00d812f021904c695091448217042c3b8806f104d042e0858023003604bc046813100de00a4063846904021dec22d81ef0ed9116e0f0835f23e6466a09bc3a71e1d04c608581c9026204dc1af80fd2146031c30d88710f022264062843908b605cc341802d004600a400d822703de1ffa22dc1531139042e0358023003604bc04682b1021601bc22d81ea88db182c304825088b7134445083f7113d042e0638135005211a4100877b0f021dc43b6835f03de39041cd8e3e81fb00a406384690402008c00d812f011a11b4016846306be09d40ed80fd08b61dec3c087710eda07bc085854f050e3b241cd8eca8a9f0d7c777839b1dd9116e06380fd0046118c0ed802d08da09d400d812f011a00a422d882700de1eec05f854f0fd5116e06380fd0046118c0ed802d08da09d401484690402006c097808d08b601bc43887cf017e20040f780b31be60a1c6f0445b805211a4100810b0052006c05f845b0f8e1fd42a7c0b31a720a1c69e445b805a008c014801b06be07bc3ff845b1aea0e5c6b9445b86be0a1c6c783971b19042e6be82871add03f6011802908d2080400d812f011a215c3d28777103e1f0c05f87f303de02cc69d40c781fa0acc063810b0eee21943b18239884e01aa085c0fd0566031c085815f849a219a085c7cb10be0fac43240c78216031c3ba87cb108a1dd4035884d07ca21040a8c4d50f59031e15880fd018e054446688c320d61f620a8c06b19ee044c1af90a302be067c0a888d7048a1f720a8cfdb033e1104035825b1a1a074c67b817f0e0e1acc014846903fa0bf41839084821701ac158810b02a218d412183ef10a1054608580fd056205441f6806b1fb6096c68681c908da116c23484631062235c7ee867b0d524bdc405415187da2132085c0c701fa0ac40a88239103a21142a7835f06c201ac70d81870fde072408586a90cf63ecc116454f8c0a153a085d2df0216215211cc06b00520d7c1b08cf704b605fc0c38d0d0c9608e41f1464b80d633dc089835f2146057c0cf88a9116e1f4c122c32b029e43ea0a8c06b1a06192a063c0fd05660ac403581511a060914063885f0c9718d4422424581fa0acc0a8824504821dda122c0fd05660544158806b048a18d612d81d31a19091607e82b302a209043ba41518562054412280c100d600a4234835f06c20314063881d105233dc12d8768848b03041228d01049a1dc40688786848b054406082b100d6) (q (ReplayFast.packedGroup 6 0x6e40b9811300d6192c435406b837206ec035811505120a443d982d71d8905be1af81ef00320c1c34186a302c708ac2e7903e80d70064183835f066206f40dc81bb05ca3b0c3518173022a0a343d982d71dd5009e013806b06be087c128806b0f221dac27b85f706be14443b98019060e0c740b7877880d71e34125877d00320c1c5b54027804e092c1aa884f0fda1ef42fb84f7259e211a013c163004e0064183806b0f922dac3ed406b80320c8c18381bd037601ac2e485a10c46169c1828807029234aa035c01906460c1c23780b300d62224127888480d702cc0358019060e06f40dd85fb208a3ed469585c509e605241f983051136176481d446f80320c1c237845d08d611943fc8b6b101512e62fc8fc4848b08347604075a35a00dc32c86610cb61a1c3128f7d0cae0a1403a406b834a065c3ed402780d6009c42183ed1095009e03580270fa20fb43ed402780d6009c45a83ed11a9009e03584b9099e0fb400c8307048a1ac430f84b9004d09160cb8019060e192412287f9110a02cc8074245848a02cc7da88c0899f01ac40187d1116a21fc26788a6897301ac30284b9049622c225cc3ed0496233a035c06b0c0a092c3c8406b8efa1e5c3c28019060e0d7c3b3806b0ed6187c3c486a91f6a186c82140758972439403a429583de4994825424586be0314198845d08d6201c3db881910061fe421b85a7029e065c81085170bf6091435481130e12158c14a87a50fe1186e33d820d20a9181630d86048f8f122428347c580c246823e1c0df005d0dd688d8374897b169c38486fb1ef512ee2f385dd0b3d110e25e84430975129625292e48f833e348a547bb83c208f200dc01b17b50ffe00d83fe8f73006c97847af80362cda3d6c01b25651ea600d91648f4b006c8b147a380363dd2010c01b00411e8600d918e8f3f006c8d340d38036034a3cdc01b17c91e4e00d8ffa823b006c08e411b8036046a092c01b024900be00d802e88e3006c238445b8c12116a3c7c3a319151e2e1ab8c8b007e3faa3c3c207042637823bfc77f1ce51e066e7877f841a39923bdc0ff0a9a32aa3bbcecd040a37ba3bac7cd113621ec7da88a28c83067c3204771a54a39a20c2c18303091cc60cd87308edf066c443476d83460d12231c5fb08c51da606b8cde80c7018c6314765858a33da3b1c107189118ae243862a85930b2463446eb82461baa3b0c60725991ce604f907881bb006c10f835f01b91cde19791d28e6317e4599472f867626a2350c2b923b51a3e1ca923e887310e483b4635857247922ebc19524d1129e2538b668b27037c939443185661a3a1b7c6010b250b8e28885c68527054c83f422381ae19b20b5c15f0dfd058e1af821f04a1009e444877d07da21fa00cc16b0bae18d43978019004e0d7c3e487d70f8a169c0f7902902a6058c35186a10d361f7c35386810d5210c482a861f076631b43e8402780321cbc31a85d702d60d7c0dd8027110a21cc2fd81ef1eee4a1c1098e78804f006439786350bae05ac1af85a7029e009c43781ef20961a8c350869b0c921a9c340874925f210c41b7877d07662234636905510fd009e0a7872f0c6a175c0dd85fb0332417c95f9042803306f40dd82fd004e02bc00c82230c6a17ec0a482ff0b421cbc82f8293049a153a149d045034e1f6a013c7310033175c11186350bf606f40dd82ff0b421cbc0138019017e187c6e89040844706f40dd82fd02920b8c39786350bae05ac1af8331004e06e400c888510b21f2421b82230efa02fc03580b30f7e37941488e02844705ac0de81bb110a10dc171885905fe168439785d703721cc41e382d30e5e18d42eb816b0376088c78184f7049a2232111c16b06be1cbc31a85d7066206f4111824d111a17dc27b85c31e320a4c3a447318e5e175c22e846b037645ec6fc472f8c6a175c0b5831706361f2231ac5d702d6224c31a83150fc918d60b588930c6a0ac442982c105ae0b6443587b311ba067c937866782be1ab231ac853037a09ea008c01121e5188e2d38884852b1aa433d86b1066203140d18759052a05ca30fc5fb25be40843b345d782d606f43fc88190f6e175c13c87ec8baf408435687ed05820b5c16c87f10f3e057c40a429385261c2221ac1bd03720b3c68642e3837a06e40dd82ff05fa178c31142d39d8e39ac1038eda82d70924169816b0c3e092c3e0845d004e11ac0dd80190a0e02fc3f8831b1bf105ae0b581bd04f6092c427877307ee212a0b5c2d306be0cc416d82d105ba10d428885f70ee6252c3d180c50ace06743338635107e16a4397816b0bae1d4c34086951fc20b8c14c472f86be1444062819d0c6a20fc83987ec8c6b0d7c19881bd03760bfc17e8635108d199e16987bd06361fb221ac24b109d0b4e3cb861f10d6092c46c843505a6214a30fc1bd03720b1c15482a70bb605dc1a944358f66067421a88dd06be031433388770c3e2062333c5fd06be144419881bd03760bfc17e88cb0c6b16840a4843723a5187e3d9843511ba0d7c0f78fe10cfe057c4294435886a214a169c1bd05a510d60de82d504f50d7e1af86350482187c21a83ed04861e42325c2c1054d10d621a8243116118d61af8243119e090430fc35f086a187c302c6050f19187e1af84350c370fdc1f788aa8c0b0fac3c245c7a4fa1cbc8ae45c5918230cc3ed454f8a9e) (ReplayFast.packedGroup 6 0x2af23a3c48522dd1cb65c382b5169d1c5e2a590d48e0b02ec01746d3842613745a346c7a33a25c48cb86b5856a252a338d277128d19560c782708c470f9c53245e98bd2188c1f38cd88c4717a459583f1165117b62f686231c4208147884623840e084c6fd461f92a20fb45a6461b9a3a259a302c60517c60fa44cf460587e649d22f8c4dd06b611f42a58faf1f5917b66ec8eb3041a39f22f4cb25163e0fac5914551820215422efc2071d1d15462a88670896b055c0aa802e81f3112c2ac84b481a7034c07c45c582f240d21d0cccd0742480a2e0c4872411037606e823c8b3b08bc630405f80be016c049458787d623d22a9c4771ef1145e07b809289fb0bd404944cf89064032252c7051fca008a237cb4f056e27da228c0a701250b2e2b982ca888b16a41898444802300443e2443f80221292115c011045509be008826e887b0044665440d8022334a203c01109f9050e0088142877300446024375802231321aec01123290d56008925683c70044931419180223db20c7c0110aa5062e0088b3a80ab004402a414580223efa05bc0110be1024e0088190801f003c00280b68023024c0088c5a812732b4049410f9f6245d2008c011021e1ad404940118022063c653401186ba063c1aa81450126120c35b8357002218141ba8ca10b8a078c63981b303150dd6087818f0d8600441e08c8d22ea078c639435d821e063c35c8f7d0126004464d9169160a16240f28c7a86ab45840084145831e3222087c0930086004421e843f072a0e5c1d19159193605146718d1f09063e8c36086bd0c761c8c68d81010a96043c2ae85810e59063e0498011087a10fc89486610d7e063c1ca839722b23e8c68f418fa06e024a0becbed07ce2f5a049c01122c233e4049839d0b8102d60ae820f0169024e6418093078e312c0be8c0b0076326c8b48d170022330c0f2858919c105f60f48010812700448b08cf9012633fc1e687791a2e0d54688847d031e07a42f685df087e326c2a3839d02f9063e26e83cd002217b42ef843f072a0ebc64d854722d214d4457865506ea1b5c00583b8812700448b087791a2e0d5420683c10786333c6888c4b041a137c04983af193645a4869871681270f0400885ed0bbe10fc04980e512ea07a42a340938786312c049840d199e0f04688820d1906071c01e90ee8317126c229417d8a6a2eda099cf8922e9024e04980910c3500ce8ba83cd0da61b1a008c01102661e24019401182660e5400882b10316177c21e817d0bd2051c216859f0c3e188a099c03300220ac40c585df087a05f42f4803702660e540a3842d0b02167c30f875b090a435c1aa854b0736346a099c011006640dc6328d17026a00cc81b8485217e42f40288cae80673044008803318b604d42c08c830f2e326c30f8c89194e0e6c30292988067316c60880110562062c21e817d026a051c2168ca7072a320c9588c9280230044641801118221e3461e835d1936187c644839b00a2316c1ab80331806063c0be843f194e324c24186050046040480592990d6e1b0435e85d302661b8c31d872318ee47f42038fa113ea10340a785a70bea323407c809307a203a43c1861086bb316c1ab8033180611bc1d384790f2e04cc1b48ca719261adc36086bd0c0a04047c586e30c761c8c94c91fd080e157c08885d30b0e053c2d38c77081a3234049861108a206cc1dc83d1196100463be851700220d7481b843d072a0e9c1cd842d193604bc30f8d1b198a319a1aec0370b02167464d9169074e330a008cc650a2e00dc0d8878d06ba0f046258cff06b6024c68b8d05090a04042678c9b08de0042267c3c119fe0d6c30f8cf900a2342410284cf199d0d766258d11038e198431686390902084c01b8d0506ba04043a38cff1a1244e4034810e8e8f10343a38cce8a2f308c3c68c070a2e31023cbcc8308f20e9c8058c928f1b0f0c3c68c2919fe32343c8c3a5206d1e363c88c9b22d21e5c6088c8300720e943c6847906d21adc35c86c30d0e3e2c7be90f9182245a48989053196231dc899809f225e087c8438ca08f2f30fc8b48c2321e6196c7be912f078e34423c8c1e70ef91e3623c83a308de44723c4d03718451df60c5817d1832051c3c483950ef91e2663d903719c11e1624190048efb33ac2ef843d0bd210b46728c5f0b02167c2a58ce10c3e4a641cd8ce28ef30d5c1ac8cf88ee7084c864476b868e0c9a38bc71722691d9e01281fe8eb730d468b839b1a3d1b2610386c88e5b187c21e812f026a10b41d78c268c47188c613464b872a40da03ac47b009e01d2318c4c708e1188e1cb839f184505161d78145087a1674216461f887a10fc1d583408c3733fc2068cce8c0b152c64945c589ba137c646840d18ed145e36086632251133e27484728957489c81f446f809e014460a43558a963412172c7ab0a8d0a463da8ec71bca0814735428d8bee0c6c27b85c28457150c396416f8a0614142384113833e18048ff406b826a12aa013c0270f2e009c429802700d6065c3f2406b804e0d7c10f801900d621dc18e825111961f9440c80b311260d7c0628019060e05bc3ad806704561ac432481128457006418381b925be0cf430082b120ae23720b7c8cb0fca20640598019060e18c43238113a30a2352035c027103201ac0a687e480d70d7c0f780c502de02c41af8331037a))) (q (q (ReplayFast.packedGroup 6 0x2d9e5b389b89553289418c8ae686170c2c5544a15863228525c9d22315c12b5650f831915a92db630085fb15cd2d9e4e28319134d2d7e561831914352d6e6b090c91b452d66300833e87ff178c1ff48bf81a222fa5a9ca871522484c50a4b4d8f520ab259dc39f1d492cde23f90f109f52cce79b8f991d292cae7dc840314312c165108fb515ad2be621f8846958f14140a24abb88ee1f32521cda31e4a04d47264155840a360208ec461148600bc0aa8fe2815b05fc056811c947328bc18b8a3893f743444fd4a83804a02a43ec4a59861e28ba17ec25b05f929566d387df04062e42516ccdd198e080c63c42f985f2041c13a430986120c545164a4b9c0e3a2c1028ef285ff0c0c0aa865505fd290e0ab85b293f731f46228205199127d65dc8ffc93c7387c1028f0e93c344243954641822a1902427d01d1f923f54427480d8ec620323ecc0550fb1276e19383230587096c16147a98f522ee202bc057210e00741c948d3864e0c8c41f88d2939f010c6e249c99e12081470c45798af212ba1bfc57906fd26a677a8e09040a3a32465c8cb0422232c1038f009187230c6b54071806e01c2482c5e10bde151a46fc2071a9922ee45d8e728ccb124c33286569183230410382111d8d236646c83a9074a3cd2461c8c31b1123767798e8b040e3cb23bbc7771ce5236e2ed913e87fb0e941fe48d99b2a0e8c6ce48d788be0e4a46ac323064e234e12d830491a3011464048cf840e084c6fe48cd919a35741058d60919b081c1088d8091974b4473f48c985da0c8a463cdf916be08241078e80918b12d4191406b806a01aa461c2031b51138674e8e9b0133138404c48c19cca082c735409981320f346429174917b3bf41018f2c91773b341018eda9173081c6b148b79b660e7c7a948b59aca081c6c24899872e1b6244bc8971132290c1888a58916701440278ed89163108c4e34077812e22c403b8c9c916308341098c74915f13b405b48ad8426378a455cd3f1abe084c6cf48a9841e3832453c2110426381a452c2131e6d228e5918b6b162122866ed820d1cfd078e3f0857103c504ae19b812b09fa3e9244fd2c1113e0834965489f9ba6081c6fa489d824215fa44dc2fb0309127e24f857e91330c2418b8a4a912f0c5418d830f16d9223644689fb13b60ad44f34895831e0a02447cbcd169e4a1452e488da2420acc15c8b52911327b45d390c31731221e1af902e910b259c4be843112a1139627285b29103029c8e6487f9abe0e947464877804a07e2278c4f108e121d60bd8189028d217e193885f064521ce65d8b8490e3122442b486f831e09fa2c8c5fd0b2121b62ff85f517f91eb605e80bb0f59121e241848725223b02415c3050b5e20aa435c9d1139e0f944e9486784b60c8a41ac277021116c62d785b10035201e4038d9e828b0cd405b814510690ffe27883fe8d173a24760868b1d75219678f8f651eba32fc88191768d1745dc34590dc90c716bc182482390c60e9478b8e491e66208c79c48639a9e362c6cd8da11047208c7cd4815902a0ee2430c7cb237d217e13b830490bb162478448599f463f647cd4857881a141a251c4a30b3e15cc0ed484d89da213242ac1050ca9214e8d590b31d6111ae2c48e8288bb11ac22e8506903f007440f4851882e10b2427c0110725213617981fa90970ef433647f985ba1fe2424c0b314690b2e30582ca908f00441c84845884e10a416f4843a22e05e4914845f032121061af80b6907f178c17782aa907b29545d542c3858640ba41dc261060920e627288358b5e11c2418cc4f0af211c23eec7dd175d20be5d48a53259e2e721bfc37f095d202e5a2880b174d20b60d088ec905716c4238482588be20922bdce1d0b1238622bbc2f106450d7e2bd857708e1046e10f835f067207d4178811b012520a60ff882788ce09d2412c4670afd208e3459176904315fc05b481f804a04b220dc41b0859207605b8305031e15fa40dc21f06be0ce40ff81251029206617880a722e1205617880928b2f165c2cd80b69027204c6d283971b45204e1cf83a51e8520363c4809290170adc4f64809863627c2403c3a51e6d20166bf83a51de9200e05180e2900347dc21647ff8b123d223fecf671f8636cc1cc8dba826f466c3fe81371b091ff61cc839b1b0d1fe63dc859e8feb02cc52647f3921e258c4cd873113451fc671f81351de91fb6047914c8fbb2d2c15b89f08fb71f743ed47c98f923842151c1c90eba063c151840d08e11fae0e4875d012604740c843fd88fe0ff43a547e98842407a3f2d19d07ca25a23f0c5e30bb2167a3efc7df1ac60ea475547df87460e946b447d38fbe1f4c52647df862e0c5453147dd862e33023edc905063625ca3ecc12d01251f5e24887d08fa70c6c5c647d188f246da3e7c479229e322a3e6c04f09263fba3e5c13d0282024a3e4c5891c291f1657989c905722be23decddb0b12377a3dbc0f501da024a3dac7b51bba11d46ed47b588f6120471247b3866a09841aa802e8f5725444be82b512cd1ad654186b5150d18de31b90c48ef3247448c82b512551a3e34787788f2f0c9c8f4827e8f1b02a4049475b87e21d6a363c6c712e20fcc840861f056a186a3c4c10502591e0e4f189e118851df65c982b316b51d6e1f28b588d1f1a3c3ad8aba8d1f1a3c1f48ac68ef348ac493475b87da) (ReplayFast.packedGroup 6 0x234e96a861b16d62c8a45bc541079105de45b82830986132420d817b02ee05d412585450a7e0c8c1268027028a234c2f18423103922de121854118c20f2467690e8872f2ccc10888b7072e0e946dd4b3396662cec6b14b33872e0e946b249ab82621b642f68039221e189c36090af19b20da2466d2291029202640488cd1355202618a880880d7162423b806a85db0bb41534a9f8fa62d7a09bc7fd026e081c85d441b883607aa3fac7f512cd285e4d382b3142d295e5dd897f07da2f3a4d9c3ed1729233618b89b29187288447e83ed14390e1646688c2825304a41c244d1872e36f220dc4d1083522be26f888a911f2c4492e894a90ff159c699438581be0e123e0c7c11a1521be87688af230d21ae9308b86904725f415c88ee8e5f1cbc51d89ab056e295a400c6d9074a04c220dc41b153e093412585639002158a30dc61b170d158e474880b07e6223220dc1eb153e0934013853f0a8a150420d85630486092c26484c3187a227c1e48323064e1a3c19a886e8ac7150420d8561049621aa20dca9f0a7e15142a082430992130c2b1824b049a06bc20d842d0a5a21fc599882307863be243fc40b049a009c0b488dd00720e9465683651cd21adc36183771d1e105c0a28322883710b4126802721da43a463081450836105c40a83db24aa14022b1c24b0a82158c453886b85062d4a411cb33224a21fc60845638986132412582430a8a14fc2588a9f049a009c8748c61028a158c216841b23ee105c1ed842d081643a417090ed050606bc067843d05ea21ac4118f3b111d34267d38368815b061c05647dd86360c543ee4d05923a24ac15c88e29a071ba437d92c89a03090c63044fd8f1213f254fc4d303d51fee4a58b170572274a3fbd0690882145650c8ab90fee2a7c3fd851491af235c8c3410d86d204343e84cff832e23d20d2c1a50336238267dce59026a36ca437c3bb10de11c2521ca43206e358409a8e2e99f300e40228d5e87ff0c8c1ff814491bb4a3479b48bd9d1e39dc73480991d21229e45388bd11b933de74590371e4933ae7f884b686833bcc7948ed101323c9a02ec391068201741dd866c99cb28cc58b8b351f6a2cb2608cb33166e304224fcf2521923a2a1ffcc4904fe33b413183ff093d338e7a08e0a87174bfc1c54ce18c1a3dfa66fc1ab0c1a0d4a66ec8db204d3366241824499a7137c5a34ccf869a213405b4ccb8942211a664c529001203849704cc58a2a099a4dec9bf137a2702382c0bd0e09110e29a8442871b0d7c156438ba3ee0e2c1c684a90559330e89991c10cd5329e2948ca684ab03fc12a4ca781c208f262ed04f08e1284e05b843f0afd26de1af82a8848b377c1228e82917b082c1088e76915313dc50948a7917a3a522b0c561194e22a474a42a5869a0d2c4268c5d248e3dc405b82a510291ca608282748ac3329c45389b68ab733b48c344478ac2111c2ad470189ee06842ff85d70636455c25c87010b12173c3944cc1813e32fe1199252997b0eec658c7a1044532be126893e995702cc8c24273820a09ca653ce071d16084c7964ca1835a182c1a94c9b8f420f6a649d243068a47645fd4c8d841e3892644d1d11e95321670c8eab04263d82641ce17040a3c1a4e4c39d072e272222cc46708b131b66368e9898d331a41c844e19cf213847354be7862212e2476c8ed13d92f8e5f38c83133e0fbc5f14c8387d60fdc4c44c7f9442053455148c79ba2231a63dc2f3064131de6568c6c98e714d47554c6d9dfe384c7074c699fc610fa46bc3df11ad319e1bd83bb08e131961f68aac91db23b41f689e898c70f7c8004ac995ba0f945644c078b0e0fdc63f4be793462ff41f68be6820b04146034c5f82de316e28e84ae887317dc287843893df27a44f783eb13d9280695e924514020f945044941a3d64c044a083eb128d313e1cb8e5c989b0ae44a548f186360c5458e458791ee161c4784c45808a31125afcb5f1555210619b884098970bd488f82748f3715cc3cd4c498506219c13f49cf807e273a622c03d00823722621c5e510bd30fe48c83f7153130f663083c8904b209405b4623a15229743118a7088b3116428347f3921e1fcc1898962986f299c48783ed14e130d63d083e09867178c2f284ae98570d7c3d747cf87461f3a07cc47701f1215601b81c482270ae40894309861248f2421c18910a908de11b8842894b010c25246c989021b223f1c6010fc51eee29487ba90db17f4436426783363dea091c12304cd05be615816e85f3155417c4c2b849a009a614c08500fe0224013802e8f7f065c3df4575807215d2613c35b1a1110ee198843a8c9b0cbc32645c38bf2170a611c3151a5530661978c2a968f084c5a3479ba46e1e6a554caa9156d2b5656a8aae982b3a9c7368ea5013239ea278c24d004e13c2608d1251d190efe1df83c88f5f48dc3d749df97aa27f415c8b8c9017277c4054c0b962e274c1598b08980f041c0494c059e4a0e5c7934c038c12167a447c88f170d06660cc816d8bf605b25f2ca2901a229923c9c46709da127c05b44f18f2613c2435c94b1a6621aa5edc081024a10725ebcac115560ad454a4bb7a44a252a565c2b915952a464df8adf05722aca418c831016d28562b39008938b2a4450a8a86937326e44df473186261cc24dcc9b9138a484c4d34b5396a62a325c9cb931565)) (q (ReplayFast.packedGroup 6 0x1a4e3498ba68cab2acc8c886548d2727b45a288890d260a6232acab315be2db4559834514b21ab22d9c75d037e40dc64b8c03012d09b613686548aab3194559411982322482071c09b01c502b62d990470aaa02b24f4d2bb1d31248e2d48be6917f0c6c25c4119923224544968927124a248c1978119117d27764ee89e8910f221c09044c189822e4a625cf2b1e4a381c7688c0389261f3a5ddcb4513da15a45cc4b3f8346406407548878546221a42ac7b9180520761bd8c34903730a42e8411d88ca04723becb3f0ef900260048bba8f37029c62542c5858a1e6a3ddc48510a9037e06f90668af3149c2bc4237830208da275c0e10f7508ee275823a8ff30cd440e44bd903607f221bc43709791efe19887be83c71b740f1411d88be04723f5c60b0ff10e862ff83a08f6706f43d9479d83721faa151c1bd05450d661ac879c9a130e9492c464185661902410c4592122183c410450d88520042285c50b0a1a114a3eec7dd1c29329665f8b0e935726ac42544478e46111a61bceff040a383a3eecf05040a3a8a397c7dd0e5d2cfe15c8b3e93570df45284843994a173690b85cd124d0b1e0d292c880230b1c00882d105051f360f28c6280230f1c0084393986e1f341fb8c3713561f32008c2c71a1e107c1e092d308b20a0416082b1148206bc1ca81e703ba079412883b1043e0ce41ef836d1f9a0e4c082801104ea0bd44c391d911da106c68488431b45343e14182c69a1b4ad46b04b65901623a41fb878294872d4c6878a38925f0774653825091cf32fc05b446b89ce1f1a163c3c71a1a11ac20f836b058e0e5411f894b120234444978d1501660c6c5b2446b872a11ac4808d111a2a0c6c67b446b92960f1c1e089411202344468a831b11ce0e5452183af075a11ac1ee89d389d2400a473c9d511ce0fdc4e94d15967225341fb8b349a232a3c48b83f71519343e4788b529a1b09441e083df1281318e0f383b08fff0fdc47e446b88d640dc95d87ff1e8911ae3de846b0412318c751446b88d639fa684d0371ac239ac6618e9e961f13b405b4a59937e057c54c41a583420692184c309161e29645434ceb9c1240dc6e9423b847648a266cc1d323ed31de7698ef51e62026479745eb83be078490745538b12154a0eac5db0bd5049e03f81d5024e164a263c35f08e21e8426381d706f612ba631c5891d3d20e641c83028f4b0d7c3d24c5d83c247da2e8c3b1196607aa2e3c5d10b8d06360c685ef0cd9313e1bd852707b5307e33683dd0a4e0e424b7c96f164b25c45924c1180de410a600c7a10cd92eee1ed83dd00b63fca5bbc3a3189d007e00b801e91a7234c3158eaf08ee3aaa5b2ce0f206e3752584c29f05de02da528c7c307c125be4b7894907e62cc24b7c3f507e2251a136c33504d9212e01787c3109525a64b4896e86930d243074a3b947640c45284a3396120e8c1d28dc292d325a44b6494396ca40c45f7493b87ee0fb45bb492f90da250c4a4893b11ce251c4a6892f128a159419781950a2212f2480ca3312020fdc51a4b9386f60ec25afc0c51831221644288ee96b70a1416f4b4198c60ec259dce4721ba3952593c0390086352a589cb2716222c8c9098a30887310e45ce85a71751195e61c865686332e245e9831914bd2c266da83a91ec525a61f583f712d12c1e52d83a91a8523b622090690dfe23b4376815f21862d02386c3ef171d161e2c389ff07de2822157c5110e1902b605682ae950b21b42fc860318011f0e06d87c294cb016c1f04a5b9bb632b470c49d1820a0dd24d5c3eb121115e61c1857892e324fc1fb8b228877053c21d48b79ca637246ff8e3e90eb2d6c45b88751cd63a7c60f8e98816b024407280b49087210c63648d38c56121423d8f62916f43244218c7690eb03a46ea443997522e3c5a28ba508722e62421c0e91c1d204e73a8d0b1d691f3661b890d07de29922f5c5e30bce17ac41847939296274415c8b128ecf342427d44ed89da0bdc3b3837480bb415c02e472d8e5a2f321aec97107e60d72363ca5d07da296a29fc04f092633aa264c0e90f99130e5b584b912e5106e20d8b9288a328f415a8a608837106c5d4831b14a5106e18b831514e90c7e1f9831e87ff4934967405d80ba07aa1aec94b162e0ad4584431f95662b7c15a8a9882430d7c813411b8146114203bc8d31295017620d84d300ba01dc29f824d028e3fd42e288750242332c1f0868e80ef01dc2a0824b02360f246808327118d046e03b841b0a7e134c02e824b0a8a093401380cf0236051c7fa92dd10861324261835d10560c7a1aed2dd0b8a1b1a08dc05d0a8a14fc20d90ed028e4b741ae407780ba134c2a0841b07fe0f2408d8801025e108c03b8ff5199626aa08dc05d0836318458682310506012408d43ff84960a0c1e184c3099215142a0853f049a009c1ff43978b8a08f21aec1210f2605de121918080bb092c0bb8327049a009c29f854502ea13242618397116e05dc20d84d304960d745a98a8515121ad402e881286bb0934013853f0a8a05d426484c3072e22dc20d817702f605e4269824b0a82231c0678cb706ba3fe4363c5410d8e229a469cb07056a2c42363c4c30a7e0934211839107c21b1a45bc18b18b901768fb902700ba0d7a1cbc1770486130c0bc84d30496150429f824d18c219b445b80cf071e1a3c46983971025) (ReplayFast.packedGroup 6 0x2b12030c06102590a767708ead253a36ca04cceb11ce239fc04c8eb684e70a741398092903f213440a881f197e20940fe48f1a4622ad206ac12501a923b601a8aba91af0ffc35648cf810e09344de48518b2e214239fcc131571034e7ea90ab01a510fe21f83908b5b14442d642fb849a1cfc1209180830b061417d886e91432f545c682b516a9222e90a8282890f121c7e94865950a2dac2018a4e908309042e84839803220e241ecf1f1dc23d74249917c905f08546b0482d83921d7496e8ff5032120a60988fd10db11fde56e84b315bd1f0e2078a8d16d62a1a17ac0a7020a0bd44144273814e0bd48a18272827f2c645b58b30810f021c079813e89ff11f427f8fa71f451eb65598b0515c104fe3fb82d7010e1f0c00c87ad010e1f0c214813f05b620b405780970f6e05243cd482d8562079c5218da6904f2dac41e4821904236441d18d8c90430ea41d28f1c8f87021c07987c30fef10ac2148087049a424c3d647db9b66081c6c147c3868e0b5c193479b96462c44544906d14611dae7b083a91b65103e20789c4835331241934087810e06a23a0c249064d1c6609886d9073617b20d4c9f5010e06a230cc4830c3106a616b81a88e1b1b6427e8c0f026106a621481a88db7108c8ac4655a03e07aa306c2eb104e487a2f0c4850ebd16be23d847708ea3b022abcb610aab0f9c5ab41a9835209347ea85e88aa309342f44545842a376a27ed29f1142233c94f44f1838a4a5495444c1812604143cd443da4724b4c41043ff8c7e1bb4811907b218504260c381090f850efe0ca8cfe823304641258327015a046412582430562109c5218b5306d602bc4a58ce51f7228bc65d8b1486d70f2463088c685cb081c70041198b5e151408c42d388823ee437d86f315622ae43a28a1882330b9416985af0c1a07941d8811911a60db42f085f3083e0e541b58501006215dc0f68307019e32dc0578429035e2904213852d056213041608243025a233421e84d907960efc1ff833d0d5619cc1fc86e10db6198c38c81c5042e13ea1dfcab314a62e740a783be89830ac483484410dfe1bb41608a3b214e2d0c8188b9685a70b0415885af0be6183417280af02320c1c2ec885f0292057c20f836b030210a40f283b106da090c0578a4107860dcc16983bf06560cf482f86b1135a2f945ae8172877f2d145298af512da27b45d481150f7d0b4e834844108061bfc3768a3a82bf2cac559905f1441046620f85af0c1a02b4214842703ca0ec417288d30916033c65b80af06da06bc52085e10bb217cc29682b1072a07741408253077e096c131812d04861ecc01883c3023207b417a84fd087a03041e582d30982057c34983f9067a1b8435586630ce6071410b415fa0d2110437f86fd0dda191c51d918516862e840af89ea8983106c83484410dfe1bb451d831b17462ebc5cd8c1916950b4e4dc8a970caa1724834832f143249245584119948214b405682b1072a13c4260811905a6106c3ed906908821bfc3768a3b07da0c6c5ca41198caa04648348554877f0b9406781e50762107c1df8b0d11ae43a21dfc2c1083e16bc30680ad0852109c0f282e503ba033c65b81af0bc217cc29682b1072a04b41aa80bf00620efc44b82d3984a0b4c4658c811d3214561038efe877f29043fb865485cb10a42d7860d084e02b40f283b10bb2176c2f9841f0a5a0e5401383c90092122c4698d350a2a09dc191855705c2319c80083d310be055c46283bf0096136417281310db2447481b80e914b632046e742e585ca154444588648aa33a146eb8ea91c623ab42a88e7a85cb43241728b37190239ca08cc11911f917265499069153114560f280ad09160ec452082b1072a009c0ee82810a2a096c1318c6707a6231c4dc865520d21104549816b156d145658688c710ea106c52490690a2a4b222d7c4d30852107c05689050a8e3dfc28d82d1035e07941d882c118e2033c214841f077e0f24860881f0f19131e92691d685cb40dc3a08ebc815b079421380ad05ca10a43b580108987379c1028ec8881f23c451c42e5815a0b6416b82e500210dee4b491dd07ee1c32172c0ad25a60b641608459083e15fc168860f05ae13cc15883c11482103c19a885709120ec41b6825107fe0f7c4c38be312d2210c1c991d9259e2e7c1fb8b9c815b109c282850309a60ec41b685430a7a092c15880270852107c1bd884510821684056919120d2290c19e82e50d5a1bb441640ad86f6150c29e824b108a009c28185051082090c0ee82b1162e1684013835f085213cc1e383c1009202b45208a430b5e131c26145b3a0622fc21bdc4d30582107c21483b106da092c27982b106f646441ffd06908360cf435686ed1286410c5fa8a0521862fa21bdc3950a5a134c2d982c1083e0ec41b685430a7a090c12582b106f6118402b818f083e10a42798027078e012452088950646218c135814913560ffc2e488ed08822acc417896c91db1bfc37e86ed0c8e28ec4768baf1736430c4f848ed8b4e2ac497c896a86f70e5429684d30b660b0420f842907620db42a1853d04960ac40b78a1306f616841ffc4f311da2acc4b68ba717522e741ff8a5291db290447683070987130c25c89b291db29044908baf249a23b2490ca411ef617e425c86ff0dda28ec18d88ed156d20b65ff8bef21862832261c82d0985))))) (q (q (q (ReplayFast.packedGroup 6 0x19651082c500c913061d983c88957167c2a3856d0ade05ba032ca230ffe092450c806525e62892032c24d084e0192162ca21049a23f41f98a1b058a10a44d342c5943609344618a21058a0de42558a1e858b134c1258a19025e41848d483b1010a41a45b58a170572103c1628a24895709341258a19144223f42138a25087b1b3c03c443b9f9200aa20ece8d114a382220dd07911cd10461e48c61113d0fee6e38dcd040e37121f2cc45139d0ede6fb9020876b22642f64381810e09345008b8305660e043ad92828703021c1268a0105664a042aa8b4e86fb48644df42f9a1be1952169c32d018a12aa14fc0b7053e09ba14ec97d01662982148d2290cd906f66598a6503b5066655f891f02f30fdc55e416d865e0cac59e415f92b225cc4d2843111f505566898d0d041e0552094c4190859049655683eb156903565de8bb08057079c0154065824a286a015c02b00ca0352092c3f114450356124840f03ba0394092839511a6035408590371cd6013c6b041258492103c1588da71625042e6d380d5223a40dc6b040d582523a62069c09f146d01963a0802b849a035422c92d309e6034c69a8065072a021c1688a4104820774015827705b20b04158841f11a61f3421e857f06da115c092841b0ec241a422086ff0dda28ec085880906362e6c1ff8bae821729040854125849a183c12980e5033204940f68b0f0a560f2c0b6876108821bf4339815e82db021c12680e50d26324c1fd86ab0dc219cc33181c504310356069806504820774015827705a20b6404380d508362904158841f06d61f344dc8ad515520db468190c281ab0e541e4836b18c221d2069c06503ba00ac13b81bd05a20b6416082b1015e03b407a80bb017a041401780d507620db41be816d078e034a0b6c0871482093420d876120d2110448286ff0dda28ec18d810b93722b541ff8aa881ab0e0406a40d3810e0b4452082d90562093420f87cd184a0df441e882711ad0196168824103ba00ac13b82d905820ac403280d302da2a7c3ef8cad0216083c583410b88360934085416d89e6021c52080e51b4e234c21c812503da1b8c0afc219206e04a676b929d1b450496636815f0522311c6b040d385a20ac412683c918c2231c069841b153e042e1f888f081a70f246d38c61118e10e2032c087085a09343078277037a0ac405780ed01ea02ec05e8105024a00bc3db84c100ca04a41c4814905f2105c05b852b09c6034c20d8a9f14aa042a069c24d01a630946d38865104e2f3a085c3e51049040e0858eb081bf0fc41f28bd881a7093486c8395049a188c5c1886916b2476435686b10e7a1c0c31487f7238e2a62015c2c105b20b4414082410056077446983070562021c52080d3072a1f3420f836d020606640bc80df03da31841e484f3043219d433b86ed0d5e40c419e8b492186276206fc2b1060e021c5208199072a0c8c80e80e5060a310c2d0816d07660f0406f870d0262013c3bf416d810e290412683c9044613cc46b816d09722e9c57a89ed14a62e745c78b5d23b2159421d417985620c1c0438a41033205e40f68c61079213cc10c86750cf219dc37687030d5e0cf44448f7b173505e61588307010e29040cc839506460b84469901d01ca0c1462185a102f20f2411184f311ae05b425c8b98833317240cc90310de21ba435986fb067a2acc7bd8ab883332abc7dc8ace82070db419182e1010e2904126860f1a6a0c1c0729037038a153c26186590cc21a1436f819902be213463083c908b23fa4509925b07960fec3b08fb908821bfc37690311692040c208415f853a057a0ccc087148203944dc85c9152e15a42b5903122f20ed437840d385020c8c17080871482234c69a830705620394216840b05a610e42a786e301a607b463083b70431034e0728d3511a60a0419182e108160b4c2a782b1060e10e4069817987660f0406f86d90e1a04c43458613009e3992069c049203a2ee4140883506460c142f1841d01a605e41e484f303311b8e33c86770e061abc19e8b8b25922e1a2a7d037038a196434286e316763c6c26190dd190e3d7a261cecf253a36320ccc2b105020c1c191901d049a0c1462185a10cda188c5c18fb903322f3a21ccabd1f722aaa169c8d314661f7c65681c50cb21a143718b3b1e36321c410429da06e130c709929d1b05037e0438a41049a039406f815f1bae34dc6238dce82bf40dc261929d1a85037e3d6876105a50186249877a80570f0c16082d905a209040ee88d305020c8c05e80bb01ea03b405783070562021c12680e5078e122c3078775072a1f3420f881f00561edc030829d206e47846b54061849a0c1c0a4815f010e290441388d701be23142a7889280570db41ca808714820934072817f00c2218c182802b1962168441e88d7104e0a740b684b90872311c5dd48d7810e09344828fb911ae47645ff4905849a2ea45ca83eb1759235e7dc833f17de283446b8bfe904f13dc4138bf3174a3ed4538483d8f5a20941f588268eeb234c19182e101ea03b40578307010e0934072842d08161dd43db88150292057c41e8905124247644a184f7053a40dc345494394c6417c5c6483d97221f7c65689d7040e20f47b04775824a10646dc877482bf1eb43b0815e924329845c58bc71f6a2f52482cb8914be2f147da8bd2904b2b345568a1d1f6a) (q (ReplayFast.packedGroup 6 0x75c23c856883af12940df8cef1a5e075c23f8c97008a08440e1865d0e3617546984519809e039468444db841e27ec67944a583d21b147e485ee80e304d4038447d826a2a9a174c6090a41082e1058f46836f120c89540cb874a013623e854d006a186426792990b7216d435b804d0d7102560218618809b12943c281950d0a46ec0a6915f0a9a03fc0db804306ae032c17484df08a60134374848d0e6d013602680950c21032e2b3832f022a03fc0db804306ae1a7c351869d0d221cf40b987212312480c065848d0a5e136c11285188e170e9c64046e998761d0c90144ff889a13fa30cc61900450d8e23c83628a4f4a8c1d485268a2b0e943a5420b8416084428a420b9cf6082c74c467fa41a19fa2f2d2470bc91b3e69b882f1ad51ad6288822c80e3438c00680708bb3021c21641838302060a276c5d909d9134e0f484d2877f066c1df413f849a04fa086c47502190bfe19a82fe8bcb0ccc66744378bf210da276c5e509d910ce4048b66885f374c8648e08882710bc21984128c63169c4bb45e996462c7c2f483ed195d162e385858a8c0f1f34544443b899a18c20fec5fd0bee2f520d6c86917060ae4500413f848213a482392d30f8e422c0f681fd0c0e064c0d6843b03d633b40e4840f027e1ad45748b1d162e144411485f72022110235acb6b20362bb4354851120c507f627481fd014e3184868808901de475411d802c8c2707543dc842c8c0f13a4801927e8b9713a486888cc8413231c4fd8097041231d2295c52b13d20e8c1a245578f060fc4405452b8a564aec101820f074637f2295d2c5074630da271c5f70d9d00b60f2802c868b376c73f82092589037e271852a81ab4804564402d81aa108406a8089010e037c1c5802c82fb184c74940df8112093443480871402019c1248b8323b20e040cf83450d5a18fc09d811501be1d6c2ab40dfa5062d3a06ac0d5011209241c0824d0bd20ac462440d58112093406a80871402019c1248b83033e408c31f86ad1f82019c1268089010e280406a82491706067c811863f0d5a1f54033824d0112021c50080d504922e0c06f819f204618fc356863d0dd2045c5ef85cb2395037e0448087049a09245c180671402067c06a90230c7e1ab43ea8fc11795035606a80df02f9149e6aa83a31aa5141e4fb88ef07ee27e21c3c3870bfe18045c34387979a181c5c54383806202fc69a418d970e0fdc5c44109831a117c22a81090a0d0a4672683a31c9d0426084852707b61284232845f08aa079442a418d8212149c1ed83870446313c1e4842b11f104260f285270cda036c1118c9f08be11542838527044619b406d854320fa115422f84650a4e0f7c1ed818d189e12841c383830cda036c14884ad030e0e340c0842d010600bc0848c6904c21edc35a47cd927e02cc51847b78a5a092c2078327258a1f748868c4a8d6b14b4125840f064e1ad462542918a4e117c630829087370e6c0b7914a8aeb0e9c23c85748cf338ec33c8e5a8aeb447400585748cf340dc1d283a31ab207a473145c988f614d47c38b46871311ec33c917482df19ac35f874a821703042a0824b03ca0c9c2078da68183150416b82c105a20b641e381dd03ca0304126852d153e042c81b83890c5605ba1c4cd5b1b9e03a4442416f86c635a47fb8dda8217042c191827705c2234c69a816f038a375c7368d6309923aaa0b7c6590cb61a147be811d096e1b542258ecf237238f208ecf1d1ec646ec72b410b9c1e368c7a28ed71d3203a4027847b0215030616b824d05a206bc520850307820f1c16c82c10a820ac429e854303ca36e43ef842d0832105c8968cad0092234c51981bf0162071411586590cc23e14342863902de0e247f1811d05c2024c0609003116e46ec410827714aa369c2e48aa91372056c326416f8a0a0934013816f028a0c8c44a47ad856e21fa25cc5a7097119c633883e907e62ca214ec29d12410a8e7d282a323ed1e3690e901f05511dfe1bd8be3062e210a3bac3a5166d1b1605780968bdf07a426990f483af1b14697412183ae04822eec48925a61d2426b453b8bde17742f3853b10e108ee1ed823b07b91d9e11781ea8e9316642ca8870830705fc0c188148e2345e4769449f9496127a386c1ad06a51b8e3718213042237920c5c019096a062a371cedb041e37ba337c5351d250cae197832b152516fe79b85351e691616746866f1de906e60dc810505421e34017443d92962a3421e8a8a847302c427b85fd0a220c442d485bf0b0a08e2367c51109ee1e9a366c01503ea096c2f385e5247516fe2d485fd21961c943a485390b1216fa06ec087049a27ba00ac025002a07d406e44479f46111c35e406380c6407a000c6e5026a1c4400046af84a20d1c0f5415181d20542349c39f2215145e0ee827e81df03bc28b468b88ea12dc81e8fa8815302a4430467999521b321aeca89151a0fcc48b407786ba01da2efcef70bbe3cf233bcec9040e3b8221ec9b5087a2a3c1fb891725e60924543443d849a245c4da843d04962a1a32ac9c70ca919d653b83f714e518a618e81588c4740040f54613840a3bea2b5c7f11b050f8e2f38cdb07c5134e0f384d28ad314d41d187668aab0ea48ef4119849a04622a7c975083e2d02032c065134e021c47e842914360fcc51044d383c20172261c1ed0392089a162c1d325d1) (ReplayFast.packedGroup 6 0x375c01d8e30802f19ec34d81628027005c00982d7058204b20a8c80b02a20fac3c143a7874e00e423f90fd0cd51ebe06b919f0102077c58d87af077a307a437c5990b6216544374345a58a0d14101820f1bf92226141896e910b00b44ba47478776326a38bc7170e8d15166448545191a3af22a2c2110a89218e2c4920a89431284431487f8b12008a32bc65722e5217642e8f0c90eb1034801811b22e208cc44d809282ab03a40aa44d78912135a438c3b1168232ca434d09517a1219630184411fbe14e22c3cc070b0d218e1d591d490c301145934857808601048e743fb88be115c26b420d841a0fec71c82051c89215608d87b68693166c1a4435186a2183a428c207115d17260e390510b911e46109800a8e6b1cd467544d789a6135a2d8c5b1080d1e1e3c3877687330e64640475f9f6e44f2268c4d11c9638b43af81e91a9d134672483a309a10cd61d183348243021c013845508be04823afc7911c91134671690371c9107ce0f983a509a1002e0748481177e1d7c330800b1a45213600e914890970fb40a841d79816075c585484786e200b20b1c14d03de058a327d0650c9d1e6e590879b029e28c241ec05b01c520d66a48d37042235023bcc4850e8e071401b88df1aad19c6126802710950a6e49589190536249a1cfc037252d07ce7aa839f1b6903c63bc91531a0901568df804711f2478c0788054829705340a581f28bd319c42f448318ac2229c417c09f20f9209e46088ba8d8f1b1c4834825846207e23f8c3710fe106fe1199246816302c40df46e981621ba22c5c0b10b150136058804c819702c406542d381620b4a40fc0b11f3d1efe05887be8c9b02c43264815816230ea3a9c0b12195193e058864e8ca702c43294173816205ca328c0b10ca11c8605887528e1302c439042ed81621c220ccc2ed03320fcc1fa8adc8f7b481c19347358af640dc3de455f9852271a14dc8e303420a6c37f92c8853702c414d85670bfe1a4414c891704a60a0418e824b047e24b4032891b1252245413385a90e0606fa14dc567056e04542ff81a1123a205440f863f0d221cf42b4813905320a6c3f19203009e00d42a684770abe1cd41d491fa903f24743568078902b0adc9098064901b249c04389be8c2f0c5c30d409b813602743f240238906008c30b8f9481530294054467f8cfe1d62404c5a916d117960fd85e50772117c233811f11391ffe6ca90c91abd1fc684b82508e5316244f0429f85d60a7a106c3fb041a084c71544f18e5613c2046c1df22a60232084c109138e33f22ecc4170bb1025e04b87288e93025c3a447e5812e21820dcc09703711f6604b8a828bbb025c2ee40a9812e02a208dc097023503be04b80ee854b025c152441b812e106a14fc097053d10fe04b843e84e7025c13942f5812e0bd23e6c09710a11f2e04b8b088f6f025c652478f812e2742276c09709d91e1604b8a128efb025c6654105812e04123aec09710ad1d6e04b88308e7f025c40a4737812e203236ec0970fb11b1604b88948d47025c57c469f812e211a33cc0970f95165e04b859680bf025c02f422b812e08aa137c09704dd103604b840c880f025c2034143812e050a1dcc09707710dd604b837486ab025c1aa418f812e063a02ac09700a902de04b80b68127025c049461d829e41b230dc61d0fca186a30ec61b07e646720c8c09703b6064407a80ce8c330ad451e45ef938612cc4e045d5957e02cc52f45cb926202cc51345b9810e0942185c897061515a60cf8c5086170194185873e8a5f0ae493744db8722119401744a598ce300219cc2e123710cde4df89c107ee238a11dd09718c208ea19ac53511a10cce1038c5285db06648fa892885230bb41488e4f1c5e11ec726804506d21b043318bb285470a8c65942ed83d239346a883a5206e38ba157c41f200100ae04b802a84af05fc17642158f3e12ea0dfc331055d06262c4867882f7095c8c941518efa277450140b580fa020c0174097837e025c2528cad192d025e10a81e5012e054405a81bf181a05ec9848c3082f706240bd83390b960ccc60b4215812e085463c81bf066a4c246744335842a31e405a81bf031205ec19c85cb198e0cce102917e842b1d7424981bf042a021c19a8096842b12943ae8493037e072419b833303d6025c01f87cf074614b410490f50b020224446420988f241ba0ebc3f121b5054604b84a5222a1d7402781bf007205441d381d701ca01cc31386c11f22315c2678ca283af06fc25280b502a2075c033875d03920ce435741d78eba00e4296870a82a31d740a88c96816b12940eb84f321a202d404b81bf0eba054410480e90aea325a05ac1d721a2085425281bf0a5e02d463c8a2d008a44f433086bf0a42025a05ac1e5181a306c0eb90d1182e129410a852f222a06fc04b8c09016a136a297cc2d03ca339a10ac4a5222a06fc10a8cef19a2325c10180450386198435f8c41012d08560df821501ca025c26dc75d09260cd687a852d0f9d085625282b103ae13cc04b8209066a1b7419b8333042a23a219ac4a505620cdc19980870dba1de210ac087066e0ccc3684209815e136c10441d783ae025c057821509b6327210ac215042631f20ebc097037e00fc0eb8335193a44f433086bf0a4311e43c7433583ae06fc19a83390a42136426f81fb0c3a31d2290c1bf007e))) (q (q (ReplayFast.packedGroup 6 0xb6c05a81468183005c35440ad828609cc06082d904960c1c056810b114503060f28143015a1304216814304e6079405684c103ba14f42a1824b01820b7c19087cb18d50b362348ed684e709cc056814304960304207427383ca050c2698da7015a092c06082b11625050e056802b12de050c01589750b3609441ef83c5125e206427481dd25d207d4070909703ca0b5c1a7804925a612f434f4193874a3fda0a1c02b12ea166c01581dd125e274c0a182c1059a064c1a78272832731ac0c941438056050c140896e828700ac2cd892f03ba4ba412881f5212e13b417a89d302861f342b887b68b3700ac168896e8ae3166c1a8402b83ca00aa284c49304110d3e1a781ae887f016421f44e18c3e2d3a260c2d704960ac458982d70496103c19384d31b4d10de5aa8bd517922f3c4bf8afb17822d7c53143db985e2fd21bec3f706f9046e0a0811b01690f46079882e876b065c1338fc711290ab632486a7098246120b5c16b0bad00a601484e1212e14241e08cfc805336e40f289b103be138484b85090a3e0f841e88187047600a424a83b511b6102415643d19b72214c27090970a12147c1e880270106294407d812f086e08ec24a83db0c6d13862708243092a0f446dc83950ae231842f091bf210e0f222f0c027027a0504041807d077212d440186788ae30e541e88853092a1a3c1edc9c907b514ae1ca868e8a1300a41e8825089c30e544428db887b7278c1d18c82805300a44d8824b1b72077c24a83d1072a260c0cc823b076a14ac1a6896f23520ac41e880271b720f6c041807d005e10dc42983d11b720e54469881c87b70f446dc839509c2179c1e083da89c3007c22c859f085a47dc4454495872a0f446dc8445813641f221bcb771ca20e7472b44138f2e0a0a1e8cdb9072a09340f2888524d60f041b885e71b7203cc4d88087072a092411d83b50f5e12ec36840ad804202b21d0c3a107e60fd450443a191ee0fc447a4389848a08d2172c14d0b52207a122c24504260b92181c60b0ae108d611a8ec0859f0e741c44235995a3d920c9c2cd059e10b2010c3c7049a4b4c04480210762107c80e8249084e0c0c09f819305de0c8c126860f11aa1fe40f5823519650c4e6568d5e8327008404483b1083e213c04482410326407412480210762107c1818395027e07ac2e8900105fa127c1248427060604fc043824d09e60a0c3b487fb097e2edc284831310c90bf618582fd081d0c4e88687dc8607022401542d5860630cc41c402183ce0b54010874085ab0f1c16a40218a7609349698089091213541d080bd0506116422e83ab04920f44189841f03022314010857e87a3093424484d50492183c3ae43a1849a1d241418089203a14ec24482490627093484892d3027e0c8c46a860f083e1fe216ac489027e09349698089203a20e4235839501ca0eac12481e10616138481b8da31e9230dc45985e0844b0934043888f097e0fc43fd407995ca2b7416a85ff0f8e2b442b28813138206844078079156a4b240328ad90dfe1bec2d3814f082618fc37686910e7a1bcc54790c30e8a089454d82bf154a11143988753092a17c2112c14f0b4e17fc2b281a1065e306485283a1086e0f4411287c080f32b7416a85ff102627040d087c715a2455415c8079157e1ab439e83ff09624bba16acae515c6019444e881313822b740d085f904ce1bec37e869b0c8e1ccc16a83130b5242d4222873118aa41247b9854d0aba1c747d442d58bf2182c5528a8f05aa0c7415f870d153624a4197823f0f8e2b4440989c1022e29fc062924915b1227656e8ab511e22daa252c4a51869204e043842903311f1e3e3842313810dbe15c811506de1f8c2b490a511da464a408c1e718b91f1e4098ae500ca1f1c55a90210d621c0c2eb8adc8f8f2a3c1688ae515ba0194547842115c6175c37d869b0dfe1a444088a9b0532094c3e38280902320447d2481388422b8a408c25304b642d455247c79022203c5478cc5063a2a922a9c3c10aa519c61a582508aa708ec056839507960f6c29187c707620f1c09681df11a622742a98c1506d21adc35c86c31efa204c338887f1ce1154e81b8552913b22f481b8c769137283c45489c2913323dc47d88e311d6138c47246e588f61b923dfc14f0f7d193e0a7864e912f40848828744912b33140598c54879f0f3c3a941638976058a03ac49300e9218e39987088faf17b43eb86d8904b0ef41e4481d81f6007c09790e28e170e8c64046d798c2388a156c2ad0da1154e0e286590cc2196c36186d71efa1c2c68585531ea11c2e76f88631db919c668585531d61119628f86708667120419942a580721c2a117c22f0549115622a881c83b311940ec439f81462092022c045073d14be0cf852e830705d40c142f583020bd2090c2cd02410d06602834088f311e48a847cd8bce1f323c6c25b0f191f6605287d89097066c45f481d88c2207217ac17505e9202e474884b1015224e12d82a685df0c9c19182ef04fd1b5e35f86d706d23d6c7f690531e1921a6434897c8dcb439c37248358cde3a523c1c6ef0161144e289889e898302bc26087448d9f04c444f81350419083e41a86cf0426083c6d4456f89d246d40fd44bf963231344ea41d988aa117c0ec89b6895715bc25f8c5a88ff07941f2c1e9097504b61f2812c82c71824255412d988a) (ReplayFast.packedGroup 6 0x22042b0426d8db6015212bc42300a9091e017889e80ab058c12681df0496158c0b1824d049600bc123805504ae227c1ae81df085a0c1c26991bf087209fc245852b0646098c2774257848e092c193824302c6077c21691f703a9091e123824d237e007c0ef81630506092c017824d04ae10b41ae91f7114e09c4233914884af093412b424782c609341258279048e095e0d387fb07e624f2123c24d005e20c41ae416389a6058a0ecc02f03b213f2115c3070616103c21989570e5e43aa0f1c6d9074613f20ecc02f0a5a1b642f683990bad07562ff828281fb04d407f90e281a311243e840c1874e44ca02bc01d034e16e402b89de816b0cc40688b630d02194a02bc0b50f62030402b89e7149a1c045c340c180ae2e2a05ac1a724cd007610f81a703aa0074447808700ae06344b3401d803a02d412081af056233640e980c104b60c0412b81d905521a7c2f381a703c61fc430d40c1834e078c974861a803b02d40e982b1023e472444985e701fa0e5c00e81ff07f607aa00ec0b503a60ac408f8893034e090466c801d018208aa07ec2b1016a074c08f8893034e090466c80fd045733244ba41d580ae2bca0d3c38700ae2e1c52681a7153e429c5c241a7849a0752090c51f0b8a0f82060d01f072212a48134057816a078c08f80870562048402b897512de0304161921d04b6224c2f185e7203e074c7c083e118c2492a060c1e3010e015c05a83870182069c115895b12fe0c341a186b10e06099c483422b87ee2dc4115846317a508ae1fb86b10e062f4c1338a5e8183021c1c38bcb16de25e44ba819925ea1aa433d9075058a2bda02bc1e3016a021c1c382b100ae134c12188db204e40bc0e4825304564a24123897916de297455e8af701824b7a123d289210a1aa434d824712b624c4483925f123d091e944824700ca2a841db8ac2848f4214354867b0d6219243818247144e2bbc2e59210848f031411381ef16ea099c52240c1818a0302115c1e3016a015c46d82c3010e181c3cd41e3816a0ac4447886b048e096c13782b903c6208c28383ed00ae134c13689f283c709bc15c822b0f8a282c12689f90f62078c4fe426f816a0ac4447824710d609bc1268bd10f622f1c5ea84f722b509be12d88692106015c269826d8a3e236c3c692ed0555091e11587c510d6091c15c8b730f62423c5e342478456282c4f2422b90d6090441183f70486499a0f1c31709ee1444300834324f21aac2c48733048d02d6450872d016a41ac22841d58fea2aaa05acb87170a2934450888d010e1eac5c585f517ae2a7c85387f501661862017c02f00ad01be318897e80af02d42a080570052093427983c119fa1b1c34786050636092c30d806f208a168411540b58a82015c01485030a0a0934013835f03aa1ee4121824b153e015c12684f3078233f44c084370d8e304430d40a58922124c76e4057816a02b40a280b5015a4bfc02b854103d50166052860480af02d438784a9015a015c125826f0455015e05a824d0a5a02b4269814525fe0e2c29e85430496078c0f5805922b2062c21188f900ae272c0aa4145875a05120aac40f1895051602e8109855e4bfa05ac15503be05541d680b50782042205ac26d09a615e405691f70a8602d41e08372816b147c0aa818b0bc6092c1268027015a036c05a842104de272c563814484df0bbc141426d82aa09341d68423003d062e1d680b7082e10fa0aac0ad09a607ac017901f0a0a0a8a052c6170d1d015e05682ee805f02b4136802f095a0552017c18b00ae00bc0568282805f09b423085410762077c62f85e3010a01fc0c58057049614f41268027118a0c8c0178a51047620ea017c24b0a820ec403f8085049a009c282850304da11840ef8c5f06be14f41bf84ab0316015c1218323004e06bc40580ad072a09bc3c4921f04c21cdc46987b3005e029409688bd038a40dc32c8f2f1e624a9c769426f815a09fa136c18b00ae150c29e85030a0a093401380ad08e2063c13f418b8486150c29e85410a0614141268027015a022c02e83b10ba212b444340578a06141412680270a82150c29e80ad00ae01740c5818f04da0d7c1d68c5e84db141428185410a7a150c125824d004e062c02b8327015a0174042807f04de09b425a802522920eb416a418b815a015c02e808500fe140c282824d004e109c2a1853d049626dc4e582ff08e20c9c0c5814485ff0c242818505049a009c2a084270496015c05689b71396150c29e8243095e178c190856f05fe0512190c24b064d0c2602b80ad02ab0eb402e414586420c2413940578a06141412680270a82109c2a1853d0496090c1ca80ad03be0ec41e385d1054612b41af8057028a0c9c184849f12962edc49e81550f910a8e25680ad0a7a150c12182a287430e8428346119a7e35fc1028d5e8c1b252442480788c0b181452b44858a82177220dc4850e2d07d60fa841a8bff09fc67688770c1917c6043824d13ee2e1c57b8bcb176a3f2c3ea45d78eee1e1c3c0459b81fe15343f6861085ef2d64356873d0fc509ee17b82f304f5164e97f83df00c513be013857908e20eec64f42dd85ba135465084d3111109f6277827c89d314443e0412580f20fac0928acb119d13061fb8a7c897b358c1088db2887707842c943c58e8e10ea139ce8b195a3c920a3c8571c61050e7cc8d5e8217)) (q (ReplayFast.packedGroup 6 0x9dc08e84691c7a3b3c8dd8ee282c7134c29682cd03a905260178243187a0486269800903ba00bc0f2824d00d204848c880bf0676069c04d85fb01960c5c19f86b10c921c0c0b2852d02c6231c27e81310bae05242d78d350991058e269800903ba00bc0f2824d00d204848c880bf0676069c04d85fb01960c5c19f86b10c921c0c0b2852d015e05240ea8385104e0a94105414990be0a740a48161058e2972004c121017e01a419d81a70136032c269802f0486093401d842d03d6058c44f88a7015e0c8c9108cb302d60f0c004416b8d8e3ed44c0416389a6032c01d81eb017e01a419d81a7024210b412681af013617ec18b833f0d5a1a441218c6119ee072419182f105d648842c982370476024c8418a1509c10486034833b05ae104c26980cb05ae00ec0f581c9017e01a419d81a7013617ec18b833f0d5a1a4401788db02ca090c126889f114e033c7fa832313b617141828cb31fe60f841299083052e1382065c069049a247c04d85fb017e0cec0d3876d0d621c0c03282671579026e034824d12fe2b0c5e78a63016618745e4406984962aac1258a4d02c62e3405f8b8b00d2026c16082d704ee032a04dc06904a60934269824b017e069c12187d302c62e345c5809b03d633dc191825b167a32cc5c3861b19e204844f3406984860864161824b017e090c10c8069149a058c5c68b8b05820b5c065cb3d13ce05ac5c3406984962bcc01787d302c62e3405f8b8b049a259c43e8879034e134c19182e119320b0c16082d703ca077459e89e70ace01a40658f631ec23b7c78e8e570ab246ec27a81cb0d19032e81b8ebf1d7a35a471b80cb1d0d01a608a852d00d20d8c23c848d0cfd01a601780691d5a38c47368e851d5e13d40e5877a80d30454017852d008a11a40e28d730cee19fc71e8ee31d9e1964034848d0b350b0e05f824b034e134c296809b03d6018c16282d51d1a0b0c79742d5a06e357c4418e8e858b3a4c81b8f34858700bc126852d08f6438438a86630e5643cc018850102d1086612580bf034e00bc208824b049a1fd4269802f0f6a02fc3e98a4d171614b40f281dd1a6a086437086df0cc61c4c2788ddb0daa373a10cc24d0c3614b41e5887307f1058e1258b10817f09340b182d909a6182405f85e8836b06c40da8218854f2f4c161808713f20b141538b88858b0924161cbc514be053c5e5897b17a62afc2ea831b0edd0a9e0cf85fb06760c641a186b10e06297c1338bca84df00ac141417d9d4e318473d4125810e09340928a9082db109c3f44129a2320dc2089ce691fee3a32077c087049a03bc1c040f78c1e1e12079c0891e6d03be2138150811300b40728d9f188e3b52040c02d010e174486d402d83ca00b203dc5350e1500b607980ef049201ec0408089005a035c07b82410226211c11183bd18c204a40b6842109b505b6082827f064e231c3e1412981de02240898847049a4b4c21089c682270f94077c02d011207a4043824d01de00a4423823b24d6179c079824900ae10b4137889f08ba0ef45ed40ef8112019c043824d01e6092415382af022609bc0778bd113f22e245a88bd3022a0c5c31a40ef83d203cc0be8249011205b41c380870a6603bc4fb8b87179a2f3c5a787d50ace1aa417685a7178503be0f480f302fa14cc124808902da0e1c0338087025203bc3e982c505aa0b0c3208b8a85ab02248348b3c858b0224043906913cd0b0e2b3808900ce3334320863d10f62e3417687a3101109be55590691579044e04482af03d20934137811300f109be0be83a3083a04fc4d4411387e202241578067010e09bc08942af810e09342ab8056854f022404382a3963610b2137c4b3156e021c12685ef0faa1ab431f819f0966019c2b49023153a2c6c569411395322acc4df811315bd05f6705817d027e338a12bc2132175091e3d4809311920a9a122c90707ee297a11ac0f30889076608483b083ab3d146568e9e82ab30e428a40c7818e134c137808300fa092c01d802f049a090c46d868f196611940aa81a7063e03c20aac4d304961ef41268cb702aa14b413c82610616312a0aac52d064e0552063c1df018d03e6126803b0d1d01de09681d8807708d402a8247025e134c023825701f2050403b8e371bb600ec01784fd055e091409e824307720b847eb8ebe80ef026c12381d5049a092c03b42459d0e38141098f2281f3011c0178245071200bc02382450db2083404d8589005e134c64c852d1f46111c35e86b90e463df407c855c848b08d404d824d0496090c12382a2846b10ac02a41d5846a091c023802f03aa083211ac247008e134c017823509fa075612181d4846b077c01782450426010404d852d08f608d42c487290836124c7744245808e077c269809b048a37b46f88589083637aa122c02f09a6011c3da809b0082091c12b80550a5a0b0c249872904fe389c1578244858700bc26980470f6a45bc33086390082091c12b8055025e13f415791111c090abe17a82eb073e19e2151c1d500ed09c60d585e484af077c2698055005e337402a8cdf0136093412b828300ed095e269802f008e0ba41b5424783be134c02a802f19b902fe0178f7e8137091c023c047049a026c05f4247848e095c02a824d048608ec2f0425784ae091a137ccd704db00bc204425780aa00bc1368257138e0f2422f83d70cf2) (ReplayFast.packedGroup 6 0x17c00080d30646098c135882b0e0a05fc21d4075805a210202bc04b00ea179c04083710bb2020405d8175011201d42f3837100be015c06b80bd0482092400089ab024e133404d86ea8103022400582490096020407680750afa000401680f50bd6091a044c02d203a022405dc0750bce178c12082490002088c63088d4811300b412082490096002c072812501020e5401084870792022463088288113002c025824901020084092802d04820f2463086ce8103021c12681ac80eb00b43d4805f0492000443382aa80bf092419380008097002c12480750096109c02f404b884e0d84124807500160e0412080750492000404084cb098a0c8c025826304fd012e3d081bd005a012c6584081805a07ac659812880eb00b421a87a90492000419387650645006606b84a480030924005801900ea000426a826f00bf021c12681d6800301d400c8001005a017c01882490016075412081eb075232cc094808080eb00640058249010e09bc4e54057805a1ea49178cbd0f490066137800104920064005802d00ae008411287a90fde01d4126846b0a76088a03ac4bb02da0dc202bc0010482035c016805f0062092400c800b00ae08942b9919f00ea02240ea83a9151212ec3d482230dea03ac1b540758016092411285730032078405f40578002035c00c802d00ae13343d484a508ce07841c6405780be09240058087049a075421384bf0a6a252c2c48f4c8003017c005807504de02ec00084270aa10006016803103aa0ea41248087049a04943fd84bf00ae1d8429a802104820dac01680310752021c1248a4101ca02bc1488001026a405c06e40bb84920064043824d03c202ec3fd84bf07d61e4a05dc573017d02262b98019017d01d612480ef0015017e124826f081d012e1dd801b03d5002e124804b078e002a025c00b004200b4126804b060e09bc02f85dd11b1017e01092d68097002c025802d048204fc46c84b100be26a41d2861080bf13cc126807907e22acc1718a7c8097021c520802d0482002c09f802109e6093407282a7009610bc55587ff14f6144493c85750b09012e005813f093e26a481b8dd3001604fc4d48323005a1844120901d1772093407292d31d2e120c88e81130096076c41f88d48017017c005802d01ca01d406680891e6e3a346ca81e125363b4a044c02d19f2002c02f8075019a09040f084870112035463080bb06d21adc36180f30a3240dc73440f3805a35c46cc91750756365a06ac02d02d214643b840cd805a0e5406683a5017605a2066c39511ba02ee12081bb198243a42d882fa80eb002c016824d00f201d440383f107ce035406b848700ca02ec7468d950492090401b81c31566034c32c865d100a3e2c38d90530d92225c56b40bb805a0e940a1407580be00b43ff807521923a5428c81e11cd101d60728e8d03c2121c388405f805a093446c805f00f220d486485be80bf002c01680ed049203d412081eb19322364072807500be05a446e911d009601442ef809b805a481425680bd017623143ce405f805a03b407a824103d648140c186f90e7e017c22f87a903b501d604d802d01da03d412088d9114e3dbc06990e900ea00f204dc02d01da092407a824111b2093418388a703da034c8748075170617c418a90a880eb00b412081eb0ba204ac2f5400b84821044016807511b2093403c800b106a432479b4075805a09041248bb9010e093407281e1090e34d404d80f300f203341ca83f100ea20345598a7d07920cac54c819f248601941d98c6115ae04543588805112e053c0b9905b0442378a079c02d083a22ac28c88ad1cd103ae05e80f50371002e016824d00f219bc29a8e0b00163672066c02d0ffe10bc005811281971b642eb8c47026102fe0168b4c813700b440380f280eb47dc3f7842c80d300b44b8803d80120a9a018cd61195a368a004c24300620024034833b064d00c6004806906764b5c00480bf00d20cec0d384d3005e14b40ea8075007a229c0f281dd070a0a4441380350062011e23d84751d4100f612680bf00d20cec0d3809b0d5619cc03a84d303aa00f4057800903da011c10d821708ea32bc0f6824d017e01a419d81a701361aa433d86b10c66134c0ea80af0a5a068c57580c501d6058c1134047807a07b412680bf00d20cec0d3809b0d5219ec26981d5001214b40238e8b03d6364c23d803703922bac1138229018a03342468fee81372d6419e81a312f901d6269803d015e002405f80690676069c126891f158229ec0d18601191e03143548b3f0cf6019c03a81eb0986026a03ac4d3005e075429681dd052200d403a8ea11cd601ec74c407588f646b403a865b045a3df424684b6813700bc2968f2d1de6137c3ba8f24807b0024017803d118e2a2201ec00900d20cec269852d18c24b5c0ea8121019611ec0b5803d0136071c648814882d7134c0ea847b00d20cec05f852d03ca07746a08de502c700dc01841498a5a2d1a090c0690676002496b80bf034e00bc2968e071d163cb43698f288197134c0ea852d03ca077469a8e99190239aa04dc4d3005e0754034833b017e14b40f281dd1b523b6c018c53f0cca04bc5ad4009817e01a419d81a7013617ec0658317067e1aac33984d3005e090c126852d0012077409081ed029202bc28090e9042e00c41708c99206e071432c868502c6)))) (q (q (q (ReplayFast.packedGroup 6 0xfdc65583ed17ba2fac50380e10a5233d486140c986e200bc279807902d203241fb81130972088a064c5fd06e213cc56b8acf15c226fc10d814f2086045c7de8ab30ea208fc0648a7c82d305a456f422d97fe2fec1ed816a82830504017829106c60f0411683a7075a02b41d581eb06f24b4c1ef83b3105a0c1c1ca84f3129610f41e3831906e20abc0598734855f089c02b84b904490ab606d8e57206e38da07bc23f03a603da148c427028109ce5e7816387ee058a116c02f05fd06862fe8538833f02b403484d703d5062e0178458811b06bc36e407d805e0942034c02f08b24b4c0cf807d003e07a4056847f0fc2023412082af0596222c0c5802900d102361e0808c833f077c056807d085a47dc00f802f25a611641e0814111160904046c08d07be1c3a0a0c02f062902a6017819880fb050409e81df005e4b4c03e823f011a271c3878417084a329c3078874811b00bc041d09704a101f60d0802f0482067c0568283063a09fc22c8141010601f433c8097020a18a404680a907c609420d0c02f0482067c0568283063a13cc0d082a704020664288822907ee180c0b187a7039508a62888bcf16de17dc3d3420195ee0fdc0a141a1830200bc969814103d2108c34f8028833f00bc1cf802f25a622c40f48028831b092415c830c831302fc09282b301e905a656d84b915cd029e053838082bf0fcc076415d831a05a209dc23f017d04e61d6909681e70ab43a740db83121342064c331018a1942039c42900e5020669691b080e7134c28f80731a5a00bc1218ce102ca236c22d811901020e548d8822b0ba206a462481d5052200c4886918d1d4502068d885d103523124207827280e700bc1218ce100e6046404083ad0ba200bc0d4836a810300bc6708f9d076208ec06d8c290f7a231a039c02f0486338422d839500ca209408c8073085e13440ae82730f7a06a440d4073976e31243684035806a03243a1870701e60ad4077808900e605b410083f909660f9a039c08903424b2201ac0c90e8603cc15a822d01de08a418380810812057c0b6852f0d5a104434882990c7e04540cf86010e86159c19781390276471c2c6836f01fe013c01a849308ee153403986210d0a142c2298c870b561c82208c52f0d5a18fc08a819f0c02480c1d4813a881303243a186f101e60ad407780890852058c100839d2062108c04340c981e60ad418386b30192020437b808887f310a40b143e784960332064c089019205b412583e70199032607780890c861a5407982b5199a04548528299034204e4027803501fe026c113831d03ae053440a822d045208fc12581ad019a03241f88614856b03bc15b82b502da020412580cd01120f9e21483f102c5051e11f81ac808b2184022814685370104005400180020a6a122c001048901be000806e81e3000407843a180020e8202cc00100b10f96000860c878b0004434401980320f1208dc0190235042e00c810a87af0004295434f80020d3a1dfc00110150eee00088988767000433843a78002154a1cfc00116490e66000877e872f00643a34393803221ba19bc001066d038e00080e28723000441e438d800217a2046c001011906660008198871700642524215803208521c3c0010c350e1600c8612870700041c1438180021f921bfc0010d5d02a600080a886f700042a7415f8002057a1b9c001125d0dc600083be86c70004286436180020dea1afc01913550d7600c89b6867b00643d242c780020b1a195c0010b9900460008010864300045b243198002240218ac00112dd007e000801e82e300040b8430d8002161a185c001196d069600081a486130064633430580023412067c001019d0c060008be285ff00044a042fb80020e4a174c0010fe50b8e00c8c2a85ab000461f42cd80321d6a162c0190fd50b0e000868e855f000423642ab8002210a00dc01900350a9600092e8853b000449e42978002478a137c001237d09ae000898284c700643cf4251800225d2126c001211109260008986848f00042804241800209420d7c001035d08de00088f6845b00043cc422980021e52113c0011299089600089468447000449642218002245a10dc001124d086600088e2842f00044b141db800225820ebc00112c9072e000895a838f006423841bd800224ca0ddc00111fd06e60008914835b000449c41a7800224d20d1c00112b9060e000898882eb00044c2416d800223ea0b5c001133905a6000896682c700044bf4151800225420a4c001123d050e0008930827f00044bc412b80022632094c001131d049e000899a824b00044a941218002262a089c001124903d600088f481e700044ac40ef80022692076c001121d03ae000890281cb000447040dd8002244206bc0011219035600089a081a700044aa40cd8002268a065c001126d02fe000896c817b000448540bb8002242204dc00112250226000899e810f00044c84081800225ca03ac0011331017e000899480af00044a2404b8002264a016c00111e500ae000895e804f00044cb4021800225aa00cc027000300ac000400b840e43fc364400180be0d84124804b001600b4043824d01ca015c0a882af0da2035c1ca8021000209044128075090e28dc0f080ca8003012c124800b00ae0abc03a824100160934124804b010e015c0a882af099a006406b8455005a) (ReplayFast.packedGroup 6 0x2e400480df80e6051205cc08f0012134c296803d0172147c125826d00be3a4c3ef80558a5a00f402a803b03be03c4813831e8173002405c80f900b902e697f81df0a5a00f404784d32175023e04784d3005e048a047c0df0a5a023c26e9125040e134c00480b900760f441ca90371e1102e62698009017232b479a40b989a60024296808f0172075426e9125049603f40748323064e090c02e8207090204047788e4304b632cc0138f0e82030c8c1758cad1e3903f66568db081d3134c24080fd195a395a06fc52d011e137489284d3001202e40ea80e904961e5a05cc4dd04224492047c4d30226075408d8211090214b40808e5f0382010489286610cba214426c862d0e363c4c06f84d303aa388c04780b88237134c08981d5005e3da46808f1504063984862865d0e363e6408d4113805e134c0898123995a3d82089c1010225048626f912482033404269852d0202081c6568f088203120409083330e3e198c87b810082433e647844113890200242698f3f0226084c1038e231e26092c12190e90aee460417082eb1cbe117c790916f0cb21a1412a8285050e0644773411389a612042968e5f008245bc89288510cb2113426c8f130d0a134c121921f03f60ce4790408f811e452206fc4d30a5a314c7d684fb09b20f0c0bb8f128013037c26981e50fbe046400440df995a037c269802f1ec23aac0908211040e075478481e5048643a46d88e5705c20bac78e80ff02263d8a090c4d31d5600bc64c811b0e3e198c080411b89a600bc7b08c990a5a314c7d68f091a023d5a080d1ed1cad037e01783c909a600bc0ee81e50486326463080e90202046c0908395219235a406f8e708243090c63080e90202046c26981e50a5a00f47cc87de8237134c017852d1ec23c246698eaa820307941218100822744ec3dd410189a600bc2968e251a8e376c44884df09ba1b5c6fe40f79ad2084c6a340e989a600bc27e40df89a6064c75540a9815207a406d40a981b602a406f8011046a1072054c0db01be03a40048055015200a2074c0db0332037e0088f351e6e14d41ca8e8d09a2077c02084691da5036e1898d9481b311d489140c78646075205fc5a70f0502ae29480e103a642641ef8167054a09f40558123185202fc2668766817f071c134835c80fb02fc092864101e9013603e804c816f465c09240a98116031a041c13d023501f602181b68043115c010406f805e151a034c02f02c9017e01788da802f0c3c00b405184ee0a7a013c0510d2500862338396802300842428021002100960b883f102bd004601280270022108c210802f054e0f140fe805f058e1bf4399802f054e09cc1fb824500de0a3202fc4f3179e2f0c52e92cf027d009e01383a500d202b446c802707520044211802f074204d472b4027802201a405688d90816009c02f8daf0a4e28cc080854b080a1b9c65c405f8746009e0088069081636c46df8d5510b2370a012c011083e02a2010c41f002300440a0401587aa0d7a008c015015a01f4213802f06c60c741838429072a0cec01083c1078e00941d683ab00be0f2c1ef904706fe21c4142825d0192004403280270cea0372013c0ad208e26a401782ad0af6217401382051ac5017e056807d004a0eac02f4025815a005403e8427005e0d8c1a6830725a610a40c583a7004a12240f0875d0afe1bac00882fa804b02b400a807d005e0e9c0c5842706c60c74272834d060e4b4c21483b1047e077c06f82fb016e0094008407d80d2062c00a802f015a0f04141831d25a6020c21682151f0201f2046c3f71359020e0d580ad004217141648096802b00bc1208015005e094403480ad212e0f7c80f84e708e607aa00ac427002a00bc046901f0105023601792d3033d0096375857e802b036c2f58015005e0c8c1b14015805e116405680e9004a055c00a80d90d9a098c0f5808b011903a601792d308b2183c05680e90afe103423981eb06c61ef461440e9815a312206dc02f25a6116430780ad01c214a484b838b0cda12241de80db054a329c0f5827b0abe1bac3c240db8a5200bc22c9097015a03dc17783628193011481b83650d6e1b047c5869901923a448298e768193011415e82bb055a04d46b4887f1ad9017e1d68622804f03a409a83ba804302b413f814080230dc401784f3019200441168a8508821bf43238021004e12e4077402187ee32ac5fc4011819200bc43680210022017c06d8bf7029e308c11f8ba881b700bc436837109e64b3c5f48a050aca08fc5ce86a106861d5c15c84b10d5a0ffc5e1405f80220dc4279804b0112410c09d4011805e21b4279801100960224093812b034e3ef42d3856506621444431401186e202cc0088b0117de2fdc5068331018a045c3274011816600bc120886d06e213cc967902b165a2fcc5bc83f5063a00445e14021805e21b4064837108b202b422086fd0c8e0084120805f01660fdc6559211165e2dec15f888a80bf13cc1b8802f10da110437e8673036a1ccc37f86ed0df602b415781130b8612e449185cf0b461694090802d00be00ac43280db21861c0418e83591e49044e017886d035a05b404380cd066214442b290c307e20c04176836d074e01ba010c371005e21b422086fd0c8e1bfc3768b6b019213cc089802102da021c06690c307d60db484b8182804312e411f80208227)) (q (ReplayFast.packedGroup 6 0x3e0088005075a0ebc1ca8c990786077c81b8f571ea20f3476f8e571a161b2c8b74005875a0ebc1ca800500f2077c008800f1d6239c424d805301323aac64c8ddb079213f4645809118c1003e008800503be0eb41d78395001e0f0c64c80431d4a092473681331d4d010e050900d0d72010c7be8c810499028671c8e291c6638d4001807a801f01e409683c9005e1f5a002c00f075a0ebc1ca8535000a004464c824b1d663ae40ef8e391ce6043c806400583ca0ebc00280111069024610f8d06800b003c29a8011000a377401fc0a1236100161d6800f0a6a004475981df1ce6014c1d7808b02060d5c002803f0a421adc0c485d3047e3184740400583be003c04583ad075e0e5400280fb012230a2081c011049502461de85350022092c7398eb30922148410486b70d0e216c15b817c801f022c0f283ad075e0e547558eb11d2607446ed862b19161adc36086c30d0e18bc0ef8e7103120ddc685885b047e102c1f78103050a318404880fb001e30a41a2834b0fb102461d783ad1d5618ac0e88ddb03ca3a4c758808b03be39c402981b3072a322c3c586b70122062473f823f18c107461d783ad072a077c04cd1b10142027c04c4189872a1b0c34380530936342c0e883eb07de0a140c4424fa52614d47a88d0b1dbd09367378e73219a39c2125cc731d59092605284b6848b13ac0a041a98d6a1d6440b417598c605160a09097043e00441d88487096213540f0824501b6092420f8a4102ea08140d4814509ee131c2b28b6b0225092676a8f3707363cf2122c3b109aa050484b818c83f713dc06c84f701f2093c03f405183f60142121c16309ee00f20c6c18d0351090610f814082c72f3c0b1803c847713040dc40d1807203443ba42378a1e13a20b5c3f507e205aa116cd690a6a35aa004c00904590576004815c831b00240c640ab801202aa115c00907c9088e00483c4842f00242b842158012226a03cc00900f10816004839883fb002419b41fb80120d220f8c00906a10666004819883b3002424e41d380120dea0e0c00906e506de00487f6836b002462c41a980120d820cfc0090641064e00483188323002418a418b801224ea012c009004905f6004830c82ef0024542417580120c020b8c00905d105a600482aa82cf00241524165801240ca0afc00904d5055e0048250829f00241264145801209220a0c009048104ee004860e8253002411b4127801228d2091c009042d04860048a46823700245bd4119801205d2089c00917d904060048a7081fb00245f940f980122822078c009025103b6004812681d3002407640e380122eaa06fc0091661036600489ae81ab002406a40d38012034a066c0090199032e00480ca818f002457840c380122ce205cc00916f902de0048afe81530024515408f8012299a040c009147d01fe0048a0680fb00245fd4077801220da039c009106501be0048a6a80d3002453c406380122842030c00917f9017e0048b8080bb0024581405980122cba02ac00914dd00ee2de81d48067031406181f0805f08ec1e94009849600ec039824300b2002401781df010a01fc04583d123620eb418581af052e038c0508427083e1b740d48c4905fa03c41a0402f80b2134c01d807303b20172004c03b072a00bc12180090a5a017c02a81df075a018403184910f9e01a47568e6d0d1600cc0be40698a5a002424887cf005e1b942e48e5880c7002401780631d4a17247a94063801200bc29687cf092639bc3b98ee480c300ec02f8055075a077c004802f00c237646f48e21066a385a030c4d3005e00ec64c8395001214b487083c90076017c02a83ad072a090c63087150cc61c4c35f84d3005e32640ef8009025a01dc1b4913d1bad017e269803b00ce0ec402c80df0075016608c803a80ab00ec02a8059005e35ac26983b100e60e54004852d11a204246bc405980aa00ec26983b100e60e54004903710c201ec0848d5a80ab00bc2968db31ac601546c1802f048631846d68d63001200ec1ca8db30b92350c874852d008a036425e803105d60c9c28b84691ae501561038120807700bc121800909a614b401e83a3075200ec28f826d00b201546a187df0ed61b4c5a38dad09be31845c84055801214b401e83a90746134c02f81e500aa02a202cc03b00b2147c040405989a614b401e849500120ea41d1802f04861f7c3b580591b4e12f40308c611b5a011406c40618242360a02cc0090a5a00f41d184d3005e1dac3ef83a91932090c022852700b2360c103875f06650166630918121d20bac6d684d905c2018c410835b1ae60184519403b8a5a00f4269802900de0024296803d0752134c161803b00b200c41d18069005e090c97f805d00fa217c04e83831b061f7c428876a80fb460422f80e880df134c03782c3007601641c385f3001214b401e839d075200bc05c92ff00ba0ac45b5833f0d5a18fc1c682c105ae01f405b83e9213a27fa037c52d007a134c03783d70a3a0024296803d073a0ea4269802f0076023c66080c701d3033c1c740c7916a1ff2047c4d30076146c004852d007a0e741d4802f011e02e201dc1e5007502e63fe82571a89023e28e802f19ae0e3c42681308013134c004808f017201cc02f806904963a4c07481df0116109c1df82a901e2096c11580c681e30a743fd83ed0f2503a626980b90762) (ReplayFast.packedGroup 6 0x22033c00d25cd004e15880130281016e81b8d6a805301ec6ad401fa06e39ca00ec53523bd004e007818d0156067a007c02f001e016c0f38282801f00bc007801b0b02004c0f383fb0ab6004c27581568027007400980e102bd004e0078099019e0074008800d0026329c09b91a30479004e0078247013e00bc04c800d03d60b5c185801d00260d3c04982f102b1004e0148012801f00bc00f81e70506003c00f81e901e60072007c01f03ce030c8a0800e803f019c00e83a9003a019c1d1806d003e00446d98d430426358a033c06d003e0074008806680db007400881e280b7007402d801b00da12cc10f8011001a209c003820a80db016c465805b03aa004478a82031d79019e64283a501bd00a620c8028803b08fc0ab800d194e057400d8581003a019c25881e700da0c1c042406d803600f4121806c80cf006c2c0801d20d2007c033876680db17f419f86ad0e7a171c2c84067805e006c2c0823f003a00f42fe805b060e087c0f682d705822e1c09f8a4113ee2d3c19f8431129e0bdc08a86410d5a1aa423b817b00da44cc348869b0cd619a414c86390e461a2407f901523764124088405b80b6019c03ec2d7005d019e00f809c80b708fc008805b0a8a007c107821f00ce0ea43e9406780ce44cc343865921e6330c74c4067802200343718e6a80b7007c04e805b00ce07dc11f801f013a08cc00d85810022003416f842d09160e1403e8c21038e15e40ab407d842e0612033c01b0b0208c400f809d047e019c16f809f03fe119c14081af012d019e00f809d00b70b04017401f814e08fc00d8581027608fc00f81f70645007e00f80a320f208cc118801b0b02220416686790859007e008848a8037006c215807c803701f400f806701b20e4c00d805b048a057a06cc01b0282016c294815e80cf006c00f81e900ce01f40a080d9002204c42cc859503ea0c8a00fc0d900fa016c00680f705b207ac00f826f01f203ec17581ff08be119c13a91f70caa00a207dc07d01ee0b6413f40f781ee03e4061801b22ce036207cc01b0282016c0068ca702bd03de00d805b01ee07040af40f780fa006c06c8141046631ec2cb406780ce006c0a080d9001a055c653852902ce0bcc03e800d01ee165c0f540f7880e01f207ac08909ee03b204ec00d03d5006e03e802f01b20d2c07a8347001a030c04e80f723ee1fbc12f877d030e01f402d815f07c2148c00d40f781b20d1c061807d005e0c7407a834b0c16016c00880f7030e128404b878f037e07a411f871902ca0f0c1ee40f7847e03641a380c300fa03d401785950c160d2c42a805b002207a407b888b0616200207bc0f501b20d2c03e81e9013a024c0088487068e030c305805b0a92119c0c781d907b207cc59990d50ef1027606c83470186004403e802f01ea016c006817f020e1fbc17a81e91002027431440f581b20d2c1a3807d0c16016c3f083030b3e0b2c2b680c30ec61a8c014406380c600fa053c1e50109028e05180a681b3021406c807c81e7004440040e381c613dc5d740df802203dc6e0407d80b605ac03e83f301a9032681b8f6080b7016c0f281e901320324096809900220034121802f05061e5c27e85d70a1249ec75640c980b6079411181e90596182c2cf856d005e222c215801e80b7088c06f80c9047e0b74121803d040202440b1805b0079032606f81e7010a037c0a081e7001a1e5c06440df844600340f580d985b200ba064cca702ad016e11484e307ee072a006c00d00b6003a035c279005d016e0ee808503be078402d8141001a0f7c0e9405b83ba030c11f834d069603640c080df050a0e441e581e100b6128c0ef85c5011a43a419d8307015e003400880c917221f7c46c8cad040e01aa064c0110192237403580f325b638c2079c01111ba234c072803f042a07ec125829b10b903962b58135117101ae7ae8db31ec239640358f6481bf0234253830b06e903660ee80c306960d34046823f01b2024c15084a70f1d03660ee80c306960414046809d02b1030e13f802e801b00441e1859d01860ac40ef86cf026208340f084fd07521b6464c87e7001a11f41c440c383ba227a052c3f702a1028681b87db206e42f433b4099800608d2046c08d01230c74017408d80fe0212045c07906fa0002042c283005d01fe168802e80c70234016405994ea0fdc0344043857e00ba01fc07900fe036407c802d0166018c2fc831b214d00b610c80f5002205b4072802d02520c6c079909a805f00bc03c802f018600fc4a5802f0086049c115831b1976016202bc0030545014e2d4814d065a014c147828b02e60b9a029c5a9065a1c8402086a5051242d2021c02f01bd01060cb82e4807f109c0c8402f805e00fc02b82270b4e08940c9884b044100fe017822709ee0882017c3f7165a064c59a8c2f1519009e7a98e59004e36ca002c6571ce5000e0018005001f00441e44005800a0e5481b800f000a000c622839503ca0eb41d7801119321b6403c81c30cb2077c361802f049e0fbc13f8220805f094c1d78c99000a000c62281c30cb21b0c03c81df03ca021404583ad072a122c0b483cb2352008409c929305c6050429a853705aa0b140fe8401029d003e1d6802e800700fc0078005078e077c1d68395206e029402085350dca394c71e8e5100060b3a020cf591cb23d4c7708041059d))) (q (q (ReplayFast.packedGroup 6 0x24032851103521a0c33e86490d3a01bc2e8805d05420cf42b5819509b2052c0b0406f954242d40b14067801601a40f5800d00f2050419583c307bd0126656804903c2002c024802f072a121c0348045038a014c32c865f0096003c00d86870d2e0cec18e8581019e0c2c87481b51116237433b828523ee216c15d82f91ea603947284053872a0662024c069013a01e4019848700d2236429383f500e100ce0348db30a6a36c2005c00b002b09dc017400b8016192c019400b802200cc00a83ab090e01a402281c50cc218941ca802700161e440248e08801700cc1ca8015075601a40138007008a0c1c1298d430eaa36b48a08d830016214200ac06903d6005401940499b9232d470b4015805e01a4245804907620f24084801504ca0c22019c01100cd002e24381c50cbe1a5c330862d0cb23e1403480db183a350c6d98db51b0614dc298800b1c26273486780330b6a065c85a83b700a61a7415e85830e11019e0348045090e071433086bf0b820f248a0806680d3000c03440418aca045c020406d82ce33b465340698132014411f801107923184656801100cf1b640cc40479ec2011c70c40618a6a01e200bc007002d017e11f8008802f005c01e816307ee30bc5e1401787e6018400b805e80c30234025405f96de0fd405c4017801e002406280b3032e005c322900680bb10a400381fc801300240a0405b83560b6c008800d023e454c1dc85db06a60c1c19286eb02164b641aa802b0a2601661c484fd0b12006a004c05900b62a040d6805d00120fd457d405980b2069c030805f09ee17dc51492cf15f9018611d805f80b202da02dc05b00b20fdc02e405b8372032c00383f10285016602c81b9019613dc0dd819b063612e40de405980b20fdc0544059828202341fb807300ee0ed4063405580960b0a002cead000a3af2028c1990097003c0a040478e9a3c2201fc07915220fdc1824031a12e05a2003c0030056001c1d581e708520512003c39500060034008802b0282087c003801d006240dc7704031800600340158045072a00440a0821f000e007464c80c90022007c81b8db2803f050410f8058803b326475e8e731d5a35ac0b79132800f007c003801d0056050410f80110006012c6b1401d801a39b2003c01f001a084c0038de70056050400f82130902001c001821f00220e546a1801d1909001e1038481000e007c006802b000607ac0a0821f072a0114018803f1e1200746c1403f828208cc39c8051008a087c0e286590d0e1a1419182e1023a44cc6a98d8d237636d2018c4810282004400686771c7a08cc39c80511d9e071407f86591dc61a1464382e10645001e00f8007001a3b5c0018007006200440ea80470056050410f83950039007e003802b0282087c006801f0c9600fc0ea80c11cd5013613b8ebf1c6e0134743403f8056050410f801f072a003400181eb0c9600fc060804f00224ab471b874b0d6e1a1c0e682851d7e01347438277108900fe0068e29005e09dc73a804d1ccd007e1ca9037000635a4001800d1ab6011403d40078056050410f8011001a000c1ca803f003e12f402d82111ab635a41168006803f00fc0088c990056050410f800d00aa007c7568ee11ec200dc02cd1f92265007e02a803f002232640158141043e0e5400f864b1d7a0554899401f8022003400f4055807e003400181eb05620e5410880551ce231bc7368535007246f408687d10d7216f42dd85b7091e12347be82ed0e76110a02ac211007e00440158141043e013c0258d090072084401f8003085200ac0ba836d0022326400681eb0282087c1ca807b06ce325435b86bb0d0e1c6c71b81cd039e11242258499092e015427c83f700b233545d482b10a4a00bc04a86ad05b2163c37685b280b300ac102405585620c5c2de85bb0b6e00bc2c582d901c5012e64c8eab0496155201fc02b02820eac84b820480570234004841f0852109c0d2817700b200ac01f804b00ce017c09080e900de02a42d48311022e0b4c0a9805480bf0c6c13386fb0dfa1a6c323805f016632ac803811a80bf048c82580ca8097012c13386ff0df61bf4376864700be03c406a8123023215941e790c280bf02cc803818a809703a41f6808e805700241fb80090852069402c84f707d6109c0bb841f000600b402f8067005603ac06e80bd037616a4025402b89ee0c6c39884b90055017e0d1873101750166004842702ee10a40d2841f00be016403080ef010e00b40eb8565022e05340348183016a051a034c42702ee075c03381ad0b5a01d2030c009084e05dc1fb805f80d2033402f80b3061e0534201405980b2026a004c06d001208fc049830f16020224030829317ed024e046800916fd01b653a8009801208fc514810109ee17dc20f8a69000610a421389ad14e6012c2d38a6c80971594288833101620bb4377872501250026214823f001202dc076841f022600fc08b87bf01f90026004841f00da08fc0d3812b0aca144419885f7000610a404b872505da169c0254097825600b408b851109ee17dc29c84b107620db402580bf0829024e86190b90a7101b600484f7063600440068003072a02cc036821d0ce61c9c049809d09620eac0d08e73046e3aca049c011068e3a82036c00d000601b403f81ea80db004400183950756079c013c487206e009c79b4009884e) (ReplayFast.packedGroup 5 0xb400b80628017006c15b800b07e20fd4092401d800a158444f8091008d002e00d82b7014a11ba001c013000607f403c8011003a002c02a81350a6a00da005c0790022002a00ec03b004e04d400e400380f2015c001808b000200ec1fb81b71579004e0028581001200ac00d4009884e0662002c00508520142002c009015a079c002400980a2001c028824100260eac004401380f2004402a802f002600fc017c42700a1006600c802e801300c4004405b843e016a005c00b045901560058834809f087c138404d843e0ee2025cbe1005d0126130802e808f087c0fc4045801639ea01dc00b1d2500e60058d5c806f002c71c403380163ab2014c00b1d29009e0058d688047002c739401f801635aa00ec00b1c6d003e0058ea0800b00bc0f282d100a201f41ca801d001629040ee800f003e009c75e8d6b001639cc02780391d823a8464c802f050238e412984cf0d82001488e80230c76189c073815b0c9a45aa013c00f03ba007c005800f008a009c014800f0a6a0342013c00b1c6e3afc01384ff0129007e005824b00f10076005839503ba003c017814100f2087c00e822d0a6a007a013c00b1d7a00ec75f401f80163af40268eaa8017007c00580c2803f32b40568069004e36cc01b802f05a2079c0ee8c991ec2007c7704027995a002c01380691b1a00cc02292950cb212040d88db50a9a0f0c6d6835b09ba114c0f381dd1b62124c6b94027995a079c01782d1001e009c0ee80611dbe013c0058f1d01fe077476f802f00d2011494a86590d0a1204168814100f2087c227844b04b20b840b3832a804f00bc0f38e5700d2011494a86590d0e0b440ee80271c7900ce03481e70066011c6d893091a8d011e01782d1001e3e6401781e700920b4400781dd00d2011494a86590d0a1204056800b1c323b7c08e8f1d009e0b8407f8c271eae0504586821f008d012672b93091b9500ce01782d1001e0182013c2412265003e003804a8017002c00781e70109003e0178033004e001c00740278066002c11f802705620b5c16082d90092015420f8067046613b403481f10d8a1e141d84067838205a202ac07902922a545558ac11376199c2924049872a003c0cc4033805e009c1688140804f002c042401582f20522005c0150022012481b802f0016012424380690066078402a808d047e43a403383ab000e017401380790a6e006603c84d5099a12c41298169029e0064200825f05a9019e03481990142090c67d88dc80ab019c02a800702d1019e03681408067121c0348045038a198431286591f0a00bc0058049015e0c1c129848b03d6072400680790066019c046823f045e)) (q (ReplayFast.packedGroup 3 0x22407a80d700520c6c11c800f0122076a000c00303c2002400b800d00f2086c301812f0332000426683ab02d20064010835c801300340028079000612c402f851107ee2b840048adf018a07841988085000a067403c85f70122019463f80130dd22a6200bc4d50331005600b801507ee009401e401594ba0fd40804013800a01e42fe804b00862b3c0208aa28007001402f8011000604bc0d5805d0026027404c813d002a013402c889e802b001404c809100d6231c02480828027000c097800d80f2017402980148007001402f80110026000c006802b03d6006c137809900ae007401382b70016034c00b8080804f) (ReplayFast.packedGroup 2 0x2807f000a0004008800303c207a402f80070036160400a8009001600b40428091001a013c09180cd01d207bc14a817100720ff4022400d800a1604243809100b600d427b802300660ca400f400b800e006c2c084b1025e10b4408800b0f5a034a005c12f00220fc4005824300510026002801101da))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25905 : (runProg 6 (evenMask 217) (s25905,get4 s25905 0) p25905).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1.H3 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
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
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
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
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [30] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6169 := (m.poolC false [17, 18] [30] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6221 := (m.poolC false [17, 51] [30] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  intro h26 h40 h82 h84 h86 h88 h102 h104 h106 h108 h110
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u105 := (R u110 (R u108 (R u106 Z2163 106) 108) 110)
  have u98 := (R u110 (R u108 (R u106 Z2173 106) 108) 110)
  have u122 := (R u110 (R u108 (R u106 Z2174 106) 108) 110)
  have u74 := (R u110 (R u108 (R u106 Z2175 106) 108) 110)
  have u44 := (R u108 Z2242 108)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u110 (R u106 (R u102 Z2379 102) 106) 110)
  have u112 := (R u110 (R u106 (R u102 Z2385 102) 106) 110)
  have u126 := (R u110 (R u106 (R u102 Z2391 102) 106) 110)
  have u78 := (R u110 (R u106 (R u102 Z2392 102) 106) 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s25905 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4276 u86 86),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1075,Z5033,Z1075,Z1075⟩,⟨(R Z2104 u42 42),(R Z5872 u126 126),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3271 63),(R Z6945 u122 122),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u84 Z179 84),Z4524,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R (R (R Z1339 u74 74) u82 82) u122 122),(R (R Z5326 u86 86) u126 126),(R (R (R Z1339 u74 74) u82 82) u122 122),(R (R (R Z1339 u74 74) u82 82) u122 122)⟩,⟨(R u49 Z2548 49),(R (R Z6195 u82 82) u98 98),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3540,(R Z7200 u82 82),Z3540,Z3540⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4754 u26 26) u78 78),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1496,(R (R Z5505 u112 112) u126 126),Z1496,Z1496⟩,⟨(R Z2779 u38 38),(R (R Z6546 u98 98) u105 105),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3761,Z7441,Z3761,Z3761⟩⟩,⟨⟨(R u79 Z748 79),(R Z4878 u109 109),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1800,(R Z5706 u126 126),Z1800,Z1800⟩,⟨Z3071,Z6782,Z3071,Z3071⟩,Z4012⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4324,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1141,(R (R (R Z5084 u78 78) u86 86) u112 112),Z1141,Z1141⟩,⟨(R u108 (R u106 Z2271 106) 108),(R Z5991 u98 98),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3351,Z7007,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z227 65),Z4580,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1381,(R Z5353 u86 86),Z1381,Z1381⟩,⟨(R u113 Z2623 113),(R Z6228 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3594,(R Z7246 u82 82),Z3594,Z3594⟩⟩,⟨⟨(R u79 Z545 79),(R Z4791 u86 86),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R (R Z1548 u86 86) u126 126),(R (R Z5546 u26 26) u109 109),(R (R Z1548 u86 86) u126 126),(R (R Z1548 u86 86) u126 126)⟩,⟨(R u127 Z2841 127),(R Z6607 u105 105),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3820,Z7609,Z3820,Z3820⟩⟩,⟨⟨(R u15 Z765 15),Z4901,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1828,(R Z5745 u109 109),Z1828,Z1828⟩,⟨Z3124,(R Z6828 u122 122),Z3124,Z3124⟩,(R Z4060 u86 86)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4384 u26 26),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5125 u78 78),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R (R Z2477 u44 44) u46 46),Z6039,(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,⟨Z3437,(R Z7073 u74 74),Z3437,Z3437⟩⟩,⟨⟨Z300,(R (R Z4694 u109 109) u112 112),Z300,Z300⟩,⟨(R u84 Z1422 84),(R Z5380 u86 86),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2679,Z6287,Z2679,Z2679⟩,⟨Z3641,(R (R Z7292 u82 82) u122 122),Z3641,Z3641⟩⟩,⟨⟨(R u108 Z609 108),(R Z4818 u26 26),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1629,Z5602,Z1629,Z1629⟩,⟨(R u88 Z2898 88),Z6720,(R u88 Z2898 88),(R u88 Z2898 88)⟩,⟨Z3863,Z7685,Z3863,Z3863⟩⟩,⟨⟨(R (R Z886 u20 20) u26 26),(R Z4949 u86 86),(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,⟨(R u110 (R u102 Z1958 102) 110),(R Z5778 u126 126),(R u110 (R u102 Z1958 102) 110),(R u110 (R u102 Z1958 102) 110)⟩,⟨(R Z3200 u46 46),Z6881,(R Z3200 u46 46),(R Z3200 u46 46)⟩,(R Z4138 u78 78)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4448,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1267,(R Z5155 u78 78),Z1267,Z1267⟩,⟨(R u113 Z2531 113),(R (R Z6130 u74 74) u98 98),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3495,(R Z7170 u74 74),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z346 79),(R Z4733 u78 78),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1447,(R (R (R Z5414 u86 86) u112 112) u126 126),Z1447,Z1447⟩,⟨(R u49 Z2719 49),(R Z6456 u98 98),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3696,(R Z7360 u98 98),Z3696,Z3696⟩⟩,⟨⟨(R Z695 u46 46),(R Z4845 u112 112),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5647 u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2991 u26 26) u42 42),(R Z6753 u82 82),(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩,⟨Z3922,(R Z7766 u98 98),Z3922,Z3922⟩⟩,⟨⟨(R u88 (R u84 Z1003 84) 88),Z4988,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R Z2028 u104 104),(R Z5833 u112 112),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z3252 127),Z6917,(R u127 Z3252 127),(R u127 Z3252 127)⟩,(R Z4180 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4296 u86 86) u109 109),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1084,(R Z5051 u112 112),Z1084,Z1084⟩,⟨Z2109,(R Z5958 u74 74),Z2109,Z2109⟩,⟨(R u127 Z3295 127),(R Z6972 u98 98),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u84 Z186 84),(R Z4538 u112 112),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1344,(R (R Z5330 u26 26) u86 86),Z1344,Z1344⟩,⟨(R u113 Z2568 113),(R Z6200 u82 82),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3559,(R Z7225 u82 82),Z3559,Z3559⟩⟩,⟨⟨(R (R Z455 u74 74) u105 105),(R Z4760 u78 78),(R (R Z455 u74 74) u105 105),(R (R Z455 u74 74) u105 105)⟩,⟨Z1502,(R (R Z5517 u26 26) u112 112),Z1502,Z1502⟩,⟨Z2806,(R Z6559 u98 98),Z2806,Z2806⟩,⟨Z3765,(R Z7450 u98 98),Z3765,Z3765⟩⟩,⟨⟨(R u79 Z752 79),(R Z4882 u126 126),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1811,Z5714,Z1811,Z1811⟩,⟨Z3086,Z6791,Z3086,Z3086⟩,(R Z4030 u109 109)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4340,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1151 u24 24),(R (R Z5098 u78 78) u112 112),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u108 (R u106 Z2283 106) 108),Z6000,(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨Z3372,(R (R Z7037 u74 74) u82 82),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z238 65),(R Z4632 u109 109),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1389,(R (R Z5362 u86 86) u126 126),Z1389,Z1389⟩,⟨(R u113 Z2634 113),Z6234,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3614,(R (R (R Z7251 u82 82) u98 98) u105 105),Z3614,Z3614⟩⟩,⟨⟨(R u79 Z556 79),(R Z4796 u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1553,(R (R Z5562 u26 26) u112 112),Z1553,Z1553⟩,⟨(R u127 Z2852 127),(R Z6663 u105 105),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3829,Z7635,Z3829,Z3829⟩⟩,⟨⟨(R u79 Z789 79),(R Z4908 u78 78),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u40 Z1837 40),(R (R Z5749 u112 112) u126 126),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u63 Z3128 63),Z6837,(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4084⟩⟩,⟨⟨⟨(R (R (R Z87 u74 74) u82 82) u98 98),(R (R Z4404 u26 26) u109 109),(R (R (R Z87 u74 74) u82 82) u98 98),(R (R (R Z87 u74 74) u82 82) u98 98)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z5136 u78 78),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R u49 Z2514 49),(R Z6063 u98 98),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3456,(R (R Z7108 u74 74) u98 98),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z314 15),(R Z4704 u109 109),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1426,(R Z5394 u86 86),Z1426,Z1426⟩,⟨(R u84 Z2686 84),Z6306,(R u84 Z2686 84),(R u84 Z2686 84)⟩,⟨Z3647,(R Z7297 u98 98),Z3647,Z3647⟩⟩,⟨⟨Z618,(R Z4823 u26 26),Z618,Z618⟩,⟨Z1645,Z5606,Z1645,Z1645⟩,⟨Z2912,Z6729,Z2912,Z2912⟩,⟨Z3873,(R (R Z7696 u98 98) u122 122),Z3873,Z3873⟩⟩,⟨⟨Z917,Z4956,Z917,Z917⟩,⟨(R (R u102 (R Z1973 u98 98) 102) u104 104),(R (R Z5782 u109 109) u126 126),(R (R u102 (R Z1973 u98 98) 102) u104 104),(R (R u102 (R Z1973 u98 98) 102) u104 104)⟩,⟨(R u63 Z3232 63),(R (R Z6891 u74 74) u98 98),(R u63 Z3232 63),(R u63 Z3232 63)⟩,(R Z4146 u78 78)⟩⟩,⟨⟨⟨Z146,Z4464,Z146,Z146⟩,⟨Z1274,(R (R Z5179 u78 78) u112 112),Z1274,Z1274⟩,⟨(R u113 Z2535 113),(R (R Z6147 u74 74) u105 105),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3503,(R Z7176 u82 82),Z3503,Z3503⟩⟩,⟨⟨(R u40 Z366 40),Z4738,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1471,(R Z5420 u26 26),Z1471,Z1471⟩,⟨(R u113 Z2733 113),Z6486,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3716,(R Z7386 u105 105),Z3716,Z3716⟩⟩,⟨⟨(R u15 Z732 15),Z4851,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1736 u42 42),(R Z5658 u109 109),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u63 Z3036 63),(R Z6761 u82 82),(R u63 Z3036 63),(R u63 Z3036 63)⟩,⟨(R Z3980 u78 78),Z7815,(R Z3980 u78 78),(R Z3980 u78 78)⟩⟩,⟨⟨(R u88 (R u84 Z1015 84) 88),Z5004,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R u40 Z2037 40),(R (R Z5853 u109 109) u112 112),(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R u127 Z3258 127),Z6923,(R u127 Z3258 127),(R u127 Z3258 127)⟩,(R Z4254 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4303 u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1094,(R Z5055 u126 126),Z1094,Z1094⟩,⟨(R Z2210 u44 44),(R Z5964 u82 82),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3317,Z6989,Z3317,Z3317⟩⟩,⟨⟨(R u1 Z200 1),Z4548,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1355,(R (R (R Z5339 u26 26) u86 86) u126 126),Z1355,Z1355⟩,⟨(R u49 Z2597 49),(R (R Z6211 u82 82) u105 105),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3575,(R Z7230 u82 82),Z3575,Z3575⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R Z4766 u78 78),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨Z1509,(R Z5532 u26 26),Z1509,Z1509⟩,⟨(R u63 Z2815 63),(R Z6564 u98 98),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3794,Z7459,Z3794,Z3794⟩⟩,⟨⟨(R u79 Z757 79),(R Z4893 u126 126),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1815,Z5729,Z1815,Z1815⟩,⟨(R Z3096 u44 44),Z6815,(R Z3096 u44 44),(R Z3096 u44 44)⟩,Z4038⟩⟩,⟨⟨⟨Z35,(R Z4356 u112 112),Z35,Z35⟩,⟨(R u88 Z1158 88),(R (R Z5105 u26 26) u78 78),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2319 u46 46),Z6022,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3393,(R (R (R Z7043 u74 74) u82 82) u98 98),Z3393,Z3393⟩⟩,⟨⟨Z250,Z4638,Z250,Z250⟩,⟨Z1394,(R (R Z5368 u86 86) u109 109),Z1394,Z1394⟩,⟨Z2647,Z6250,Z2647,Z2647⟩,⟨Z3618,(R Z7262 u82 82),Z3618,Z3618⟩⟩,⟨⟨Z573,Z4803,Z573,Z573⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5581 u26 26) u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u40 Z2862 40),(R Z6706 u122 122),(R u40 Z2862 40),(R u40 Z2862 40)⟩,⟨Z3842,(R Z7644 u98 98),Z3842,Z3842⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4919 u78 78),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z1867 u98 98) u104 104),Z5762,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨(R u127 Z3165 127),(R Z6845 u98 98),(R u127 Z3165 127),(R u127 Z3165 127)⟩,Z4116⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4412 u26 26),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5142 u78 78),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u49 Z2520 49),(R Z6079 u105 105),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3463,(R (R Z7128 u74 74) u98 98),Z3463,Z3463⟩⟩,⟨⟨(R u15 Z320 15),(R Z4712 u112 112),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u84 Z1431 84),(R Z5405 u86 86),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u84 Z2691 84),Z6338,(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3663,Z7332,Z3663,Z3663⟩⟩,⟨⟨(R u15 Z633 15),Z4828,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u88 Z1650 88),Z5614,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2932 49),(R Z6737 u74 74),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3879,(R Z7738 u98 98),Z3879,Z3879⟩⟩,⟨⟨(R Z941 u20 20),(R Z4971 u26 26),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1989,Z5786,Z1989,Z1989⟩,⟨(R u63 Z3241 63),(R Z6902 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩,(R Z4158 u78 78)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4476,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1285,(R (R Z5187 u78 78) u112 112),Z1285,Z1285⟩,⟨(R u113 Z2540 113),(R Z6170 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3521,(R Z7185 u82 82),Z3521,Z3521⟩⟩,⟨⟨Z390,Z4743,Z390,Z390⟩,⟨Z1481,Z5451,Z1481,Z1481⟩,⟨Z2750,Z6523,Z2750,Z2750⟩,⟨Z3724,Z7420,Z3724,Z3724⟩⟩,⟨⟨(R u15 Z739 15),Z4857,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1786,Z5669,Z1786,Z1786⟩,⟨(R u127 Z3050 127),Z6767,(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3992⟩,⟨⟨Z1046,(R Z5011 u126 126),Z1046,Z1046⟩,⟨(R u40 Z2047 40),(R Z5862 u126 126),(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u127 Z3263 127),(R Z6931 u122 122),(R u127 Z3263 127),(R u127 Z3263 127)⟩,(R Z4262 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4310 u86 86) u126 126),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1098 u24 24),(R (R Z5077 u78 78) u86 86),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨(R u108 Z2224 108),Z5984,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3324,(R Z6998 u98 98),Z3324,Z3324⟩⟩,⟨⟨(R u1 Z213 1),Z4568,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1364,(R (R Z5348 u86 86) u112 112),Z1364,Z1364⟩,⟨(R u49 Z2609 49),(R Z6223 u82 82),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3587,(R (R Z7238 u82 82) u98 98),Z3587,Z3587⟩⟩,⟨⟨(R u15 Z531 15),(R Z4786 u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1516,(R Z5539 u26 26),Z1516,Z1516⟩,⟨Z2829,Z6571,Z2829,Z2829⟩,⟨Z3811,Z7586,Z3811,Z3811⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4897 u109 109) u126 126),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1821,(R Z5739 u112 112),Z1821,Z1821⟩,⟨(R u108 Z3114 108),Z6821,(R u108 Z3114 108),(R u108 Z3114 108)⟩,(R Z4047 u126 126)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4360,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1168,(R (R (R Z5114 u26 26) u78 78) u126 126),Z1168,Z1168⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6034 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3418,(R (R Z7051 u74 74) u82 82),Z3418,Z3418⟩⟩,⟨⟨(R Z272 u38 38),(R Z4676 u109 109),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1413,(R (R Z5372 u86 86) u126 126),Z1413,Z1413⟩,⟨(R Z2671 u20 20),(R Z6270 u105 105),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3633,(R Z7270 u82 82),Z3633,Z3633⟩⟩,⟨⟨(R Z588 u44 44),(R Z4812 u126 126),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5585 u26 26) u126 126),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2881 u24 24),Z6715,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3854,(R (R Z7651 u98 98) u122 122),Z3854,Z3854⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4941 u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1894 u38 38),Z5766,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z3188,Z6853,Z3188,Z3188⟩,(R Z4130 u78 78)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4426,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1260 u26 26),(R (R Z5147 u78 78) u126 126),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u113 Z2527 113),(R (R Z6103 u74 74) u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3488,(R (R Z7135 u74 74) u98 98),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z340 79),(R Z4726 u126 126),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u84 Z1435 84),(R (R Z5409 u86 86) u109 109),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2700,(R Z6411 u98 98),Z2700,Z2700⟩,⟨Z3689,Z7344,Z3689,Z3689⟩⟩,⟨⟨(R (R Z669 u78 78) u109 109),(R Z4837 u126 126),(R (R Z669 u78 78) u109 109),(R (R Z669 u78 78) u109 109)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5629,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2966,(R (R Z6747 u74 74) u122 122),Z2966,Z2966⟩,⟨Z3883,(R Z7746 u98 98),Z3883,Z3883⟩⟩,⟨⟨Z961,Z4980,Z961,Z961⟩,⟨Z2022,Z5825,Z2022,Z2022⟩,⟨(R u127 Z3248 127),(R Z6908 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩,(R (R Z4172 u78 78) u109 109)⟩⟩,⟨⟨⟨(R Z167 u20 20),Z4513,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R (R Z1335 u74 74) u82 82),(R (R Z5191 u78 78) u126 126),(R (R Z1335 u74 74) u82 82),(R (R Z1335 u74 74) u82 82)⟩,⟨(R u49 Z2544 49),(R Z6186 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3533,(R Z7191 u82 82),Z3533,Z3533⟩⟩,⟨⟨(R Z401 u104 104),Z4749,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1492,Z5471,Z1492,Z1492⟩,⟨(R Z2774 u38 38),(R Z6536 u98 98),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3756,Z7426,Z3756,Z3756⟩⟩,⟨⟨(R u79 Z744 79),(R Z4864 u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1796,(R (R Z5698 u109 109) u112 112),Z1796,Z1796⟩,⟨(R u127 Z3061 127),Z6777,(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4002⟩,⟨⟨(R Z1070 u86 86),Z5018,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u40 (R Z2051 u38 38) 40),(R Z5866 u109 109),(R u40 (R Z2051 u38 38) 40),(R u40 (R Z2051 u38 38) 40)⟩,⟨(R u63 Z3267 63),(R Z6936 u98 98),(R u63 Z3267 63),(R u63 Z3267 63)⟩,(R Z4270 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4282 u86 86),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1081,Z5034,Z1081,Z1081⟩,⟨(R Z2105 u42 42),(R Z5886 u82 82),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3272 63),Z6960,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u84 Z181 84),Z4532,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R (R (R Z1340 u74 74) u82 82) u122 122),(R (R Z5327 u26 26) u86 86),(R (R (R Z1340 u74 74) u82 82) u122 122),(R (R (R Z1340 u74 74) u82 82) u122 122)⟩,⟨(R u49 Z2549 49),(R (R Z6196 u82 82) u98 98),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3542,(R (R Z7201 u82 82) u122 122),Z3542,Z3542⟩⟩,⟨⟨(R u1 Z426 1),(R Z4756 u78 78),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1497,(R Z5507 u126 126),Z1497,Z1497⟩,⟨(R u102 Z2782 102),(R (R Z6547 u98 98) u105 105),(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3762,Z7442,Z3762,Z3762⟩⟩,⟨⟨(R u79 Z749 79),(R Z4879 u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1808,Z5709,Z1808,Z1808⟩,⟨Z3075,(R Z6783 u98 98),Z3075,Z3075⟩,Z4017⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4326,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1142,(R (R Z5085 u78 78) u86 86),Z1142,Z1142⟩,⟨(R u108 (R u106 Z2272 106) 108),(R Z5992 u98 98),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3352,Z7013,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z232 65),(R Z4586 u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1382,(R (R Z5359 u86 86) u112 112),Z1382,Z1382⟩,⟨(R u113 Z2624 113),(R (R Z6230 u82 82) u122 122),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3595,(R (R Z7247 u82 82) u122 122),Z3595,Z3595⟩⟩,⟨⟨(R u79 Z550 79),(R Z4793 u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R (R Z1550 u78 78) u86 86) u126 126),(R (R Z5547 u26 26) u112 112),(R (R (R Z1550 u78 78) u86 86) u126 126),(R (R (R Z1550 u78 78) u86 86) u126 126)⟩,⟨(R u127 Z2846 127),Z6618,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3823,Z7630,Z3823,Z3823⟩⟩,⟨⟨(R u15 Z766 15),(R Z4902 u126 126),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u40 Z1830 40),(R (R Z5746 u109 109) u126 126),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u63 Z3125 63),(R Z6829 u98 98),(R u63 Z3125 63),(R u63 Z3125 63)⟩,(R Z4066 u26 26)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4390 u26 26),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z5127 u78 78),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u49 Z2509 49),Z6043,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3439,(R Z7079 u74 74),Z3439,Z3439⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4696 u109 109) u112 112),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1423,(R (R Z5381 u86 86) u126 126),Z1423,Z1423⟩,⟨(R u84 Z2680 84),(R Z6290 u122 122),(R u84 Z2680 84),(R u84 Z2680 84)⟩,⟨Z3642,Z7294,Z3642,Z3642⟩⟩,⟨⟨(R u108 Z610 108),(R Z4820 u26 26),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R Z1630 u24 24),(R Z5603 u109 109),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u88 Z2900 88),(R Z6721 u98 98),(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨Z3864,(R Z7688 u98 98),Z3864,Z3864⟩⟩,⟨⟨(R Z887 u20 20),(R Z4950 u86 86),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u110 (R u102 Z1959 102) 110),(R (R Z5779 u109 109) u112 112),(R u110 (R u102 Z1959 102) 110),(R u110 (R u102 Z1959 102) 110)⟩,⟨(R Z3201 u46 46),(R Z6882 u122 122),(R Z3201 u46 46),(R Z3201 u46 46)⟩,(R Z4140 u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4452 u109 109),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1268,(R (R Z5156 u78 78) u126 126),Z1268,Z1268⟩,⟨(R u113 Z2532 113),(R (R Z6131 u74 74) u98 98),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3496,(R (R Z7171 u74 74) u122 122),Z3496,Z3496⟩⟩,⟨⟨Z349,(R Z4735 u86 86),Z349,Z349⟩,⟨Z1464,(R Z5415 u86 86),Z1464,Z1464⟩,⟨(R u113 Z2727 113),Z6460,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3697,(R (R Z7361 u98 98) u122 122),Z3697,Z3697⟩⟩,⟨⟨(R u15 Z726 15),Z4846,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1733 u38 38) u42 42),(R Z5648 u112 112),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨Z3018,(R (R Z6754 u82 82) u98 98),Z3018,Z3018⟩,⟨(R Z3958 u112 112),(R (R Z7767 u98 98) u122 122),(R Z3958 u112 112),(R Z3958 u112 112)⟩⟩,⟨⟨(R u84 Z1006 84),Z4991,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2029,(R (R Z5834 u112 112) u126 126),Z2029,Z2029⟩,⟨(R u127 Z3253 127),Z6920,(R u127 Z3253 127),(R u127 Z3253 127)⟩,(R Z4184 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4298 u86 86) u112 112),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1085,(R Z5052 u112 112),Z1085,Z1085⟩,⟨Z2189,(R Z5960 u74 74),Z2189,Z2189⟩,⟨(R u127 Z3297 127),Z6979,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u84 Z187 84),(R Z4540 u112 112),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1345,(R (R Z5334 u26 26) u86 86),Z1345,Z1345⟩,⟨(R (R (R Z2593 u82 82) u98 98) u122 122),(R Z6203 u82 82),(R (R (R Z2593 u82 82) u98 98) u122 122),(R (R (R Z2593 u82 82) u98 98) u122 122)⟩,⟨Z3560,(R Z7227 u82 82),Z3560,Z3560⟩⟩,⟨⟨Z460,(R Z4762 u78 78),Z460,Z460⟩,⟨Z1503,(R Z5518 u26 26),Z1503,Z1503⟩,⟨(R u63 Z2808 63),(R Z6560 u98 98),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3773,(R Z7451 u98 98),Z3773,Z3773⟩⟩,⟨⟨(R u79 Z753 79),(R Z4889 u109 109),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1812,Z5715,Z1812,Z1812⟩,⟨Z3093,Z6806,Z3093,Z3093⟩,(R Z4032 u109 109)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4350 u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1153 u24 24),(R Z5099 u78 78),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z6007 u105 105),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨Z3375,(R (R Z7038 u74 74) u82 82),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z239 65),(R Z4634 u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1390,(R Z5363 u86 86),Z1390,Z1390⟩,⟨(R u113 Z2635 113),Z6242,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3615,(R (R Z7254 u82 82) u98 98),Z3615,Z3615⟩⟩,⟨⟨(R u79 Z557 79),(R Z4797 u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5563 u26 26),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2855,(R Z6667 u105 105),Z2855,Z2855⟩,⟨Z3830,Z7640,Z3830,Z3830⟩⟩,⟨⟨(R u79 Z790 79),(R Z4910 u78 78),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u108 Z1852 108),Z5750,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u63 Z3139 63),(R Z6839 u98 98),(R u63 Z3139 63),(R u63 Z3139 63)⟩,(R Z4104 u109 109)⟩⟩,⟨⟨⟨Z88,(R (R Z4406 u26 26) u112 112),Z88,Z88⟩,⟨(R u88 (R u84 Z1226 84) 88),(R (R Z5137 u78 78) u126 126),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R u49 Z2515 49),(R Z6064 u98 98),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3458,(R Z7115 u74 74),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4706 u109 109) u126 126),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1427,(R Z5395 u86 86),Z1427,Z1427⟩,⟨(R u84 Z2688 84),(R Z6310 u98 98),(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3649,Z7298,Z3649,Z3649⟩⟩,⟨⟨(R u15 Z620 15),(R Z4824 u26 26),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u88 Z1646 88),(R Z5607 u126 126),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u49 Z2920 49),(R (R Z6731 u74 74) u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3874,Z7730,Z3874,Z3874⟩⟩,⟨⟨Z935,(R Z4966 u26 26),Z935,Z935⟩,⟨Z1977,(R Z5783 u112 112),Z1977,Z1977⟩,⟨(R u63 Z3233 63),(R Z6898 u74 74),(R u63 Z3233 63),(R u63 Z3233 63)⟩,(R Z4148 u78 78)⟩⟩,⟨⟨⟨Z150,(R Z4466 u126 126),Z150,Z150⟩,⟨Z1280,(R Z5180 u78 78),Z1280,Z1280⟩,⟨(R u113 Z2536 113),(R Z6159 u74 74),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3505,(R Z7177 u82 82),Z3505,Z3505⟩⟩,⟨⟨(R Z374 u24 24),Z4739,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1478,(R Z5421 u26 26),Z1478,Z1478⟩,⟨(R u113 Z2739 113),(R Z6492 u122 122),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3718,Z7411,Z3718,Z3718⟩⟩,⟨⟨(R u15 Z734 15),(R Z4854 u109 109),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R Z1737 u38 38) u42 42),Z5661,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u63 Z3037 63),(R Z6762 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z3986 u86 86)⟩,⟨⟨(R u84 (R Z1020 u82 82) 84),(R Z5007 u109 109),(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨(R u40 Z2038 40),(R Z5854 u109 109),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u127 Z3259 127),(R Z6926 u105 105),(R u127 Z3259 127),(R u127 Z3259 127)⟩,(R Z4256 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4304 u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1095,(R Z5056 u126 126),Z1095,Z1095⟩,⟨(R Z2212 u44 44),Z5966,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3318,Z6990,Z3318,Z3318⟩⟩,⟨⟨(R u1 Z201 1),(R Z4550 u126 126),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1356,(R Z5341 u86 86),Z1356,Z1356⟩,⟨(R u49 Z2598 49),(R (R Z6212 u82 82) u105 105),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3578,(R Z7235 u82 82),Z3578,Z3578⟩⟩,⟨⟨Z512,(R (R Z4767 u78 78) u126 126),Z512,Z512⟩,⟨Z1510,(R Z5534 u26 26),Z1510,Z1510⟩,⟨(R u63 Z2821 63),(R (R Z6566 u98 98) u122 122),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3799,Z7465,Z3799,Z3799⟩⟩,⟨⟨Z758,(R (R Z4894 u109 109) u112 112),Z758,Z758⟩,⟨Z1817,Z5730,Z1817,Z1817⟩,⟨(R Z3097 u44 44),Z6818,(R Z3097 u44 44),(R Z3097 u44 44)⟩,Z4040⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4357,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 Z1159 88),(R (R (R Z5111 u26 26) u78 78) u112 112),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2401,Z6023,Z2401,Z2401⟩,⟨Z3397,(R (R Z7044 u74 74) u82 82),Z3397,Z3397⟩⟩,⟨⟨Z261,Z4640,Z261,Z261⟩,⟨Z1400,(R (R Z5369 u86 86) u112 112),Z1400,Z1400⟩,⟨Z2664,(R Z6254 u98 98),Z2664,Z2664⟩,⟨Z3619,(R Z7263 u82 82),Z3619,Z3619⟩⟩,⟨⟨Z576,(R Z4808 u109 109),Z576,Z576⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5582 u26 26) u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u40 Z2865 40),(R Z6708 u122 122),(R u40 Z2865 40),(R u40 Z2865 40)⟩,⟨Z3847,(R (R Z7646 u98 98) u105 105),Z3847,Z3847⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4920 u78 78) u126 126),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1871,(R Z5763 u109 109),Z1871,Z1871⟩,⟨(R (R Z3175 u109 109) u126 126),(R Z6846 u98 98),(R (R Z3175 u109 109) u126 126),(R (R Z3175 u109 109) u126 126)⟩,(R Z4118 u126 126)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4418 u26 26) u126 126),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1235,(R (R Z5144 u78 78) u112 112),Z1235,Z1235⟩,⟨(R u49 Z2524 49),Z6090,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3464,(R (R Z7129 u74 74) u98 98),Z3464,Z3464⟩⟩,⟨⟨(R u79 Z328 79),(R Z4716 u112 112),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1432,(R Z5406 u86 86),Z1432,Z1432⟩,⟨(R u84 Z2692 84),Z6339,(R u84 Z2692 84),(R u84 Z2692 84)⟩,⟨Z3665,(R Z7333 u98 98),Z3665,Z3665⟩⟩,⟨⟨(R u15 Z634 15),(R Z4834 u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1655,Z5615,Z1655,Z1655⟩,⟨(R u113 Z2953 113),(R (R Z6738 u74 74) u98 98),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3880,(R Z7739 u98 98),Z3880,Z3880⟩⟩,⟨⟨(R u84 Z948 84),(R (R Z4975 u26 26) u112 112),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1990,(R Z5787 u126 126),Z1990,Z1990⟩,⟨(R u63 Z3242 63),(R Z6905 u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩,(R Z4160 u78 78)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4494 u109 109),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1286,(R (R Z5188 u78 78) u112 112),Z1286,Z1286⟩,⟨Z2541,(R Z6172 u82 82),Z2541,Z2541⟩,⟨Z3528,(R Z7186 u82 82),Z3528,Z3528⟩⟩,⟨⟨(R u88 Z391 88),(R Z4746 u109 109),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1482,Z5454,Z1482,Z1482⟩,⟨Z2753,Z6526,Z2753,Z2753⟩,⟨Z3733,Z7423,Z3733,Z3733⟩⟩,⟨⟨(R u15 Z741 15),(R Z4858 u126 126),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1787,Z5670,Z1787,Z1787⟩,⟨(R u127 Z3051 127),(R Z6769 u98 98),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z3994 u26 26)⟩,⟨⟨Z1048,Z5013,Z1048,Z1048⟩,⟨(R u40 Z2048 40),(R (R Z5863 u109 109) u112 112),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨Z3264,Z6933,Z3264,Z3264⟩,(R Z4264 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4314 u26 26),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1100 u24 24),(R (R Z5078 u78 78) u86 86),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u108 Z2225 108),Z5986,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3325,(R Z6999 u98 98),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z221 65),(R Z4570 u109 109),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1366,(R Z5349 u86 86),Z1366,Z1366⟩,⟨(R u49 Z2610 49),(R Z6224 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3589,(R Z7239 u82 82),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z539 79),(R Z4787 u86 86),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1520,(R Z5540 u26 26),Z1520,Z1520⟩,⟨(R u127 Z2834 127),(R Z6580 u105 105),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3813,(R (R Z7591 u98 98) u105 105),Z3813,Z3813⟩⟩,⟨⟨(R u15 Z762 15),(R Z4898 u112 112),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1822,(R Z5742 u126 126),Z1822,Z1822⟩,⟨(R u108 Z3116 108),(R Z6823 u105 105),(R u108 Z3116 108),(R u108 Z3116 108)⟩,(R Z4048 u126 126)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4366 u126 126),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1171,(R Z5116 u78 78),Z1171,Z1171⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6035 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3420,(R (R (R Z7052 u74 74) u82 82) u122 122),Z3420,Z3420⟩⟩,⟨⟨(R u102 Z277 102),(R Z4680 u112 112),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R (R Z1415 u20 20) u26 26),(R Z5374 u86 86),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R Z2672 u20 20),(R Z6272 u105 105),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3635,(R (R Z7281 u82 82) u105 105),Z3635,Z3635⟩⟩,⟨⟨(R Z590 u44 44),(R Z4813 u26 26),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1606,(R (R Z5586 u26 26) u126 126),Z1606,Z1606⟩,⟨Z2886,Z6716,Z2886,Z2886⟩,⟨Z3858,Z7657,Z3858,Z3858⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4942 u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1900 102),(R Z5767 u126 126),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z3192,Z6854,Z3192,Z3192⟩,(R Z4132 u78 78)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4428,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1262,(R Z5149 u78 78),Z1262,Z1262⟩,⟨(R u113 Z2528 113),(R (R Z6104 u74 74) u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3489,(R (R (R Z7136 u74 74) u98 98) u122 122),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z341 79),(R Z4728 u126 126),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u84 Z1437 84),(R (R Z5410 u86 86) u109 109),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u49 Z2701 49),Z6439,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3690,Z7351,Z3690,Z3690⟩⟩,⟨⟨Z677,Z4839,Z677,Z677⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5630,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2988 u26 26) u42 42),(R Z6748 u82 82),(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩,⟨Z3884,(R (R Z7747 u98 98) u122 122),Z3884,Z3884⟩⟩,⟨⟨Z969,Z4981,Z969,Z969⟩,⟨(R Z2024 u104 104),(R (R Z5828 u109 109) u112 112),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z3249 127),(R Z6914 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩,(R (R Z4174 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u84 Z173 84),Z4514,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R (R Z1336 u82 82) u122 122),(R Z5317 u86 86),(R (R Z1336 u82 82) u122 122),(R (R Z1336 u82 82) u122 122)⟩,⟨(R u49 Z2545 49),(R Z6188 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3536,(R (R Z7192 u82 82) u98 98),Z3536,Z3536⟩⟩,⟨⟨Z406,(R Z4750 u126 126),Z406,Z406⟩,⟨Z1493,(R Z5472 u126 126),Z1493,Z1493⟩,⟨(R Z2776 u38 38),(R Z6538 u98 98),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3758,Z7431,Z3758,Z3758⟩⟩,⟨⟨(R u79 Z745 79),Z4865,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1797,(R Z5699 u109 109),Z1797,Z1797⟩,⟨(R u127 Z3062 127),(R Z6778 u122 122),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4004⟩,⟨⟨(R Z1071 u86 86),Z5019,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u40 (R Z2052 u38 38) 40),(R Z5869 u112 112),(R u40 (R Z2052 u38 38) 40),(R u40 (R Z2052 u38 38) 40)⟩,⟨(R u63 Z3268 63),Z6937,(R u63 Z3268 63),(R u63 Z3268 63)⟩,(R Z4271 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4292 u86 86),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1082,(R (R Z5047 u109 109) u112 112),Z1082,Z1082⟩,⟨(R Z2107 u42 42),(R Z5915 u98 98),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3273 63),Z6968,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u84 Z183 84),(R Z4534 u109 109),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1341,(R (R Z5328 u26 26) u86 86),Z1341,Z1341⟩,⟨(R u49 Z2550 49),(R Z6198 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3553,(R (R Z7217 u82 82) u98 98),Z3553,Z3553⟩⟩,⟨⟨(R u65 Z446 65),(R Z4757 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1499,(R Z5510 u26 26),Z1499,Z1499⟩,⟨(R u102 Z2791 102),(R (R Z6548 u98 98) u105 105),(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3763,(R Z7443 u122 122),Z3763,Z3763⟩⟩,⟨⟨(R u79 Z750 79),Z4880,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1809,(R Z5712 u109 109),Z1809,Z1809⟩,⟨Z3080,Z6784,Z3080,Z3080⟩,Z4018⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4328,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1148,(R (R Z5086 u78 78) u86 86),Z1148,Z1148⟩,⟨(R u108 Z2278 108),Z5994,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3357,Z7034,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z233 65),(R Z4588 u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1387,(R Z5360 u86 86),Z1387,Z1387⟩,⟨(R u113 Z2632 113),(R (R Z6231 u82 82) u122 122),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3596,(R (R Z7248 u82 82) u98 98),Z3596,Z3596⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4794 u86 86) u109 109),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R (R Z1551 u78 78) u86 86) u126 126),(R Z5548 u26 26),(R (R (R Z1551 u78 78) u86 86) u126 126),(R (R (R Z1551 u78 78) u86 86) u126 126)⟩,⟨(R u127 Z2847 127),Z6619,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3826,(R Z7633 u98 98),Z3826,Z3826⟩⟩,⟨⟨(R u15 Z767 15),(R Z4903 u126 126),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u40 Z1831 40),(R Z5747 u112 112),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u63 Z3126 63),Z6830,(R u63 Z3126 63),(R u63 Z3126 63)⟩,Z4072⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4392 u26 26),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1216 88),(R Z5128 u78 78),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u49 Z2510 49),Z6058,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3451,(R Z7080 u74 74),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z308 15),(R Z4698 u109 109),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1424,(R (R Z5392 u86 86) u109 109),Z1424,Z1424⟩,⟨(R u84 Z2682 84),(R Z6292 u122 122),(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3644,Z7295,Z3644,Z3644⟩⟩,⟨⟨(R u108 Z611 108),(R (R Z4821 u26 26) u109 109),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R Z1631 u24 24),(R Z5604 u112 112),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u88 Z2903 88),Z6722,(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3866,(R Z7694 u98 98),Z3866,Z3866⟩⟩,⟨⟨(R (R Z888 u20 20) u26 26),(R (R Z4951 u86 86) u126 126),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R u102 Z1960 102),(R Z5780 u109 109),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R Z3202 u46 46),(R (R Z6884 u74 74) u82 82),(R Z3202 u46 46),(R Z3202 u46 46)⟩,(R Z4142 u78 78)⟩⟩,⟨⟨⟨Z139,(R Z4456 u112 112),Z139,Z139⟩,⟨Z1271,(R (R Z5168 u78 78) u112 112),Z1271,Z1271⟩,⟨(R u113 Z2533 113),(R (R Z6132 u74 74) u98 98),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3498,(R Z7173 u82 82),Z3498,Z3498⟩⟩,⟨⟨Z353,Z4736,Z353,Z353⟩,⟨Z1468,(R (R Z5416 u86 86) u126 126),Z1468,Z1468⟩,⟨(R u113 Z2731 113),(R Z6472 u105 105),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3703,Z7368,Z3703,Z3703⟩⟩,⟨⟨(R u15 Z728 15),(R Z4848 u126 126),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1734 u38 38) u42 42),(R (R Z5649 u112 112) u126 126),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u63 Z3024 63),(R Z6755 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3976,(R (R Z7768 u98 98) u122 122),Z3976,Z3976⟩⟩,⟨⟨(R u88 (R u84 Z1013 84) 88),Z4992,(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R u40 Z2035 40),Z5835,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u127 Z3254 127),Z6921,(R u127 Z3254 127),(R u127 Z3254 127)⟩,(R (R Z4186 u78 78) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4300 u86 86) u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1086,(R (R Z5053 u112 112) u126 126),Z1086,Z1086⟩,⟨Z2203,(R Z5962 u82 82),Z2203,Z2203⟩,⟨(R u127 Z3299 127),Z6980,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z189,Z4542,Z189,Z189⟩,⟨Z1349,(R (R (R Z5336 u26 26) u86 86) u112 112),Z1349,Z1349⟩,⟨(R u49 Z2595 49),(R Z6204 u82 82),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3561,(R (R Z7228 u82 82) u98 98),Z3561,Z3561⟩⟩,⟨⟨Z470,(R (R Z4764 u78 78) u112 112),Z470,Z470⟩,⟨Z1504,(R Z5519 u26 26),Z1504,Z1504⟩,⟨(R u63 Z2811 63),(R Z6562 u98 98),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3774,(R (R Z7452 u98 98) u122 122),Z3774,Z3774⟩⟩,⟨⟨(R u79 Z754 79),(R Z4890 u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1813,(R Z5716 u126 126),Z1813,Z1813⟩,⟨(R Z3094 u44 44),(R Z6808 u98 98),(R Z3094 u44 44),(R Z3094 u44 44)⟩,(R Z4034 u112 112)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4352 u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1154 u24 24),(R (R Z5103 u26 26) u78 78),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R u108 Z2293 108) u112 112),Z6018,(R (R u108 Z2293 108) u112 112),(R (R u108 Z2293 108) u112 112)⟩,⟨Z3378,(R (R Z7041 u74 74) u82 82),Z3378,Z3378⟩⟩,⟨⟨Z244,(R Z4636 u112 112),Z244,Z244⟩,⟨Z1392,(R Z5365 u86 86),Z1392,Z1392⟩,⟨(R u113 Z2636 113),Z6246,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3616,(R (R Z7255 u82 82) u98 98),Z3616,Z3616⟩⟩,⟨⟨Z562,(R (R Z4798 u86 86) u126 126),Z562,Z562⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5577 u26 26) u109 109) u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2859,(R (R Z6671 u105 105) u122 122),Z2859,Z2859⟩,⟨Z3831,Z7641,Z3831,Z3831⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z4917 u78 78) u112 112),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u108 Z1853 108),(R Z5751 u126 126),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u63 Z3140 63),(R Z6840 u98 98),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4108 u112 112)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4408 u26 26) u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z5138 u78 78),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u49 Z2518 49),Z6067,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3460,(R (R Z7118 u74 74) u98 98),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z4708 u109 109) u126 126),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u84 Z1428 84),(R (R Z5396 u86 86) u126 126),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u84 Z2689 84),(R Z6311 u98 98),(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3651,Z7305,Z3651,Z3651⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4825 u26 26) u126 126),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u88 Z1647 88),Z5609,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2921 49),(R Z6733 u74 74),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3875,(R Z7732 u122 122),Z3875,Z3875⟩⟩,⟨⟨(R Z938 u20 20),(R Z4968 u26 26),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u40 Z1978 40),(R Z5784 u112 112),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u63 Z3235 63),(R Z6899 u74 74),(R u63 Z3235 63),(R u63 Z3235 63)⟩,(R Z4150 u78 78)⟩⟩,⟨⟨⟨Z152,(R Z4468 u126 126),Z152,Z152⟩,⟨Z1282,(R (R (R Z5183 u78 78) u109 109) u112 112),Z1282,Z1282⟩,⟨(R u113 Z2537 113),(R (R Z6167 u74 74) u122 122),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3506,(R (R Z7178 u82 82) u98 98),Z3506,Z3506⟩⟩,⟨⟨(R u88 Z382 88),Z4740,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1479,(R (R Z5427 u26 26) u112 112),Z1479,Z1479⟩,⟨(R u113 Z2744 113),(R Z6495 u98 98),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3719,(R Z7413 u98 98),Z3719,Z3719⟩⟩,⟨⟨(R u15 Z737 15),(R Z4855 u112 112),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1765,(R Z5662 u126 126),Z1765,Z1765⟩,⟨(R u127 Z3045 127),(R (R Z6763 u82 82) u122 122),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z3988 u86 86)⟩,⟨⟨Z1023,(R Z5008 u112 112),Z1023,Z1023⟩,⟨(R u40 Z2039 40),(R Z5857 u112 112),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u127 Z3260 127),Z6929,(R u127 Z3260 127),(R u127 Z3260 127)⟩,(R (R Z4258 u26 26) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4306 u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1096,(R (R (R Z5074 u26 26) u78 78) u86 86),Z1096,Z1096⟩,⟨(R Z2214 u44 44),Z5968,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3319,(R Z6991 u122 122),Z3319,Z3319⟩⟩,⟨⟨(R u1 Z206 1),(R Z4552 u126 126),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1361,(R Z5342 u86 86),Z1361,Z1361⟩,⟨(R u49 Z2606 49),(R Z6221 u82 82),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3579,(R Z7236 u82 82),Z3579,Z3579⟩⟩,⟨⟨(R u15 Z518 15),(R Z4784 u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1514,(R (R Z5537 u26 26) u109 109),Z1514,Z1514⟩,⟨(R u63 Z2824 63),(R (R Z6567 u98 98) u122 122),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3800,Z7486,Z3800,Z3800⟩⟩,⟨⟨(R u15 Z759 15),(R Z4895 u109 109),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1818,(R Z5731 u126 126),Z1818,Z1818⟩,⟨(R u108 Z3105 108),(R Z6819 u98 98),(R u108 Z3105 108),(R u108 Z3105 108)⟩,(R Z4045 u126 126)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4358,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 Z1162 88),(R (R Z5112 u26 26) u78 78),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6028 u122 122),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3412,(R (R Z7045 u74 74) u82 82),Z3412,Z3412⟩⟩,⟨⟨Z268,(R Z4646 u126 126),Z268,Z268⟩,⟨Z1401,(R Z5370 u86 86),Z1401,Z1401⟩,⟨(R Z2669 u20 20),(R Z6256 u98 98),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3620,(R (R Z7264 u82 82) u122 122),Z3620,Z3620⟩⟩,⟨⟨Z579,(R Z4809 u112 112),Z579,Z579⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5583 u26 26) u112 112) u126 126),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u40 Z2871 40),(R Z6713 u74 74),(R u40 Z2871 40),(R u40 Z2871 40)⟩,⟨Z3848,(R Z7649 u98 98),Z3848,Z3848⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4938 u26 26) u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1892 u38 38),(R Z5764 u112 112),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z3182,(R (R Z6847 u98 98) u122 122),Z3182,Z3182⟩,(R Z4120 u126 126)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4420 u26 26) u126 126),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1256 u26 26),(R Z5145 u78 78),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u113 Z2525 113),Z6095,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3465,(R (R (R Z7131 u74 74) u98 98) u105 105),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4718 u112 112) u126 126),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1433,(R (R Z5407 u86 86) u126 126),Z1433,Z1433⟩,⟨(R u84 Z2693 84),Z6342,(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3666,Z7341,Z3666,Z3666⟩⟩,⟨⟨(R u79 Z656 79),Z4835,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1659,(R Z5616 u126 126),Z1659,Z1659⟩,⟨(R u113 Z2956 113),(R Z6745 u74 74),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3881,(R (R Z7740 u98 98) u122 122),Z3881,Z3881⟩⟩,⟨⟨(R u84 Z951 84),(R Z4976 u26 26),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2015,(R Z5788 u126 126),Z2015,Z2015⟩,⟨(R u63 Z3244 63),(R Z6906 u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩,(R Z4168 u78 78)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4496 u109 109),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1287,(R (R (R Z5189 u78 78) u112 112) u126 126),Z1287,Z1287⟩,⟨(R u49 Z2542 49),(R Z6174 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3530,(R (R Z7187 u82 82) u122 122),Z3530,Z3530⟩⟩,⟨⟨(R u88 Z393 88),(R Z4747 u112 112),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1490,(R Z5460 u112 112),Z1490,Z1490⟩,⟨Z2762,(R Z6534 u98 98),Z2762,Z2762⟩,⟨Z3735,(R Z7424 u98 98),Z3735,Z3735⟩⟩,⟨⟨(R u79 Z742 79),Z4860,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1788,(R Z5671 u126 126),Z1788,Z1788⟩,⟨(R u127 Z3056 127),Z6770,(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z3996 u26 26)⟩,⟨⟨Z1063,(R Z5016 u109 109),Z1063,Z1063⟩,⟨(R u40 Z2049 40),(R (R Z5864 u109 109) u112 112),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u63 Z3265 63),Z6934,(R u63 Z3265 63),(R u63 Z3265 63)⟩,(R Z4268 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4316 u26 26),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1102 u24 24),(R (R Z5080 u78 78) u86 86),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨(R Z2241 u105 105),(R Z5989 u98 98),(R Z2241 u105 105),(R Z2241 u105 105)⟩,⟨Z3326,(R (R Z7000 u98 98) u122 122),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z225 65),(R Z4572 u109 109),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1370,(R Z5350 u86 86),Z1370,Z1370⟩,⟨(R u113 Z2621 113),(R Z6226 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3591,(R Z7240 u82 82),Z3591,Z3591⟩⟩,⟨⟨(R u79 Z543 79),(R Z4788 u86 86),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1527,(R (R Z5541 u26 26) u126 126),Z1527,Z1527⟩,⟨(R u127 Z2837 127),Z6590,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3814,(R Z7594 u98 98),Z3814,Z3814⟩⟩,⟨⟨(R u15 Z763 15),(R Z4899 u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u40 Z1824 40),(R (R Z5743 u109 109) u112 112),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u108 Z3117 108),Z6826,(R u108 Z3117 108),(R u108 Z3117 108)⟩,(R Z4052 u78 78)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4368 u126 126),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1181,(R Z5117 u78 78),Z1181,Z1181⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6036 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3432,(R (R Z7058 u74 74) u98 98),Z3432,Z3432⟩⟩,⟨⟨(R u102 Z286 102),Z4684,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R (R Z1416 u20 20) u26 26),(R (R Z5378 u86 86) u112 112),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R Z2673 u20 20),Z6282,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3637,(R Z7290 u82 82),Z3637,Z3637⟩⟩,⟨⟨(R u108 Z600 108),(R Z4815 u26 26),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R Z1627 u24 24),Z5598,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u88 Z2889 88),Z6718,(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3860,Z7658,Z3860,Z3860⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4944 u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1901 102),(R Z5775 u112 112),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z3195,(R Z6855 u122 122),Z3195,Z3195⟩,(R (R Z4134 u26 26) u78 78)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4432,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1264,(R (R Z5153 u78 78) u112 112),Z1264,Z1264⟩,⟨(R u113 Z2529 113),(R Z6106 u74 74),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3491,(R Z7142 u74 74),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z343 79),(R Z4730 u126 126),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u84 Z1438 84),(R (R Z5412 u86 86) u112 112),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u49 Z2706 49),Z6450,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3691,(R Z7353 u98 98),Z3691,Z3691⟩⟩,⟨⟨Z688,Z4841,Z688,Z688⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5639 u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2989 u26 26) u42 42),(R Z6749 u82 82),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩,⟨Z3885,(R (R Z7757 u98 98) u105 105),Z3885,Z3885⟩⟩,⟨⟨(R u88 (R u84 Z1001 84) 88),Z4983,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R Z2025 u104 104),(R Z5829 u109 109),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z3250 127),(R Z6915 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩,(R (R Z4176 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u84 Z175 84),Z4515,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R (R Z1337 u74 74) u122 122),(R (R Z5323 u86 86) u112 112),(R (R Z1337 u74 74) u122 122),(R (R Z1337 u74 74) u122 122)⟩,⟨(R u49 Z2546 49),(R Z6190 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3538,(R Z7193 u82 82),Z3538,Z3538⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4752 u78 78) u86 86),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1494,(R (R Z5499 u109 109) u112 112),Z1494,Z1494⟩,⟨(R Z2777 u38 38),(R Z6539 u98 98),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3759,Z7432,Z3759,Z3759⟩⟩,⟨⟨(R u79 Z746 79),Z4866,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1798,(R Z5702 u112 112),Z1798,Z1798⟩,⟨(R u127 Z3063 127),Z6780,(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4006⟩,⟨⟨(R Z1072 u86 86),(R Z5020 u126 126),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u40 (R Z2053 u38 38) 40),(R (R Z5870 u112 112) u126 126),(R u40 (R Z2053 u38 38) 40),(R u40 (R Z2053 u38 38) 40)⟩,⟨(R u63 Z3269 63),Z6943,(R u63 Z3269 63),(R u63 Z3269 63)⟩,(R Z4272 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4294 u86 86) u109 109),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1083,(R Z5048 u109 109),Z1083,Z1083⟩,⟨(R Z2108 u42 42),Z5956,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3274 63),Z6971,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u84 Z184 84),(R Z4536 u109 109),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1343,(R (R Z5329 u26 26) u86 86),Z1343,Z1343⟩,⟨(R u49 Z2551 49),(R Z6199 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3557,(R Z7224 u82 82),Z3557,Z3557⟩⟩,⟨⟨(R u65 Z449 65),(R Z4758 u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1500,(R Z5511 u26 26),Z1500,Z1500⟩,⟨(R (R Z2801 u86 86) u126 126),(R Z6558 u98 98),(R (R Z2801 u86 86) u126 126),(R (R Z2801 u86 86) u126 126)⟩,⟨Z3764,(R Z7444 u98 98),Z3764,Z3764⟩⟩,⟨⟨(R u79 Z751 79),Z4881,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1810,(R Z5713 u112 112),Z1810,Z1810⟩,⟨Z3082,Z6790,Z3082,Z3082⟩,Z4020⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4332,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1150 u24 24),(R Z5092 u78 78),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u108 (R u106 Z2282 106) 108),Z5996,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨Z3359,(R Z7036 u122 122),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z237 65),(R Z4630 u109 109),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1388,(R Z5361 u86 86),Z1388,Z1388⟩,⟨(R u113 Z2633 113),(R (R Z6232 u82 82) u122 122),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3613,(R (R Z7249 u82 82) u98 98),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4795 u86 86) u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R (R Z1552 u78 78) u86 86) u126 126),(R (R Z5550 u26 26) u126 126),(R (R (R Z1552 u78 78) u86 86) u126 126),(R (R (R Z1552 u78 78) u86 86) u126 126)⟩,⟨(R u127 Z2849 127),Z6623,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3827,Z7634,Z3827,Z3827⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z4905 u78 78) u86 86),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1834,(R Z5748 u112 112),Z1834,Z1834⟩,⟨(R u63 Z3127 63),Z6836,(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z4080⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4402 u26 26) u109 109),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 Z1218 88),(R Z5135 u78 78),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u49 Z2511 49),(R Z6062 u98 98),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3452,(R (R Z7097 u74 74) u98 98),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z309 15),(R Z4700 u109 109),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u84 Z1425 84),(R (R Z5393 u86 86) u112 112),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u84 Z2683 84),Z6302,(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3645,Z7296,Z3645,Z3645⟩⟩,⟨⟨(R Z612 u74 74),(R (R Z4822 u26 26) u112 112),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u88 Z1643 88),Z5605,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R Z2906 u104 104),Z6728,(R Z2906 u104 104),(R Z2906 u104 104)⟩,⟨Z3868,(R Z7695 u98 98),Z3868,Z3868⟩⟩,⟨⟨(R Z889 u26 26),Z4955,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u110 (R u102 Z1970 102) 110),(R Z5781 u109 109),(R u110 (R u102 Z1970 102) 110),(R u110 (R u102 Z1970 102) 110)⟩,⟨(R Z3203 u46 46),(R Z6886 u74 74),(R Z3203 u46 46),(R Z3203 u46 46)⟩,(R Z4144 u78 78)⟩⟩,⟨⟨⟨Z141,Z4460,Z141,Z141⟩,⟨Z1273,(R Z5169 u78 78),Z1273,Z1273⟩,⟨(R u113 Z2534 113),(R Z6136 u74 74),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3500,(R Z7175 u82 82),Z3500,Z3500⟩⟩,⟨⟨(R u40 Z360 40),(R Z4737 u26 26),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1470,(R (R Z5417 u86 86) u126 126),Z1470,Z1470⟩,⟨(R u113 Z2732 113),Z6482,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3704,Z7374,Z3704,Z3704⟩⟩,⟨⟨(R u15 Z730 15),Z4849,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1735 u38 38),Z5650,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u63 Z3025 63),(R (R Z6758 u82 82) u105 105),(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨(R Z3978 u78 78),Z7794,(R Z3978 u78 78),(R Z3978 u78 78)⟩⟩,⟨⟨(R u88 (R u84 Z1014 84) 88),Z5002,(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R u40 Z2036 40),(R Z5836 u126 126),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u127 Z3257 127),(R Z6922 u98 98),(R u127 Z3257 127),(R u127 Z3257 127)⟩,(R (R Z4188 u78 78) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4301 u86 86),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1093,Z5054,Z1093,Z1093⟩,⟨Z2204,(R Z5963 u82 82),Z2204,Z2204⟩,⟨(R (R Z3316 u112 112) u126 126),(R Z6982 u98 98),(R (R Z3316 u112 112) u126 126),(R (R Z3316 u112 112) u126 126)⟩⟩,⟨⟨Z194,Z4544,Z194,Z194⟩,⟨Z1351,(R (R Z5337 u26 26) u86 86),Z1351,Z1351⟩,⟨(R u49 Z2596 49),(R (R Z6210 u82 82) u105 105),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3572,(R Z7229 u82 82),Z3572,Z3572⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R Z4765 u78 78),(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨Z1508,(R Z5521 u26 26),Z1508,Z1508⟩,⟨(R u63 Z2814 63),(R Z6563 u98 98),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3793,Z7458,Z3793,Z3793⟩⟩,⟨⟨(R u79 Z755 79),Z4891,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1814,(R Z5728 u112 112),Z1814,Z1814⟩,⟨(R Z3095 u44 44),Z6809,(R Z3095 u44 44),(R Z3095 u44 44)⟩,(R Z4036 u112 112)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4354 u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 Z1156 88),(R (R Z5104 u26 26) u78 78),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2318 u46 46),Z6019,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3380,(R (R Z7042 u74 74) u82 82),Z3380,Z3380⟩⟩,⟨⟨Z247,Z4637,Z247,Z247⟩,⟨Z1393,(R Z5367 u86 86),Z1393,Z1393⟩,⟨Z2645,Z6248,Z2645,Z2645⟩,⟨Z3617,(R (R (R Z7256 u82 82) u98 98) u122 122),Z3617,Z3617⟩⟩,⟨⟨Z565,(R Z4799 u26 26),Z565,Z565⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5578 u26 26) u109 109),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2860,Z6702,Z2860,Z2860⟩,⟨Z3832,(R Z7643 u98 98),Z3832,Z3832⟩⟩,⟨⟨(R (R Z810 u78 78) u112 112),(R Z4918 u78 78),(R (R Z810 u78 78) u112 112),(R (R Z810 u78 78) u112 112)⟩,⟨(R u108 Z1864 108),(R Z5752 u126 126),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u127 Z3163 127),(R (R Z6842 u98 98) u105 105),(R u127 Z3163 127),(R u127 Z3163 127)⟩,Z4112⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4410 u26 26),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1228 88),(R Z5140 u78 78),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u49 Z2519 49),Z6071,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3462,(R Z7125 u74 74),Z3462,Z3462⟩⟩,⟨⟨(R u15 Z318 15),(R Z4710 u112 112),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u84 Z1429 84),(R (R Z5404 u86 86) u112 112),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2690,(R Z6312 u98 98),Z2690,Z2690⟩,⟨Z3661,(R Z7322 u98 98),Z3661,Z3661⟩⟩,⟨⟨(R u15 Z622 15),Z4827,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u88 Z1649 88),(R Z5613 u112 112),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2926 49),(R Z6736 u74 74),(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3878,(R (R Z7735 u98 98) u105 105),Z3878,Z3878⟩⟩,⟨⟨(R Z940 u20 20),(R Z4969 u26 26),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u40 Z1983 40),(R (R Z5785 u112 112) u126 126),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u63 Z3238 63),(R Z6901 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩,(R Z4152 u78 78)⟩⟩,⟨⟨⟨Z159,Z4470,Z159,Z159⟩,⟨Z1283,(R (R Z5184 u78 78) u109 109),Z1283,Z1283⟩,⟨(R u113 Z2538 113),(R Z6169 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3517,(R Z7179 u82 82),Z3517,Z3517⟩⟩,⟨⟨(R u88 Z385 88),Z4741,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1480,Z5444,Z1480,Z1480⟩,⟨(R u113 Z2745 113),Z6522,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3722,Z7414,Z3722,Z3722⟩⟩,⟨⟨(R u15 Z738 15),Z4856,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1770,(R Z5668 u112 112),Z1770,Z1770⟩,⟨(R u127 Z3049 127),Z6764,(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3990⟩,⟨⟨Z1025,Z5009,Z1025,Z1025⟩,⟨(R u40 Z2040 40),(R (R Z5859 u112 112) u126 126),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u127 Z3261 127),Z6930,(R u127 Z3261 127),(R u127 Z3261 127)⟩,(R (R Z4260 u26 26) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4308 u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1097 u24 24),(R (R Z5075 u78 78) u86 86),(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨(R u108 Z2223 108),Z5970,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3320,(R Z6992 u98 98),Z3320,Z3320⟩⟩,⟨⟨(R u1 Z207 1),Z4560,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1363,(R Z5346 u86 86),Z1363,Z1363⟩,⟨(R u49 Z2607 49),(R Z6222 u82 82),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3585,(R (R Z7237 u82 82) u122 122),Z3585,Z3585⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4785 u26 26) u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1515,(R (R Z5538 u26 26) u112 112),Z1515,Z1515⟩,⟨(R u63 Z2826 63),(R (R Z6568 u98 98) u122 122),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3810,(R Z7568 u98 98),Z3810,Z3810⟩⟩,⟨⟨(R u15 Z760 15),(R Z4896 u109 109),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u40 Z1819 40),(R Z5738 u109 109),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u108 Z3107 108),Z6820,(R u108 Z3107 108),(R u108 Z3107 108)⟩,(R Z4046 u126 126)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4359,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1167,(R (R Z5113 u26 26) u78 78),Z1167,Z1167⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6031 u74 74),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3417,(R (R Z7050 u74 74) u82 82),Z3417,Z3417⟩⟩,⟨⟨(R Z270 u38 38),(R Z4648 u126 126),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1404,(R Z5371 u86 86),Z1404,Z1404⟩,⟨(R Z2670 u20 20),Z6260,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3632,(R Z7269 u82 82),Z3632,Z3632⟩⟩,⟨⟨Z582,Z4810,Z582,Z582⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5584 u26 26),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u40 Z2873 40),(R Z6714 u82 82),(R u40 Z2873 40),(R u40 Z2873 40)⟩,⟨Z3849,(R Z7650 u98 98),Z3849,Z3849⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4939 u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1893 u38 38),Z5765,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z3186,(R Z6850 u105 105),Z3186,Z3186⟩,(R (R Z4126 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4424,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1259 u26 26),(R Z5146 u78 78),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u113 Z2526 113),(R (R Z6102 u74 74) u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3467,(R (R Z7134 u74 74) u98 98),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4720 u112 112) u126 126),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u84 Z1434 84),(R (R (R Z5408 u86 86) u109 109) u112 112),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2694,Z6343,Z2694,Z2694⟩,⟨Z3668,(R Z7343 u98 98),Z3668,Z3668⟩⟩,⟨⟨(R u79 Z658 79),Z4836,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5628 u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2961 u105 105) u122 122),(R Z6746 u74 74),(R (R Z2961 u105 105) u122 122),(R (R Z2961 u105 105) u122 122)⟩,⟨Z3882,(R Z7745 u98 98),Z3882,Z3882⟩⟩,⟨⟨(R u84 Z952 84),(R Z4977 u26 26),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2016,(R Z5824 u112 112),Z2016,Z2016⟩,⟨(R u63 Z3247 63),(R (R Z6907 u82 82) u98 98),(R u63 Z3247 63),(R u63 Z3247 63)⟩,(R (R Z4170 u78 78) u109 109)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4510 u126 126),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1315,(R Z5190 u78 78),Z1315,Z1315⟩,⟨(R u49 Z2543 49),(R Z6176 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3531,(R Z7190 u82 82),Z3531,Z3531⟩⟩,⟨⟨(R u88 Z396 88),Z4748,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1491,(R Z5469 u112 112),Z1491,Z1491⟩,⟨Z2768,(R Z6535 u98 98),Z2768,Z2768⟩,⟨Z3739,Z7425,Z3739,Z3739⟩⟩,⟨⟨(R u79 Z743 79),(R Z4863 u109 109),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1789,Z5684,Z1789,Z1789⟩,⟨(R u127 Z3057 127),(R Z6773 u105 105),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4000⟩,⟨⟨Z1064,(R Z5017 u112 112),Z1064,Z1064⟩,⟨(R u40 Z2050 40),(R (R (R Z5865 u109 109) u112 112) u126 126),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u63 Z3266 63),Z6935,(R u63 Z3266 63),(R u63 Z3266 63)⟩,(R Z4269 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4320,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1129,(R (R Z5082 u78 78) u86 86),Z1129,Z1129⟩,⟨(R u108 (R u106 Z2270 106) 108),(R Z5990 u98 98),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨Z3328,Z7006,Z3328,Z3328⟩⟩,⟨⟨(R u65 Z226 65),(R Z4576 u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1371,(R Z5352 u86 86),Z1371,Z1371⟩,⟨(R u113 Z2622 113),(R Z6227 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3593,(R Z7245 u82 82),Z3593,Z3593⟩⟩,⟨⟨(R u79 Z544 79),(R Z4789 u86 86),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R (R Z1547 u78 78) u86 86),(R Z5543 u26 26),(R (R Z1547 u78 78) u86 86),(R (R Z1547 u78 78) u86 86)⟩,⟨(R u127 Z2840 127),(R Z6600 u122 122),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3817,(R Z7595 u98 98),Z3817,Z3817⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z4900 u112 112) u126 126),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u40 Z1825 40),(R Z5744 u109 109),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R Z3119 u122 122),Z6827,(R Z3119 u122 122),(R Z3119 u122 122)⟩,(R Z4058 u86 86)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4374 u26 26),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z5124 u78 78),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6038,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3434,(R (R Z7072 u74 74) u98 98),Z3434,Z3434⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R Z4692 u126 126),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1421,(R Z5379 u86 86),Z1421,Z1421⟩,⟨Z2678,Z6286,Z2678,Z2678⟩,⟨Z3639,(R (R Z7291 u82 82) u122 122),Z3639,Z3639⟩⟩,⟨⟨(R u108 Z601 108),(R Z4816 u26 26),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R Z1628 u24 24),Z5600,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u88 Z2892 88),Z6719,(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3861,Z7664,Z3861,Z3861⟩⟩,⟨⟨(R (R Z885 u20 20) u26 26),(R (R Z4948 u86 86) u112 112),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R Z1923 u109 109),Z5776,(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨Z3199,(R Z6871 u105 105),Z3199,Z3199⟩,(R (R Z4136 u26 26) u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4440,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1265,(R Z5154 u78 78),Z1265,Z1265⟩,⟨(R u113 Z2530 113),(R Z6124 u74 74),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3493,(R Z7149 u74 74),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z344 79),(R Z4732 u126 126),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1443,(R (R Z5413 u86 86) u112 112),Z1443,Z1443⟩,⟨(R u49 Z2707 49),(R Z6454 u98 98),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3694,(R Z7359 u98 98),Z3694,Z3694⟩⟩,⟨⟨(R Z694 u46 46),(R Z4844 u109 109),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5643 u109 109) u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2990 u26 26) u42 42),(R Z6752 u82 82),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩,⟨Z3886,(R (R (R Z7758 u98 98) u105 105) u122 122),Z3886,Z3886⟩⟩,⟨⟨(R u88 (R u84 Z1002 84) 88),(R Z4987 u112 112),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R Z2027 u104 104),(R Z5832 u112 112),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z3251 127),(R (R Z6916 u82 82) u122 122),(R u127 Z3251 127),(R u127 Z3251 127)⟩,(R Z4178 u78 78)⟩⟩,⟨⟨⟨(R u84 Z177 84),Z4522,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R (R (R Z1338 u74 74) u82 82) u122 122),(R Z5324 u86 86),(R (R (R Z1338 u74 74) u82 82) u122 122),(R (R (R Z1338 u74 74) u82 82) u122 122)⟩,⟨(R u49 Z2547 49),(R (R Z6194 u82 82) u98 98),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3539,(R Z7199 u82 82),Z3539,Z3539⟩⟩,⟨⟨(R u1 Z414 1),(R Z4753 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1495,(R Z5503 u112 112),Z1495,Z1495⟩,⟨(R Z2778 u38 38),(R Z6540 u98 98),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3760,(R Z7434 u98 98),Z3760,Z3760⟩⟩,⟨⟨(R u79 Z747 79),(R Z4867 u126 126),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1799,(R (R Z5704 u112 112) u126 126),Z1799,Z1799⟩,⟨Z3068,Z6781,Z3068,Z3068⟩,Z4008⟩,⟨⟨(R Z1074 u86 86),(R Z5032 u112 112),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u40 (R Z2054 u38 38) 40),(R (R Z5871 u112 112) u126 126),(R u40 (R Z2054 u38 38) 40),(R u40 (R Z2054 u38 38) 40)⟩,⟨(R u63 Z3270 63),Z6944,(R u63 Z3270 63),(R u63 Z3270 63)⟩,(R Z4274 u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25905 ok25905)
